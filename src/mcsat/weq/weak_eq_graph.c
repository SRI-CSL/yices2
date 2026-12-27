/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#include "weak_eq_graph.h"

#include "mcsat/tracing.h"
#include "mcsat/utils/branch_utils.h"
#include "terms/term_explorer.h"

#include "utils/int_array_sort2.h"
#include "utils/ptr_vectors.h"
#include "utils/refcount_strings.h"


// declaration
void weq_graph_stats_init(weq_graph_t* weq);

void weq_graph_construct(weq_graph_t* weq, plugin_context_t* ctx, eq_graph_t* eq) {
  weq->ctx = ctx;
  scope_holder_construct(&weq->scope);

  weq->eq_graph = eq;

  init_ivector(&weq->array_terms, 0);
  init_ivector(&weq->select_terms, 0);

  init_ptr_hmap(&weq->fun_node_map, 0);

  init_int_hmap(&weq->val_id_term_map, 0);
  init_tuple_hmap(&weq->not_weak_eq_cache, 0);

  init_ivector(&weq->path_cond, 0);
  init_ivector(&weq->path_edges1, 0);
  init_ivector(&weq->path_edges2, 0);

  weq_graph_stats_init(weq);
}

void weq_graph_destruct(weq_graph_t* weq) {
  scope_holder_destruct(&weq->scope);

  delete_ivector(&weq->array_terms);
  delete_ivector(&weq->select_terms);

  delete_ivector(&weq->path_cond);
  delete_ivector(&weq->path_edges1);
  delete_ivector(&weq->path_edges2);

  weq_graph_clear(weq);
  delete_ptr_hmap(&weq->fun_node_map);
  delete_int_hmap(&weq->val_id_term_map);
  delete_tuple_hmap(&weq->not_weak_eq_cache);
}

void weq_graph_push(weq_graph_t* weq) {
  scope_holder_push(&weq->scope,
                    &weq->array_terms.size,
                    &weq->select_terms.size,
                    NULL);
}

void weq_graph_pop(weq_graph_t* weq) {
  uint32_t t1, t2;

  // Pop the int variable values
  scope_holder_pop(&weq->scope,
                   &t1, &t2,
                   NULL);

  ivector_shrink(&weq->array_terms, t1);
  ivector_shrink(&weq->select_terms, t2);
}

void weq_graph_stats_init(weq_graph_t* weq) {
  weq->stats.array_check_calls = statistics_new_int(weq->ctx->stats, "mcsat::uf::array_check_calls");
  weq->stats.array_terms = statistics_new_int(weq->ctx->stats, "mcsat::uf::array_terms");
  weq->stats.select_terms = statistics_new_int(weq->ctx->stats, "mcsat::uf::select_terms");
  weq->stats.array_update1_axioms = statistics_new_int(weq->ctx->stats, "mcsat::uf::array_update1_axioms");
  weq->stats.array_update2_axioms = statistics_new_int(weq->ctx->stats, "mcsat::uf::array_update2_axioms");
  weq->stats.array_ext_axioms = statistics_new_int(weq->ctx->stats, "mcsat::uf::array_ext_axioms");
}

static
bool weq_graph_function_type_is_equality_sensitive(weq_graph_t* weq, type_t tau) {
  return type_kind(weq->ctx->types, tau) == FUNCTION_TYPE &&
    mcsat_branch_type_is_equality_sensitive(weq->ctx, tau);
}

static
bool weq_graph_function_pair_is_equality_sensitive(weq_graph_t* weq, term_t lhs, term_t rhs) {
  type_t tau;

  tau = term_type(weq->ctx->terms, lhs);
  return tau == term_type(weq->ctx->terms, rhs) &&
    weq_graph_function_type_is_equality_sensitive(weq, tau);
}

#ifndef NDEBUG
static
void weq_graph_assert_generated_equality_sensitive(weq_graph_t* weq, const char* origin,
                                                   term_t lhs, term_t rhs) {
  type_t tau;

  (void) origin;
  if (!mcsat_branch_equality_sensitivity_is_frozen(weq->ctx)) {
    return;
  }
  tau = super_type(weq->ctx->types, term_type(weq->ctx->terms, lhs), term_type(weq->ctx->terms, rhs));
  assert(tau != NULL_TYPE && "WEQ generated equality on mismatched types");
  assert(mcsat_branch_type_is_equality_sensitive(weq->ctx, tau) &&
         "WEQ generated equality on non-sensitive type");
}

// Where the build is a debug build, when the weak-equality check explains an equality with a new
// equality atom whose type is equality sensitive, the weak-equality check shall not stop on the
// equality-sensitivity assert for that atom.
// Thus the assert tests the type of the new atom, as the equality-sensitivity scan does, and not
// the type of the two terms that the check explains.
static
void weq_graph_assert_new_reason_sensitive(weq_graph_t* weq, term_t reason) {
  term_table_t* terms = weq->ctx->terms;

  reason = unsigned_term(reason);
  if (reason == true_term ||
      !mcsat_branch_equality_sensitivity_is_frozen(weq->ctx) ||
      variable_db_has_variable(weq->ctx->var_db, reason) ||
      term_constructor(terms, reason) != YICES_EQ_TERM ||
      term_num_children(terms, reason) == 0) {
    return;
  }
  assert(mcsat_branch_type_is_equality_sensitive(weq->ctx,
                                                 term_type(terms, term_child(terms, reason, 0))) &&
         "WEQ generated equality on non-sensitive type");
}
#endif

/*
 * When the MCSAT solver returns sat, `yices_smt2` shall print, for
 * `get-model`, a model under which each assertion of the context is
 * true.
 * One class of the eq graph can hold an Int array and a Real array. Thus
 * lhs and rhs can have two compatible types, for example Int and Real. For
 * two function types, the sensitivity test uses their super type.
 */
static
bool weq_graph_pair_allows_diseq_reason(weq_graph_t* weq, term_t lhs, term_t rhs) {
  type_t tau;

  tau = super_type(weq->ctx->types, term_type(weq->ctx->terms, lhs), term_type(weq->ctx->terms, rhs));
  if (tau == NULL_TYPE) {
    return false;
  }

  return type_kind(weq->ctx->types, tau) != FUNCTION_TYPE ||
    mcsat_branch_type_is_equality_sensitive(weq->ctx, tau);
}

// save array (vars and updates) terms
void weq_graph_add_array_term(weq_graph_t* weq, term_t arr) {
  ivector_push(&weq->array_terms, arr);
}

// save select terms
void weq_graph_add_select_term(weq_graph_t* weq, term_t sel) {
  ivector_push(&weq->select_terms, sel);
}


/* Weakly equivalant graph node, where
 * p = primary node
 * pstore = update term that created the primary edge (the edge between this node and p)
 * s = secondary node
 * sstore = update term that created the secondary edge (the edge between this node and s)
 * key = the representative term of the equality class of this node
 *
 * see Weakly Equivalent Arrays paper:
 * https://link.springer.com/chapter/10.1007/978-3-319-24246-0_8
 */
typedef struct weq_graph_node_s {
  struct weq_graph_node_s* p;
  term_t pstore;
  struct weq_graph_node_s* s;
  term_t sstore;
  term_t key;
} weq_graph_node_t;

/* Clear the weq_graph
 * Free the memory used for the graph nodes
 * Clear the cache for the graph nodes
 * Clear the cache for the vales to terms map (used to find a rep term)
 */
void weq_graph_clear(weq_graph_t* weq) {
  ptr_hmap_pair_t *p;
  for (p = ptr_hmap_first_record(&weq->fun_node_map);
       p != NULL;
       p = ptr_hmap_next_record(&weq->fun_node_map, p)) {
    safe_free((weq_graph_node_t *) p->val);
  }
  ptr_hmap_reset(&weq->fun_node_map);
  int_hmap_reset(&weq->val_id_term_map);
  reset_tuple_hmap(&weq->not_weak_eq_cache);
}

/* Create a new weq_graph node
 */
static inline weq_graph_node_t *weq_new_node(term_t key) {
  weq_graph_node_t *n = safe_malloc(sizeof(weq_graph_node_t));
  n->p = NULL;
  n->pstore = NULL_TERM;
  n->s  = NULL;
  n->sstore = NULL_TERM;
  n->key = key;
  return n;
}

/* Find the weakly-equivalent root node of a given weq_graph node
 */
static const weq_graph_node_t* weq_graph_get_rep(const weq_graph_node_t* n) {
  const weq_graph_node_t* res = n;
  // root (rep) node doesn't have a primary edge
  while (res->p != NULL) {
    res = res->p;
  }
  return res;
}

/* Count the number of primary edges from a given node n to its root
 * node.
 */
static uint32_t count_primary(const weq_graph_node_t* n) {
  uint32_t res = 0;
  const weq_graph_node_t* tmp = n;
  
  while (tmp->p != NULL) {
    tmp = tmp->p;
    res++;
  }
  return res;
}

static inline void add_if_not_true_term(ivector_t* vec, term_t t);
static term_t weq_graph_get_term_rep(weq_graph_t* weq, term_t t);
static bool weq_graph_store_indices_equal(weq_graph_t* weq, term_t store,
                                          uint32_t n, const term_t* idx);

/* Find the weak-equivalent root node for the index vector idx.
 * A weak path for idx may not traverse an update whose whole index vector
 * is equal to idx.
 */
static const weq_graph_node_t* weq_graph_get_rep_at(weq_graph_t* weq,
                                                    const weq_graph_node_t* n,
                                                    uint32_t idx_arity,
                                                    const term_t* idx) {
  const weq_graph_node_t* res = n;
  while (res->p != NULL) {
    if (weq_graph_store_indices_equal(weq, res->pstore, idx_arity, idx)) {
      if (res->s == NULL) {
        // no secondary edge means that we have found the node
        break;
      }
      res = res->s;
    } else {
      res = res->p;
    }
  }
  return res;
}

/* Count nodes that have primary edges masking the index vector idx.
 */
static
uint32_t weq_graph_count_secondary(weq_graph_t* weq, const weq_graph_node_t* n,
                                   uint32_t idx_arity, const term_t* idx) {
  uint32_t res = 0;
  const weq_graph_node_t* tmp = n;
  while (tmp->p != NULL) {
    if (weq_graph_store_indices_equal(weq, tmp->pstore, idx_arity, idx)) {
      if (tmp->s == NULL) {
        break;
      }
      tmp = tmp->s;
      res++;
    } else {
      tmp = tmp->p;
    }
  }
  return res;
}

/* Find the next node with primary edge masking the index vector idx.
 */
static
weq_graph_node_t* weq_graph_find_secondary_node(weq_graph_t* weq,
                                                weq_graph_node_t* n,
                                                uint32_t idx_arity,
                                                const term_t* idx) {
  weq_graph_node_t* res = n;
  while (res->p != NULL &&
         !weq_graph_store_indices_equal(weq, res->pstore, idx_arity, idx)) {
    res = res->p;
  }
  return res;
}

/* const version of the weq_graph_find_secondary_node
 */
static
const weq_graph_node_t* weq_graph_find_secondary_node_const(weq_graph_t* weq,
                                                            const weq_graph_node_t* n,
                                                            uint32_t idx_arity,
                                                            const term_t* idx) {
  const weq_graph_node_t* res = n;
  while (res->p != NULL &&
         !weq_graph_store_indices_equal(weq, res->pstore, idx_arity, idx)) {
    res = res->p;
  }
  return res;
}

static inline
uint32_t weq_graph_store_index_arity(const term_table_t* terms, term_t store) {
  assert(term_kind(terms, store) == UPDATE_TERM);
  return update_term_desc(terms, store)->arity - 2;
}

static inline
const term_t* weq_graph_store_indices(const term_table_t* terms, term_t store) {
  assert(term_kind(terms, store) == UPDATE_TERM);
  return update_term_desc(terms, store)->arg + 1;
}

static
bool weq_graph_terms_equal_in_eq_graph(weq_graph_t* weq, term_t lhs, term_t rhs) {
  eq_graph_t* eq = weq->eq_graph;
  eq_node_id_t lhs_id, rhs_id;

  lhs_id = eq_graph_term_id_if_exists(eq, lhs);
  if (lhs_id == eq_node_null) {
    return false;
  }

  rhs_id = eq_graph_term_id_if_exists(eq, rhs);
  if (rhs_id == eq_node_null) {
    return false;
  }

  return eq->nodes[lhs_id].find == eq->nodes[rhs_id].find;
}

static
bool weq_graph_terms_equal_in_graph(weq_graph_t* weq, term_t lhs, term_t rhs) {
  type_t lhs_type;

  if (lhs == rhs) {
    return true;
  }

  lhs_type = term_type(weq->ctx->terms, lhs);
  if (lhs_type == term_type(weq->ctx->terms, rhs) &&
      is_unit_type(weq->ctx->types, lhs_type)) {
    return true;
  }

  return weq_graph_terms_equal_in_eq_graph(weq, lhs, rhs);
}

static
bool weq_graph_add_terms_eq_reason(weq_graph_t* weq, ivector_t* vec,
                                   term_t lhs, term_t rhs) {
  term_t eq;
  type_t lhs_type;
  ivector_t reasons;
  uint32_t i;

  if (lhs == rhs) {
    return true;
  }

  lhs_type = term_type(weq->ctx->terms, lhs);
  if (lhs_type == term_type(weq->ctx->terms, rhs) &&
      is_unit_type(weq->ctx->types, lhs_type)) {
    return true;
  }

  // Where the build is a debug build, when the weak-equality check explains an equality with an
  // equality atom that already has a variable, the weak-equality check shall not stop on the
  // equality-sensitivity assert for that atom.
  // Thus only the type assert runs here. The sensitivity assert runs below, on the type of each
  // reason that has no variable.
  // When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under
  // which each assertion of the context is true.
  // One class of the eq graph can hold an Int array and a Real array. Thus lhs and rhs can have
  // two compatible types, for example Int and Real.
  assert((!mcsat_branch_equality_sensitivity_is_frozen(weq->ctx) ||
          compatible_types(weq->ctx->types, lhs_type, term_type(weq->ctx->terms, rhs))) &&
         "WEQ generated equality on mismatched types");
  eq = _o_yices_eq(lhs, rhs);
  if (eq == NULL_TERM ||
      eq == false_term ||
      mcsat_branch_bool_term_is_false(weq->ctx, eq)) {
    return false;
  }

  if (eq == true_term) {
    return true;
  }

  if (mcsat_branch_bool_term_is_false(weq->ctx, opposite_term(eq))) {
    add_if_not_true_term(vec, eq);
    return true;
  }

  if (eq_graph_has_term(weq->eq_graph, lhs) &&
      eq_graph_has_term(weq->eq_graph, rhs) &&
      eq_graph_are_equal(weq->eq_graph, lhs, rhs)) {
    init_ivector(&reasons, 0);
    eq_graph_explain_eq(weq->eq_graph, lhs, rhs, &reasons, NULL, NULL);
    for (i = 0; i < reasons.size; ++ i) {
#ifndef NDEBUG
      weq_graph_assert_new_reason_sensitive(weq, reasons.data[i]);
#endif
      add_if_not_true_term(vec, reasons.data[i]);
    }
    delete_ivector(&reasons);
    return true;
  }

  return false;
}

static
bool weq_graph_index_vectors_equal(weq_graph_t* weq, uint32_t n,
                                   const term_t* lhs, const term_t* rhs) {
  uint32_t i;

  for (i = 0; i < n; ++ i) {
    if (!weq_graph_terms_equal_in_graph(weq, lhs[i], rhs[i])) {
      return false;
    }
  }

  return true;
}

static
const mcsat_value_t* weq_graph_get_term_value(weq_graph_t* weq, term_t t) {
  eq_graph_t* eq = weq->eq_graph;
  eq_node_id_t id, find_id;
  const eq_node_t* node;
  const eq_node_t* find;

  if (!eq_graph_has_term(eq, t)) {
    return NULL;
  }

  id = eq_graph_term_id(eq, t);
  node = eq->nodes + id;
  find_id = node->find;
  find = eq->nodes + find_id;
  if (find->type != EQ_NODE_VALUE) {
    return NULL;
  }

  return eq->values_list.data + find->index;
}

static
eq_node_id_t weq_graph_get_term_value_id(weq_graph_t* weq, term_t t) {
  eq_graph_t* eq = weq->eq_graph;
  eq_node_id_t id, find_id;
  const eq_node_t* node;

  id = eq_graph_term_id(eq, t);
  node = eq->nodes + id;
  find_id = node->find;

  assert(eq->nodes[find_id].type == EQ_NODE_VALUE);

  return find_id;
}

static
bool weq_graph_terms_have_different_values(weq_graph_t* weq, term_t lhs, term_t rhs) {
  const mcsat_value_t* lhs_value = weq_graph_get_term_value(weq, lhs);
  const mcsat_value_t* rhs_value = weq_graph_get_term_value(weq, rhs);
#ifndef NDEBUG
  type_t tau = term_type(weq->ctx->terms, lhs);
  assert(tau != term_type(weq->ctx->terms, rhs) ||
         type_kind(weq->ctx->types, tau) != FUNCTION_TYPE ||
         mcsat_branch_type_is_equality_sensitive(weq->ctx, tau) ||
         !"WEQ value disequality used for non-sensitive function type");
#endif

  return lhs_value != NULL && rhs_value != NULL &&
    !mcsat_value_eq(lhs_value, rhs_value);
}

static
bool weq_graph_terms_diseq_reason(weq_graph_t* weq, term_t lhs, term_t rhs,
                                  term_t* reason) {
  term_t neq;

  if (!weq_graph_pair_allows_diseq_reason(weq, lhs, rhs)) {
    return false;
  }

#ifndef NDEBUG
  weq_graph_assert_generated_equality_sensitive(weq, "disequality reason", lhs, rhs);
#endif
  neq = _o_yices_neq(lhs, rhs);
  if (neq == false_term || mcsat_branch_bool_term_is_false(weq->ctx, neq)) {
    return false;
  }
  if (neq == true_term || mcsat_branch_bool_term_is_true(weq->ctx, neq)) {
    *reason = neq;
    return true;
  }

  if (weq_graph_terms_have_different_values(weq, lhs, rhs)) {
    *reason = neq;
    return true;
  }

  return false;
}

static
bool weq_graph_store_indices_equal(weq_graph_t* weq, term_t store,
                                   uint32_t n, const term_t* idx) {
  term_table_t* terms = weq->ctx->terms;
  if (weq_graph_store_index_arity(terms, store) != n) {
    return false;
  }
  return weq_graph_index_vectors_equal(weq, n, weq_graph_store_indices(terms, store), idx);
}

static
bool weq_graph_store_indices_diseq_reason(weq_graph_t* weq, term_t store,
                                          uint32_t n, const term_t* idx,
                                          term_t* reason) {
  term_table_t* terms = weq->ctx->terms;
  const term_t* store_idx;
  uint32_t i;

  if (weq_graph_store_index_arity(terms, store) != n) {
    return false;
  }

  store_idx = weq_graph_store_indices(terms, store);
  for (i = 0; i < n; ++ i) {
    if (weq_graph_terms_diseq_reason(weq, store_idx[i], idx[i], reason)) {
      return true;
    }
  }

  return false;
}

static
bool weq_graph_store_indices_have_diseq_reason(weq_graph_t* weq, term_t store,
                                               uint32_t n, const term_t* idx) {
  term_t reason;
  return weq_graph_store_indices_diseq_reason(weq, store, n, idx, &reason);
}

static
void weq_graph_add_index_vector_equalities(weq_graph_t* weq, ivector_t* vec,
                                           uint32_t n, const term_t* lhs, const term_t* rhs) {
  uint32_t i;

  for (i = 0; i < n; ++ i) {
    if (!weq_graph_add_terms_eq_reason(weq, vec, lhs[i], rhs[i])) {
      assert(false);
    }
  }
}

static
void weq_graph_add_store_index_disequality(weq_graph_t* weq, ivector_t* vec,
                                           term_t store, uint32_t n, const term_t* idx) {
  term_t reason;

  if (weq_graph_store_indices_diseq_reason(weq, store, n, idx, &reason)) {
    add_if_not_true_term(vec, reason);
  } else {
    assert(false);
  }
}

static
void weq_graph_store_index_key(weq_graph_t* weq, term_t store, ivector_t* key) {
  term_table_t* terms = weq->ctx->terms;
  const term_t* idx = weq_graph_store_indices(terms, store);
  uint32_t i, n = weq_graph_store_index_arity(terms, store);

  ivector_reset(key);
  for (i = 0; i < n; ++ i) {
    ivector_push(key, weq_graph_get_term_rep(weq, idx[i]));
  }
}


/* add t to vec if t is not the true term
 */
static inline
void add_if_not_true_term(ivector_t* vec, term_t t) {
  if (t != true_term) {
    ivector_push(vec, t);
  }
}

static inline
uint32_t weq_graph_app_index_arity(const composite_term_t* app_desc) {
  assert(app_desc->arity >= 1);
  return app_desc->arity - 1;
}

static inline
const term_t* weq_graph_app_indices(const composite_term_t* app_desc) {
  return app_desc->arg + 1;
}

/* make the given node weak-I representative, by inverting the
 * secondary edges
 */
static void weq_graph_make_rep_at(weq_graph_t* weq, weq_graph_node_t* n) {
  if (n->s == NULL) {
    return;
  }

  term_table_t* terms = weq->ctx->terms;
  weq_graph_node_t* prev = n;
  weq_graph_node_t* next = n->s;
  term_t prev_store = n->sstore;
  uint32_t idx_arity = weq_graph_store_index_arity(terms, n->pstore);
  const term_t* idx = weq_graph_store_indices(terms, n->pstore);
  weq_graph_node_t* tmp = NULL;
  term_t tmp_sec_store = NULL_TERM;

  assert(term_kind(weq->ctx->terms, n->pstore) == UPDATE_TERM);
  
  while (next) {
    next = weq_graph_find_secondary_node(weq, next, idx_arity, idx);
    tmp = next->s;
    tmp_sec_store = next->sstore;

    next->s = prev;
    next->sstore = prev_store;

    assert(!weq_graph_store_indices_equal(weq, next->sstore, idx_arity, idx));

    prev = next;
    prev_store = tmp_sec_store;
    next = tmp;
  }

  n->s = NULL;
  n->sstore = NULL_TERM;
}

/* make the given node a weak representative (root) node, by inverted
 * the primary edges
 */
static void weq_graph_make_rep(weq_graph_t* weq, weq_graph_node_t* n) {
  if (n->p == NULL) {
    return;
  }

  weq_graph_node_t* tmp = n;
  weq_graph_node_t* prev = NULL;
  weq_graph_node_t* next = NULL;
  pvector_t to_process;
  init_pvector(&to_process, 0);

  // invert all the primary edges
  // first goto the root and keep track of the visited nodes in a stack
  while (tmp) {
    pvector_push(&to_process, tmp);
    tmp = tmp->p;
  }

  // now invert he primary edges by popping nodes from the stack
  prev = pvector_pop2(&to_process);
  while (to_process.size > 0) {
    next = pvector_pop2(&to_process);
    prev->p = next;
    prev->pstore = next->pstore;

    next->p = NULL;
    // make sure the node is weak-rep-i
    weq_graph_make_rep_at(weq, next);
    next->pstore = NULL_TERM;

    prev = next;
  }

  delete_pvector(&to_process);
}

/* Get representative term w.r.t. the equality graph.
 * This assumes that the term has been assigned a value.
 * To find a representative term, we pick one term from
 * the equivalence class whose root is a value node.
 */
static term_t weq_graph_get_term_rep(weq_graph_t* weq, term_t t) {
  eq_node_id_t val_id = weq_graph_get_term_value_id(weq, t);

  int_hmap_pair_t *v = int_hmap_find(&weq->val_id_term_map, val_id);
  if (v == NULL) {
    v = int_hmap_get(&weq->val_id_term_map, val_id);
    v->val = t;
  }

  assert(weq_graph_get_term_value_id(weq, v->val) == val_id);

  return v->val;
}

/* Add secondary edge from the node a to node b. 
 * store is saved as the update term for that secondary edge.
 */
static void weq_graph_add_secondary(weq_graph_t* weq, int_array_hset_t* idx_set,
                                    weq_graph_node_t* a, weq_graph_node_t* b, term_t store) {
  assert(b->p == NULL);
  weq_graph_node_t* n = a;
  ivector_t key;
  init_ivector(&key, 0);

  while (n != b) {
    assert(n->p);
    weq_graph_store_index_key(weq, n->pstore, &key);
    if (int_array_hset_find(idx_set, key.size, key.data) == NULL &&
        weq_graph_get_rep_at(weq, n, key.size, key.data) != b) {
      weq_graph_make_rep_at(weq, n);
      assert(!weq_graph_store_indices_equal(weq, store, key.size, key.data));
      n->s = b;
      n->sstore = store;
    }
    int_array_hset_get(idx_set, key.size, key.data);
    n = n->p;
  }

  delete_ivector(&key);
}

/* Add the update term in the weq_graph.
 * Add the store (update term) on the primary edge or call add-secondary.
 */
static void weq_graph_add_store(weq_graph_t* weq, weq_graph_node_t* a, weq_graph_node_t* b,
                                term_t store) {
  if (a == b) {
    return;
  }

  weq_graph_make_rep(weq, b);
  if (weq_graph_get_rep(a) == b) {
    int_array_hset_t s;
    ivector_t key;
    init_int_array_hset(&s, 0);
    init_ivector(&key, 0);
    weq_graph_store_index_key(weq, store, &key);
    int_array_hset_get(&s, key.size, key.data);
    weq_graph_add_secondary(weq, &s, a, b, store);
    delete_ivector(&key);
    delete_int_array_hset(&s);
  } else {
    assert(b->p == NULL);
    b->p = a;
    b->pstore = store;
  }
}

/* Get the weq graph node for a given term.
 * We create a single node for all equivalent terms in the equality graph.
 * If not in cache, create a new one.
 */
static weq_graph_node_t *weq_graph_get_node(weq_graph_t* weq, term_t t) {
  term_t t_rep = weq_graph_get_term_rep(weq, t);
  ptr_hmap_pair_t *v = ptr_hmap_find(&weq->fun_node_map, t_rep);
  if (v == NULL) {
    v = ptr_hmap_get(&weq->fun_node_map, t_rep);
    weq_graph_node_t *n = weq_new_node(t_rep);
    v->val = n;
  }

  return v->val;
}

/* Step through one primary edge, storing the path conditions and the
 * update edges.
 */
static
term_t weq_graph_compute_weak_path_primary(weq_graph_t* weq, term_t arr,
                                           ivector_t* edges,
                                           ivector_t* path_cond) {
  const weq_graph_node_t* a = weq_graph_get_node(weq, arr);
  term_t res = NULL_TERM;
  composite_term_t* t_desc = NULL;
  term_table_t* terms = weq->ctx->terms;

  assert(a->p);
  t_desc = update_term_desc(terms, a->pstore);

  if (eq_graph_are_equal(weq->eq_graph, t_desc->arg[0], arr)) {
    if (path_cond != NULL &&
        !weq_graph_add_terms_eq_reason(weq, path_cond, t_desc->arg[0], arr)) {
      return NULL_TERM;
    }
    res = a->pstore;
  } else {
    if (path_cond != NULL &&
        !weq_graph_add_terms_eq_reason(weq, path_cond, a->pstore, arr)) {
      return NULL_TERM;
    }
    res = t_desc->arg[0];
  }

  ivector_push(edges, a->pstore);

  return res;
}

/* Compute a weak path between arr1 and arr2.
 * arr1 and arr2 are terms
 */
static bool weq_graph_compute_weak_path(weq_graph_t* weq, term_t arr1,
                                        term_t arr2, ivector_t* edges,
                                        ivector_t* path_cond) {
  const weq_graph_node_t* a = weq_graph_get_node(weq, arr1);
  const weq_graph_node_t* b = weq_graph_get_node(weq, arr2);

  //arr1 and arr2 must be in the same weak equivalence class
  assert(weq_graph_get_rep(a) == weq_graph_get_rep(b));

  if (a == b) {
    if (path_cond != NULL &&
        !weq_graph_add_terms_eq_reason(weq, path_cond, arr1, arr2)) {
      return false;
    }
    return true;
  }

  uint32_t prim_cnt1 = count_primary(a);
  uint32_t prim_cnt2 = count_primary(b);
  term_t t1 = arr1;
  term_t t2 = arr2;
  
  while (prim_cnt1 > prim_cnt2) {
    t1 = weq_graph_compute_weak_path_primary(weq, t1, edges, path_cond);
    if (t1 == NULL_TERM) {
      return false;
    }
    a = a->p;
    prim_cnt1--;
  }

  while (prim_cnt2 > prim_cnt1) {
    t2 = weq_graph_compute_weak_path_primary(weq, t2, edges, path_cond);
    if (t2 == NULL_TERM) {
      return false;
    }
    b = b->p;
    prim_cnt2--;
  }

  while (a != b) {
    t1 = weq_graph_compute_weak_path_primary(weq, t1, edges, path_cond);
    if (t1 == NULL_TERM) {
      return false;
    }
    a = a->p;

    t2 = weq_graph_compute_weak_path_primary(weq, t2, edges, path_cond);
    if (t2 == NULL_TERM) {
      return false;
    }
    b = b->p;
  }

  assert(a == b);
  if (path_cond != NULL && t1 != t2) {
    if (!weq_graph_add_terms_eq_reason(weq, path_cond, t1, t2)) {
      return false;
    }
  }

  return true;
}

/* Compute the path between the arr term and the next secondary node.
 * Save the update terms in the path_cond vector and the update edges
 * present on the path in the edges vector.
 */
static
term_t weq_graph_compute_path_secondary(weq_graph_t* weq, term_t arr,
                                        uint32_t idx_arity,
                                        const term_t* idx,
                                        ivector_t* edges,
                                        ivector_t* path_cond) {
  term_t res = NULL_TERM;
  term_table_t* terms = weq->ctx->terms;
  const weq_graph_node_t* tmp =
    weq_graph_find_secondary_node_const(weq, weq_graph_get_node(weq, arr), idx_arity, idx);

  assert(tmp->sstore != NULL_TERM);
  assert(tmp->s);
  assert(weq_graph_store_indices_equal(weq, tmp->pstore, idx_arity, idx));
  assert(!weq_graph_store_indices_equal(weq, tmp->sstore, idx_arity, idx));

  composite_term_t* t_desc = update_term_desc(terms, tmp->sstore);

  if (weq_graph_find_secondary_node_const(weq, weq_graph_get_node(weq, t_desc->arg[0]),
                                          idx_arity, idx) == tmp) {
    if (!weq_graph_compute_weak_path(weq, arr, t_desc->arg[0], edges, path_cond)) {
      return NULL_TERM;
    }
    res = tmp->sstore;
  } else {
    assert(weq_graph_find_secondary_node_const(weq,
                                               weq_graph_get_node(weq, tmp->sstore),
                                               idx_arity, idx) == tmp);

    if (!weq_graph_compute_weak_path(weq, arr, tmp->sstore, edges, path_cond)) {
      return NULL_TERM;
    }
    res = t_desc->arg[0];
  }

  ivector_push(edges, tmp->sstore);

  return res;
}

/* Compute weak-I (index vector) path, the path doesn't mask index vector idx.
 * Store the path conditions and the update edges on the path.
 */
static
bool weq_graph_compute_weak_path_at(weq_graph_t* weq, term_t arr1,
                                   term_t arr2, uint32_t idx_arity,
                                   const term_t* idx,
                                   ivector_t* edges,
                                   ivector_t* path_cond) {
  const weq_graph_node_t* a = weq_graph_get_node(weq, arr1);
  const weq_graph_node_t* b = weq_graph_get_node(weq, arr2);
  uint32_t sec_cnt1 = weq_graph_count_secondary(weq, a, idx_arity, idx);
  uint32_t sec_cnt2 = weq_graph_count_secondary(weq, b, idx_arity, idx);

  assert(weq_graph_get_rep_at(weq, a, idx_arity, idx) ==
         weq_graph_get_rep_at(weq, b, idx_arity, idx));

  while (sec_cnt1 > sec_cnt2) {
    arr1 = weq_graph_compute_path_secondary(weq, arr1, idx_arity, idx, edges, path_cond);
    if (arr1 == NULL_TERM) {
      return false;
    }
    sec_cnt1--;
    a = weq_graph_get_node(weq, arr1);

    assert(weq_graph_count_secondary(weq, a, idx_arity, idx) == sec_cnt1);
    assert(weq_graph_get_rep_at(weq, a, idx_arity, idx) == weq_graph_get_rep_at(weq, b, idx_arity, idx));
  }
  while (sec_cnt2 > sec_cnt1) {
    arr2 = weq_graph_compute_path_secondary(weq, arr2, idx_arity, idx, edges, path_cond);
    if (arr2 == NULL_TERM) {
      return false;
    }
    sec_cnt2--;
    b = weq_graph_get_node(weq, arr2);

    assert(weq_graph_count_secondary(weq, b, idx_arity, idx) == sec_cnt2);
    assert(weq_graph_get_rep_at(weq, a, idx_arity, idx) == weq_graph_get_rep_at(weq, b, idx_arity, idx));
  }

  assert(sec_cnt1 == sec_cnt2);
  while (weq_graph_find_secondary_node_const(weq, a, idx_arity, idx) !=
         weq_graph_find_secondary_node_const(weq, b, idx_arity, idx)) {

    assert(weq_graph_count_secondary(weq, a, idx_arity, idx) ==
           weq_graph_count_secondary(weq, b, idx_arity, idx));

    arr1 = weq_graph_compute_path_secondary(weq, arr1, idx_arity, idx, edges, path_cond);
    if (arr1 == NULL_TERM) {
      return false;
    }
    arr2 = weq_graph_compute_path_secondary(weq, arr2, idx_arity, idx, edges, path_cond);
    if (arr2 == NULL_TERM) {
      return false;
    }
    a = weq_graph_get_node(weq, arr1);
    b = weq_graph_get_node(weq, arr2);

    assert(weq_graph_get_rep_at(weq, a, idx_arity, idx) == weq_graph_get_rep_at(weq, b, idx_arity, idx));
  }

  return weq_graph_compute_weak_path(weq, arr1, arr2, edges, path_cond);
}

/* Checks if arr1 and arr2 terms are weakly equivalent on index vector idx.
 * If so, it also stores update edges and path conditions.
 */
static
bool weq_graph_array_weak_eq_at(weq_graph_t* weq, term_t arr1, term_t arr2,
                                uint32_t idx_arity, const term_t* idx,
                                ivector_t* edges, ivector_t* path_cond) {
  bool res = false;
  uint32_t i, old_edges_size, old_path_cond_size;
  int32_t cache_key[idx_arity + 2];

  cache_key[0] = arr1;
  cache_key[1] = arr2;
  for (i = 0; i < idx_arity; ++ i) {
    cache_key[i + 2] = idx[i];
  }
  tuple_hmap_rec_t* cache_res = tuple_hmap_find(&weq->not_weak_eq_cache, idx_arity + 2, cache_key);
  if (cache_res != NULL) {
    assert(cache_res->value == 1);
    return false;
  }

  const weq_graph_node_t* fn_arr1 =
    weq_graph_get_rep_at(weq, weq_graph_get_node(weq, arr1), idx_arity, idx);
  const weq_graph_node_t* fn_arr2 =
    weq_graph_get_rep_at(weq, weq_graph_get_node(weq, arr2), idx_arity, idx);

  assert(fn_arr1 != NULL);
  assert(fn_arr2 != NULL);

  old_edges_size = edges->size;
  old_path_cond_size = path_cond != NULL ? path_cond->size : 0;

  if (fn_arr1 == fn_arr2) {
    res = weq_graph_compute_weak_path_at(weq, arr1, arr2, idx_arity, idx, edges, path_cond);

    // all edge index vectors on the path must differ from idx
    if (res) {
      for (i = old_edges_size; i < edges->size; ++i) {
        if (!weq_graph_store_indices_have_diseq_reason(weq, edges->data[i], idx_arity, idx)) {
          res = false;
          break;
        }
      }
    }
  }

  if (!res) {
    ivector_shrink(edges, old_edges_size);
    if (path_cond != NULL) {
      ivector_shrink(path_cond, old_path_cond_size);
    }
    tuple_hmap_add(&weq->not_weak_eq_cache, idx_arity + 2, cache_key, 1);
  }

  return res;
}

/* Check if arr1 and arr2 terms are weakly congruent on index vector idx.
 * If that is case, store path conditions in the path_cond vector.
 */
static
bool weq_graph_array_weak_congruence_at(weq_graph_t* weq, const ivector_t* select_terms,
                                        term_t arr1, term_t arr2,
                                        uint32_t idx_arity, const term_t* idx,
                                        ivector_t* path_cond) {
  bool res = false;
  term_table_t* terms = weq->ctx->terms;

  uint32_t i, j, k;
  uint32_t old_path_cond_size;
  
  if (path_cond) {
    old_path_cond_size = path_cond->size;
  }

  ivector_shrink(&weq->path_edges1, 0);
  if (weq_graph_array_weak_eq_at(weq, arr1, arr2, idx_arity, idx,
                                &weq->path_edges1, path_cond)) {
    for (k = 0; k < weq->path_edges1.size; ++k) {
      if (!weq_graph_store_indices_have_diseq_reason(weq, weq->path_edges1.data[k],
                                                     idx_arity, idx)) {
        goto nextcheck;
      }
    }

    res = true;

    for (k = 0; k < weq->path_edges1.size; ++k) {
      weq_graph_add_store_index_disequality(weq, path_cond, weq->path_edges1.data[k],
                                            idx_arity, idx);
    }

    goto done;
  }

 nextcheck:
  if (path_cond) {
    ivector_shrink(path_cond, old_path_cond_size);
  }

  for (i = 0; !res && i < select_terms->size; ++ i) {
    term_t t_i = select_terms->data[i];
    type_t t_i_type = term_type(terms, t_i);
    assert(variable_db_get_variable_if_exists(weq->ctx->var_db, t_i) != variable_null);

    ivector_shrink(&weq->path_edges1, 0);
    composite_term_t* e_i_desc = app_term_desc(terms, t_i);
    if (weq_graph_app_index_arity(e_i_desc) != idx_arity ||
        !weq_graph_index_vectors_equal(weq, idx_arity, weq_graph_app_indices(e_i_desc), idx) ||
        !weq_graph_array_weak_eq_at(weq, arr1, e_i_desc->arg[0], idx_arity, idx,
                                   &weq->path_edges1, path_cond)) {
      continue;
    }

    uint32_t size1 = weq->path_edges1.size;
    uint32_t size2;
    if (path_cond) {
      size2 = path_cond->size;
    }

    for (j = 0; !res && j < select_terms->size; ++ j) {
      term_t t_j = select_terms->data[j];
      type_t t_j_type = term_type(terms, t_j);
      if (t_i_type != t_j_type ||
          !eq_graph_are_equal(weq->eq_graph, t_i, t_j)) {
        continue;
      }
      
      ivector_shrink(&weq->path_edges1, size1);
      if (path_cond) {
        ivector_shrink(path_cond, size2);
      }

      composite_term_t* e_j_desc = app_term_desc(terms, t_j);
      if (weq_graph_app_index_arity(e_j_desc) != idx_arity ||
          !weq_graph_index_vectors_equal(weq, idx_arity, weq_graph_app_indices(e_j_desc), idx) ||
          !weq_graph_array_weak_eq_at(weq, arr2, e_j_desc->arg[0], idx_arity, idx,
                                     &weq->path_edges1, path_cond)) {
        continue;
      }
      
      res = true;
      if (path_cond) {
        // Conditions of arr1 weakly-eq-at-idx to a and arr2 weakly-eq-at-idx to b'
        for (k = 0; k < weq->path_edges1.size; ++k) {
          if (!weq_graph_store_indices_have_diseq_reason(weq, weq->path_edges1.data[k],
                                                        idx_arity, idx)) {
            res = false;
            break;
          }
        }

        if (res) {
          for (k = 0; k < weq->path_edges1.size; ++k) {
            weq_graph_add_store_index_disequality(weq, path_cond, weq->path_edges1.data[k],
                                                  idx_arity, idx);
          }

          weq_graph_add_index_vector_equalities(weq, path_cond, idx_arity, idx,
                                                weq_graph_app_indices(e_i_desc));
          if (!weq_graph_add_terms_eq_reason(weq, path_cond, t_i, t_j)) {
            res = false;
            break;
          }
          weq_graph_add_index_vector_equalities(weq, path_cond, idx_arity, idx,
                                                weq_graph_app_indices(e_j_desc));

          goto done;
        }
      }
    }
  }

 done:
  if (!res && path_cond) {
    ivector_shrink(path_cond, old_path_cond_size);
  }

  return res;
}

/* Check array ext lemma: arr1 and arr2 should be equal, but they are
 * given different values. If that case, conflict will have the terms
 * that are in conflict.
 */
static
bool weq_graph_array_ext_lemma(weq_graph_t* weq, ivector_t* conflict,
                               term_t arr1, term_t arr2,
                               const ivector_t* select_terms) {
  bool res = true;
  term_table_t* terms = weq->ctx->terms;

  type_t arr1_type = term_type(terms, arr1);
  type_t arr2_type = term_type(terms, arr2);
  term_t arr_diseq;
  if (arr1 == arr2 || arr1_type != arr2_type ||
      !weq_graph_function_type_is_equality_sensitive(weq, arr1_type) ||
      eq_graph_are_equal(weq->eq_graph, arr1, arr2) ||
      !weq_graph_terms_diseq_reason(weq, arr1, arr2, &arr_diseq)) {
    return res;
  }
      
  const weq_graph_node_t* fn_arr1 = weq_graph_get_rep(weq_graph_get_node(weq, arr1));
  const weq_graph_node_t* fn_arr2 = weq_graph_get_rep(weq_graph_get_node(weq, arr2));

  if (fn_arr1 == fn_arr2) {
    bool ok = true;
    uint32_t k;
    
    ivector_shrink(&weq->path_cond, 0);
    ivector_shrink(&weq->path_edges2, 0);
    if (!weq_graph_compute_weak_path(weq, arr1, arr2, &weq->path_edges2, &weq->path_cond)) {
      return res;
    }

    ivector_remove_duplicates(&weq->path_edges2);
    for (k = 0; k < weq->path_edges2.size; ++ k) {
      term_t store = weq->path_edges2.data[k];
      uint32_t idx_arity = weq_graph_store_index_arity(terms, store);
      const term_t* idx = weq_graph_store_indices(terms, store);
      if (!weq_graph_array_weak_congruence_at(weq, select_terms, arr1, arr2,
                                             idx_arity, idx, &weq->path_cond)) {
        ok = false;
        break;
      }
    }

    if (ok) {
      res = false;
      assert(conflict->size == 0);

      for (k = 0; k < weq->path_cond.size; ++k) {
        add_if_not_true_term(conflict, weq->path_cond.data[k]);
      }

      ivector_push(conflict, arr_diseq);

      ivector_remove_duplicates(conflict);

      if (ctx_trace_enabled(weq->ctx, "weq_graph::array")) {
        ctx_trace_printf(weq->ctx, ">2 Array conflict BEGIN 2\n");
        for (k = 0; k < conflict->size; ++ k) {
          ctx_trace_term(weq->ctx, conflict->data[k]);
        }
        ctx_trace_printf(weq->ctx, ">2 Array conflict END 2\n");
      }

      assert(conflict->size > 1);
      (*weq->stats.array_ext_axioms) ++;
    }
  }

  return res;
}

/* Check array ext conflicts (based on weakly equivalent arrays
 * reasoning) for all the array terms. It checks the lemma between all
 * array pairs. If a conflict is found, the conflicting terms are
 * added to the conflict vector.
 */
static
bool weq_graph_array_ext_check(weq_graph_t* weq, ivector_t* conflict,
                               const ivector_t* array_terms,
                               const ivector_t* select_terms) {
  uint32_t i, j;
  bool res = true;

  term_t arr1, arr2;
  int_hset_t seen;

  init_int_hset(&seen, 0);

  for (i = 1; res && i < array_terms->size; ++i) {
    arr1 = array_terms->data[i];
    
    for (j = 0; res && j < i; ++j) {
      term_t eq;

      arr2 = array_terms->data[j];
      if (!weq_graph_function_pair_is_equality_sensitive(weq, arr1, arr2)) {
        continue;
      }
#ifndef NDEBUG
      weq_graph_assert_generated_equality_sensitive(weq, "array extensionality pair", arr1, arr2);
#endif

      eq = _o_yices_eq(arr1, arr2);
      if (!int_hset_member(&seen, eq)) {
        res = weq_graph_array_ext_lemma(weq, conflict, arr1, arr2, select_terms);
        int_hset_add(&seen, eq);
      }
    }
  }

  delete_int_hset(&seen);

  return res;
}

/* Check read-over-right conflict (based on weakly equivalent array
 * reasoning) for all select terms. If a conflict is found, the
 * conflict terms are added in the conflict vector.
 */
static
bool weq_graph_array_read_over_write_check(weq_graph_t* weq, ivector_t* conflict,
                                           const ivector_t* select_terms) {
  term_table_t* terms = weq->ctx->terms;
  uint32_t i, j, k;

  // generalized read-over-write lemma
  for (i = 1; i < select_terms->size; ++ i) {
    term_t t_i = select_terms->data[i];
    type_t t_i_type = term_type(terms, t_i);
    term_t select_diseq;
    composite_term_t* e_i_desc = app_term_desc(terms, t_i);

    assert(variable_db_get_variable_if_exists(weq->ctx->var_db, t_i) != variable_null);

    for (j = 0; j < i; ++ j) {
      term_t t_j = select_terms->data[j];
      type_t t_j_type = term_type(terms, t_j);
      composite_term_t* e_j_desc = app_term_desc(terms, t_j);
      /*
       * When the MCSAT solver returns sat, `yices_smt2` shall print, for
       * `get-model`, a model under which each assertion of the context is
       * true.
       * One class of the eq graph can hold an Int array and a Real array.
       * Thus t_i and t_j can have two compatible types, for example Int and Real.
       */
      if (t_i == t_j ||
          (t_i_type != t_j_type &&
           !compatible_types(weq->ctx->types, t_i_type, t_j_type)) ||
          weq_graph_app_index_arity(e_i_desc) != weq_graph_app_index_arity(e_j_desc) ||
          !weq_graph_index_vectors_equal(weq, weq_graph_app_index_arity(e_i_desc),
                                         weq_graph_app_indices(e_i_desc),
                                         weq_graph_app_indices(e_j_desc)) ||
          eq_graph_are_equal(weq->eq_graph, t_i, t_j) ||
          !weq_graph_terms_diseq_reason(weq, t_i, t_j, &select_diseq)) {
        continue;
      }
      
      ivector_shrink(&weq->path_edges1, 0);
      ivector_shrink(&weq->path_cond, 0);

      if (weq_graph_array_weak_eq_at(weq, e_i_desc->arg[0], e_j_desc->arg[0],
                                     weq_graph_app_index_arity(e_i_desc),
                                     weq_graph_app_indices(e_i_desc),
                                     &weq->path_edges1, &weq->path_cond)) {
        // found conflict
        assert(conflict->size == 0);

        bool ok = true;
        for (k = 0; k < weq->path_edges1.size; ++ k) {
          if (!weq_graph_store_indices_have_diseq_reason(weq, weq->path_edges1.data[k],
                                                         weq_graph_app_index_arity(e_i_desc),
                                                         weq_graph_app_indices(e_i_desc))) {
            ok = false;
            break;
          }

          weq_graph_add_store_index_disequality(weq, conflict, weq->path_edges1.data[k],
                                                weq_graph_app_index_arity(e_i_desc),
                                                weq_graph_app_indices(e_i_desc));
        }

        if (!ok) {
          ivector_reset(conflict);
        } else {
          for (k = 0; k < weq->path_cond.size; ++k) {
            add_if_not_true_term(conflict, weq->path_cond.data[k]);
          }

          weq_graph_add_index_vector_equalities(weq, conflict,
                                                weq_graph_app_index_arity(e_i_desc),
                                                weq_graph_app_indices(e_i_desc),
                                                weq_graph_app_indices(e_j_desc));
          add_if_not_true_term(conflict, select_diseq);

          ivector_remove_duplicates(conflict);

          if (ctx_trace_enabled(weq->ctx, "weq_graph::array")) {
            ctx_trace_printf(weq->ctx, ">3 Array conflict BEGIN 3\n");
            for (k = 0; k < conflict->size; ++ k) {
              ctx_trace_term(weq->ctx, conflict->data[k]);
            }
            ctx_trace_printf(weq->ctx, ">3 Array conflict END 3\n");
          }

          /*
           * When the read-over-write check of the MCSAT array solver finds a
           * conflict that has one term, the read-over-write check shall report
           * that conflict to its caller.
           * The disequality of two distinct constant indices is a true term,
           * so the conflict can hold only select_diseq.
           */
          assert(conflict->size > 0);
          (*weq->stats.array_update2_axioms) ++;

          goto done;
        }
      }
    }
  }

 done:
  return conflict->size == 0;
}

/* Build weak equivalence graph. 
 */
static
void weq_graph_array_build_weak_eq_graph(weq_graph_t* weq,
                                         const ivector_t* array_terms) {
  term_table_t* terms = weq->ctx->terms;
  uint32_t i;

  // clear the fun node map
  // we start from a fresh weak equivalence graph
  weq_graph_clear(weq);

  // build the graph
  for (i = 0; i < array_terms->size; ++ i) {
    term_t t = array_terms->data[i];
    term_kind_t t_kind = term_kind(terms, t);
    assert(is_function_term(terms, t));

    weq_graph_node_t *b = weq_graph_get_node(weq, t);
    if (t_kind == UPDATE_TERM) {
      composite_term_t* t_desc = update_term_desc(terms, t);
      weq_graph_node_t *a = weq_graph_get_node(weq, t_desc->arg[0]);
      weq_graph_add_store(weq, a, b, t);
    }
  }
}

/* Return array update index lemma (when select and update indices are
 * the same
 */
term_t weq_graph_get_array_update_idx_lemma(weq_graph_t* weq, term_t update_term) {
  term_table_t* terms = weq->ctx->terms;
  assert(term_kind(terms, update_term) == UPDATE_TERM);

  composite_term_t* t_desc = update_term_desc(terms, update_term);
  term_t r = app_term(terms, update_term, t_desc->arity - 2, t_desc->arg + 1);
#ifndef NDEBUG
  weq_graph_assert_generated_equality_sensitive(weq, "array update index lemma",
                                                r, t_desc->arg[t_desc->arity - 1]);
#endif
  term_t r_lemma = _o_yices_eq(r, t_desc->arg[t_desc->arity - 1]);

  if (t_desc->arity > 3) {
    weq->ctx->register_term(weq->ctx, r);
    weq->ctx->register_term(weq->ctx, r_lemma);
  }

  (*weq->stats.array_update1_axioms) ++;

  return r_lemma;
}

/* Compare terms according to their heuristic score
 */
static
bool weq_graph_array_terms_compare(void *data, term_t t1, term_t t2) {
  plugin_context_t* ctx = (plugin_context_t*) data;

  variable_t v1 = variable_db_get_variable_if_exists(ctx->var_db, t1);
  variable_t v2 = variable_db_get_variable_if_exists(ctx->var_db, t2);

  if (v1 != variable_null && v2 != variable_null) {
    return ctx->cmp_variables(ctx, v1, v2) > 0;
  } else {
    return t1 > t2;
  }
}

static
void copy_uniques(ivector_t *to, ivector_t *from) {
  int_hset_t seen;
  init_int_hset(&seen, 0);

  term_t t = NULL_TERM;
  uint32_t i;
  for (i = 0; i < from->size; ++i) {
    t = from->data[i];
    if (!int_hset_member(&seen, t)) {
      ivector_push(to, t);
      int_hset_add(&seen, t);
    }
  }

  delete_int_hset(&seen);
}

/* checks if the array terms (variable, select term, update term) are
 * full assigned in the trail
 */
static
bool weq_is_fully_assigned(const weq_graph_t* weq, term_t t) {
  variable_t t_var = variable_db_get_variable_if_exists(weq->ctx->var_db, unsigned_term(t));
  assert(t_var != variable_null);
  if (!trail_has_value(weq->ctx->trail, t_var)) {
    return false;
  }

  const term_table_t* terms = weq->ctx->terms;
  composite_term_t* t_desc = NULL;

  switch (term_kind(terms, t)) {
  case UNINTERPRETED_TERM:
    // already checked
    break;
  case APP_TERM:
    t_desc = app_term_desc(terms, t);
    break;
  case UPDATE_TERM:
    t_desc = update_term_desc(terms, t);
    break;
  default:
    assert(false);
  }

  uint32_t i;
  for (i = 0; t_desc && i < t_desc->arity; ++ i) {
    term_t c = t_desc->arg[i];
    variable_t c_var;

    if (c == true_term || c == false_term) {
      continue;
    }

    c_var = variable_db_get_variable_if_exists(weq->ctx->var_db, unsigned_term(c));
    if (c_var == variable_null) {
      return false;
    }
    if (!trail_has_value(weq->ctx->trail, c_var)) {
      return false;
    }
  }

  return true;
}

/* filter array-terms based on the current model.  We keep the
 * array terms (array variables and update terms) that have been
 * assigned a value in the trail. For array variables, it is
 * just a value assigned to the variable. For update terms, we check
 * if update term, array term in the update, index term, value term
 * have been assigned a value.
 */
static
void filter_array_terms(const weq_graph_t* weq,
                        ivector_t *array_terms) {
  uint32_t i, j;
  term_t t;
  
  j = 0;
  for (i = 0; i < array_terms->size; ++i) {
    t = array_terms->data[i];
    if (!weq_is_fully_assigned(weq, t)) {
      continue;
    }

    array_terms->data[j++] = array_terms->data[i];
  }
  ivector_shrink(array_terms, j);
}

/* filtered select terms in the select_terms vector,
 * according to the current array terms.
 * Basically, we keep select terms whose first argument (i.e. an array)
 * has the value of a term in the array_terms vector.
 * Moreover, we filter terms that don't have values assigned in the trail.
 *
 * When the MCSAT solver returns sat, `yices_smt2` shall print, for
 * `get-model`, a model under which each assertion of the context is
 * true.
 * A select can read an array that is not an array term, for example an
 * array that is only an argument of a function. When that array has the
 * value of an array term, the array check and the model graph need the
 * select too.
 */
static
void filter_select_terms(weq_graph_t* weq,
                         ivector_t *select_terms,
                         const ivector_t *array_terms) {
  const term_table_t* terms = weq->ctx->terms;

  uint32_t i, j;
  composite_term_t* select_desc;
  term_t t;
  term_kind_t t_kind;
  int_hset_t array_values;
  init_int_hset(&array_values, 0);

  for (i = 0; i < array_terms->size; ++i) {
    t = array_terms->data[i];
    if (weq_graph_get_term_value(weq, t) != NULL) {
      int_hset_add(&array_values, weq_graph_get_term_value_id(weq, t));
    }
  }

  j = 0;
  for (i = 0; i < select_terms->size; ++i) {
    t = select_terms->data[i];
    if (!weq_is_fully_assigned(weq, t)) {
      continue;
    }
    select_desc = app_term_desc(terms, t);
    
    do {
      /* The array term (first arg) in the select term can be a select
       * term that returns an array term. We loop to get the array
       * variable or the store term.
       */
      select_desc = app_term_desc(terms, t);
      t = select_desc->arg[0];
      if (weq_graph_get_term_value(weq, t) != NULL &&
          int_hset_member(&array_values, weq_graph_get_term_value_id(weq, t))) {
        select_terms->data[j++] = select_terms->data[i];
        break;
      }
      t_kind = term_kind(terms, t);
    } while (t_kind == APP_TERM);
  }
  ivector_shrink(select_terms, j);

  delete_int_hset(&array_values);
}

/* Returns true if all the select terms and arrays terms are fully
 * assigned, otherwise returns false.
 */
bool weq_graph_is_all_assigned(weq_graph_t* weq) {
  uint32_t i;
  for (i = 0; i < weq->array_terms.size; ++i) {
    if (!weq_is_fully_assigned(weq, weq->array_terms.data[i])) {
      return false;
    }
  }

  for (i = 0; i < weq->select_terms.size; ++i) {
    if (!weq_is_fully_assigned(weq, weq->select_terms.data[i])) {
      return false;
    }
  }

  return true;
}

/* Put the assigned array terms in array_terms and the assigned select
 * terms in select_terms. Returns true if array_terms contains an update
 * term and all the array terms have a value in the equality graph.
 */
static
bool weq_graph_collect_assigned_terms(weq_graph_t* weq, ivector_t* array_terms,
                                      ivector_t* select_terms) {
  copy_uniques(array_terms, &weq->array_terms);
  // filter array terms
  filter_array_terms(weq, array_terms);
  // store array terms according to heuristic score
  int_array_sort2(array_terms->data, array_terms->size, weq->ctx, weq_graph_array_terms_compare);

  copy_uniques(select_terms, &weq->select_terms);
  // filter select terms
  filter_select_terms(weq, select_terms, array_terms);

  // store select terms according to heuristic score
  int_array_sort2(select_terms->data, select_terms->size, weq->ctx, weq_graph_array_terms_compare);

  // check if updates are present.
  // also make sure that relevant array terms have been assigned values
  bool ok = true;
  bool updates_present = false;
  uint32_t i;
  term_table_t* terms = weq->ctx->terms;
  for (i = 0; ok && i < array_terms->size; ++i) {
    if (!eq_graph_term_has_value(weq->eq_graph, array_terms->data[i])) {
       ok = false;
    }
    if (term_kind(terms, array_terms->data[i]) == UPDATE_TERM) {
      updates_present = true;
    }
  }

  return ok && updates_present;
}

/* The main method to check array conflicts. The conflict vector will
 * contain conflicting terms if an array conflict is found. It assumes
 * that all terms (assignable) present in the array_terms and
 * select_terms have been assigned values.
 */
void weq_graph_check_array_conflict(weq_graph_t* weq, ivector_t* conflict) {

  if (weq->array_terms.size == 0) {
    return;
  }

  bool ok;
  ivector_t array_terms, select_terms;

  init_ivector(&array_terms, 0);
  init_ivector(&select_terms, 0);
  ok = weq_graph_collect_assigned_terms(weq, &array_terms, &select_terms);

  (*weq->stats.array_terms) = array_terms.size;
  (*weq->stats.select_terms) = select_terms.size;

  if (ok) {
    (*weq->stats.array_check_calls) ++;

    weq_graph_array_build_weak_eq_graph(weq, &array_terms);
    ok = weq_graph_array_read_over_write_check(weq, conflict, &select_terms);

    if (ok) {
      ok = weq_graph_array_ext_check(weq, conflict, &array_terms, &select_terms);
    }
  }

  delete_ivector(&select_terms);
  delete_ivector(&array_terms);
}

bool weq_graph_build_model_graph(weq_graph_t* weq, ivector_t* select_terms,
                                 ivector_t* update_terms) {
  term_table_t* terms = weq->ctx->terms;
  ivector_t array_terms;
  bool ok;
  uint32_t i;

  ivector_reset(select_terms);
  ivector_reset(update_terms);
  init_ivector(&array_terms, 0);
  ok = weq_graph_collect_assigned_terms(weq, &array_terms, select_terms);
  if (ok) {
    weq_graph_array_build_weak_eq_graph(weq, &array_terms);
    for (i = 0; i < array_terms.size; ++ i) {
      if (term_kind(terms, array_terms.data[i]) == UPDATE_TERM) {
        ivector_push(update_terms, array_terms.data[i]);
      }
    }
  } else {
    // No graph: each query returns NULL_TERM
    weq_graph_clear(weq);
    ivector_reset(select_terms);
  }
  delete_ivector(&array_terms);

  return ok;
}

/* Return the graph node of the equality class of arr, or NULL if the
 * graph has no node for that class.
 */
static
const weq_graph_node_t* weq_graph_find_node(weq_graph_t* weq, term_t arr) {
  int_hmap_pair_t* rep;
  ptr_hmap_pair_t* node;

  if (weq_graph_get_term_value(weq, arr) == NULL) {
    return NULL;
  }

  rep = int_hmap_find(&weq->val_id_term_map, weq_graph_get_term_value_id(weq, arr));
  if (rep == NULL) {
    return NULL;
  }

  node = ptr_hmap_find(&weq->fun_node_map, rep->val);
  return node == NULL ? NULL : node->val;
}

term_t weq_graph_get_root_term(weq_graph_t* weq, term_t arr) {
  const weq_graph_node_t* n = weq_graph_find_node(weq, arr);
  return n == NULL ? NULL_TERM : weq_graph_get_rep(n)->key;
}

term_t weq_graph_get_root_term_at(weq_graph_t* weq, term_t arr,
                                  uint32_t n, const term_t* idx) {
  const weq_graph_node_t* node = weq_graph_find_node(weq, arr);
  return node == NULL ? NULL_TERM : weq_graph_get_rep_at(weq, node, n, idx)->key;
}
