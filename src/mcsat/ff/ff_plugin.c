/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Anything that includes "yices.h" requires these macros.
 * Otherwise the code doesn't build on Windows or Cygwin.
 */
#if defined(CYGWIN) || defined(MINGW)
#ifndef __YICES_DLLSPEC__
#define __YICES_DLLSPEC__ __declspec(dllexport)
#endif
#endif


#include "context/context_types.h"

#include "mcsat/ff/ff_plugin.h"
#include "mcsat/ff/ff_feasible_set_db.h"
#include "mcsat/ff/ff_plugin_internal.h"
#include "mcsat/ff/ff_plugin_explain.h"
#include "mcsat/ff/ff_libpoly.h"
#include "mcsat/tracing.h"

#include "utils/int_array_sort2.h"

#include <poly/integer.h>
#include <poly/polynomial.h>
#include <poly/polynomial_context.h>
#include <poly/variable_order.h>
#include <poly/variable_list.h>
#include <poly/feasibility_set_int.h>
#include <poly/upolynomial.h>
#include <poly/upolynomial_factors.h>

static
void ff_plugin_stats_init(ff_plugin_t* ff) {
  // Add statistics
  ff->stats.propagations = statistics_new_int(ff->ctx->stats, "mcsat::ff::propagations");
  ff->stats.conflicts = statistics_new_int(ff->ctx->stats, "mcsat::ff::conflicts");
  ff->stats.conflicts_assumption = statistics_new_int(ff->ctx->stats, "mcsat::ff::conflicts_assumption");
  ff->stats.constraints_attached = statistics_new_int(ff->ctx->stats, "mcsat::ff::constraints_attached");
  ff->stats.evaluations = statistics_new_int(ff->ctx->stats, "mcsat::ff::evaluations");
  ff->stats.constraint = statistics_new_int(ff->ctx->stats, "mcsat::ff::constraints");
  ff->stats.variable_hints = statistics_new_int(ff->ctx->stats, "mcsat::ff::variable_hints");
}

static
void ff_plugin_heuristics_init(ff_plugin_t* ff) {
  // Initialize heuristic
}

static
void ff_plugin_construct(plugin_t* plugin, plugin_context_t* ctx) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  ff->ctx = ctx;
  ff->trail_i = 0;
  ff->conflict_variable = variable_null;
  ff->last_decided_and_unprocessed = variable_null;

  watch_list_manager_construct(&ff->wlm, ctx->var_db);

  init_ivector(&ff->processed_variables, 0);
  ff->processed_variables_size = 0;

  scope_holder_construct(&ff->scope);

  constraint_unit_info_init(&ff->unit_info);

  // Atoms
  ctx->request_term_notification_by_kind(ctx, ARITH_FF_EQ_ATOM, false);
  ctx->request_term_notification_by_kind(ctx, ARITH_FF_BINEQ_ATOM, false);

  // Terms
  ctx->request_term_notification_by_kind(ctx, ARITH_FF_CONSTANT, false);
  ctx->request_term_notification_by_kind(ctx, ARITH_FF_POLY, false);
  ctx->request_term_notification_by_kind(ctx, POWER_PRODUCT, false);

  // Types
  ctx->request_term_notification_by_type(ctx, FF_TYPE);
  ctx->request_decision_calls(ctx, FF_TYPE);

  // Constraint db and libpoly are set once the field size is known
  ff->constraint_db = NULL;
  ff->lp_data = NULL;
  ff->feasible_set_db = NULL;

  init_rba_buffer(&ff->buffer, ctx->terms->pprods);

  ff_plugin_stats_init(ff);
  ff_plugin_heuristics_init(ff);
}

static
void ff_plugin_destruct(plugin_t* plugin) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  constraint_unit_info_destruct(&ff->unit_info);

  if (ff->lp_data) {
    lp_data_destruct(ff->lp_data);
    assert(ff->constraint_db);
    poly_constraint_db_delete(ff->constraint_db);
    assert(ff->feasible_set_db);
    ff_feasible_set_db_delete(ff->feasible_set_db);
  }

  delete_ivector(&ff->processed_variables);
  watch_list_manager_destruct(&ff->wlm);
  scope_holder_destruct(&ff->scope);
  delete_rba_buffer(&ff->buffer);
}

static inline
bool ff_plugin_has_assignment(const ff_plugin_t* ff, variable_t x) {
  return trail_has_value(ff->ctx->trail, x) && trail_get_index(ff->ctx->trail, x) < ff->trail_i;
}

static inline
bool ff_plugin_trail_variable_compare(void *data, variable_t t1, variable_t t2) {
  return trail_variable_compare((const mcsat_trail_t *)data, t1, t2);
}

static inline
void ff_plugin_report_conflict(ff_plugin_t* ff, trail_token_t* prop, variable_t variable) {
  prop->conflict(prop);
  ff->conflict_variable = variable;
  (*ff->stats.conflicts) ++;
}

static
const mcsat_value_t* ff_plugin_constraint_evaluate(ff_plugin_t* ff, variable_t cstr_var, uint32_t* cstr_level) {

  assert(ff->lp_data && ff->constraint_db && ff->feasible_set_db);
  assert(!trail_has_value(ff->ctx->trail, cstr_var));

  // Check if it is a valid constraints
  const poly_constraint_t* cstr = poly_constraint_db_get(ff->constraint_db, cstr_var);
  if (!poly_constraint_is_valid(cstr)) {
    return NULL;
  }
  assert(!poly_constraint_is_root_constraint(cstr));

  // Constraint var list
  variable_list_ref_t var_list_ref = watch_list_manager_get_list_of(&ff->wlm, cstr_var);
  const variable_t* var_list = watch_list_manager_get_list(&ff->wlm, var_list_ref);

  // Get the timestamp and level
  uint32_t cstr_timestamp = 0;
  *cstr_level = ff->ctx->trail->decision_level_base;
  const mcsat_trail_t* trail = ff->ctx->trail;
  const variable_t* var_i = var_list;
  while (*var_i != variable_null) {
    if (ff_plugin_has_assignment(ff, *var_i)) {
      uint32_t timestamp_i = trail_get_value_timestamp(trail, *var_i);
      assert(timestamp_i > 0);
      if (cstr_timestamp < timestamp_i) {
        cstr_timestamp = timestamp_i;
      }
      uint32_t level_i = trail_get_level(trail, *var_i);
      if (level_i > *cstr_level) {
        *cstr_level = level_i;
      }
    } else {
      // Doesn't evaluate
      return NULL;
    }
    var_i ++;
  }

  bool cstr_value = false;

#if 0
  // Check the cache
  int_hmap_pair_t* find_value = int_hmap_find(&ff->evaluation_value_cache, cstr_var);
  int_hmap_pair_t* find_timestamp = NULL;
  if (find_value != NULL) {
    find_timestamp = int_hmap_find(&ff->evaluation_timestamp_cache, cstr_var);
    assert(find_timestamp != NULL);
    if (find_timestamp->val == cstr_timestamp) {
      // Can use the cached value;
      cstr_value = find_value->val;
      return cstr_value ? &mcsat_value_true : &mcsat_value_false;
    }
  }
#endif

  // NOTE: with/without caching can change search. Some poly constraints
  // do not evaluate (see ok below, but we can evaluate them in the cache)

  // Compute the evaluation
  bool ok = poly_constraint_evaluate(cstr, ff->lp_data, &cstr_value);
  (void) ok;
  assert(ok);
  (*ff->stats.evaluations) ++;

#if 0
  // Set the cache
  if (find_value != NULL) {
    find_value->val = cstr_value;
    find_timestamp->val = cstr_timestamp;
  } else {
    int_hmap_add(&ff->evaluation_value_cache, cstr_var, cstr_value);
    int_hmap_add(&ff->evaluation_timestamp_cache, cstr_var, cstr_timestamp);
  }
#endif

  return cstr_value ? &mcsat_value_true : &mcsat_value_false;
}

static
void ff_plugin_process_fully_assigned_constraint(ff_plugin_t* ff, trail_token_t* prop, variable_t cstr_var) {

  uint32_t cstr_level = 0;
  const mcsat_value_t* cstr_value = NULL;

  assert(!trail_has_value(ff->ctx->trail, cstr_var));

  if (ctx_trace_enabled(ff->ctx, "ff::evaluate")) {
    trail_print(ff->ctx->trail, ctx_trace_out(ff->ctx));
    ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, cstr_var));
  }

  // Compute the evaluation timestamp
  cstr_value = ff_plugin_constraint_evaluate(ff, cstr_var, &cstr_level);

  // Propagate
  if (cstr_value) {
    bool ok = prop->add_at_level(prop, cstr_var, cstr_value, cstr_level);
    (void)ok;
    assert(ok);
  }

  if (ctx_trace_enabled(ff->ctx, "ff::evaluate")) {
    trail_print(ff->ctx->trail, ctx_trace_out(ff->ctx));
  }
}

/*
 * Check whether the variable database has a variable of the finite field of lp_data
 */
static
bool ff_plugin_lp_data_in_use(const ff_plugin_t *ff) {
  const variable_db_t *var_db = ff->ctx->var_db;
  bool in_use = false;
  mpz_t order;

  mpz_init(order);
  for (variable_t x = 1; x < var_db->variable_to_term_map.size && !in_use; ++ x) {
    if (variable_db_is_variable(var_db, x, false) && variable_db_is_finitefield(var_db, x)) {
      type_t tau = term_type(ff->ctx->terms, variable_db_get_term(var_db, x));
      q_get_mpz(ff_type_size(ff->ctx->types, tau), order);
      in_use = lp_data_is_order(ff->lp_data, order);
    }
  }
  mpz_clear(order);

  return in_use;
}

/*
 * Delete lp_data, the constraint db and the feasible-set db
 */
static
void ff_plugin_delete_lp_data(ff_plugin_t *ff) {
  ff_feasible_set_db_delete(ff->feasible_set_db);
  poly_constraint_db_delete(ff->constraint_db);
  lp_data_delete(ff->lp_data);
  ff->feasible_set_db = NULL;
  ff->constraint_db = NULL;
  ff->lp_data = NULL;
}

static
void ff_plugin_set_lp_data(ff_plugin_t *ff, term_t t) {
  type_t tau = term_type(ff->ctx->terms, t);
  assert(is_ff_type(ff->ctx->types, tau));

  mpz_t order;
  mpz_init(order);
  const rational_t *order_q = ff_type_size(ff->ctx->types, tau);
  q_get_mpz(order_q, order);

  /*
   * While the FF plugin has a finite field and no MCSAT variable of that
   * finite field exists, when the FF plugin receives a term over another
   * finite field, the FF plugin shall solve the constraints of that term in
   * the finite field of that term.
   */
  if (ff->lp_data && !lp_data_is_order(ff->lp_data, order) && !ff_plugin_lp_data_in_use(ff)) {
    ff_plugin_delete_lp_data(ff);
  }

  if (ff->lp_data) {
    assert(ff->constraint_db);
    if (!lp_data_is_order(ff->lp_data, order)) {
      /*
       * While an MCSAT variable of the finite field of the FF plugin exists,
       * if the FF plugin receives a term over another finite field, then the
       * FF plugin shall raise the MCSAT unsupported-theory exception.
       */
      longjmp(*ff->ctx->exception, MCSAT_EXCEPTION_UNSUPPORTED_THEORY);
    }
  } else {
    ff->lp_data = lp_data_new(order, ff->ctx);
    ff->constraint_db = poly_constraint_db_new(ff->lp_data);
    ff->feasible_set_db = ff_feasible_set_db_new(ff);

    // Open the scopes that the context pushed before the first finite-field term
    uint32_t open_scopes = 0;
    if (ff->scope.push_size > 0) {
      open_scopes = ff->scope.trace.size / ff->scope.push_size;
    }
    for (uint32_t i = 0; i < open_scopes; i++) {
      lp_data_variable_order_push(ff->lp_data);
      ff_feasible_set_db_push(ff->feasible_set_db);
    }
  }
  mpz_clear(order);

  assert(ff->lp_data);
  assert(ff->constraint_db);
  assert(ff->feasible_set_db);
}

static
void ff_plugin_new_term_notify(plugin_t* plugin, term_t t, trail_token_t* prop) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  term_table_t* terms = ff->ctx->terms;

  if (ctx_trace_enabled(ff->ctx, "mcsat::new_term")) {
    ctx_trace_printf(ff->ctx, "ff_plugin_new_term_notify: ");
    ctx_trace_term(ff->ctx, t);
  }

  assert(!is_neg_term(t));

  term_kind_t t_kind = term_kind(terms, t);

  if (t_kind == POWER_PRODUCT && !is_finitefield_term(terms, t)) {
    return;
  }

  // The variable
  variable_t t_var = variable_db_get_variable(ff->ctx->var_db, t);

// uninterpreted terms are just variables
//  if (t_kind == UNINTERPRETED_TERM && term_type_kind(terms, t) != FF_TYPE) {
//    assert(0);
//    return;
//  }

  int_mset_t t_variables;
  int_mset_construct(&t_variables, variable_null);
  ff_plugin_get_constraint_variables(ff, t, &t_variables);

  bool is_constraint = t_variables.element_list.size != 1 || t_variables.element_list.data[0] != t_var;

  if (is_constraint) {

    // Get the list of variables
    ivector_t* t_variables_list = int_mset_get_list(&t_variables);

    assert(t_variables_list->size > 0);

    // Register all the variables to libpoly (these are mcsat_variables)
    for (uint32_t i = 0; i < t_variables_list->size; ++ i) {
      term_t tt = variable_db_get_term(ff->ctx->var_db, t_variables_list->data[i]);
      ff_plugin_set_lp_data(ff, tt);
      if (!lp_data_variable_has_term(ff->lp_data, tt)) {
        lp_data_add_lp_variable(ff->lp_data, terms, tt);
      }
    }

    // Bump variables
    for (uint32_t i = 0; i < t_variables_list->size; ++ i) {
      variable_t x = t_variables_list->data[i];
      uint32_t deg = int_mset_contains(&t_variables, x);
      ff->ctx->bump_variable_n(ff->ctx, x, deg);
    }

    // Sort variables by trail index
    int_array_sort2(t_variables_list->data, t_variables_list->size, (void*) ff->ctx->trail, ff_plugin_trail_variable_compare);

    if (ctx_trace_enabled(ff->ctx, "mcsat::new_term")) {
      ctx_trace_printf(ff->ctx, "ff_plugin_new_term_notify: vars: \n");
      for (uint32_t i = 0; i < t_variables_list->size; ++ i) {
        ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, t_variables_list->data[i]));
      }
    }

    variable_list_ref_t var_list = watch_list_manager_new_list(&ff->wlm, t_variables_list->data, t_variables_list->size, t_var);

    // Add first variable to watch list
    watch_list_manager_add_to_watch(&ff->wlm, var_list, t_variables_list->data[0]);

    // Add second variable to watch list
    if (t_variables_list->size > 1) {
      watch_list_manager_add_to_watch(&ff->wlm, var_list, t_variables_list->data[1]);
    }

    // Check the current status of the constraint
    variable_t top_var = t_variables_list->data[0];
    constraint_unit_state_t unit_status = CONSTRAINT_UNKNOWN;
    if (ff_plugin_has_assignment(ff, top_var)) {
      // All variables assigned,
      unit_status = CONSTRAINT_FULLY_ASSIGNED;
    } else {
      if (t_variables_list->size == 1) {
        // Single variable, unassigned => unit
        unit_status = CONSTRAINT_UNIT;
      } else if (ff_plugin_has_assignment(ff, t_variables_list->data[1])) {
        // Second one is assigned and processed, so we're unit
        unit_status = CONSTRAINT_UNIT;
      }
    }

    // Set the status of the constraint
    constraint_unit_info_set(&ff->unit_info, t_var, unit_status == CONSTRAINT_UNIT ? top_var : variable_null, unit_status);

    // Add the constraint to the database
    ff_poly_constraint_add(ff, t_var);

    // Propagate if fully assigned
    if (unit_status == CONSTRAINT_FULLY_ASSIGNED) {
      ff_plugin_process_fully_assigned_constraint(ff, prop, t_var);
    }

    // Stats
    (*ff->stats.constraints_attached) ++;
  } else {
    if (t_kind == ARITH_FF_CONSTANT) {
      lp_integer_t int_value;
      lp_integer_construct(&int_value);
      q_get_mpz(finitefield_term_desc(terms, t), &int_value);
      lp_value_t lp_value;
      lp_value_construct(&lp_value, LP_VALUE_INTEGER, &int_value);
      mcsat_value_t mcsat_value;
      mcsat_value_construct_lp_value(&mcsat_value, &lp_value);
      prop->add_at_level(prop, t_var, &mcsat_value, ff->ctx->trail->decision_level_base);
      mcsat_value_destruct(&mcsat_value);
      lp_value_destruct(&lp_value);
      lp_integer_destruct(&int_value);
    } else {
      // create variable for t if not existent
      variable_db_get_variable(ff->ctx->var_db, t);
      ff_plugin_set_lp_data(ff, t);
      // register lp_variable for t if not existent
      if (!lp_data_variable_has_term(ff->lp_data, t)) {
        lp_data_add_lp_variable(ff->lp_data, terms, t);
      }
    }
  }

  // Remove the variables vector
  int_mset_destruct(&t_variables);
}

static
lp_feasibility_set_int_t* ff_plugin_get_feasible_set(ff_plugin_t *ff, variable_t cstr_var, variable_t x, bool is_negated) {
  const poly_constraint_t* constraint = poly_constraint_db_get(ff->constraint_db, cstr_var);
  lp_assignment_t *m = ff->lp_data->lp_assignment;

  assert(!poly_constraint_is_root_constraint(constraint));
  assert(constraint->sgn_condition == LP_SGN_EQ_0);
  assert(lp_polynomial_is_univariate_m(constraint->polynomial, m));
  assert(lp_data_get_ring(ff->lp_data) == lp_polynomial_get_context(constraint->polynomial)->K);
#ifndef NDEBUG
  {
    lp_variable_t lp_x = lp_data_get_lp_variable_from_term(ff->lp_data, variable_db_get_term(ff->ctx->var_db, x));
    lp_variable_list_t list;
    lp_variable_list_construct(&list);
    lp_polynomial_get_variables(constraint->polynomial, &list);
    assert(lp_variable_list_contains(&list, lp_x));
    lp_variable_list_destruct(&list);
  }
#endif

  // TODO caching

  if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
    ctx_trace_printf(ff->ctx, "ff: solutions of ");
    lp_polynomial_print(constraint->polynomial, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "\n\t wrt ");
    lp_assignment_print(m, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "\n");
  }

  return lp_polynomial_constraint_get_feasible_set_Zp(constraint->polynomial, constraint->sgn_condition, is_negated, m);
}

static
void ff_plugin_process_unit_constraint(ff_plugin_t* ff, trail_token_t* prop, variable_t constraint_var) {
  assert(ff->lp_data && ff->constraint_db && ff->feasible_set_db);

  if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
    ctx_trace_printf(ff->ctx, "ff: processing unit constraint :\n");
    ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, constraint_var));
  }

  // Process if constraint is assigned, or an evaluation constraint
  bool is_eval_constraint = !variable_db_is_boolean(ff->ctx->var_db, constraint_var);
  if (is_eval_constraint || trail_has_value(ff->ctx->trail, constraint_var)) {
    // Get the constraint value
    bool constraint_value = is_eval_constraint || trail_get_value(ff->ctx->trail, constraint_var)->b;

    // Variable of the constraint
    variable_t x = constraint_unit_info_get_unit_var(&ff->unit_info, constraint_var);
    assert(x != variable_null);

    bool is_negated = !constraint_value;
    lp_feasibility_set_int_t *constraint_feasible = ff_plugin_get_feasible_set(ff, constraint_var, x, is_negated);

    if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
      ctx_trace_printf(ff->ctx, "ff: constraint_feasible = ");
      lp_feasibility_set_int_print(constraint_feasible, ctx_trace_out(ff->ctx));
    }

    bool consistent = ff_feasible_set_db_update(ff->feasible_set_db, x, constraint_feasible, &constraint_var, 1);

    if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
      ctx_trace_printf(ff->ctx, "ff: new feasible = ");
      lp_feasibility_set_int_print(ff_feasible_set_db_get(ff->feasible_set_db, x), ctx_trace_out(ff->ctx));
      ctx_trace_printf(ff->ctx, "\n");
    }

    if (!consistent) {
      // conflict
      ff_plugin_report_conflict(ff, prop, x);
    } else {
      const lp_feasibility_set_int_t *feasible = ff_feasible_set_db_get(ff->feasible_set_db, x);
      if (lp_feasibility_set_int_is_point(feasible)) {
        // If the value is implied at zero level, propagate it
        // TODO why not always propagate it?
        // because generating an explanation is not doable in case there is a a_2*x^2 +a_1*x + a_0 = 0
        // you need to find a term s that evaluates to the propagated value under the current assignment, but works in general
        // and you need to find an explanaiton for this propagation
        // TODO this can be done in ff -> propagation like single polynomial propagation
        if (!trail_has_value(ff->ctx->trail, x)) {
          if (trail_is_at_base_level(ff->ctx->trail)) {
            mcsat_value_t value;
            lp_value_t x_value;
            lp_value_construct_zero(&x_value);
            assert(x_value.type == LP_VALUE_INTEGER);
            lp_feasibility_set_int_pick_value(feasible, &x_value.value.z);
            mcsat_value_construct_lp_value(&value, &x_value);
            prop->add_at_level(prop, x, &value, ff->ctx->trail->decision_level_base);
            mcsat_value_destruct(&value);
            lp_value_destruct(&x_value);
          } else {
            (*ff->stats.variable_hints) ++;
            ff->ctx->hint_next_decision(ff->ctx, x);
          }
        }
      }
    }
  }
}

static
void ff_plugin_process_variable_assignment(ff_plugin_t* ff, trail_token_t* prop, variable_t var) {
  remove_iterator_t it;
  variable_list_ref_t var_list_ref;
  variable_t* var_list;
  variable_t* var_list_it;

  // The trail
  const mcsat_trail_t* trail = ff->ctx->trail;

  assert(ff->lp_data && ff->constraint_db && ff->feasible_set_db);
  assert(trail_is_consistent(trail));

  // Mark the variable as processed
  ivector_push(&ff->processed_variables, var);
  ff->processed_variables_size ++;

  // Check if we have processed our last decision
  if (var == ff->last_decided_and_unprocessed) {
    ff->last_decided_and_unprocessed = variable_null;
  }

  term_t t = variable_db_get_term(ff->ctx->var_db, var);
  if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
    ctx_trace_printf(ff->ctx, "ff: processing var assignment of :");
    ctx_trace_term(ff->ctx, t);
    ctx_trace_printf(ff->ctx, "\n");
  }

  // If it's constant, just skip it
  if (!lp_data_variable_has_term(ff->lp_data, t)) {
    return;
  }

  // Add to the lp model and context
  assert(trail_get_value(trail, var)->type == VALUE_LIBPOLY);
  lp_data_add_to_model_and_context(ff->lp_data, lp_data_get_lp_variable_from_term(ff->lp_data, t), &trail_get_value(trail, var)->lp_value);

  if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
    ctx_trace_printf(ff->ctx, "ff: var order: ");
    lp_data_variable_order_print(ff->lp_data, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "\n");
  }

  if (ctx_trace_enabled(ff->ctx, "ff::wlm")) {
    watch_list_manager_print(&ff->wlm, ctx_trace_out(ff->ctx));
  }

  remove_iterator_construct(&it, &ff->wlm, var);

  // Go through all constraints where this variable appears
  while (!remove_iterator_done(&it)) {

    // Get the variables of the constraint
    var_list_ref = remove_iterator_get_list_ref(&it);
    var_list = watch_list_manager_get_list(&ff->wlm, var_list_ref);

    // Constraint variable
    variable_t constraint_var = watch_list_manager_get_constraint(&ff->wlm, var_list_ref);

    if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
      ctx_trace_printf(ff->ctx, "ff: processing constraint :");
      ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, constraint_var));

      ctx_trace_printf(ff->ctx, "ff: var_list :");
      var_list_it = var_list;
      while (*var_list_it != variable_null) {
        ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, *var_list_it));
        var_list_it ++;
      }
    }

    // Put the variable to [1] so that [0] is the unit one
    if (var_list[0] == var && var_list[1] != variable_null) {
      var_list[0] = var_list[1];
      var_list[1] = var;
    }

    // Find a new watch (start from [2], increase in for loop again!)
    var_list_it = var_list + 1;
    if (*var_list_it != variable_null) {
      for (++ var_list_it; *var_list_it != variable_null; ++ var_list_it) {
        if (!ff_plugin_has_assignment(ff, *var_list_it)) {
          // Swap with var_list[1]
          var_list[1] = *var_list_it;
          *var_list_it = var;
          // Add to new watch
          watch_list_manager_add_to_watch(&ff->wlm, var_list_ref, var_list[1]);
          // Don't watch this one
          remove_iterator_next_and_remove(&it);
          break;
        }
      }
    }

    if (*var_list_it == variable_null) {
      if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
        ctx_trace_printf(ff->ctx, "no watch found\n");
      }
      if (!ff_plugin_has_assignment(ff, *var_list)) {
        // We're unit
        constraint_unit_info_set(&ff->unit_info, constraint_var, *var_list, CONSTRAINT_UNIT);
        // Process the constraint
        if (trail_is_consistent(trail)) {
          ff_plugin_process_unit_constraint(ff, prop, constraint_var);
        }
      } else {
        // Fully assigned
        constraint_unit_info_set(&ff->unit_info, constraint_var, variable_null, CONSTRAINT_FULLY_ASSIGNED);
        // Evaluate the constraint and propagate (if not assigned already)
        if (trail_is_consistent(trail) && !trail_has_value(trail, constraint_var)) {
          ff_plugin_process_fully_assigned_constraint(ff, prop, constraint_var);
        }
      }
      // Keep the watch
      remove_iterator_next_and_keep(&it);
    }
  }

  // Done, destruct the iterator
  remove_iterator_destruct(&it);
}

#ifndef NDEBUG
static
bool ff_plugin_check_assignment(ff_plugin_t* ff) {
  if (!ctx_trace_enabled(ff->ctx, "ff::check_assignment")) {
    return true;
  }

  const mcsat_trail_t* trail = ff->ctx->trail;
  const variable_db_t* var_db = ff->ctx->var_db;
  const lp_data_t* lp_data = ff->lp_data;

  if (lp_data == NULL) {
    // there's nothing to check
    return true;
  }

  assert(ff->lp_data && ff->constraint_db && ff->feasible_set_db);

  // Go through the trail and check if all assigned are in lp_assignment
  uint32_t i;
  for (i = 0; i < trail->elements.size; ++ i) {
    variable_t x = trail->elements.data[i];
    if (x == ff->last_decided_and_unprocessed) {
      continue;
    }
    const mcsat_value_t* value = trail_get_value(trail, x);
    if (value->type == VALUE_LIBPOLY && ff_plugin_has_assignment(ff, x)) {
      term_t t = variable_db_get_term(var_db, x);
      lp_variable_t x_lp = lp_data_get_lp_variable_from_term(lp_data, t);
      const lp_value_t* value_lp = lp_assignment_get_value(lp_data->lp_assignment, x_lp);
      if (lp_value_cmp(&value->lp_value, value_lp) != 0) {
        return false;
      }
    }
  }

  // Go through lp_assignment and check if they are assigned in trail
  const lp_variable_list_t* order = lp_variable_order_get_list(lp_data->lp_var_order);
  for (i = 0; i < order->list_size; ++ i) {
    lp_variable_t x_lp = order->list[i];
    term_t x_term = lp_data_get_term_from_lp_variable(lp_data, x_lp);
    variable_t x = variable_db_get_variable_if_exists(var_db, x_term);
    assert(x != variable_null);
    const mcsat_value_t* value = trail_get_value(trail, x);
    const lp_value_t* value_lp = lp_assignment_get_value(lp_data->lp_assignment, x_lp);
    if (lp_value_cmp(&value->lp_value, value_lp) != 0) {
      return false;
    }
  }

  return true;
}
#endif

/**
 * Propagates the trail with BCP. When done, either the trail is fully
 * propagated, or the trail is in an inconsistent state.
 */
static
void ff_plugin_propagate(plugin_t* plugin, trail_token_t* prop) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  variable_t var;

  assert(ff_plugin_check_assignment(ff));

  // Context
  const mcsat_trail_t* trail = ff->ctx->trail;
  variable_db_t* var_db = ff->ctx->var_db;

  if (ctx_trace_enabled(ff->ctx, "ff::propagate")) {
    ctx_trace_printf(ff->ctx, "trail:\n");
    trail_print(trail, ff->ctx->tracer->file);
  }

  // Propagate
  while(trail_is_consistent(trail) && ff->trail_i < trail_size(trail)) {
    var = trail_at(trail, ff->trail_i);
    ff->trail_i ++;
    if (variable_db_is_finitefield(var_db, var) /* TODO && same order */) {
      ff_plugin_process_variable_assignment(ff, prop, var);
    }
    if (constraint_unit_info_has(&ff->unit_info, var)) {
      constraint_unit_state_t info = constraint_unit_info_get(&ff->unit_info, var);
      switch (info) {
      case CONSTRAINT_UNIT:
        // Process any unit constraints
        ff_plugin_process_unit_constraint(ff, prop, var);
        break;
      case CONSTRAINT_UNKNOWN:
        // Can't infer bounds for finite fields
      case CONSTRAINT_FULLY_ASSIGNED:
        // Do nothing
        break;
      }
    }
  }

  assert(ff_plugin_check_assignment(ff));

  /* two jobs:
   *  - propagate information, like x = y, propagate f(x) = f(y).
   *    In my case propagate a truth value of a constraint if I know the constraint is fully assigned
   *    (can create new terms, keep track why I created new term (lazy explanation, mcsat might ask later about the explanation))
   *  - base minimum: find a conflict (no assignment for one variable)
   *    report like in uf_plugin.c:390
   *    then mcsat calls get_conflict and I fill the conflict vector
   *
   *
   *    propagate stuff like x == \alpha, because it forces a model value.
   *    maybe keep x != \alpha internally.
   */
}

/*
 * Check sat mod assignment (given a partial model at is-sat call).
 * The decide_assignment is just recording an external assignment. Register a forced value from outside.
 * decide is deciding on a theory variable by the solver. Pick a value and return it to the solver.
 */

static
void ff_plugin_decide(plugin_t* plugin, variable_t x, trail_token_t* decide_token, bool must) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  assert(variable_db_is_finitefield(ff->ctx->var_db, x));
  assert(ff->lp_data && ff->constraint_db && ff->feasible_set_db);

  const lp_feasibility_set_int_t* feasible = ff_feasible_set_db_get(ff->feasible_set_db, x);

  if (ctx_trace_enabled(ff->ctx, "ff::decide")) {
    ctx_trace_printf(ff->ctx, "decide on ");
    variable_db_print_variable(ff->ctx->var_db, x, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "[%d] at level %d\n", x, ff->ctx->trail->decision_level);
    if (feasible) {
      ctx_trace_printf(ff->ctx, "feasible :");
      ff_feasible_set_db_print_var(ff->feasible_set_db, x, ctx_trace_out(ff->ctx));
      ctx_trace_printf(ff->ctx, "\n");
    } else {
      ctx_trace_printf(ff->ctx, "feasible : ALL\n");
    }
  }

  // the new value
  bool using_cached = false;
  const mcsat_value_t *x_new = NULL;
  mcsat_value_t x_new_local;

  // see if there is a fitting cached value: the trail returns the cached hints in
  // priority order; check each against the feasible set and take the first fit.
  const mcsat_value_t* x_candidates[2];
  uint32_t x_num_candidates = trail_get_cached_candidates(ff->ctx->trail, x, x_candidates);
  for (uint32_t i = 0; i < x_num_candidates && !using_cached; ++i) {
    assert(x_candidates[i]->type == VALUE_LIBPOLY);
    assert(x_candidates[i]->lp_value.type == LP_VALUE_INTEGER);
    if (feasible == NULL || lp_feasibility_set_int_contains(feasible, &x_candidates[i]->lp_value.value.z)) {
      x_new = x_candidates[i];
      using_cached = true;
    }
  }

  if (!using_cached) {
    // create a 0 integer value
    lp_value_t x_new_lp;
    lp_value_construct_zero(&x_new_lp);

    // perform a db lookup
    if (feasible) {
      assert(!lp_feasibility_set_int_is_empty(feasible));
      assert(x_new_lp.type == LP_VALUE_INTEGER);
      lp_feasibility_set_int_pick_value(feasible, &x_new_lp.value.z);
    } // otherwise, all values are valid, including 0

    // make an mcsat value
    mcsat_value_construct_lp_value(&x_new_local, &x_new_lp);
    x_new = &x_new_local;
    lp_value_destruct(&x_new_lp);
  }

  if (ctx_trace_enabled(ff->ctx, "ff::decide")) {
    ctx_trace_printf(ff->ctx, "decided on ");
    variable_db_print_variable(ff->ctx->var_db, x, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "[%d]: ", x);
    mcsat_value_print(x_new, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "\n");
  }

  decide_token->add(decide_token, x, x_new);

  // Remember that we've decided this guy
  ff->last_decided_and_unprocessed = x;

  if (x_new == &x_new_local) {
    mcsat_value_destruct(&x_new_local);
  }
}

static
void ff_plugin_get_conflict(plugin_t* plugin, ivector_t* conflict) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  // we don't yet support assumptions, thus no assumption conflicts yet
  assert(ff->conflict_variable != variable_null);
  variable_t x = ff->conflict_variable;

  if (ctx_trace_enabled(ff->ctx, "ff::conflict")) {
    ctx_trace_printf(ff->ctx, "ff_plugin_get_conflict(): ");
    ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, x));
  }

  ivector_t core, lemma_reasons;
  init_ivector(&core, 0);
  init_ivector(&lemma_reasons, 0);
  ff_feasible_set_db_get_conflict_reasons(ff->feasible_set_db, x, &core, &lemma_reasons);

  if (ctx_trace_enabled(ff->ctx, "ff::conflict")) {
    ctx_trace_printf(ff->ctx, "ff_plugin_get_conflict(): core:\n");
    for (size_t i = 0; i < core.size; ++ i) {
      ctx_trace_printf(ff->ctx, "[%zu] (", i);
      if (trail_has_value(ff->ctx->trail, core.data[i])) {
        mcsat_value_print(trail_get_value(ff->ctx->trail, core.data[i]), ctx_trace_out(ff->ctx));
      }
      ctx_trace_printf(ff->ctx, "): ");
      ctx_trace_term(ff->ctx, variable_db_get_term(ff->ctx->var_db, core.data[i]));
    }
  }

  // not yet used
  assert(lemma_reasons.size == 0);
  assert(conflict->size == 0);
  ff_plugin_explain_conflict(ff, &core, &lemma_reasons, conflict);

  if (ctx_trace_enabled(ff->ctx, "ff::conflict")) {
    ctx_trace_printf(ff->ctx, "ff_plugin_get_conflict(): conflict:\n");
    for (size_t i = 0; i < conflict->size; ++ i) {
      ctx_trace_printf(ff->ctx, "[%zu]: ", i);
      ctx_trace_term(ff->ctx, conflict->data[i]);
    }
  }

  // Remove temps
  delete_ivector(&core);
  delete_ivector(&lemma_reasons);
}

static
term_t ff_plugin_explain_propagation(plugin_t* plugin, variable_t var, ivector_t* reasons) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  // We only propagate evaluations, and we explain them using the literal itself
  // The only other propagations are at 0-level, and those we explain with the value and no reasons
  term_t atom = variable_db_get_term(ff->ctx->var_db, var);
  if (ctx_trace_enabled(ff->ctx, "ff::conflict")) {
    ctx_trace_printf(ff->ctx, "ff_plugin_explain_propagation():\n");
    ctx_trace_term(ff->ctx, atom);
  }
  const mcsat_value_t* value = trail_get_value(ff->ctx->trail, var);
  if (ctx_trace_enabled(ff->ctx, "ff::conflict")) {
    ctx_trace_printf(ff->ctx, "assigned to:");
    mcsat_value_print(value, ctx_trace_out(ff->ctx));
    ctx_trace_printf(ff->ctx, "\n");
  }

  if (value->type == VALUE_BOOLEAN) {
    if (value->b) {
      // atom => atom = true
      ivector_push(reasons, atom);
      return bool2term(true);
    } else {
      // neg atom => atom = false
      ivector_push(reasons, opposite_term(atom));
      return bool2term(false);
    }
  } else {
    // we just return true => var = value
    // this is only allowed at base level when explaining under assumptions
    // there is currently no was to assert this properly
    // assert(trail_is_at_base_level(ff->ctx->trail));
    return mcsat_value_to_term(value, ff->ctx->tm);
  }
}

static
bool ff_plugin_explain_evaluation(plugin_t* plugin, term_t t, int_mset_t* vars, const mcsat_value_t* value) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  (void) value;

  bool result = true;

  // Get all the variables and make sure they are all assigned.
  ff_plugin_get_constraint_variables(ff, t, vars);

  // Check if the variables are assigned
  ivector_t* var_list = int_mset_get_list(vars);
  for (size_t i = 0; i < var_list->size; ++ i) {
    if (!trail_has_value(ff->ctx->trail, var_list->data[i])) {
      result = false;
    }
  }

  // All variables assigned
  return result;
}


/*
 * It is dealing with trail addition and rollback.
 * Push and Pop trail frames
 */

static
void ff_plugin_push(plugin_t* plugin) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  /*
   * While an MCSAT context has no finite-field term, when the context
   * pushes a scope, the FF plugin shall record that scope.
   */
  scope_holder_push(&ff->scope,
                    &ff->trail_i,
                    &ff->processed_variables_size,
                    NULL);

  if (ff->lp_data != NULL) {
    assert(ff->constraint_db && ff->feasible_set_db);
    lp_data_variable_order_push(ff->lp_data);
    ff_feasible_set_db_push(ff->feasible_set_db);
  }
}

static
void ff_plugin_pop(plugin_t* plugin) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  /*
   * When an MCSAT context pops a scope, the FF plugin shall remove the
   * finite-field variables and constraints that it added in that scope.
   */
  // Pop the scoped variables
  scope_holder_pop(&ff->scope,
                   &ff->trail_i,
                   &ff->processed_variables_size,
                   NULL);

  // Pop the variable order and the lp model
  if (ff->lp_data != NULL) {
    lp_data_variable_order_pop(ff->lp_data);
  }

  // Undo the processed variables
  while (ff->processed_variables.size > ff->processed_variables_size) {
    // The variable to undo
    variable_t x = ivector_last(&ff->processed_variables);
    ivector_pop(&ff->processed_variables);
    assert(variable_db_is_finitefield(ff->ctx->var_db, x));
    // Go through the watch and mark the constraints
    remove_iterator_t it;
    remove_iterator_construct(&it, &ff->wlm, x);
    while (!remove_iterator_done(&it)) {
      variable_t constraint_var = remove_iterator_get_constraint(&it);
      constraint_unit_info_demote(&ff->unit_info, constraint_var, x);
      remove_iterator_next_and_keep(&it);
    }
    remove_iterator_destruct(&it);
  }

  if (ff->lp_data != NULL) {
    ff_feasible_set_db_pop(ff->feasible_set_db);
    assert(ff_plugin_check_assignment(ff));
  }
}

static
void ff_plugin_gc_mark(plugin_t* plugin, gc_info_t* gc_vars) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  if (ff->lp_data) {
    assert(ff->feasible_set_db);
    ff_feasible_set_db_gc_mark(ff->feasible_set_db, gc_vars);
  }

  watch_list_manager_gc_mark(&ff->wlm, gc_vars);
}

static
void ff_plugin_gc_sweep(plugin_t* plugin, const gc_info_t* gc_vars) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  constraint_unit_info_gc_sweep(&ff->unit_info, gc_vars);
  watch_list_manager_gc_sweep_lists(&ff->wlm, gc_vars);

  if (ff->lp_data) {
    lp_data_gc_sweep(ff->lp_data, gc_vars);
    assert(ff->constraint_db);
    poly_constraint_db_gc_sweep(ff->constraint_db, ff->ctx, gc_vars);
  }
}

static
void ff_plugin_event_notify(plugin_t* plugin, plugin_notify_kind_t kind) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  (void)ff;

  switch (kind) {
    case MCSAT_SOLVER_START:
      // Re-initialize the heuristics
      break;
    case MCSAT_SOLVER_RESTART:
      // Check if clause compaction needed
      break;
    case MCSAT_SOLVER_CONFLICT:
      // Decay the scores each conflict
      break;
    case MCSAT_SOLVER_POP:
      // Not much to do
      break;
    default:
      assert(false);
  }
}

static
void ff_plugin_set_exception_handler(plugin_t* plugin, jmp_buf* handler) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  ff->exception = handler;
}

// assumptions are not yet supported in the ff plugin
#if 0
static
void ff_plugin_decide_assignment(plugin_t* plugin, variable_t x, const mcsat_value_t* value, trail_token_t* decide) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  (void)ff;
  assert(false);
}

static
void ff_plugin_learn(plugin_t* plugin, trail_token_t* prop) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  /*
   * heavy propagation at the base level (when no decisions are made yet).
   * General lemmas that are assignment independent are thus never undone.
   * Should be called at every restart. Currently, it's only called once at the beginning of the search.
   */
  (void)ff;
  assert(false);
}

static
bool ff_plugin_simplify_conflict_literal(plugin_t* plugin, term_t lit, ivector_t* output) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;
  (void)ff;
  assert(false);
  return false;
}

static
void ff_plugin_new_lemma_notify(plugin_t* plugin, ivector_t* lemma, trail_token_t* prop) {
  ff_plugin_t* ff = (ff_plugin_t*) plugin;

  (void)ff;
  // nothing to be done here
}

#endif

plugin_t* ff_plugin_allocator(void) {
  ff_plugin_t* plugin = safe_malloc(sizeof(ff_plugin_t));
  plugin_construct((plugin_t*) plugin);
  plugin->plugin_interface.construct           = ff_plugin_construct;
  plugin->plugin_interface.destruct            = ff_plugin_destruct;
  plugin->plugin_interface.new_term_notify     = ff_plugin_new_term_notify;
//  plugin->plugin_interface.new_lemma_notify    = ff_plugin_new_lemma_notify;
  plugin->plugin_interface.event_notify        = ff_plugin_event_notify;
  plugin->plugin_interface.propagate           = ff_plugin_propagate;
  plugin->plugin_interface.decide              = ff_plugin_decide;
//  plugin->plugin_interface.decide_assignment   = ff_plugin_decide_assignment;
//  plugin->plugin_interface.learn               = ff_plugin_learn;
  plugin->plugin_interface.get_conflict        = ff_plugin_get_conflict;
  plugin->plugin_interface.explain_propagation = ff_plugin_explain_propagation;
  plugin->plugin_interface.explain_evaluation  = ff_plugin_explain_evaluation;
//  plugin->plugin_interface.simplify_conflict_literal = ff_plugin_simplify_conflict_literal;
  plugin->plugin_interface.push                = ff_plugin_push;
  plugin->plugin_interface.pop                 = ff_plugin_pop;
  plugin->plugin_interface.gc_mark             = ff_plugin_gc_mark;
  plugin->plugin_interface.gc_sweep            = ff_plugin_gc_sweep;
  plugin->plugin_interface.set_exception_handler = ff_plugin_set_exception_handler;

  return (plugin_t*) plugin;
}
