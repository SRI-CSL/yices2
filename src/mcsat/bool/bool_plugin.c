/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#include "mcsat/bool/bool_plugin.h"

#include "mcsat/bool/clause_db.h"
#include "mcsat/bool/cnf.h"
#include "mcsat/bool/bcp_watch_manager.h"

#include "mcsat/tracing.h"

#include "utils/int_array_sort2.h"
#include "mcsat/utils/scope_holder.h"

#include <math.h>

typedef struct {

  /** The plugin interface */
  plugin_t plugin_interface;

  /** The plugin context */
  plugin_context_t* ctx;

  /** The clause database */
  clause_db_t clause_db;

  /** The CNF converter */
  cnf_t cnf;

  /** Clauses that have been added and need to be processed */
  ivector_t clauses_to_add;

  /** Clauses, these we keep forever */
  ivector_t clauses;

  /** Lemmas, so that we can potentially remove them */
  ivector_t lemmas;

  /** Cumulative number of conflicts (drives the conflict-based reduce trigger) */
  uint64_t conflicts;

  /** Next conflict count at which to reduce the lemma database */
  uint64_t reduce_threshold;

  /**
   * Whether the next GC was requested by this plugin's reduce schedule.
   * The 'used' protection counters decay only on such GCs, not on GCs
   * triggered for other reasons (e.g. the GC on every pop).
   */
  bool reduce_requested;

  /**
   * One-literal clauses that the plugin re-checks after a backjump. A one-literal clause has only one literal
   * that is not false at the base level when the plugin adds the clause. The clause level is the base level at
   * that time. The plugin keeps the clause level in the tag level of the clause. The plugin puts a one-literal
   * clause in this list when the literal of the clause has a value above the base level. A one-literal clause
   * has no watch. Thus, BCP does not see a backjump that removes the value of the literal.
   */
  ivector_t clauses_to_repropagate;

  /** True after a backjump, until the plugin re-checks the clauses in clauses_to_repropagate */
  bool repropagate;

  /** The watch manager for BCP */
  bcp_watch_manager_t wlm;

  /** Map from variables to clauses that we used to propagate the value */
  ivector_t reason;

  /** List of propagated variables */
  ivector_t propagated;

  /** Size of the propagated vector */
  uint32_t propagated_size;

  /** Next index of the trail to process */
  uint32_t trail_i;

  /** The clause of the latest conflict */
  clause_ref_t conflict;

  /** Scope holder for the int variables */
  scope_holder_t scope;

  /** GC info for clause removal */
  gc_info_t gc_clauses;

  struct {

    /** Score increase per bump (multiplicative) */
    float clause_score_bump_factor;
    /** Decay all scores */
    float clause_score_decay_factor;
    /** Limit for when to scale down */
    float clause_score_limit;

    /** Initial conflict count at which to reduce the lemma database */
    uint32_t reduce_init_threshold;
    /** Reduce interval multiplier (next threshold = conflicts + this * sqrt(conflicts)) */
    uint32_t reduce_interval;

    /** bump factor for bool vars -- geq 1. Higher number means more weightage **/
    uint32_t bool_var_bump_factor;

  } heuristic_params;

  struct {
    statistic_int_t* propagations;
    statistic_int_t* conflicts;
    statistic_int_t* clauses_attached;
    statistic_int_t* clauses_attached_binary;
  } stats;

  /** Exception handler */
  jmp_buf* exception;

} bool_plugin_t;

static
void bool_plugin_stats_init(bool_plugin_t* bp) {
  bp->stats.propagations = statistics_new_int(bp->ctx->stats, "mcsat::bool::propagations");
  bp->stats.conflicts = statistics_new_int(bp->ctx->stats, "mcsat::bool::conflicts");
  bp->stats.clauses_attached = statistics_new_int(bp->ctx->stats, "mcsat::bool::clauses_attached");
  bp->stats.clauses_attached_binary = statistics_new_int(bp->ctx->stats, "mcsat::bool::clauses_attached_binary");
}

static
void bool_plugin_heuristics_init(bool_plugin_t* bp) {
  // Clause scoring
  bp->heuristic_params.clause_score_bump_factor = 1;
  bp->heuristic_params.clause_score_decay_factor = 0.999F;
  bp->heuristic_params.clause_score_limit = 1e20F;

  // Clause database reduction (conflict-based schedule, cf. smt_core)
  bp->heuristic_params.reduce_init_threshold = 300;
  bp->heuristic_params.reduce_interval = 25;

  // Bool var scoring
  bp->heuristic_params.bool_var_bump_factor = 20;
}

static
void bool_plugin_construct(plugin_t* plugin, plugin_context_t* ctx) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  bp->ctx = ctx;
  clause_db_construct(&bp->clause_db, ctx->var_db);
  cnf_construct(&bp->cnf, ctx, &bp->clause_db);
  init_ivector(&bp->clauses_to_add, 0);
  init_ivector(&bp->clauses, 0);
  init_ivector(&bp->lemmas, 0);
  init_ivector(&bp->clauses_to_repropagate, 0);
  bp->repropagate = false;
  bcp_watch_manager_construct(&bp->wlm);
  init_ivector(&bp->reason, 0);
  init_ivector(&bp->propagated, 0);

  bp->trail_i = 0;
  bp->propagated_size = 0;

  ctx->request_term_notification_by_kind(ctx, OR_TERM, false);
  ctx->request_term_notification_by_kind(ctx, XOR_TERM, false);
  ctx->request_term_notification_by_kind(ctx, EQ_TERM, false);
  ctx->request_term_notification_by_kind(ctx, ITE_TERM, false);
  ctx->request_term_notification_by_kind(ctx, ITE_SPECIAL, false);

  ctx->request_term_notification_by_type(ctx, BOOL_TYPE);

  ctx->request_decision_calls(ctx, BOOL_TYPE);

  scope_holder_construct(&bp->scope);
  // CONSTRUCTED ON DEMAND: gc_info_construct(&bp->gc_clauses, clause_ref_null);

  bool_plugin_stats_init(bp);
  bool_plugin_heuristics_init(bp);

  // Conflict-based reduce schedule. Conflicts are counted cumulatively here so
  // bp->conflicts matches the core solver's conflict count (mcsat::conflicts);
  // only the schedule (threshold) is reset per search, not the count.
  bp->conflicts = 0;
  bp->reduce_threshold = bp->heuristic_params.reduce_init_threshold;
  bp->reduce_requested = false;
}

static
void bool_plugin_destruct(plugin_t* plugin) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;
  clause_db_destruct(&bp->clause_db);
  cnf_destruct(&bp->cnf);
  delete_ivector(&bp->clauses_to_add);
  delete_ivector(&bp->clauses);
  delete_ivector(&bp->lemmas);
  bcp_watch_manager_destruct(&bp->wlm);
  delete_ivector(&bp->clauses_to_repropagate); // BD: fixed memory leak
  delete_ivector(&bp->reason);
  delete_ivector(&bp->propagated);
  scope_holder_destruct(&bp->scope);
  // DESTRUCTED ON DEMAND: gc_info_destruct(&bp->gc_clauses);
}

static
void bool_plugin_new_term_notify(plugin_t* plugin, term_t term, trail_token_t* prop) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  if (ctx_trace_enabled(bp->ctx, "mcsat::new_term")) {
    ctx_trace_printf(bp->ctx, "bool_plugin_new_term_notify: ");
    ctx_trace_term(bp->ctx, term);
  }

  // Ignore non-Boolean terms
  if (term_type_kind(bp->ctx->terms, term) != BOOL_TYPE) {
    assert(is_ite_term(bp->ctx->terms, term));
    return;
  }

  // Convert to CNF
  cnf_convert(&bp->cnf, term, &bp->clauses_to_add);

  // Variable to the watch list manager
  assert(variable_db_has_variable(bp->ctx->var_db, term));
  const variable_t term_var = variable_db_get_variable(bp->ctx->var_db, term);
  bcp_watch_manager_new_variable_notify(&bp->wlm, term_var);

  // Registering True and False as terms should not happen.
  assert(term != true_term && term != false_term);
  // Passing a true_term is a bug, but not unsound if we treat it correctly.
  if (term == true_term) {
    prop->add_at_level(prop, term_var, &mcsat_value_true, bp->ctx->trail->decision_level_base);
  }
}

static
void bool_plugin_new_lemma_notify(plugin_t* plugin, ivector_t* lemma, trail_token_t* prop) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;
  (void)prop;

  // Convert to CNF
  uint32_t i = bp->clauses_to_add.size;
  cnf_convert_lemma(&bp->cnf, lemma, &bp->clauses_to_add);

  // Remember the lemma clauses
  for (; i < bp->clauses_to_add.size; ++ i) {
    const clause_ref_t clause_ref = bp->clauses_to_add.data[i];
    assert(clause_db_is_clause(&bp->clause_db, clause_ref, true));
    ivector_push(&bp->lemmas, clause_ref);
  }
}

/** Comparison based on trail */
static
bool bool_plugin_trail_literal_compare(void *data, mcsat_literal_t l1, mcsat_literal_t l2) {
  bool l1_value, l2_value;
  const mcsat_trail_t* trail = data;

  // We compare based literals so that true < undef < false, while sorting
  // literals with the same value based on the trail level

  // Literals with no value
  const bool l1_has_value = literal_has_value(l1, trail);
  const bool l2_has_value = literal_has_value(l2, trail);
  if (!l1_has_value && !l2_has_value) {
    // Both have no value, just order by variable
    return literal_get_variable(l1) < literal_get_variable(l2);
  }

  // At least one has a value
  if (!l1_has_value) {
    l2_value = literal_get_value(l2, trail);
    return !l2_value;
  }
  if (!l2_has_value) {
    l1_value = literal_get_value(l1, trail);
    return l1_value;
  }

  // Both literals have a value

  // True literals go up front
  l1_value = literal_get_value(l1, trail);
  l2_value = literal_get_value(l2, trail);
  if (l1_value && !l2_value) {
    return true;
  }
  if (l2_value && !l1_value) {
    return false;
  }

  // Same value, sort by decreasing level for false literals and by
  // increasing level for true literals
  const uint32_t l1_level = literal_get_level(l1, trail);
  const uint32_t l2_level = literal_get_level(l2, trail);
  if (l1_level != l2_level) {
    if (l1_value) {
      return l1_level < l2_level;
    } else {
      return l1_level > l2_level;
    }
  } else {
    return literal_get_variable(l1) < literal_get_variable(l2);
  }
}

/**
 * Add a new clause, normalize and attach to any internal structures. Returns
 * -1 if the clause does not propagate, otherwise returns the level at which
 * the clause propagates.
 */
static
int bool_plugin_attach_clause(bool_plugin_t* bp, const clause_ref_t c_ref, trail_token_t* prop) {
  int propagation_level;

  // Get the clause
  mcsat_clause_t* c = clause_db_get_clause(&bp->clause_db, c_ref);

  if (ctx_trace_enabled(bp->ctx, "mcsat::bool::attach")) {
    ctx_trace_printf(bp->ctx, "bool_plugin_attach_clause: ");
    clause_db_print_clause(&bp->clause_db, c_ref, ctx_trace_out(bp->ctx));
    ctx_trace_printf(bp->ctx, "\n");
  }

  // Sort the clause based on trail
  int_array_sort2(c->literals, c->size, (void*) bp->ctx->trail, bool_plugin_trail_literal_compare);

  if (ctx_trace_enabled(bp->ctx, "mcsat::bool::attach")) {
    ctx_trace_printf(bp->ctx, "sorted: ");
    clause_db_print_clause(&bp->clause_db, c_ref, ctx_trace_out(bp->ctx));
    ctx_trace_printf(bp->ctx, "\n");
  }

  // Reduce the size of the clause by removing base level false literals.
  // These literals are at the end (see trail_compare in the sort)
  int i = c->size - 1;
  while (i >= 0) {
    if (literal_has_value_at_base(c->literals[i], bp->ctx->trail) && literal_is_false(c->literals[i], bp->ctx->trail)) {
      c->size --;
      i --;
    } else {
      break;
    }
  }

  if (c->size == 0) {
    // Empty clause derived, we have a conflict at base level
    prop->conflict(prop);
    return -1;
  }

  // If the first literal at base, it must be true at base making the clause irrelevant
  if (literal_has_value_at_base(c->literals[0], bp->ctx->trail)) {
    assert(literal_is_true(c->literals[0], bp->ctx->trail));
    return -1;
  }

  // If it propagates, add it to the delayed propagation list (even empty clauses)
  if (c->size == 1) {
    propagation_level = bp->ctx->trail->decision_level_base;
  } else if (literal_is_false(c->literals[1], bp->ctx->trail)) {
    propagation_level = trail_get_level(bp->ctx->trail, literal_get_variable(c->literals[1]));
  } else {
    propagation_level = -1;
  }

  // Attach the two first literals
  // ~c[0], ~c[1], i.e. when c[0] or c[1] become false we do something
  if (c->size == 2) {
    bcp_watch_manager_add_to_watch(&bp->wlm, literal_negate(c->literals[0]), c_ref, true, c->literals[1]);
    bcp_watch_manager_add_to_watch(&bp->wlm, literal_negate(c->literals[1]), c_ref, true, c->literals[0]);
    (*bp->stats.clauses_attached_binary) ++;
  } else if (c->size > 2) {
    bcp_watch_manager_add_to_watch(&bp->wlm, literal_negate(c->literals[0]), c_ref, false, c->literals[1]);
    bcp_watch_manager_add_to_watch(&bp->wlm, literal_negate(c->literals[1]), c_ref, false, c->literals[0]);
    (*bp->stats.clauses_attached) ++;
  }

  if (ctx_trace_enabled(bp->ctx, "mcsat::bool::attach")) {
    ctx_trace_printf(bp->ctx, "propagates at level %d\n", propagation_level);
  }

  // Return the level at which the clause propagates
  return propagation_level;
}

static
void bool_plugin_decay_clause_scores(bool_plugin_t* bp) {
  bp->heuristic_params.clause_score_bump_factor *= (1 / bp->heuristic_params.clause_score_decay_factor);
}

static
void bool_plugin_rescale_clause_scores(bool_plugin_t* bp) {
  for (uint32_t i = 0; i < bp->lemmas.size; ++ i) {
    const clause_ref_t clause = bp->lemmas.data[i];
    mcsat_clause_tag_t* tag = clause_db_get_tag(&bp->clause_db, clause);
    assert(tag->type == CLAUSE_LEMMA);
    tag->score /= bp->heuristic_params.clause_score_limit;
  }

  bp->heuristic_params.clause_score_bump_factor /= bp->heuristic_params.clause_score_limit;
}

static
void bool_plugin_bump_clause(bool_plugin_t* bp, const mcsat_clause_t* clause) {
  mcsat_clause_tag_t* tag = clause_get_tag(clause);
  if (tag->type == CLAUSE_LEMMA) {
    // Bump
    tag->score += bp->heuristic_params.clause_score_bump_factor;
    // Used in conflict analysis: protect from the next GC round(s)
    tag->used = clause_used_init(clause->size);
    // If over the limit, normalize
    if (tag->score > bp->heuristic_params.clause_score_limit) {
      bool_plugin_rescale_clause_scores(bp);
    }
  }
}

static inline
void bool_plugin_report_conflict(bool_plugin_t* bp, trail_token_t* prop, clause_ref_t c) {
  // Bump the conflict clause
  const mcsat_tagged_clause_t* clause = clause_db_get_tagged_clause(&bp->clause_db, c);
  if (clause->tag.type == CLAUSE_LEMMA) {
    bool_plugin_bump_clause(bp, &clause->clause);
  }

  prop->conflict(prop);
  bp->conflict = c;

  (*bp->stats.conflicts) ++;
}

static inline
void bool_plugin_set_reason_ref(bool_plugin_t* bp, variable_t x, clause_ref_t reason_ref) {
  assert(x < bp->reason.size);
  assert(variable_db_is_variable(bp->ctx->var_db, x, true));
  assert(reason_ref == clause_ref_null || clause_db_is_clause(&bp->clause_db, reason_ref, true));

  bp->reason.data[x] = reason_ref;
}

/**
 * Propagate the literal and remember any needed information.
 */
static inline
void bool_plugin_propagate_literal(bool_plugin_t* bp, mcsat_literal_t l, trail_token_t* prop, clause_ref_t cref) {
  assert(cref != clause_ref_null);
  assert(!literal_has_value(l, bp->ctx->trail));

  (*bp->stats.propagations) ++;

  literal_set_value(l, prop);
  ivector_push(&bp->propagated, literal_get_variable(l));

  const variable_t x = literal_get_variable(l);
  while (x >= bp->reason.size) {
    ivector_push(&bp->reason, clause_ref_null);
  }
  assert(bp->reason.data[x] == clause_ref_null);
  bool_plugin_set_reason_ref(bp, x, cref);
}

/**
 * Get the reason of why x is set to this value.
 */
static inline
clause_ref_t bool_plugin_get_reason_ref(bool_plugin_t* bp, variable_t x) {
  assert(x < bp->reason.size);
  assert(variable_db_is_variable(bp->ctx->var_db, x, true));

  const clause_ref_t reason_ref = bp->reason.data[x];
  assert(clause_db_is_clause(&bp->clause_db, reason_ref, true));

  return reason_ref;
}

/**
 * Get the reason of why x is set to this value.
 */
static inline
const mcsat_clause_t* bool_plugin_get_reason(bool_plugin_t* bp, variable_t x) {
  return clause_db_get_clause(&bp->clause_db, bool_plugin_get_reason_ref(bp, x));
}

/**
 * Add any new clauses that were added in the meantime.
 */
static
void bool_plugin_add_new_clauses(bool_plugin_t* bp, trail_token_t* prop) {
  const mcsat_trail_t* trail = bp->ctx->trail;

  // Attach all the clauses
  for (uint32_t i = 0; i < bp->clauses_to_add.size; ++ i) {
    // Get the clause and attach it
    const clause_ref_t c_ref = bp->clauses_to_add.data[i];
    const int propagation_level = bool_plugin_attach_clause(bp, c_ref, prop);

    if (propagation_level >= 0) {
      const mcsat_clause_t* c = clause_db_get_clause(&bp->clause_db, c_ref);
      const mcsat_literal_t l = c->literals[0];
      // When the bool plugin adds a new clause that has a true literal, the bool plugin shall not assign a value to
      // a literal of that clause during the addition of that clause.
      // The attach sort puts the true literals first. Thus, the first literal is true when the clause has a true
      // literal.
      // If every literal of a new clause is false when the bool plugin adds that clause, then the bool plugin shall
      // not assign a value to a literal of that clause during the addition of that clause.
      // The attach sort puts the false literals last. Thus, all literals are false when the first literal is false.
      if (!literal_has_value(l, trail)) {
        assert(propagation_level <= trail->decision_level);
        bool_plugin_propagate_literal(bp, l, prop, c_ref);
      }
      // A backjump can remove the value of the literal of a one-literal clause. Keep the clause for the re-check.
      if (c->size == 1 && literal_get_level(l, trail) > trail->decision_level_base) {
        clause_db_get_tag(&bp->clause_db, c_ref)->level = trail->decision_level_base;
        ivector_push(&bp->clauses_to_repropagate, c_ref);
      }
    }
  }

  // Done with the clause, reset
  ivector_reset(&bp->clauses_to_add);
}

/**
 * Re-check the clauses in clauses_to_repropagate after a backjump.
 */
static
void bool_plugin_repropagate(bool_plugin_t* bp, trail_token_t* prop) {
  const mcsat_trail_t* trail = bp->ctx->trail;
  ivector_t* clauses = &bp->clauses_to_repropagate;
  uint32_t i, keep;

  assert(trail_is_consistent(trail));

  for (i = 0, keep = 0; i < clauses->size; ++ i) {
    const clause_ref_t c_ref = clauses->data[i];
    const mcsat_clause_t* c = clause_db_get_clause(&bp->clause_db, c_ref);
    const mcsat_literal_t l = c->literals[0];
    const uint32_t clause_level = clause_db_get_tag(&bp->clause_db, c_ref)->level;
    assert(c->size == 1);
    assert(clause_level <= trail->decision_level_base);

    if (!literal_has_value(l, trail)) {
      // While the literal of a one-literal clause is not false and that clause is not stale, when a backjump
      // removes the value of that literal, the bool plugin shall make that literal true at the current decision
      // level before the next decision.
      bool_plugin_propagate_literal(bp, l, prop, c_ref);
      if (trail->decision_level > clause_level) {
        clauses->data[keep ++] = c_ref;
      }
    } else if (literal_is_false(l, trail)) {
      // While a one-literal clause is not stale, if the literal of that clause becomes false after a backjump
      // removed its value and before the bool plugin made it true, then the bool plugin shall report a conflict
      // on that clause before the next decision.
      bool_plugin_report_conflict(bp, prop, c_ref);
      break;
    } else if (literal_get_level(l, trail) > clause_level) {
      clauses->data[keep ++] = c_ref;
    }
  }

  // A conflict stops the loop. Keep the conflict clause and each clause after it for the next re-check.
  bp->repropagate = i < clauses->size;
  for (; i < clauses->size; ++ i) {
    clauses->data[keep ++] = clauses->data[i];
  }
  ivector_shrink(clauses, keep);
}

/**
 * Propagates the trail with BCP. When done, either the trail is fully
 * propagated, or the trail is in an inconsistent state.
 */
static
void bool_plugin_propagate(plugin_t* plugin, trail_token_t* prop) {
  bool_plugin_t* bp = (bool_plugin_t*)plugin;
  const mcsat_trail_t* trail = bp->ctx->trail;

  // Add any new clauses
  bool_plugin_add_new_clauses(bp, prop);

  if (bp->repropagate && trail_is_consistent(trail)) {
    bool_plugin_repropagate(bp, prop);
  }

  if (ctx_trace_enabled(bp->ctx, "bool::propagate")) {
    ctx_trace_printf(bp->ctx, "trail:\n");
    trail_print(bp->ctx->trail, bp->ctx->tracer->file);
  }

  // Propagate
  for(; trail_is_consistent(trail) && bp->trail_i < trail_size(trail); ++ bp->trail_i) {

    // Current trail element
    const variable_t var = trail_at(bp->ctx->trail, bp->trail_i);;

    // Only for Boolean variables
    if (!variable_db_is_boolean(bp->ctx->var_db, var)) {
      continue;
    }

    assert(trail_has_value(trail, var));
    const bool var_value = trail_get_value(trail, var)->b;

    if (ctx_trace_enabled(bp->ctx, "bool::propagate")) {
      ctx_trace_printf(bp->ctx, "checking propagation due to ");
      variable_db_print_variable(bp->ctx->var_db, var, bp->ctx->tracer->file);
      ctx_trace_printf(bp->ctx, "\n");
    }

    // The literal we're propagating
    const mcsat_literal_t var_lit = literal_construct(var, !var_value);
    const mcsat_literal_t var_lit_neg = literal_negate(var_lit);

    // Get the watch-list
    bcp_remove_iterator_t it;
    bcp_remove_iterator_construct(&it, &bp->wlm, var_lit);

    while (trail_is_consistent(trail) && !bcp_remove_iterator_done(&it)) {
      bcp_watcher_t* it_w = bcp_remove_iterator_get_watcher(&it);

      // Check the blocker
      if(literal_is_true(it_w->blocker, trail)) {
        bcp_remove_iterator_next_and_keep(&it);
        continue;
      }

      // The binary clause case
      if (it_w->is_binary) {
        // Check the blocker, the blocker is the other literal by construction
        if (literal_is_false(it_w->blocker, trail)) {
          bool_plugin_report_conflict(bp, prop, it_w->cref);
        } else {
          bool_plugin_propagate_literal(bp, it_w->blocker, prop, it_w->cref);
        }
        bcp_remove_iterator_next_and_keep(&it);
        continue;
      }

      // Get the clause
      mcsat_clause_t* clause = clause_db_get_clause(&bp->clause_db, it_w->cref);

      if (ctx_trace_enabled(bp->ctx, "bool::propagate")) {
        ctx_trace_printf(bp->ctx, "bool propagate on: %d ", it_w->cref);
        clause_print(clause, bp->ctx->var_db, bp->ctx->tracer->file);
        ctx_trace_printf(bp->ctx, "\n");
      }

      // Put the literal to [1] so that [0] is the propagation one
      if (clause->literals[0] == var_lit_neg) {
        clause_swap_literals(clause, 0, 1);
      }
      assert(literal_get_variable(clause->literals[1]) == var);

      // If [0] is true, the clause is already satisfied
      if (literal_is_true(clause->literals[0], trail)) {
        it_w->blocker = clause->literals[0];
        bcp_remove_iterator_next_and_keep(&it);

        if (ctx_trace_enabled(bp->ctx, "bool::propagate")) {
          ctx_trace_printf(bp->ctx, "clause true due to blocker\n");
        }
        continue;
      }

      // Find a new watch
      bool watch_found = false;
      for (uint32_t k = 2; k < clause->size; ++ k) {
        if (!literal_is_false(clause->literals[k], trail)) {
          // Put it in place and add to watch list if not true at base level
          clause_swap_literals(clause, 1, k);
          const mcsat_literal_t lit = clause->literals[1];
          const mcsat_literal_t lit_neg = literal_negate(lit);
          bcp_watch_manager_add_to_watch(&bp->wlm, lit_neg, it_w->cref, false, clause->literals[0]);
          // Found the watch, done
          watch_found = true;
          break;
        } else {
          // Literal is false, see if at level 0, to push to back
          // TODO: We can check == clause level, but it's not clear
          // this optimization has any merit
          if (literal_get_level(clause->literals[k], trail) == 0) {
            clause->size --;
            clause_swap_literals(clause, k, clause->size);
            -- k;
          }
        }
      }

      if (!watch_found) {
        if (ctx_trace_enabled(bp->ctx, "bool::propagate")) {
          ctx_trace_printf(bp->ctx, "no watch found\n");
        }
        // No watch, we're ready to propagate
        const mcsat_literal_t lit = clause->literals[0];
        if (literal_has_value(lit, trail)) {
          // We've checked that it's not true, so it must be false
          assert(literal_is_false(lit, trail));
          bool_plugin_report_conflict(bp, prop, it_w->cref);
        } else {
          bool_plugin_propagate_literal(bp, lit, prop, it_w->cref);
        }
        // Keep the watch
        bcp_remove_iterator_next_and_keep(&it);
      } else {
        if (ctx_trace_enabled(bp->ctx, "bool::propagate")) {
          ctx_trace_printf(bp->ctx, "new watch found: %d ", it_w->cref);
          clause_print(clause, bp->ctx->var_db, bp->ctx->tracer->file);
          ctx_trace_printf(bp->ctx, "\n");
        }
        bcp_remove_iterator_next_and_remove(&it);
      }
    }

    // Done, destruct the iterator
    bcp_remove_iterator_destruct(&it);
  }
}

static
void bool_plugin_decide(plugin_t* plugin, variable_t x, trail_token_t* decide, bool must) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;
  (void)must;
  mcsat_literal_t literal;
  (void) must;

  assert(!trail_has_value(bp->ctx->trail, x));

  if (trail_has_cached_value(bp->ctx->trail, x)) {
    // Use the cached value if exists
    literal = literal_construct(x, !trail_get_cached_value(bp->ctx->trail, x)->b);
  } else {
    // Go negative
    literal = literal_construct(x, true);
  }

  literal_set_value(literal, decide);
}

static
void bool_plugin_get_conflict(plugin_t* plugin, ivector_t* conflict) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  assert(bp->conflict != clause_ref_null);

  // Get the clause in conflict
  const mcsat_clause_t* conflict_clause = clause_db_get_clause(&bp->clause_db, bp->conflict);

  // Add the negated literals to the conflict
  // (or l1 ... ln) is the same as
  // (and ~l1 ... ~ln) => false
  for (uint32_t i = 0; i < conflict_clause->size; ++ i) {
    const mcsat_literal_t l_i = conflict_clause->literals[i];
    const variable_t var_i = literal_get_variable(l_i);
    term_t term_i = variable_db_get_term(bp->ctx->var_db, var_i);
    if (literal_is_negated(l_i)) {
      term_i = opposite_term(term_i);
    }
    ivector_push(conflict, opposite_term(term_i));
  }
}

static
term_t bool_plugin_explain_propagation(plugin_t* plugin, variable_t var, ivector_t* reasons) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  // Add the other literals from the clause as explanations
  assert(trail_has_value(bp->ctx->trail, var));
  const bool var_value = trail_get_value(bp->ctx->trail, var)->b;
  const mcsat_clause_t* clause = bool_plugin_get_reason(bp, var);
  assert(clause->size == 2 || literal_get_variable(clause->literals[0]) == var);
  // Start from 0 to cover the binary clause case
  for (uint32_t i = 0; i < clause->size; ++ i) {
    mcsat_literal_t l_i = clause->literals[i];
    variable_t x_i = literal_get_variable(l_i);
    if (x_i == var) {
      continue;
    }

    term_t t_i = variable_db_get_term(bp->ctx->var_db, x_i);
    if (literal_is_negated(l_i)) {
      t_i = opposite_term(t_i);
    }
    ivector_push(reasons, opposite_term(t_i));

    // Bump the reason variable -- give more weightage to boolean reasons
    bp->ctx->bump_variable_n(bp->ctx, x_i,
			     bp->heuristic_params.bool_var_bump_factor);
  }

  // Bump the clause as useful
  bool_plugin_bump_clause(bp, clause);

  return bool2term(var_value);
}

static
bool bool_plugin_explain_evaluation(plugin_t* plugin, term_t t, int_mset_t* vars, const mcsat_value_t* value) {

  bool_plugin_t* bp = (bool_plugin_t*) plugin;
  const variable_db_t* var_db = bp->ctx->var_db;
  const mcsat_trail_t* trail = bp->ctx->trail;

  const term_t t_unsigned = unsigned_term(t);
  const variable_t t_var = variable_db_get_variable_if_exists(var_db, t_unsigned);
  // While a Boolean equality has no value on the trail and both of its arguments have a value on the trail,
  // when the MCSAT evaluator asks the bool plugin whether a literal of that equality evaluates to a Boolean
  // value, the bool plugin shall report an answer of yes exactly when the values of the two arguments give
  // that literal that value, and a variable set of exactly the variables of the two arguments.
  if (t_var == variable_null || !trail_has_value(trail, t_var)) {
    // trying one step further to evaluate equality terms
    if (term_kind(bp->ctx->terms, t_unsigned) == EQ_TERM) {
      const composite_term_t* t_desc = eq_term_desc(bp->ctx->terms, t_unsigned);
      const term_t t1 = t_desc->arg[0];
      const term_t t2 = t_desc->arg[1];
      assert(t1 != NULL_TERM);
      assert(t2 != NULL_TERM);
      const variable_t t1_var = variable_db_get_variable_if_exists(var_db, t1);
      const variable_t t2_var = variable_db_get_variable_if_exists(var_db, t2);
      if (t1_var != variable_null && t2_var != variable_null) {
        if (trail_has_value(trail, t1_var) && trail_has_value(trail, t2_var)) {
          int_mset_add(vars, t1_var);
          int_mset_add(vars, t2_var);
          const bool negated = is_neg_term(t);
          const mcsat_value_t* t1_var_value = trail_get_value(trail, t1_var);
          const mcsat_value_t* t2_var_value = trail_get_value(trail, t2_var);
          if (negated) {
            return (t1_var_value->b == t2_var_value->b) != value->b;
          } else {
            return (t1_var_value->b == t2_var_value->b) == value->b;
          }
        }
      }
    }
    if (t_var == variable_null) {
      // couldn't evaluate
      return false;
    }
  }

  int_mset_add(vars, t_var);
  if (trail_has_value(trail, t_var)) {
    const bool negated = is_neg_term(t);
    const mcsat_value_t* t_var_value = trail_get_value(trail, t_var);
    if (negated) {
      return t_var_value->b != value->b;
    } else {
      return t_var_value->b == value->b;
    }
  }

  return false;
}

static
void bool_plugin_push(plugin_t* plugin) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  bp->propagated_size = bp->propagated.size;

  scope_holder_push(&bp->scope,
      &bp->trail_i,
      &bp->propagated_size,
      NULL);
}

static
void bool_plugin_pop(plugin_t* plugin) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  scope_holder_pop(&bp->scope,
      &bp->trail_i,
      &bp->propagated_size,
      NULL);

  bp->repropagate = bp->clauses_to_repropagate.size > 0;

  assert(bp->propagated.size >= bp->propagated_size);
  while (bp->propagated.size > bp->propagated_size) {
    const variable_t propagated_var = ivector_pop2(&bp->propagated);
    bool_plugin_set_reason_ref(bp, propagated_var, clause_ref_null);
  }
}

/**
 * Comparison based on clause value. Better go front.
 */
static
bool bool_plugin_clause_compare_for_removal(void *data, clause_ref_t c1, clause_ref_t c2) {

  const clause_db_t* clause_db = data;
  const mcsat_clause_tag_t* c1_tag = clause_db_get_tag(clause_db, c1);
  const mcsat_clause_tag_t* c2_tag = clause_db_get_tag(clause_db, c2);

  assert(c1_tag->type == CLAUSE_LEMMA);
  assert(c2_tag->type == CLAUSE_LEMMA);

  return c1_tag->score > c2_tag->score;
}

/**
 * True if the clause is binary with a satisfied literal. GC runs at base
 * level, so such a clause is permanently satisfied and not worth keeping
 * (unless it is the reason of a propagation). Binary clauses only: they
 * are the ones given extra retention (cf. clause_used_init), and the
 * check is two literal lookups instead of a full clause scan.
 */
static inline
bool bool_plugin_binary_clause_is_true(const mcsat_clause_t* c, const mcsat_trail_t* trail) {
  return c->size == 2 &&
    (literal_is_true(c->literals[0], trail) ||
     literal_is_true(c->literals[1], trail));
}

static
void bool_plugin_gc_mark(plugin_t* plugin, gc_info_t* gc_vars) {

  bool_plugin_t* bp = (bool_plugin_t*) plugin;
  clause_db_t* db = &bp->clause_db;
  const mcsat_trail_t* trail = bp->ctx->trail;

  if (gc_vars->level == 0) {
    // Construct the gc info (destructed in collect())
    gc_info_construct(&bp->gc_clauses, clause_ref_null, false);

    // Sort the lemmas based on scores
    int_array_sort2(bp->lemmas.data, bp->lemmas.size, (void*) db, bool_plugin_clause_compare_for_removal);

    // avg activity score
    const float act_threshold = bp->heuristic_params.clause_score_bump_factor / bp->lemmas.size;

    // Mark all the variables in half of lemmas as used
    for (uint32_t i = 0; i < bp->lemmas.size / 2; ++ i) {
      const clause_ref_t clause_ref = bp->lemmas.data[i];
      assert(clause_db_is_clause(db, clause_ref, true));
      const mcsat_clause_tag_t* c_tag = clause_db_get_tag(db, clause_ref);
      if (c_tag->score <= act_threshold) {
        // consider clauses with score higher than the avg activity score
        // since the clauses are sorted according to their scores, we break here
        break;
      }
      // don't keep binary clauses with a satisfied literal
      const mcsat_clause_t* c = clause_db_get_clause(db, clause_ref);
      if (bool_plugin_binary_clause_is_true(c, trail)) {
        continue;
      }
      gc_info_mark(&bp->gc_clauses, clause_ref);
    }

    // We also keep the clauses of any propagated literals
    for (uint32_t i = 0; i < bp->propagated.size; ++ i) {
      const variable_t var = bp->propagated.data[i];
      const clause_ref_t clause_ref = bool_plugin_get_reason_ref(bp, var);
      gc_info_mark(&bp->gc_clauses, clause_ref);
    }

    // Keep clauses recently created or resolved in conflict analysis
    // (cf. smt_core). The protection decays only on reduce GCs (the ones
    // this plugin scheduled), not on GCs triggered for other reasons.
    // Binary clauses start higher, so they get an extra reduce round.
    for (uint32_t i = 0; i < bp->lemmas.size; ++ i) {
      const clause_ref_t clause_ref = bp->lemmas.data[i];
      assert(clause_db_is_clause(db, clause_ref, true));
      mcsat_clause_tag_t* c_tag = clause_db_get_tag(db, clause_ref);
      if (c_tag->used > 0) {
        if (bp->reduce_requested) {
          c_tag->used --;
        }
        // no protection for binary clauses with a satisfied literal
        const mcsat_clause_t* c = clause_db_get_clause(db, clause_ref);
        if (bool_plugin_binary_clause_is_true(c, trail)) {
          continue;
        }
        gc_info_mark(&bp->gc_clauses, clause_ref);
      }
    }
    bp->reduce_requested = false;
  }

  // Mark all the CNF definitions
  cnf_gc_mark(&bp->cnf, &bp->gc_clauses, gc_vars);

  // Mark all variables through the clause database
  clause_db_gc_mark(db, &bp->gc_clauses, gc_vars);
}

static
void bool_plugin_gc_sweep(plugin_t* plugin, const gc_info_t* gc_vars) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  int_mset_t vars_undefined;

  // Clauses
  int_mset_construct(&vars_undefined, variable_null);
  clause_db_gc_sweep(&bp->clause_db, &bp->gc_clauses, &vars_undefined);
  cnf_gc_sweep(&bp->cnf, &bp->gc_clauses, &vars_undefined);
  int_mset_destruct(&vars_undefined);

  // Vectors of clauses
  gc_info_sweep_ivector(&bp->gc_clauses, &bp->clauses_to_add);
  gc_info_sweep_ivector(&bp->gc_clauses, &bp->clauses);
  gc_info_sweep_ivector(&bp->gc_clauses, &bp->lemmas);
  gc_info_sweep_ivector(&bp->gc_clauses, &bp->clauses_to_repropagate);

  assert(clause_db_is_clause_vector(&bp->clause_db, &bp->clauses_to_add, true));
  assert(clause_db_is_clause_vector(&bp->clause_db, &bp->clauses, true));
  assert(clause_db_is_clause_vector(&bp->clause_db, &bp->lemmas, true));
  assert(clause_db_is_clause_vector(&bp->clause_db, &bp->clauses_to_repropagate, true));

  // Watch manager
  bcp_watch_manager_sweep(&bp->wlm, &bp->gc_clauses, gc_vars);

  // Reasons
  assert(gc_vars->is_id);
  for (uint32_t i = 0; i < bp->propagated.size; ++ i) {

    // The variable itself
    const variable_t var = bp->propagated.data[i];
    assert(bp->reason.data[var] != clause_ref_null);

    // Variable might be gone, just remove the reason
    if (gc_info_get_reloc(gc_vars, var) == variable_null) {
      bool_plugin_set_reason_ref(bp, var, clause_ref_null);
    } else {
      // The clausal reason for var propagation
      const clause_ref_t clause = bp->reason.data[var]; // Getting directly, not a valid reason anymore
      const clause_ref_t clause_reloc = gc_info_get_reloc(&bp->gc_clauses, clause);
      assert(clause_reloc != clause_ref_null);
      bool_plugin_set_reason_ref(bp, var, clause_reloc);
    }
  }

  // Propagated vector
  gc_info_sweep_ivector(gc_vars, &bp->propagated);

  // Destroy the gc info (constructed in mark())
  gc_info_destruct(&bp->gc_clauses);
}

static
void bool_plugin_remove_stale_clauses(bool_plugin_t* bp) {
  uint32_t i, to_keep;
  const clause_db_t* db = &bp->clause_db;
  const uint32_t base_level = bp->ctx->trail->decision_level_base;
  for (i = 0, to_keep = 0; i < bp->lemmas.size; ++ i) {
    const clause_ref_t clause_ref = bp->lemmas.data[i];
    assert(clause_db_is_clause(db, clause_ref, true));
    // Keep the lemma if it's at the right level
    if (clause_db_get_tag(db, clause_ref)->level <= base_level) {
      bp->lemmas.data[to_keep++] = clause_ref;
    }
  }
  ivector_shrink(&bp->lemmas, to_keep);

  // While a one-literal clause is stale, the bool plugin shall not use that clause to assign a value to the
  // literal of that clause.
  // A one-literal clause becomes stale when a user pop sets the base level less than the clause level.
  for (i = 0, to_keep = 0; i < bp->clauses_to_repropagate.size; ++ i) {
    const clause_ref_t clause_ref = bp->clauses_to_repropagate.data[i];
    if (clause_db_get_tag(db, clause_ref)->level <= base_level) {
      bp->clauses_to_repropagate.data[to_keep++] = clause_ref;
    }
  }
  ivector_shrink(&bp->clauses_to_repropagate, to_keep);
}

static
void bool_plugin_event_notify(plugin_t* plugin, plugin_notify_kind_t kind) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;

  switch (kind) {
  case MCSAT_SOLVER_START:
    // Re-initialize the reduce schedule for this search. bp->conflicts is
    // cumulative (it tracks the core solver's conflict count), so anchor the
    // first threshold at the current conflict count + the initial offset
    // (cf. CaDiCaL's lim.reduce = conflicts + reduceinit).
    bp->reduce_threshold = bp->conflicts + bp->heuristic_params.reduce_init_threshold;
    break;
  case MCSAT_SOLVER_RESTART:
    // Nothing to do: the reduce schedule is driven by MCSAT_SOLVER_CONFLICT
    break;
  case MCSAT_SOLVER_CONFLICT:
    // Count conflicts and decay the scores each conflict
    bp->conflicts ++;
    bool_plugin_decay_clause_scores(bp);
    // Reduce the lemma database on a conflict-based schedule (cf. smt_core):
    // when the conflict count reaches the threshold, request a GC and set the
    // next threshold to conflicts + reduce_interval * sqrt(conflicts). The
    // solver runs the GC at base level, right after the next restart (a
    // pending GC forces a full restart, even with partial restarts enabled).
    if (bp->conflicts >= bp->reduce_threshold) {
      bp->ctx->request_gc(bp->ctx);
      bp->reduce_requested = true;
      bp->reduce_threshold = bp->conflicts +
        (uint64_t) (bp->heuristic_params.reduce_interval * sqrt((double) bp->conflicts));
    }
    break;
  case MCSAT_SOLVER_POP:
    // Remove all learnt clauses above base level, regular clauses will be
    // removed through garbage collection
    bool_plugin_remove_stale_clauses(bp);
    break;
  default:
    assert(false);
  }
}

static
void bool_plugin_set_exception_handler(plugin_t* plugin, jmp_buf* handler) {
  bool_plugin_t* bp = (bool_plugin_t*) plugin;
  bp->exception = handler;
}

static
void bool_plugin_decide_assignment(plugin_t* plugin, variable_t x, const mcsat_value_t* value, trail_token_t* decide) {
  (void) plugin;
  // Nothing to do here apart from setting the value
  decide->add(decide, x, value);
}


plugin_t* bool_plugin_allocator(void) {
  bool_plugin_t* plugin = safe_malloc(sizeof(bool_plugin_t));
  plugin_construct((plugin_t*) plugin);
  plugin->plugin_interface.construct             = bool_plugin_construct;
  plugin->plugin_interface.destruct              = bool_plugin_destruct;
  plugin->plugin_interface.new_term_notify       = bool_plugin_new_term_notify;
  plugin->plugin_interface.new_lemma_notify      = bool_plugin_new_lemma_notify;
  plugin->plugin_interface.event_notify          = bool_plugin_event_notify;
  plugin->plugin_interface.propagate             = bool_plugin_propagate;
  plugin->plugin_interface.decide                = bool_plugin_decide;
  plugin->plugin_interface.decide_assignment     = bool_plugin_decide_assignment;
  plugin->plugin_interface.get_conflict          = bool_plugin_get_conflict;
  plugin->plugin_interface.explain_propagation   = bool_plugin_explain_propagation;
  plugin->plugin_interface.explain_evaluation    = bool_plugin_explain_evaluation;
  plugin->plugin_interface.push                  = bool_plugin_push;
  plugin->plugin_interface.pop                   = bool_plugin_pop;
  plugin->plugin_interface.gc_mark               = bool_plugin_gc_mark;
  plugin->plugin_interface.gc_sweep              = bool_plugin_gc_sweep;
  plugin->plugin_interface.set_exception_handler = bool_plugin_set_exception_handler;

  return (plugin_t*) plugin;
}
