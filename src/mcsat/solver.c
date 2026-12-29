/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#if defined(CYGWIN) || defined(MINGW)
#ifndef __YICES_DLLSPEC__
#define __YICES_DLLSPEC__ __declspec(dllexport)
#endif
#endif

#include "mcsat/solver.h"

#include "context/context.h"
#include "model/models.h"
#include "model/concrete_values.h"
#include "model/model_queries.h"
#include "io/concrete_value_printer.h"

#include "mcsat/variable_db.h"
#include "mcsat/variable_queue.h"
#include "mcsat/trail.h"
#include "mcsat/conflict.h"
#include "mcsat/plugin.h"
#include "mcsat/tracing.h"

#include "mcsat/eq/equality_sensitivity.h"

#include "utils/int_queues.h"
#include "utils/int_hash_sets.h"

#include "mcsat/bool/bool_plugin.h"
#include "mcsat/ite/ite_plugin.h"
#include "mcsat/uf/uf_plugin.h"
#include "mcsat/bv/bv_plugin.h"
#include "mcsat/ff/ff_plugin.h"
#include "mcsat/na/na_plugin.h"

#include "mcsat/preprocessor.h"

#include "mcsat/l2o/l2o.h"

#include "mcsat/utils/statistics.h"

#include "terms/term_substitution.h"

#include "utils/dprng.h"
#include "io/model_printer.h"

#include "yices.h"
#include "api/yices_api_lock_free.h"
#include "api/yices_error_report.h"
#include <inttypes.h>
#include <math.h>

/**
 * Notification of new variables for the main solver.
 */
typedef struct {
  /** The interface, must be the first entry. */
  variable_db_new_variable_notify_t notify_interface;
  /** The solver */
  mcsat_solver_t* mcsat;
} solver_new_variable_notify_t;

/**
 * Context of each plugin encapsulates its essential information, including
 * the solver itself, its index in the solver and its name (for debugging
 * purposes).
 */
typedef struct mcsat_plugin_context_s {
  /** The regular plugin context */
  plugin_context_t ctx;
  /** The solver reference */
  mcsat_solver_t* mcsat;
  /** The name of the plugin */
  const char* plugin_name;
} mcsat_plugin_context_t;

/**
 * The token is passed to plugins for trail operations (propagation and
 * decisions) and encapsulates additional information for debugging purposes.
 */
typedef struct {
  /** The token interface */
  trail_token_t token_interface;
  /** Link to the context */
  mcsat_plugin_context_t* ctx;
  /** If this is a decision token, this is the suggested variable to decide */
  variable_t x;
  /** How many times has the token been used */
  uint32_t used;
} plugin_trail_token_t;

/** Type of lemma weight for adding to restart counter */
typedef enum {
  /** Just add 1 */
  LEMMA_WEIGHT_UNIT,
  /** Add the size of the lemma */
  LEMMA_WEIGHT_SIZE,
  /** Add the glue of the lemma */
  LEMMA_WEIGHT_GLUE,
} lemma_weight_type_t;

#define MCSAT_MAX_PLUGINS 10

typedef struct {
  /** The interface, must be the first entry. */
  mcsat_evaluator_interface_t evaluator_interface;
  /** The solver */
  mcsat_solver_t* solver;
} mcsat_evaluator_t;

static void mcsat_process_registration_queue(mcsat_solver_t* mcsat);

struct mcsat_solver_s {

  /** Context of the solver */
  const context_t* ctx;

  /** Flag to stop the search */
  bool stop_search;

  /** Exception handler */
  jmp_buf* exception;

  /** Term manager for everyone to use */
  term_manager_t tm;

  /** Input types are from this table */
  type_table_t* types;

  /** Input terms are from this table */
  term_table_t* terms;

  /** Size of the input table at entry to solve() */
  uint32_t terms_size_on_solver_entry;

  /** The status (real status is in trail, this is for context integration) */
  smt_status_t status;

  /** Number of inconsistent push calls */
  uint32_t inconsistent_push_calls;

  /** True if mcsat_clear must pop the last pushed scope (see mcsat_pop_at_clear) */
  bool pop_at_clear;

  /** Notifications for new variables */
  solver_new_variable_notify_t var_db_notify;

  /** Variable database */
  variable_db_t* var_db;

  /** List of assertions (positive variables) asserted to true. */
  ivector_t assertion_vars;

  /**
   * List of assertions (terms) as sent to the solver through the API. These
   * terms have not been pre-processed.
   */
  ivector_t assertion_terms_original;

  /** Temp assertion vector while preprocessing */
  ivector_t assertions_tmp;

  /** Equality-sensitive type classifier. */
  equality_sensitivity_t eqsens;

  /** The trail */
  mcsat_trail_t* trail;

  /** Mark when adding an assertion */
  bool registration_is_assertion;

  /** Queue for registering new variables */
  int_queue_t registration_queue;

  /** True while draining the registration queue. */
  bool registration_queue_processing;

  /** Has a term been registered already */
  int_hset_t registration_cache;

  /** Array of individual plugins, and the additional info */
  struct {
    plugin_t* plugin;
    mcsat_plugin_context_t* plugin_ctx;
    char* plugin_name;
  } plugins[MCSAT_MAX_PLUGINS];

  /** The evaluator */
  mcsat_evaluator_t evaluator;

  /** The preprocessor */
  preprocessor_t preprocessor;

  /** L2O operator */
  l2o_t l2o;

  /**
   * Array of owners for each term kind. If there are more than one, they
   * continue at indices mod NUM_TERM_KINDS.
   */
  uint32_t kind_owners[NUM_TERM_KINDS * MCSAT_MAX_PLUGINS];

  /**
   * Which of the kinds are 'internal': not for external use.
   */
  int_hset_t internal_kinds;

  /**
   * Array of owners for each type. If there are more than one, they
   * continue at indices mod NUM_TYPE_KINDS.
   */
  uint32_t type_owners[NUM_TYPE_KINDS * MCSAT_MAX_PLUGINS];

  /**
   * Array of decision makers for each type. There can be only one.
   */
  uint32_t decision_makers[NUM_TYPE_KINDS];

  /** Plugin the reported a conflict */
  mcsat_plugin_context_t* plugin_in_conflict;

  /** Variable that is in conflict (if found during assumption decisions) */
  variable_t variable_in_conflict;

  /** Lemmas reported by plugins  */
  ivector_t plugin_lemmas;

  /** Lemmas defining a variable. Will be re-asserted on pop if the variable is still there */
  ivector_t plugin_definition_lemmas;

  /** Variables of definition lemmas (as terms) */
  ivector_t plugin_definition_vars;

  /** Last processed definition lemma */
  uint32_t plugin_definition_lemmas_i;

  /** Number of plugins */
  uint32_t plugins_count;

  /** Variable to decide on first */
  ivector_t top_decision_vars;

  /** Variables hinted by the plugins to decide next */
  int_queue_t hinted_decision_vars;

  /** The queue for variable decisions */
  var_queue_t var_queue;

  /**
   * All pending requests. Note: gc_calls can stay set while
   * pending_requests is false — a GC is deferred until right after a full
   * restart, and the next restart request triggers its processing.
   */
  struct {
    bool restart;
    bool gc_calls;
    bool recache;
  } pending_requests_all;

  /** Any pending requests */
  bool pending_requests;

  /** Assumption variables */
  ivector_t assumption_vars;

  /** Model values for assumption variables, parallel to assumption_vars */
  ivector_t assumption_values;

  /** Index of the assumption to process next */
  uint32_t assumption_i;

  /** Level at which last assumption has been decided (-1 if not yet) */
  int32_t assumptions_decided_level;

  /** Model used for assumptions solving */
  model_t* assumptions_model;

  /**
   * Current sticky interpolant. Always stored in the public/postprocessed
   * world: i.e. any tuple-blasted leaf variables have already been replaced
   * by accessors over the original tuple/function atoms (see
   * preprocessor_unblast_term). Writers MUST go through
   * mcsat_set_interpolant_from_internal (applies unblast) for values
   * produced by conflict analysis, or assign directly when the value is
   * already in the public world (constants such as false_term, or values
   * already retrieved via mcsat_get_unsat_model_interpolant). The getter
   * is a plain field read.
   */
  term_t interpolant;

  /** Statistics */
  statistics_t stats;

  struct {
    // Assertions added
    statistic_int_t* assertions;
    // Lemmas added
    statistic_int_t* lemmas;
    // Decisions performed
    statistic_int_t* decisions;
    // Restarts performed
    statistic_int_t* restarts;
    // Partial restarts performed
    statistic_int_t* partial_restarts;
    // Conflicts handled
    statistic_int_t* conflicts;
    // Average conflict size
    statistic_avg_t* avg_conflict_size;
    // GC calls
    statistic_int_t* gc_calls;
    // Recache calls
    statistic_int_t* recaches;
    // Backjump-learn resolutions
    statistic_int_t* backjump_learn;
    // Backjump-decide resolutions
    statistic_int_t* backjump_decide;
  } solver_stats;

  struct {
    // Restart interval (used as multiplier in luby sequence)
    uint32_t restart_interval;
    // Type of weight to use for restart counter
    lemma_weight_type_t lemma_restart_weight_type;
    // recache interval
    uint32_t recache_interval;
    // wait some time until the first l2o operation
    uint32_t recache_initial_delay;
    // Random decision frequency
    double random_decision_freq;
    // Random decision seed
    double random_decision_seed;
  } heuristic_params;

  /** Scope holder for backtracking int variables */
  scope_holder_t scope;

  /** IDs of various plugins, if added */
  uint32_t bool_plugin_id;
  uint32_t uf_plugin_id;
  uint32_t ite_plugin_id;
  uint32_t na_plugin_id;
  uint32_t bv_plugin_id;
  uint32_t ff_plugin_id;
};

static
bool mcsat_is_consistent(mcsat_solver_t* mcsat) {
  return trail_is_consistent(mcsat->trail) && mcsat->variable_in_conflict == variable_null;
}

static
void mcsat_add_lemma(mcsat_solver_t* mcsat, ivector_t* lemma, term_t decision_bound);

static
bool mcsat_flatten_model_value(mcsat_solver_t* mcsat, value_table_t* vtbl, type_t tau, value_t value, ivector_t* out);

static
void mcsat_value_construct_from_typed_model_value(mcsat_value_t* mcsat_value, value_table_t* vtbl,
                                                  type_table_t* types, type_t tau, value_t value);

static
void propagation_check(const ivector_t* reasons, term_t x, term_t subst);

static
void mcsat_stats_init(mcsat_solver_t* mcsat) {
  mcsat->solver_stats.assertions = statistics_new_int(&mcsat->stats, "mcsat::assertions");
  mcsat->solver_stats.conflicts = statistics_new_int(&mcsat->stats, "mcsat::conflicts");
  mcsat->solver_stats.avg_conflict_size = statistics_new_avg(&mcsat->stats, "mcsat::avg_conflict_size");
  mcsat->solver_stats.decisions = statistics_new_int(&mcsat->stats, "mcsat::decisions");
  mcsat->solver_stats.gc_calls = statistics_new_int(&mcsat->stats, "mcsat::gc_calls");
  mcsat->solver_stats.lemmas = statistics_new_int(&mcsat->stats, "mcsat::lemmas");
  mcsat->solver_stats.restarts = statistics_new_int(&mcsat->stats, "mcsat::restarts");
  mcsat->solver_stats.partial_restarts = statistics_new_int(&mcsat->stats, "mcsat::partial_restarts");
  mcsat->solver_stats.recaches = statistics_new_int(&mcsat->stats, "mcsat::recaches");
  mcsat->solver_stats.backjump_learn = statistics_new_int(&mcsat->stats, "mcsat::backjump_learn");
  mcsat->solver_stats.backjump_decide = statistics_new_int(&mcsat->stats, "mcsat::backjump_decide");
}

static
void mcsat_heuristics_init(mcsat_solver_t* mcsat, const param_t *params) {
  mcsat->heuristic_params.restart_interval = 10;
  mcsat->heuristic_params.lemma_restart_weight_type = LEMMA_WEIGHT_SIZE;
  mcsat->heuristic_params.recache_interval = mcsat->ctx->mcsat_options.l2o ? 50 : 300;
  mcsat->heuristic_params.recache_initial_delay = mcsat->ctx->mcsat_options.l2o ? 50 : 300;
  // Use params for random decision parameters
  mcsat->heuristic_params.random_decision_freq = params->randomness;
  mcsat->heuristic_params.random_decision_seed = params->random_seed;
}

static
bool mcsat_evaluates_at(const mcsat_evaluator_interface_t* self, term_t t, int_mset_t* vars, const mcsat_value_t* value) {

  const mcsat_solver_t* mcsat = ((const mcsat_evaluator_t*) self)->solver;
  assert(value != NULL);

  if (trace_enabled(mcsat->ctx->trace, "mcsat::resolve")) {
    FILE* out = trace_out(mcsat->ctx->trace);
    fprintf(out, "explaining eval of: ");
    term_print_to_file(out, mcsat->terms, t);
    fprintf(out, " -> ");
    mcsat_value_print(value, out);
    fprintf(out, "\n");
  }

  bool evaluates = false;
  plugin_t* plugin;

  const term_kind_t kind = term_kind(mcsat->terms, t);
  bool is_equality = false;
  switch (kind) {
  case EQ_TERM:
  case BV_EQ_ATOM:
  case ARITH_BINEQ_ATOM:
  case ARITH_FF_BINEQ_ATOM:
    is_equality = true;
    break;
  default:
    // Nothing
    break;
  }

  if (!is_equality) {
    for (uint32_t i = kind; mcsat->kind_owners[i] != MCSAT_MAX_PLUGINS; i += NUM_TERM_KINDS) {
      int_mset_clear(vars);
      plugin = mcsat->plugins[mcsat->kind_owners[i]].plugin;
      if (plugin->explain_evaluation) {
        if (trace_enabled(mcsat->ctx->trace, "mcsat::resolve")) {
          FILE* out = trace_out(mcsat->ctx->trace);
          fprintf(out, "explaining eval with: %s\n", mcsat->plugins[mcsat->kind_owners[i]].plugin_name);
        }
        evaluates = plugin->explain_evaluation(plugin, t, vars, value);
        if (evaluates) {
          return true;
        }
      }
    }
  } else {
    const composite_term_t* eq_desc = composite_term_desc(mcsat->terms, t);
    const type_kind_t type_kind = term_type_kind(mcsat->terms, eq_desc->arg[0]);
    for (uint32_t i = type_kind; mcsat->type_owners[i] != MCSAT_MAX_PLUGINS; i += NUM_TERM_KINDS) {
      int_mset_clear(vars);
      plugin = mcsat->plugins[mcsat->type_owners[i]].plugin;
      if (plugin->explain_evaluation) {
        if (trace_enabled(mcsat->ctx->trace, "mcsat::resolve")) {
          FILE* out = trace_out(mcsat->ctx->trace);
          fprintf(out, "explaining eval with: %s\n", mcsat->plugins[mcsat->type_owners[i]].plugin_name);
        }
        evaluates = plugin->explain_evaluation(plugin, t, vars, value);
        if (evaluates) {
          return true;
        }
      }
    }
  }

  if (!evaluates) {
    // Maybe the term itself evaluates
    term_t t_unsigned = unsigned_term(t);
    variable_t t_var = variable_db_get_variable_if_exists(mcsat->var_db, t_unsigned);
    if (t_var != variable_null) {
      if (trail_has_value(mcsat->trail, t_var)) {
        const mcsat_value_t* t_var_value = trail_get_value(mcsat->trail, t_var);
        const bool negated = is_neg_term(t);
        if ((negated && t_var_value->b != value->b)
            || (!negated && t_var_value->b == value->b)) {
          int_mset_clear(vars);
          int_mset_add(vars, t_var);
          return true;
        }
      }
      if (vars->size == 0) {
        int_mset_add(vars, t_var);
      }
    }
  }

  return false;
}

/** Construct the mcsat evaluator */
static inline
void mcsat_evaluator_construct(mcsat_evaluator_t* evaluator, mcsat_solver_t* solver) {
  evaluator->evaluator_interface.evaluates = mcsat_evaluates_at;
  evaluator->solver = solver;
}

static inline
mcsat_evaluator_interface_t* mcsat_evaluator_get(mcsat_solver_t* solver)
{
  return &solver->evaluator.evaluator_interface;
}

/** Callback on propagations */
static
bool trail_token_add(trail_token_t* token, variable_t x, const mcsat_value_t* value) {
  plugin_trail_token_t* tk = (plugin_trail_token_t*) token;
  mcsat_solver_t* mcsat = tk->ctx->mcsat;
  mcsat_trail_t* trail = mcsat->trail;

  const bool is_decision = tk->x != variable_null;

  if (ctx_trace_enabled(&tk->ctx->ctx, "trail::add")) {
    if (is_decision) {
      ctx_trace_printf(&tk->ctx->ctx, "plugin %s deciding ", tk->ctx->plugin_name);\
    } else {
      ctx_trace_printf(&tk->ctx->ctx, "plugin %s propagating ", tk->ctx->plugin_name);\
    }
    variable_db_print_variable(mcsat->var_db, x, ctx_trace_out(&tk->ctx->ctx));
    ctx_trace_printf(&tk->ctx->ctx, " -> ");
    mcsat_value_print(value, ctx_trace_out(&tk->ctx->ctx));
    ctx_trace_printf(&tk->ctx->ctx, "\n");
  }

  if (trail_has_value(trail, x)) {
    return false;
  }

  tk->used ++;

  if (is_decision) {
    trail_add_decision(trail, x, value, tk->ctx->ctx.plugin_id);
  } else {
    trail_add_propagation(trail, x, value, tk->ctx->ctx.plugin_id, trail->decision_level);
  }

  if (ctx_trace_enabled(&tk->ctx->ctx, "mcsat::propagation::check") && !is_decision) {
    uint32_t plugin_id = tk->ctx->ctx.plugin_id;
    if (plugin_id != mcsat->bool_plugin_id) {
      ivector_t reason;
      init_ivector(&reason, 0);
      plugin_t* plugin = mcsat->plugins[plugin_id].plugin;
      term_t substitution = plugin->explain_propagation(plugin, x, &reason);
      term_t x_term = variable_db_get_term(mcsat->var_db, x);
      propagation_check(&reason, x_term, substitution);
      delete_ivector(&reason);
    }
  }

  return true;
}

/** Callback on propagations at lower levels */
static
bool trail_token_add_at_level(trail_token_t* token, variable_t x, const mcsat_value_t* value, uint32_t level) {
  plugin_trail_token_t* tk = (plugin_trail_token_t*) token;
  mcsat_solver_t* mcsat = tk->ctx->mcsat;
  mcsat_trail_t* trail = mcsat->trail;

  if (ctx_trace_enabled(&tk->ctx->ctx, "trail::add")) {
    ctx_trace_printf(&tk->ctx->ctx, "plugin %s propagating ", tk->ctx->plugin_name);
    variable_db_print_variable(mcsat->var_db, x, ctx_trace_out(&tk->ctx->ctx));
    ctx_trace_printf(&tk->ctx->ctx, " -> ");
    mcsat_value_print(value, ctx_trace_out(&tk->ctx->ctx));
    ctx_trace_printf(&tk->ctx->ctx, "\n");
  }

  // Only for propagations, we can't decide on lower levels
  assert(tk->x == variable_null);

  if (trail_has_value(trail, x)) {
    return false;
  }

  tk->used ++;

  // Check for trail level
  if (level < trail->decision_level_base) {
    level = trail->decision_level_base;
  }

  // Add the propagation
  trail_add_propagation(trail, x, value, tk->ctx->ctx.plugin_id, level);

  return true;
}


static
void trail_token_conflict(trail_token_t* token) {
  plugin_trail_token_t* tk = (plugin_trail_token_t*) token;

  if (ctx_trace_enabled(&tk->ctx->ctx, "trail::conflict")) {
    ctx_trace_printf(&tk->ctx->ctx, "plugin %s reporting a conflict\n", tk->ctx->plugin_name);
  }

  tk->used ++;

  // Remember the plugin that reported the
  tk->ctx->mcsat->plugin_in_conflict = tk->ctx;

  // Set the trail to be inconsistent
  trail_set_inconsistent(tk->ctx->mcsat->trail);
}

static
void trail_token_lemma(trail_token_t* token, term_t lemma) {
  plugin_trail_token_t* tk = (plugin_trail_token_t*) token;

  if (ctx_trace_enabled(&tk->ctx->ctx, "trail::lemma")) {
    ctx_trace_printf(&tk->ctx->ctx, "plugin %s reporting a lemma\n", tk->ctx->plugin_name);
    ctx_trace_term(&tk->ctx->ctx, lemma);
  }

  tk->used ++;

  // Remember the lemma
  ivector_push(&tk->ctx->mcsat->plugin_lemmas, lemma);
}

static
void trail_token_definition_lemma(trail_token_t* token, term_t lemma, term_t t) {
  plugin_trail_token_t* tk = (plugin_trail_token_t*) token;

  if (ctx_trace_enabled(&tk->ctx->ctx, "trail::lemma")) {
    ctx_trace_printf(&tk->ctx->ctx, "plugin %s reporting a definition lemma\n", tk->ctx->plugin_name);
    ctx_trace_term(&tk->ctx->ctx, lemma);
  }

  tk->used ++;

  // Remember the definition
  ivector_push(&tk->ctx->mcsat->plugin_definition_lemmas, lemma);
  ivector_push(&tk->ctx->mcsat->plugin_definition_vars, t);
}

/** Construct the trail token */
static inline
void trail_token_construct(plugin_trail_token_t* token, mcsat_plugin_context_t* ctx, variable_t x) {
  token->token_interface.add = trail_token_add;
  token->token_interface.add_at_level = trail_token_add_at_level;
  token->token_interface.conflict = trail_token_conflict;
  token->token_interface.lemma = trail_token_lemma;
  token->token_interface.definition_lemma = trail_token_definition_lemma;
  token->ctx = ctx;
  token->x = x;
  token->used = 0;
}

static
void mcsat_plugin_term_notification_by_kind(plugin_context_t* self, term_kind_t kind, bool is_internal) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  assert(self->plugin_id != MCSAT_MAX_PLUGINS);

  uint32_t i;
  for (i = kind; mctx->mcsat->kind_owners[i] != MCSAT_MAX_PLUGINS; i += NUM_TERM_KINDS) {}
  mctx->mcsat->kind_owners[i] = self->plugin_id;
  if (is_internal) {
    int_hset_add(&mctx->mcsat->internal_kinds, kind);
  }
}

static
void mcsat_plugin_term_notification_by_type(plugin_context_t* self, type_kind_t kind) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  assert(self->plugin_id != MCSAT_MAX_PLUGINS);

  uint32_t i;
  for (i = kind; mctx->mcsat->type_owners[i] != MCSAT_MAX_PLUGINS; i += NUM_TYPE_KINDS) {}
  mctx->mcsat->type_owners[i] = self->plugin_id;
}

static
void mcsat_request_restart(mcsat_solver_t* mcsat) {
  mcsat->pending_requests = true;
  mcsat->pending_requests_all.restart = true;
}

static
void mcsat_request_gc(mcsat_solver_t* mcsat) {
  mcsat->pending_requests = true;
  mcsat->pending_requests_all.gc_calls = true;
}

static
void mcsat_request_recache(mcsat_solver_t* mcsat) {
  mcsat->pending_requests = true;
  mcsat->pending_requests_all.recache = true;
}

static
void mcsat_plugin_context_restart(plugin_context_t* self) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  mcsat_request_restart(mctx->mcsat);
}

static
void mcsat_plugin_context_gc(plugin_context_t* self) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  mcsat_request_gc(mctx->mcsat);
}

static inline
void mcsat_add_top_decision(mcsat_solver_t* mcsat, variable_t x) {
  for (int i = 0; i < mcsat->top_decision_vars.size; ++i) {
    if (mcsat->top_decision_vars.data[i] == x) {
      return;
    }
  }
  ivector_push(&mcsat->top_decision_vars, x);
}

static inline
void mcsat_add_decision_hint(mcsat_solver_t* mcsat, variable_t x) {
  int_queue_push(&mcsat->hinted_decision_vars, x);
}

static inline
void mcsat_bump_variable(mcsat_solver_t* mcsat, variable_t x, uint32_t factor) {
  var_queue_bump_variable(&mcsat->var_queue, x, factor);
}

static inline
void mcsat_bump_variables_mset(mcsat_solver_t* mcsat, const int_mset_t* vars) {
  for (uint32_t i = 0; i < vars->element_list.size; ++ i) {
    variable_t x = vars->element_list.data[i];
    uint32_t n = int_mset_contains(vars, x);
    mcsat_bump_variable(mcsat, x, n);
  }
}

static
void mcsat_plugin_context_bump_variable(plugin_context_t* self, variable_t x) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  mcsat_bump_variable(mctx->mcsat, x, 1);
}

static
void mcsat_plugin_context_bump_variable_n(plugin_context_t* self, variable_t x, uint32_t n) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  mcsat_bump_variable(mctx->mcsat, x, n);
}

static
int mcsat_plugin_context_cmp_variables(plugin_context_t* self, variable_t x, variable_t y) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  return var_queue_cmp_variables(&mctx->mcsat->var_queue, x, y);
}

static
void mcsat_plugin_context_request_top_decision(plugin_context_t* self, variable_t x) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  mcsat_add_top_decision(mctx->mcsat, x);
}

static
void mcsat_plugin_context_hint_next_decision(plugin_context_t* self, variable_t x) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  mcsat_add_decision_hint(mctx->mcsat, x);
}

/*
 * Provide hint to the trail cache.
 */
static
void mcsat_plugin_context_hint_value(plugin_context_t* self, variable_t x, const mcsat_value_t* val) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  trail_set_cached_value(mctx->mcsat->trail, x, val);
}

static
void mcsat_plugin_context_register_term(plugin_context_t* self, term_t t) {
  mcsat_plugin_context_t* mctx;
  mctx = (mcsat_plugin_context_t*) self;
  t = unsigned_term(t);
#ifndef NDEBUG
  equality_sensitivity_assert_generated_equality_is_sensitive(&mctx->mcsat->eqsens, t);
#endif
  variable_db_get_variable(mctx->mcsat->var_db, t);
  if (!mctx->mcsat->registration_queue_processing) {
    mcsat_process_registration_queue(mctx->mcsat);
  }
}

static
bool mcsat_plugin_context_type_is_equality_sensitive(plugin_context_t* self, type_t tau) {
  mcsat_plugin_context_t* mctx;

  mctx = (mcsat_plugin_context_t*) self;
  return equality_sensitivity_type_is_sensitive(&mctx->mcsat->eqsens, tau);
}

static
uint32_t mcsat_plugin_context_equality_sensitivity_generation(plugin_context_t* self) {
  mcsat_plugin_context_t* mctx;

  mctx = (mcsat_plugin_context_t*) self;
  return equality_sensitivity_generation(&mctx->mcsat->eqsens);
}

static
bool mcsat_plugin_context_equality_sensitivity_is_frozen(plugin_context_t* self) {
  mcsat_plugin_context_t* mctx;

  mctx = (mcsat_plugin_context_t*) self;
  return equality_sensitivity_is_frozen(&mctx->mcsat->eqsens);
}

static
void mcsat_plugin_context_decision_calls(plugin_context_t* self, type_kind_t type) {
  mcsat_plugin_context_t* mctx = (mcsat_plugin_context_t*)self;
  assert(mctx->mcsat->decision_makers[type] == MCSAT_MAX_PLUGINS);
  mctx->mcsat->decision_makers[type] = self->plugin_id;
}

static
void mcsat_plugin_context_construct(mcsat_plugin_context_t* ctx, mcsat_solver_t* mcsat, uint32_t plugin_i, const char* plugin_name) {
  ctx->ctx.plugin_id = plugin_i;
  ctx->ctx.var_db = mcsat->var_db;
  ctx->ctx.tm = &mcsat->tm;
  ctx->ctx.terms = mcsat->terms;
  ctx->ctx.types = mcsat->types;
  ctx->ctx.exception = mcsat->exception;
  ctx->ctx.options = &mcsat->ctx->mcsat_options;
  ctx->ctx.trail = mcsat->trail;
  ctx->ctx.stats = &mcsat->stats;
  ctx->ctx.tracer = mcsat->ctx->trace;
  ctx->ctx.stop_search = &mcsat->stop_search;
  ctx->ctx.request_decision_calls = mcsat_plugin_context_decision_calls;
  ctx->ctx.request_term_notification_by_kind = mcsat_plugin_term_notification_by_kind;
  ctx->ctx.request_term_notification_by_type = mcsat_plugin_term_notification_by_type;
  ctx->ctx.request_restart = mcsat_plugin_context_restart;
  ctx->ctx.request_gc = mcsat_plugin_context_gc;
  ctx->ctx.bump_variable = mcsat_plugin_context_bump_variable;
  ctx->ctx.bump_variable_n = mcsat_plugin_context_bump_variable_n;
  ctx->ctx.cmp_variables = mcsat_plugin_context_cmp_variables;
  ctx->ctx.request_top_decision = mcsat_plugin_context_request_top_decision;
  ctx->ctx.hint_next_decision = mcsat_plugin_context_hint_next_decision;
  ctx->ctx.hint_value = mcsat_plugin_context_hint_value;
  ctx->ctx.register_term = mcsat_plugin_context_register_term;
  ctx->ctx.type_is_equality_sensitive = mcsat_plugin_context_type_is_equality_sensitive;
  ctx->ctx.equality_sensitivity_generation = mcsat_plugin_context_equality_sensitivity_generation;
  ctx->ctx.equality_sensitivity_is_frozen = mcsat_plugin_context_equality_sensitivity_is_frozen;
  ctx->mcsat = mcsat;
  ctx->plugin_name = plugin_name;
}

static
void mcsat_term_registration_enqueue(mcsat_solver_t* mcsat, term_t t) {
  // Make sure it's positive polarity
  t = unsigned_term(t);

  // Enqueue if not processed already
  if (!int_hset_member(&mcsat->registration_cache, t)) {
    int_hset_add(&mcsat->registration_cache, t);
    int_queue_push(&mcsat->registration_queue, t);
  }
}

static
void mcsat_new_variable_notify(variable_db_new_variable_notify_t* self, variable_t x) {
  mcsat_solver_t *mcsat = ((solver_new_variable_notify_t*) self)->mcsat;

  // Enqueue for registration
  const term_t t = variable_db_get_term(mcsat->var_db, x);
  mcsat_term_registration_enqueue(mcsat, t);

  // Ensure that the trail/model is aware of this
  trail_new_variable_notify(mcsat->trail, x);

  // Add the variable to the queue
  if (x >= mcsat->var_queue.size) {
    const uint32_t size = x + (x / 2) + 1;
    assert(size > x);
    var_queue_extend(&mcsat->var_queue, size);
  }
  var_queue_insert(&mcsat->var_queue, x);
}

static
void mcsat_new_variable_notify_construct(solver_new_variable_notify_t* notify, mcsat_solver_t* mcsat) {
  notify->mcsat = mcsat;
  notify->notify_interface.new_variable = mcsat_new_variable_notify;
}

static
uint32_t mcsat_add_plugin(mcsat_solver_t* mcsat, plugin_allocator_t plugin_allocator, const char* plugin_name) {

  // Allocate the plugin
  plugin_t* plugin = plugin_allocator();
  // The index of the plugin
  uint32_t plugin_i = mcsat->plugins_count;
  // Allocate the request
  mcsat_plugin_context_t* plugin_ctx = safe_malloc(sizeof(mcsat_plugin_context_t));
  mcsat_plugin_context_construct(plugin_ctx, mcsat, plugin_i, plugin_name);
  // Construct the plugin
  plugin->construct(plugin, (plugin_context_t*) plugin_ctx);

  // Add the plugin to the list of plugins
  mcsat->plugins[plugin_i].plugin = plugin;
  mcsat->plugins[plugin_i].plugin_ctx = plugin_ctx;
  mcsat->plugins[plugin_i].plugin_name = safe_strdup(plugin_name);
  mcsat->plugins_count ++;

  return plugin_i;
}

static
void mcsat_add_plugins(mcsat_solver_t* mcsat) {
  mcsat->bool_plugin_id = mcsat_add_plugin(mcsat, bool_plugin_allocator, "bool_plugin");
  mcsat->uf_plugin_id = mcsat_add_plugin(mcsat, uf_plugin_allocator, "uf_plugin");
  mcsat->ite_plugin_id = mcsat_add_plugin(mcsat, ite_plugin_allocator, "ite_plugin");
  mcsat->na_plugin_id = mcsat_add_plugin(mcsat, na_plugin_allocator, "na_plugin");
  mcsat->bv_plugin_id = mcsat_add_plugin(mcsat, bv_plugin_allocator, "bv_plugin");
  mcsat->ff_plugin_id = mcsat_add_plugin(mcsat, ff_plugin_allocator, "ff_plugin");
}

static
void mcsat_construct(mcsat_solver_t* mcsat, const context_t* ctx) {
  uint32_t i;

  assert(ctx != NULL);
  assert(ctx->arch == CTX_ARCH_MCSAT);
  assert(ctx->terms != NULL);
  assert(ctx->types != NULL);

  mcsat->stop_search = false;
  mcsat->ctx = ctx;
  mcsat->exception = (jmp_buf*) &ctx->env;
  mcsat->types = ctx->types;
  mcsat->terms = ctx->terms;
  mcsat->terms_size_on_solver_entry = 0;
  mcsat->status = YICES_STATUS_IDLE;
  mcsat->inconsistent_push_calls = 0;
  mcsat->pop_at_clear = false;

  // New term manager
  init_term_manager(&mcsat->tm, mcsat->terms);
  mcsat->tm.simplify_bveq1 = false;
  mcsat->tm.simplify_ite = false;

  // The variable database
  mcsat->var_db = safe_malloc(sizeof(variable_db_t));
  variable_db_construct(mcsat->var_db, mcsat->terms, mcsat->types, mcsat->ctx->trace);
  mcsat_new_variable_notify_construct(&mcsat->var_db_notify, mcsat);
  variable_db_add_new_variable_listener(mcsat->var_db, &mcsat->var_db_notify.notify_interface);

  // List of assertions
  init_ivector(&mcsat->assertion_vars, 0);
  init_ivector(&mcsat->assertion_terms_original, 0);
  init_ivector(&mcsat->assertions_tmp, 0);
  equality_sensitivity_construct(&mcsat->eqsens, mcsat->types, mcsat->terms);

  // The trail
  mcsat->trail = safe_malloc(sizeof(mcsat_trail_t));
  trail_construct(mcsat->trail, mcsat->var_db);

  // Variable registration queue
  init_int_queue(&mcsat->registration_queue, 0);
  mcsat->registration_queue_processing = false;
  init_int_hset(&mcsat->registration_cache, 0);

  // Init all the term owners to NULL
  for (i = 0; i < NUM_TERM_KINDS * MCSAT_MAX_PLUGINS; ++ i) {
    mcsat->kind_owners[i] = MCSAT_MAX_PLUGINS;
  }

  // Internal kinds
  init_int_hset(&mcsat->internal_kinds, 0);

  // Init all the type owners to NULL
  for (i = 0; i < NUM_TYPE_KINDS * MCSAT_MAX_PLUGINS; ++ i) {
    mcsat->type_owners[i] = MCSAT_MAX_PLUGINS;
  }

  // Init all the decision makers to NULL
  for (i = 0; i < NUM_TYPE_KINDS; ++ i) {
    mcsat->decision_makers[i] = MCSAT_MAX_PLUGINS;
  }

  // Plugin vectors
  mcsat->plugins_count = 0;
  mcsat->plugin_in_conflict = NULL;

  // Construct the evaluator
  mcsat_evaluator_construct(&mcsat->evaluator, mcsat);

  // Construct the preprocessor
  preprocessor_construct(&mcsat->preprocessor, mcsat->terms, mcsat->exception, &mcsat->ctx->mcsat_options);

  // The variable queue
  init_ivector(&mcsat->top_decision_vars, 0);
  init_int_queue(&mcsat->hinted_decision_vars, 0);
  var_queue_construct(&mcsat->var_queue);

  mcsat->pending_requests_all.restart = false;
  mcsat->pending_requests_all.gc_calls = false;
  mcsat->pending_requests_all.recache = false;
  mcsat->pending_requests = false;

  mcsat->variable_in_conflict = variable_null;
  mcsat->assumption_i = 0;
  mcsat->assumptions_decided_level = -1;
  mcsat->interpolant = NULL_TERM;

  // Assumptions vector
  init_ivector(&mcsat->assumption_vars, 0);
  init_ivector(&mcsat->assumption_values, 0);

  // Lemmas vector
  init_ivector(&mcsat->plugin_lemmas, 0);
  init_ivector(&mcsat->plugin_definition_lemmas, 0);
  init_ivector(&mcsat->plugin_definition_vars, 0);
  mcsat->plugin_definition_lemmas_i = 0;

  // Construct stats
  statistics_construct(&mcsat->stats);
  mcsat_stats_init(mcsat);

  // Scope for backtracking
  scope_holder_construct(&mcsat->scope);

  // Construct the plugins
  mcsat_add_plugins(mcsat);

  // Construct L2O
  l2o_construct(&mcsat->l2o, mcsat->terms, mcsat->exception,
                mcsat->plugins[mcsat->na_plugin_id].plugin,
                mcsat->plugins[mcsat->bool_plugin_id].plugin);
}

void mcsat_destruct(mcsat_solver_t* mcsat) {
  // Delete the plugin data
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    // Plugin
    plugin_t* plugin = mcsat->plugins[i].plugin;
    plugin->destruct(mcsat->plugins[i].plugin);
    safe_free(plugin);
    // Plugin context
    safe_free(mcsat->plugins[i].plugin_ctx);
    // The name
    safe_free(mcsat->plugins[i].plugin_name);
  }

  delete_term_manager(&mcsat->tm);
  delete_int_queue(&mcsat->registration_queue);
  delete_int_hset(&mcsat->registration_cache);
  delete_ivector(&mcsat->assertion_vars);
  delete_ivector(&mcsat->assertion_terms_original);
  delete_ivector(&mcsat->assertions_tmp);
  equality_sensitivity_destruct(&mcsat->eqsens);
  trail_destruct(mcsat->trail);
  safe_free(mcsat->trail);
  variable_db_destruct(mcsat->var_db);
  safe_free(mcsat->var_db);
  preprocessor_destruct(&mcsat->preprocessor);
  l2o_destruct(&mcsat->l2o);
  delete_ivector(&mcsat->top_decision_vars);
  delete_int_queue(&mcsat->hinted_decision_vars);
  var_queue_destruct(&mcsat->var_queue);
  delete_ivector(&mcsat->plugin_lemmas);
  delete_ivector(&mcsat->plugin_definition_lemmas);
  delete_ivector(&mcsat->plugin_definition_vars);
  statistics_destruct(&mcsat->stats);
  scope_holder_destruct(&mcsat->scope);
  delete_ivector(&mcsat->assumption_vars);
  delete_ivector(&mcsat->assumption_values);
  delete_int_hset(&mcsat->internal_kinds);
}

mcsat_solver_t* mcsat_new(const context_t* ctx) {
  mcsat_solver_t* mcsat = (mcsat_solver_t*) safe_malloc(sizeof(mcsat_solver_t));
  mcsat_construct(mcsat, ctx);
  return mcsat;
}


smt_status_t mcsat_status(const mcsat_solver_t* mcsat) {
  return mcsat->status;
}

static
void mcsat_notify_plugins(mcsat_solver_t* mcsat, plugin_notify_kind_t kind) {
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    plugin_t* plugin = mcsat->plugins[i].plugin;
    if (plugin->event_notify) {
      plugin->event_notify(plugin, kind);
    }
  }
}

void mcsat_reset(mcsat_solver_t* mcsat) {
  // Reset everything
  const context_t* ctx = mcsat->ctx;
  mcsat_destruct(mcsat);
  mcsat_construct(mcsat, ctx);
}

static
void mcsat_push_internal(mcsat_solver_t* mcsat) {
  // Push the plugins
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    plugin_t* plugin = mcsat->plugins[i].plugin;
    if (plugin->push) {
      plugin->push(plugin);
    }
  }
}

static
void mcsat_pop_internal(mcsat_solver_t* mcsat) {
  // Pop the plugins
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    plugin_t* plugin = mcsat->plugins[i].plugin;
    if (plugin->pop) {
      plugin->pop(plugin);
    }
  }

  // Re-add the variables that were unassigned
  ivector_t* unassigned = trail_get_unassigned(mcsat->trail);
  for (uint32_t i = 0; i < unassigned->size; ++ i) {
    var_queue_insert(&mcsat->var_queue, unassigned->data[i]);
  }
  ivector_reset(unassigned);

  // remove all the hints
  int_queue_reset(&mcsat->hinted_decision_vars);
}

static
void mcsat_backtrack_to(mcsat_solver_t* mcsat, uint32_t level, bool update_cache);

static
void mcsat_gc(mcsat_solver_t* mcsat, bool mark_and_gc_internal);

void mcsat_push(mcsat_solver_t* mcsat) {
  uint32_t eqsens_obligation_roots_size;

  assert(mcsat->status == YICES_STATUS_IDLE); // We must have clear before

  if (trace_enabled(mcsat->ctx->trace, "mcsat::push")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat::push start\n");
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }

  if (!mcsat_is_consistent(mcsat)) {
    mcsat->inconsistent_push_calls ++;
    return;
  }

  eqsens_obligation_roots_size = equality_sensitivity_obligation_root_count(&mcsat->eqsens);

  // Internal stuff push
  scope_holder_push(&mcsat->scope,
      &mcsat->assertion_vars.size,
      &mcsat->assertion_terms_original.size,
      &mcsat->plugin_definition_lemmas.size,
      &eqsens_obligation_roots_size,
      NULL);
  // Regular push for the internal data structures
  mcsat_push_internal(mcsat);
  // Push and set the base level on the trail
  trail_new_base_level(mcsat->trail);
  // Push the preprocessor
  preprocessor_push(&mcsat->preprocessor);
  // Push the l2o assertions
  l2o_push(&mcsat->l2o);

  if (trace_enabled(mcsat->ctx->trace, "mcsat::push")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat::pop end\n");
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }

  mcsat->interpolant = NULL_TERM;
}


void mcsat_pop(mcsat_solver_t* mcsat) {

  // External pop:
  // - internal pop
  // - assertions
  // - variables and terms

  if (trace_enabled(mcsat->ctx->trace, "mcsat::pop")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat::pop start\n");
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }

  if (mcsat->inconsistent_push_calls > 0) {
    mcsat->inconsistent_push_calls --;
    mcsat->status = YICES_STATUS_IDLE;
    return;
  }

  // Backtrack trail
  uint32_t new_base_level = trail_pop_base_level(mcsat->trail);

  // Backtrack solver
  mcsat_backtrack_to(mcsat, new_base_level, false);

  // Internal stuff pop
  uint32_t assertion_vars_size = 0;
  uint32_t assertion_terms_size = 0;
  uint32_t definition_lemmas_size = 0;
  uint32_t eqsens_obligation_roots_size = 0;
  scope_holder_pop(&mcsat->scope,
      &assertion_vars_size,
      &assertion_terms_size,
      &definition_lemmas_size,
      &eqsens_obligation_roots_size,
      NULL);
  ivector_shrink(&mcsat->assertion_vars, assertion_vars_size);
  ivector_shrink(&mcsat->assertion_terms_original, assertion_terms_size);
  equality_sensitivity_restore_obligation_roots(&mcsat->eqsens, eqsens_obligation_roots_size);

  // Pop the preprocessor
  preprocessor_pop(&mcsat->preprocessor);
  // Pop the l2o assertions
  l2o_pop(&mcsat->l2o);

  // Notify all the plugins that we just popped
  mcsat_notify_plugins(mcsat, MCSAT_SOLVER_POP);

  // Garbage collect
  mcsat_gc(mcsat, false);
  (*mcsat->solver_stats.gc_calls) ++;

  // Definition lemmas (keep the ones that need the definition (variable still active)
  uint32_t lemma_i = definition_lemmas_size, lemma_to_keep = definition_lemmas_size;
  for (; lemma_i < mcsat->plugin_definition_lemmas.size; ++ lemma_i) {
    term_t lemma = mcsat->plugin_definition_lemmas.data[lemma_i];
    term_t variable = mcsat->plugin_definition_vars.data[lemma_i];
    if (variable_db_has_variable(mcsat->var_db, variable)) {
      mcsat->plugin_definition_lemmas.data[lemma_to_keep] = lemma;
      mcsat->plugin_definition_vars.data[lemma_to_keep] = variable;
      lemma_to_keep ++;
    }
  }
  ivector_shrink(&mcsat->plugin_definition_lemmas, lemma_to_keep);
  ivector_shrink(&mcsat->plugin_definition_vars, lemma_to_keep);
  mcsat->plugin_definition_lemmas_i = definition_lemmas_size;
  if (definition_lemmas_size < mcsat->plugin_definition_lemmas.size) {
    mcsat_assert_formulas(mcsat, 0, NULL);
  }

  // Set the status back to idle
  mcsat->status = YICES_STATUS_IDLE;
  mcsat->interpolant = NULL_TERM;

  if (trace_enabled(mcsat->ctx->trace, "mcsat::pop")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat::pop end\n");
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }
}

void mcsat_clear(mcsat_solver_t* mcsat) {
  /*
   * Where an MCSAT context supports push and pop, while the context has the status sat from
   * an MCSAT check with assumptions, when `yices_push`, `yices_pop`, `yices_assert_formula`,
   * `yices_garbage_collect`, or a later check is called, the context shall remove the label
   * assertions of that check.
   *
   * When `yices_garbage_collect` runs after an MCSAT check with assumptions, the context shall
   * keep each assertion that the user adds after the collection until the user pops the scope
   * of that assertion.
   */
  if (mcsat->pop_at_clear) {
    mcsat->pop_at_clear = false;
    mcsat_cleanup_assumptions(mcsat);
    mcsat_pop(mcsat);
  }

  // Clear to be ready for more assertions:
  // - Pop internal to base level
  mcsat->assumption_i = 0;
  ivector_reset(&mcsat->assumption_vars);
  ivector_reset(&mcsat->assumption_values);
  equality_sensitivity_clear_assumption_roots(&mcsat->eqsens);
  equality_sensitivity_unfreeze(&mcsat->eqsens);
  mcsat->assumptions_decided_level = -1;
  mcsat_backtrack_to(mcsat, mcsat->trail->decision_level_base, true);
  mcsat->status = YICES_STATUS_IDLE;
  mcsat->interpolant = NULL_TERM;
}

/**
 * Get the indices of the plugins that claim to own the term t by type.
 */
static inline
void mcsat_get_type_owners(mcsat_solver_t* mcsat, term_t t, int_mset_t* owners) {
  uint32_t i = type_kind(mcsat->types, term_type(mcsat->terms, t));
  uint32_t plugin_i = mcsat->type_owners[i];
  assert(plugin_i != MCSAT_MAX_PLUGINS);
  do  {
    int_mset_add(owners, plugin_i);
    i += NUM_TYPE_KINDS;
    plugin_i = mcsat->type_owners[i];
  } while (plugin_i != MCSAT_MAX_PLUGINS);
}

/**
 * Get the indices of the plugins that claim to own the term t by kind.
 */
static inline
void mcsat_get_kind_owners(mcsat_solver_t* mcsat, term_t t, int_mset_t* owners) {
  uint32_t i = term_kind(mcsat->terms, t);
  uint32_t plugin_i = mcsat->kind_owners[i];
  if (trace_enabled(mcsat->ctx->trace, "mcsat::get_kind_owner")) {
    mcsat_trace_printf(mcsat->ctx->trace, "get_kind_owner: ");
    trace_term_ln(mcsat->ctx->trace, mcsat->terms, t);
  }
  assert(plugin_i != MCSAT_MAX_PLUGINS || i == UNINTERPRETED_TERM || i == CONSTANT_TERM);
  while (plugin_i != MCSAT_MAX_PLUGINS) {
    int_mset_add(owners, plugin_i);
    i += NUM_TERM_KINDS;
    plugin_i = mcsat->kind_owners[i];
  };
}


static void mcsat_process_registration_queue(mcsat_solver_t* mcsat) {
  plugin_trail_token_t prop_token;
  int_mset_t to_notify;

  if (mcsat->registration_queue_processing) {
    return;
  }
  mcsat->registration_queue_processing = true;
  int_mset_construct(&to_notify, MCSAT_MAX_PLUGINS);

  while (!int_queue_is_empty(&mcsat->registration_queue)) {
    // Next term to register
    term_t t = int_queue_pop(&mcsat->registration_queue);
    assert(is_pos_term(t));
    equality_sensitivity_note_registered_term(&mcsat->eqsens, t);

    if (trace_enabled(mcsat->ctx->trace, "mcsat::registration")) {
      mcsat_trace_printf(mcsat->ctx->trace, "term registration: ");
      trace_term_ln(mcsat->ctx->trace, mcsat->terms, t);
    }

    // Get who to notify
    int_mset_clear(&to_notify);

    // We notify the owners of the term type
    mcsat_get_type_owners(mcsat, t, &to_notify);

    // We also notify the term kind owners, except for equality
    term_kind_t kind = term_kind(mcsat->terms, t);
    if (kind == EQ_TERM) {
      mcsat_get_type_owners(mcsat, composite_term_arg(mcsat->terms, t, 0), &to_notify);
      mcsat_get_type_owners(mcsat, composite_term_arg(mcsat->terms, t, 1), &to_notify);
    } else {
      mcsat_get_kind_owners(mcsat, t, &to_notify);
    }

    // Notify
    ivector_t* to_notify_list = int_mset_get_list(&to_notify);
    for (uint32_t i = 0; i < to_notify_list->size; ++i) {
      uint32_t plugin_i = to_notify_list->data[i];
      plugin_t* plugin = mcsat->plugins[plugin_i].plugin;
      trail_token_construct(&prop_token, mcsat->plugins[plugin_i].plugin_ctx, variable_null);
      plugin->new_term_notify(plugin, t, (trail_token_t*) &prop_token);
    }
  }

  int_mset_destruct(&to_notify);
  mcsat->registration_queue_processing = false;
}

static
void mcsat_prepare_search(mcsat_solver_t* mcsat) {
  mcsat_process_registration_queue(mcsat);
  equality_sensitivity_freeze(&mcsat->eqsens);
}

/** Pass true to mark terms and types in the internal yices term tables */
static
void mcsat_gc(mcsat_solver_t* mcsat, bool mark_and_gc_internal) {

  uint32_t i;
  variable_t var;
  gc_info_t gc_vars;
  plugin_t* plugin;

  if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc():\n");
    mcsat_show_stats(mcsat, mcsat->ctx->trace->file);
  }

  // Mark previously used term in the term table
  // set_bitvector(mcsat->terms->mark, mcsat->terms_size_on_solver_entry);

  // Construct the variable info
  gc_info_construct(&gc_vars, variable_null, true);

  if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): marking\n");
  }

  // Mark the assertion variables as needed
  for (i = 0; i < mcsat->assertion_vars.size; ++ i) {
    var = mcsat->assertion_vars.data[i];
    assert(variable_db_is_variable(mcsat->var_db, var, true));
    gc_info_mark(&gc_vars, var);
    if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
      mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): marking ");
      trace_term_ln(mcsat->ctx->trace, mcsat->terms, variable_db_get_term(mcsat->var_db, var));
    }
  }
  for (i = 0; i < mcsat->assumption_vars.size; ++ i) {
    var = mcsat->assumption_vars.data[i];
    assert(variable_db_is_variable(mcsat->var_db, var, true));
    gc_info_mark(&gc_vars, var);
    if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
      mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): marking ");
      trace_term_ln(mcsat->ctx->trace, mcsat->terms, variable_db_get_term(mcsat->var_db, var));
    }
  }
  for (i = 0; i < equality_sensitivity_obligation_root_count(&mcsat->eqsens); ++ i) {
    var = variable_db_get_variable_if_exists(mcsat->var_db,
        equality_sensitivity_obligation_root(&mcsat->eqsens, i));
    if (var != variable_null) {
      gc_info_mark(&gc_vars, var);
    }
  }
  for (i = 0; i < equality_sensitivity_assumption_root_count(&mcsat->eqsens); ++ i) {
    var = variable_db_get_variable_if_exists(mcsat->var_db,
        equality_sensitivity_assumption_root(&mcsat->eqsens, i));
    if (var != variable_null) {
      gc_info_mark(&gc_vars, var);
    }
  }

  // Mark the decision hints if there are any
  for (i = 0; i < int_queue_size(&mcsat->hinted_decision_vars); ++ i) {
    gc_info_mark(&gc_vars, int_queue_at(&mcsat->hinted_decision_vars, i));
  }
  for (i = 0; i < mcsat->top_decision_vars.size; ++i) {
    gc_info_mark(&gc_vars, mcsat->top_decision_vars.data[i]);
  }

  // Mark the trail variables as needed
  trail_gc_mark(mcsat->trail, &gc_vars);

  // Mark variables by plugins
  for (;;) {

    // Mark with each plugin
    for (i = 0; i < mcsat->plugins_count; ++ i) {
      if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
        mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): marking with %s\n", mcsat->plugins[i].plugin_name);
      }
      plugin = mcsat->plugins[i].plugin;
      if (plugin->gc_mark) {
        plugin->gc_mark(plugin, &gc_vars);
      }
    }

    // If any new ones marked, go to the new level and continue marking
    if (gc_info_get_level_size(&gc_vars) > 0) {
      gc_info_new_level(&gc_vars);
    } else {
      // Nothing new marked
      break;
    }
  }

  if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): sweeping\n");
  }

  // Collect the unused variables
  variable_db_gc_sweep(mcsat->var_db, &gc_vars);

  // Do the sweep
  for (i = 0; i < mcsat->plugins_count; ++ i) {
    plugin = mcsat->plugins[i].plugin;
    if (plugin->gc_sweep) {
      plugin->gc_sweep(plugin, &gc_vars);
    }
  }

  // Trail sweep
  trail_gc_sweep(mcsat->trail, &gc_vars);

  // Variable queue sweep
  var_queue_gc_sweep(&mcsat->var_queue, &gc_vars);

  // If asked mark all the terms
  if (mark_and_gc_internal) {
    for (i = 0; i < gc_vars.marked.size; ++ i) {
      variable_t x = gc_vars.marked.data[i];
      term_t x_term = variable_db_get_term(mcsat->var_db, x);
      term_t x_type = term_type(mcsat->terms, x_term);
      term_table_set_gc_mark(mcsat->terms, index_of(x_term));
      type_table_set_gc_mark(mcsat->types, x_type);
    }

    // Mark with each plugin
    for (i = 0; i < mcsat->plugins_count; ++ i) {
      if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
        mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): marking with %s\n", mcsat->plugins[i].plugin_name);
      }
      plugin = mcsat->plugins[i].plugin;
      if (plugin->gc_mark_and_clear) {
        plugin->gc_mark_and_clear(plugin);
      }
    }

    // Mark with the preprocessor
    preprocessor_gc_mark(&mcsat->preprocessor);

    // While an MCSAT context stores a definition lemma, when `yices_garbage_collect` runs, the
    // context shall keep the lemma.
    // mcsat_pop asserts the stored lemmas again. A lemma that MCSAT asserts in an inconsistent
    // scope gets no variable, so the marks of the live variables above do not mark the lemma.
    for (i = 0; i < mcsat->plugin_definition_lemmas.size; ++ i) {
      term_table_set_gc_mark(mcsat->terms, index_of(mcsat->plugin_definition_lemmas.data[i]));
    }

    // While an MCSAT context stores a plain lemma that MCSAT has not asserted yet, when
    // `yices_garbage_collect` runs, the context shall keep the lemma.
    // A plugin can send a plain lemma during a check. MCSAT asserts the lemma only at the next
    // assertion, so the marks of the live variables above can miss the lemma.
    for (i = 0; i < mcsat->plugin_lemmas.size; ++ i) {
      term_table_set_gc_mark(mcsat->terms, index_of(mcsat->plugin_lemmas.data[i]));
    }

    // While an MCSAT context stores a term in its initial variable order or in its fixed variable order,
    // `yices_garbage_collect` shall not delete that term.
    // A term of an order can have no live variable, for example after a pop. For a satellite,
    // mcsat_satellite_gc_mark calls mcsat_gc_mark. The satellite context `mcsat->ctx` holds copies
    // of the two orders.
    for (i = 0; i < mcsat->ctx->mcsat_var_order.size; ++ i) {
      term_table_set_gc_mark(mcsat->terms, index_of(mcsat->ctx->mcsat_var_order.data[i]));
    }
    for (i = 0; i < mcsat->ctx->mcsat_initial_var_order.size; ++ i) {
      term_table_set_gc_mark(mcsat->terms, index_of(mcsat->ctx->mcsat_initial_var_order.data[i]));
    }
  }

  // Done, destruct
  gc_info_destruct(&gc_vars);

  // Remove terms from registration cache
  int_hset_t new_registration_cache;
  init_int_hset(&new_registration_cache, 0);
  int_hset_close(&mcsat->registration_cache);
  for (i = 0; i < mcsat->registration_cache.nelems; ++ i) {
    term_t t = mcsat->registration_cache.data[i];
    variable_t x = variable_db_get_variable_if_exists(mcsat->var_db, t);
    if (x != variable_null) {
      int_hset_add(&new_registration_cache, t);
    }
  }
  delete_int_hset(&mcsat->registration_cache);
  mcsat->registration_cache = new_registration_cache;

  // Garbage collect with yices
  // term_table_gc(mcsat->terms, 1);

  if (trace_enabled(mcsat->ctx->trace, "mcsat::gc")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_gc(): done\n");
  }
}

static
void mcsat_backtrack_to(mcsat_solver_t* mcsat, uint32_t level, bool update_cache) {
  assert((int32_t) level >= mcsat->assumptions_decided_level);
  while (mcsat->trail->decision_level > level) {

    if (trace_enabled(mcsat->ctx->trace, "mcsat::incremental")) {
      trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
    }

    // Pop the trail
    trail_pop(mcsat->trail);

    if (trace_enabled(mcsat->ctx->trace, "mcsat::incremental")) {
      trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
    }

    // Pop the plugins
    mcsat_pop_internal(mcsat);
  }

  // save target cache (when backtracking)
  if (update_cache) {
    trail_update_extra_cache(mcsat->trail);
  }
}

static
uint32_t mcsat_partial_restart_level(mcsat_solver_t *mcsat) {
  // If heap is empty, we go to base level
  if (var_queue_is_empty(&mcsat->var_queue)) {
    return mcsat->trail->decision_level_base;
  }

  uint32_t base = mcsat->trail->decision_level_base;
  uint32_t n = mcsat->trail->decision_level;
  uint32_t target_level = UINT32_MAX;
  variable_t x = mcsat->var_queue.heap[1];
  double ax = var_queue_get_activity(&mcsat->var_queue, x);
  // Most active unassigned variable in the heap
  while (!var_queue_is_empty(&mcsat->var_queue)) {
    x = var_queue_pop(&mcsat->var_queue);
    if (!trail_has_value(mcsat->trail, x)) {
      ax = var_queue_get_activity(&mcsat->var_queue, x);
      var_queue_insert(&mcsat->var_queue, x);
      break;
    }
  }

  // Scan the trail for decision variables
  for (uint32_t i = 0; i < mcsat->trail->elements.size; ++i) {
    variable_t v = mcsat->trail->elements.data[i];
    if (trail_get_assignment_type(mcsat->trail, v) == DECISION) {
      uint32_t level = trail_get_level(mcsat->trail, v);
      if (level > base && level <= n) {
        double v_activity = var_queue_get_activity(&mcsat->var_queue, v);
        //printf("  Level %u: decision var %d (activity %g)\n", level, v, v_activity);
        if (v_activity < ax) {
          //printf("  Backtracking to level %u\n", level - 1);
          target_level = level - 1;
          break;
        }
      }
    }
  }
  if (target_level != UINT32_MAX) {
    return target_level;
  }

  return base;
}

static
void mcsat_process_requests(mcsat_solver_t* mcsat) {

  if (mcsat->pending_requests) {

    // Restarts
    bool full_restart = false;
    if (mcsat->pending_requests_all.restart) {
      // save target cache before restart
      trail_update_extra_cache(mcsat->trail);

      if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
        mcsat_trace_printf(mcsat->ctx->trace, "restarting\n");
      }

      // Determine the backtrack level for restart:
      // If partial_restart is enabled, use mcsat_partial_restart_level to compute the level.
      // Otherwise, perform a full restart by backtracking to the base level.
      // A pending GC (clause-database reduction) forces a full restart: the
      // GC must run at base level.
      uint32_t backtrack_level = mcsat->trail->decision_level_base;
      if (mcsat->ctx->mcsat_options.partial_restart && !mcsat->pending_requests_all.gc_calls) {
        backtrack_level = mcsat_partial_restart_level(mcsat);
      }
      if (backtrack_level == mcsat->trail->decision_level_base) {
        mcsat->assumptions_decided_level = -1;
        mcsat->assumption_i = 0;
      }
      mcsat_backtrack_to(mcsat, backtrack_level, false);
      mcsat->pending_requests_all.restart = false;
      // notify if backtracked to base level
      if (backtrack_level == mcsat->trail->decision_level_base) {
        full_restart = true;
        (*mcsat->solver_stats.restarts) ++;
        mcsat_notify_plugins(mcsat, MCSAT_SOLVER_RESTART);
      } else {
        (*mcsat->solver_stats.partial_restarts) ++;
      }
    }

    // GC -- only right after a full restart, when the solver is in a
    // quiescent state at base level. A pending GC forces the next restart
    // to be full (see above), so the GC is never deferred for long.
    if (mcsat->pending_requests_all.gc_calls && full_restart) {
      if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
        mcsat_trace_printf(mcsat->ctx->trace, "garbage collection\n");
      }
      mcsat_gc(mcsat, false);
      mcsat->pending_requests_all.gc_calls = false;
      (*mcsat->solver_stats.gc_calls) ++;
    }

    // recache target cache
    if (mcsat->pending_requests_all.recache) {
      mcsat->pending_requests_all.recache = false;
      uint32_t recache_count = *mcsat->solver_stats.recaches;
      bool use_l2o = mcsat->ctx->mcsat_options.l2o && (recache_count % 2 == 0);
      if (use_l2o) {
        // vary cache seeding: use cache for two l2o runs, then every 3rd cold-starts
        bool use_cached_values = (recache_count / 2) % 3 != 2;
        l2o_run(&mcsat->l2o, mcsat->trail, use_cached_values, NULL);
        trail_clear_extra_cache(mcsat->trail, true); // keep best cache and clear target cache
      } else {
        uint32_t recache_param = mcsat->ctx->mcsat_options.l2o ? recache_count / 2 : recache_count;
        trail_recache(mcsat->trail, recache_param);
      }
      (*mcsat->solver_stats.recaches) ++;
    }

    // All services done. A deferred GC stays recorded in
    // pending_requests_all.gc_calls; the next restart request triggers
    // its processing.
    mcsat->pending_requests = false;
  }
}

/**
 * Perform propagation by running all plugins in sequence. Stop if a conflict
 * is encountered.
 */
static
bool mcsat_propagate(mcsat_solver_t* mcsat, bool run_learning) {

  assert(int_queue_is_empty(&mcsat->registration_queue));

  uint32_t plugin_i;
  plugin_t* plugin;
  plugin_trail_token_t prop_token;
  bool someone_propagated;

  do {
    // Repeat until no plugin makes any progress
    someone_propagated = false;
    // Propagate with all the plugins in turn
    for (plugin_i = 0; mcsat_is_consistent(mcsat) && plugin_i < mcsat->plugins_count; ++ plugin_i) {
      if (trace_enabled(mcsat->ctx->trace, "mcsat::propagate")) {
        mcsat_trace_printf(mcsat->ctx->trace, "mcsat_propagate(): propagating with %s\n", mcsat->plugins[plugin_i].plugin_name);
      }
      // Make the token
      trail_token_construct(&prop_token, mcsat->plugins[plugin_i].plugin_ctx, variable_null);
      // Propagate
      plugin = mcsat->plugins[plugin_i].plugin;
      if (plugin->propagate) {
        plugin->propagate(plugin, (trail_token_t*) &prop_token);
      }
      if (prop_token.used > 0) {
        someone_propagated = true;
      }
    }
    // If at base level, plugins can do some more expensive learning/propagation
    if (run_learning && !someone_propagated && trail_is_at_base_level(mcsat->trail)) {
      // Propagate with all the plugins in turn
      for (plugin_i = 0; mcsat_is_consistent(mcsat) && plugin_i < mcsat->plugins_count; ++ plugin_i) {
        if (trace_enabled(mcsat->ctx->trace, "mcsat::propagate")) {
          mcsat_trace_printf(mcsat->ctx->trace, "mcsat_propagate(): learning with %s\n", mcsat->plugins[plugin_i].plugin_name);
        }
        // Make the token
        trail_token_construct(&prop_token, mcsat->plugins[plugin_i].plugin_ctx, variable_null);
        // Propagate
        plugin = mcsat->plugins[plugin_i].plugin;
        if (plugin->learn) {
          plugin->learn(plugin, (trail_token_t*) &prop_token);
        }
        if (prop_token.used > 0) {
          someone_propagated = true;
        }
      }
    }
  } while (someone_propagated && mcsat_is_consistent(mcsat));

  return someone_propagated;
}

static
void mcsat_assert_formula(mcsat_solver_t* mcsat, term_t f, bool assumption_obligation) {
  bool old_registration_roots_are_assumptions = false;

  if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_assert_formula()\n");
    trace_term_ln(mcsat->ctx->trace, mcsat->terms, f);
  }

  // If we're unsat, no more assertions
  if (!mcsat_is_consistent(mcsat)) {
    return;
  }

  (*mcsat->solver_stats.assertions) ++;

  assert(trail_is_at_base_level(mcsat->trail));
  assert(int_queue_is_empty(&mcsat->registration_queue));

  if (f == true_term) {
    return;
  }
  if (f == false_term) {
    trail_set_inconsistent(mcsat->trail);
    return;
  }

  // Add the terms
  const term_t f_pos = unsigned_term(f);
  if (assumption_obligation) {
    old_registration_roots_are_assumptions =
        equality_sensitivity_set_registration_roots_are_assumptions(&mcsat->eqsens, true);
  }
  const variable_t f_pos_var = variable_db_get_variable(mcsat->var_db, f_pos);
  if (assumption_obligation) {
    equality_sensitivity_note_assumption_root(&mcsat->eqsens, f_pos);
  } else {
    equality_sensitivity_note_obligation_root(&mcsat->eqsens, f_pos);
  }
  mcsat_process_registration_queue(mcsat);
  if (assumption_obligation) {
    equality_sensitivity_set_registration_roots_are_assumptions(&mcsat->eqsens,
        old_registration_roots_are_assumptions);
  }

  // Remember the assertion
  ivector_push(&mcsat->assertion_vars, f_pos_var);

  // Assert the formula
  if (f_pos == f) {
    // f = true
    if (!trail_has_value(mcsat->trail, f_pos_var)) {
      trail_add_propagation(mcsat->trail, f_pos_var, &mcsat_value_true, MCSAT_MAX_PLUGINS, mcsat->trail->decision_level);
    } else {
      // If negative already, we're inconsistent
      if (!trail_get_boolean_value(mcsat->trail, f_pos_var)) {
        trail_set_inconsistent(mcsat->trail);
        return;
      }
    }
  } else {
    // f = false
    if (!trail_has_value(mcsat->trail, f_pos_var)) {
      trail_add_propagation(mcsat->trail, f_pos_var, &mcsat_value_false, MCSAT_MAX_PLUGINS, mcsat->trail->decision_level);
    } else {
      // If positive already, we're inconsistent
      if (trail_get_boolean_value(mcsat->trail, f_pos_var)) {
        trail_set_inconsistent(mcsat->trail);
        return;
      }
    }
  }

  // Do propagation
  mcsat_propagate(mcsat, false);
}

/**
 * Decide one of the unassigned literals. Decide the first literal that is bigger
 * than the given bound (to make sure we decide on t(x) instead of x).
 */
static
bool mcsat_decide_one_of(mcsat_solver_t* mcsat, ivector_t* literals, term_t bound) {

  uint32_t unassigned_count = 0;
  term_t to_decide_lit = NULL_TERM;
  term_t to_decide_atom = NULL_TERM;
  variable_t to_decide_var = variable_null;

  for (uint32_t i = 0; i < literals->size; ++ i) {

    const term_t literal = literals->data[i];
    const term_t literal_pos = unsigned_term(literal);
    const variable_t literal_var = variable_db_get_variable_if_exists(mcsat->var_db, literal_pos);

    assert(literal_var != variable_null);

    if (trace_enabled(mcsat->ctx->trace, "mcsat::lemma")) {
      mcsat_trace_printf(mcsat->ctx->trace, "trying undecided :\n");
      trace_term_ln(mcsat->ctx->trace, mcsat->ctx->terms, literal);
    }

    // Can be decided?
    if (!trail_has_value(mcsat->trail, literal_var)) {
      unassigned_count ++;
      if (trace_enabled(mcsat->ctx->trace, "mcsat::lemma")) {
        mcsat_trace_printf(mcsat->ctx->trace, "unassigned!\n");
      }
      if (bound == NULL_TERM || literal_pos > bound) {
        to_decide_lit = literal;
        to_decide_atom = literal_pos;
        to_decide_var = literal_var;
        break;
      }
    } else {
      if (trace_enabled(mcsat->ctx->trace, "mcsat::lemma")) {
        mcsat_trace_printf(mcsat->ctx->trace, "assigned!\n");
      }
    }
  }

  if (to_decide_var != variable_null) {
    if (trace_enabled(mcsat->ctx->trace, "mcsat::lemma")) {
      mcsat_trace_printf(mcsat->ctx->trace, "picked:\n");
      trace_term_ln(mcsat->ctx->trace, mcsat->ctx->terms, to_decide_lit);
    }
    mcsat_push_internal(mcsat);
    const mcsat_value_t* value = to_decide_atom == to_decide_lit ? &mcsat_value_true : &mcsat_value_false;
    trail_add_decision(mcsat->trail, to_decide_var, value, MCSAT_MAX_PLUGINS);
    return true;
  } else {
    if (unassigned_count > 0) {
      // Couldn't find a bound decision, do arbitrary
      return mcsat_decide_one_of(mcsat, literals, NULL_TERM);
    }
    return false;
  }
}

/**
 * Add a lemma (a disjunction). Each lemma needs to lead to some progress. This
 * means that:
 *  - no literal should evaluate to true
 *  - if only one literal is false, it should be propagated by one of the plugins
 *  - if more than one literal is false, one of them should be decided to true
 *    by one of the plugins
 */
static
void mcsat_add_lemma(mcsat_solver_t* mcsat, ivector_t* lemma, term_t decision_bound) {
  ivector_t unassigned;

  (*mcsat->solver_stats.lemmas)++;

  // assert(int_queue_is_empty(&mcsat->registration_queue));
  // TODO: revisit this. it's done in integer solver to do splitting in
  // conflict analysis

  if (trace_enabled(mcsat->ctx->trace, "mcsat::lemma")) {
    mcsat_trace_printf(mcsat->ctx->trace, "lemma:\n");
    for (uint32_t i = 0; i < lemma->size; ++ i) {
      mcsat_trace_printf(mcsat->ctx->trace, "\t");
      trace_term_ln(mcsat->ctx->trace, mcsat->ctx->terms, lemma->data[i]);
    }
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }

  init_ivector(&unassigned, 0);

  uint32_t top_level = mcsat->trail->decision_level_base;
  for (uint32_t i = 0; i < lemma->size; ++ i) {
    // Get the variables for the disjunct
    const term_t disjunct = lemma->data[i];
    assert(term_type_kind(mcsat->terms, disjunct) == BOOL_TYPE);
    const term_t disjunct_pos = unsigned_term(disjunct);
    const variable_t disjunct_pos_var = variable_db_get_variable(mcsat->var_db, disjunct_pos);

    if (trace_enabled(mcsat->ctx->trace, "mcsat::lemma")) {
      mcsat_trace_printf(mcsat->ctx->trace, "literal: ");
      variable_db_print_variable(mcsat->var_db, disjunct_pos_var, mcsat->ctx->trace->file);
      if (trail_has_value(mcsat->trail, disjunct_pos_var)) {
        mcsat_trace_printf(mcsat->ctx->trace, "\nvalue: ");
        const mcsat_value_t* value = trail_get_value(mcsat->trail, disjunct_pos_var);
        mcsat_value_print(value, mcsat->ctx->trace->file);
        mcsat_trace_printf(mcsat->ctx->trace, "\n");
      } else {
        mcsat_trace_printf(mcsat->ctx->trace, "\nno value\n");
      }
    }

    // Process any newly registered variables
    mcsat_process_registration_queue(mcsat);

    // Check if the literal has value (only negative allowed)
    if (trail_has_value(mcsat->trail, disjunct_pos_var)) {
      assert(trail_get_value(mcsat->trail, disjunct_pos_var)->type == VALUE_BOOLEAN);
      assert(trail_get_value(mcsat->trail, disjunct_pos_var)->b == (disjunct != disjunct_pos));
      const uint32_t level = trail_get_level(mcsat->trail, disjunct_pos_var);
      if (level > top_level) {
        top_level = level;
      }
    } else {
      ivector_push(&unassigned, disjunct);
    }
  }

  assert(unassigned.size > 0);
  assert(top_level <= mcsat->trail->decision_level);

  const bool uip = unassigned.size == 1;
  // Backtrack to the appropriate level and do some progress
  if (uip) {
    // UIP, just make sure we're not going below assumptions
    if ((int32_t) top_level >= mcsat->assumptions_decided_level) {
      mcsat_backtrack_to(mcsat, top_level, false);
    }
  } else {
    // Non-UIP, we're already below, and we'll split on a new term, that's enough
  }

  const uint32_t old_trail_size = mcsat->trail->elements.size;

  // Notify the plugins about the lemma
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    plugin_t* plugin = mcsat->plugins[i].plugin;
    if (plugin->new_lemma_notify) {
      // Make the token
      plugin_trail_token_t prop_token;
      trail_token_construct(&prop_token, mcsat->plugins[i].plugin_ctx, variable_null);
      plugin->new_lemma_notify(plugin, lemma, (trail_token_t*) &prop_token);
    }
  }

  // Propagate any
  mcsat_propagate(mcsat, false);
  const bool propagated = old_trail_size < mcsat->trail->elements.size;

  // Decide a literal if necessary. At this point, if it was UIP they are all
  // assigned. If not, we assign arbitrary.
  bool decided = false;
  const bool consistent = mcsat_is_consistent(mcsat);
  if (consistent) {
    decided = mcsat_decide_one_of(mcsat, &unassigned, decision_bound);
  }
  if(trace_enabled(mcsat->ctx->trace, "mcsat::lemma") && !(propagated || !consistent || decided)) {
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }
  // if consistent, propagation or decision was done
  assert(!consistent || decided || propagated);
  // if consistent and uip then decision
  assert(!consistent || !uip || propagated);

  delete_ivector(&unassigned);
}

static
uint32_t mcsat_get_lemma_weight(mcsat_solver_t* mcsat, const ivector_t* lemma, lemma_weight_type_t type) {
  uint32_t weight = 0;
  int_mset_t levels;

  switch(type) {
  case LEMMA_WEIGHT_UNIT:
    weight = 1;
    break;
  case LEMMA_WEIGHT_SIZE:
    weight = lemma->size;
    break;
  case LEMMA_WEIGHT_GLUE:
    int_mset_construct(&levels, UINT32_MAX);
    for (uint32_t i = 0; i < lemma->size; ++ i) {
      const term_t atom = unsigned_term(lemma->data[i]);
      const variable_t atom_var = variable_db_get_variable_if_exists(mcsat->var_db, atom);
      assert(atom_var != variable_null);
      if (trail_has_value(mcsat->trail, atom_var)) {
        int_mset_add(&levels, trail_get_level(mcsat->trail, atom_var));
      }
    }
    weight = int_mset_get_list(&levels)->size;
    int_mset_destruct(&levels);
    break;
  }

  return weight;
}

/** Check propagation with Yices: reasons => x = subst */
static
void propagation_check(const ivector_t* reasons, term_t x, term_t subst) {
#ifdef THREAD_SAFE
   (void) reasons;
   (void) x;
   (void) subst;
   return;
#else
   context_t* ctx = _o_yices_new_context(NULL);
   for (uint32_t i = 0; i < reasons->size; ++i) {
     term_t literal = reasons->data[i];
     int32_t ret = _o_yices_assert_formula(ctx, literal);
     if (ret != 0) {
       // unsupported by regular yices
       fprintf(stderr, "skipping propagation (ret 1)\n");
       yices_print_error(stderr);
       _o_yices_free_context(ctx);
       return;
     }
   }
   term_t eq = _o_yices_eq(x, subst);
   int32_t ret = _o_yices_assert_formula(ctx, opposite_term(eq));
   if (ret != 0) {
     fprintf(stderr, "skipping propagation (ret 2)\n");
     yices_print_error(stderr);
     _o_yices_free_context(ctx);
     return;
   }
   smt_status_t result = check_context(ctx, NULL);
   (void) result;
   assert(result == YICES_STATUS_UNSAT);
   _o_yices_free_context(ctx);
#endif
}

static
uint32_t mcsat_compute_backtrack_level(mcsat_solver_t* mcsat, uint32_t level) {
  uint32_t backtrack_level = mcsat->trail->decision_level_base;
  if (backtrack_level < level)
    backtrack_level = level;
  if ((int32_t) backtrack_level <= mcsat->assumptions_decided_level)
    backtrack_level = mcsat->assumptions_decided_level;
  return backtrack_level;
}

/**
 * Input: literals that can evaluate to true (or false if negated)
 * Output: simplified literals that can evaluate to true and imply the input literals
 */
static
void mcsat_simplify_literals(mcsat_solver_t* mcsat, ivector_t* literals, bool literals_negated, ivector_t* out_literals) {
  for (uint32_t i = 0; i < literals->size; ++ i) {
    term_t disjunct = literals->data[i];
    if (literals_negated) {
      disjunct = opposite_term(disjunct);
    }
    term_kind_t kind = term_kind(mcsat->terms, disjunct);
    if (int_hset_member(&mcsat->internal_kinds, kind)) {
      uint32_t kind_i = kind;
      bool simplified = false;
      for (; !simplified && mcsat->kind_owners[kind_i] != MCSAT_MAX_PLUGINS; kind_i += NUM_TERM_KINDS) {
        plugin_t* plugin = mcsat->plugins[mcsat->kind_owners[kind_i]].plugin;
        if (plugin->simplify_conflict_literal) {
          simplified = plugin->simplify_conflict_literal(plugin, disjunct, out_literals);
        }
      }
      assert(simplified);
    } else {
      ivector_push(out_literals, disjunct);
    }
  }
}

static
term_t mcsat_analyze_final(mcsat_solver_t* mcsat, conflict_t* input_conflict) {
  tracer_t* trace = mcsat->ctx->trace;

  // First we try to massage the conflict into presentable form
  ivector_t literals;
  init_ivector(&literals, 0);
  conflict_get_negated_literals(input_conflict, &literals);

  assert(mcsat->trail->elements.size > 0);

  // A temporary copy of the trail to be destructed while resolution.
  // This is required by the conflict handling.
  mcsat_trail_t trail;
  trail_construct_copy(&trail, mcsat->trail);
  // Propagations below the base level (e.g., after a push) would keep their value
  // when popped, and block resolution of the variables below them (see #659)
  trail_flatten_below_base(&trail);

  conflict_t conflict;
  conflict_construct(&conflict, &literals, false, mcsat_evaluator_get(mcsat), mcsat->var_db, &trail, &mcsat->tm, trace);

  // Analyze while at least one variable at conflict level
  while (trail_size(&trail) > 0) {

    // Variable we might be resolving
    const variable_t var = trail_back(&trail);

    if (trace_enabled(trace, "mcsat::conflict")) {
      mcsat_trace_printf(trace, "current trail:\n");
      trail_print(&trail, trace->file);
      mcsat_trace_printf(trace, "current conflict: ");
      conflict_print(&conflict, trace->file);
      mcsat_trace_printf(trace, "var: ");
      variable_db_print_variable(mcsat->var_db, var, trace->file);
      mcsat_trace_printf(trace, "\n");
    }

    // Skip decisions
    if (trail_get_assignment_type(&trail, var) == DECISION) {
      trail_pop_decision(&trail);
      conflict_recompute_level_info(&conflict);
      continue;
    }

    // Skip the conflict variable (it was propagated)
    if (var == mcsat->variable_in_conflict) {
      trail_pop_propagation(&trail);
      conflict_recompute_level_info(&conflict);
      continue;
    }

    if (conflict_contains(&conflict, var)) {
      // Get the plugin that performed the propagation
      const uint32_t plugin_i = trail_get_source_id(&trail, var);
      plugin_t* plugin = NULL;
      if (plugin_i != MCSAT_MAX_PLUGINS) {
        plugin = mcsat->plugins[plugin_i].plugin;
      } else {
        plugin = NULL;
      }

      if (trace_enabled(trace, "mcsat::conflict")) {
        mcsat_trace_printf(trace, "resolving ");
        variable_db_print_variable(mcsat->var_db, var, trace->file);
        if (plugin) {
          mcsat_trace_printf(trace, " with %s\n", mcsat->plugins[plugin_i].plugin_name);
        } else {
          mcsat_trace_printf(trace, " with assertion\n");
        }
        mcsat_trace_printf(trace, "current conflict:\n");
        conflict_print(&conflict, trace->file);
      }

      // Resolve the variable
      term_t substitution;
      ivector_reset(&literals);
      if (plugin) {
        assert(plugin->explain_propagation);
        substitution = plugin->explain_propagation(plugin, var, &literals);
      } else {
        bool value = trail_get_boolean_value(&trail, var);
        substitution = value ? true_term : false_term;
      }
      conflict_resolve_propagation(&conflict, var, substitution, &literals);
    } else {
      // Continue with resolution
      trail_pop_propagation(&trail);
    }
  }

  if (trace_enabled(trace, "mcsat::conflict")) {
    mcsat_trace_printf(trace, "final conflict:\n");
    conflict_print(&conflict, trace->file);
  }

  trail_destruct(&trail);

  // Simplify the conflict literals
  ivector_t* final_literals = conflict_get_literals(&conflict);
  ivector_reset(&literals);
  mcsat_simplify_literals(mcsat, final_literals, true, &literals);

  // Construct the interpolant
  term_t interpolant = literals.size == 0 ? true_term : mk_and(&mcsat->tm, literals.size, literals.data);
  interpolant = opposite_term(interpolant);

  if (trace_enabled(trace, "mcsat::interpolant::check")) {
    value_t v = model_get_term_value(mcsat->assumptions_model, interpolant);
    bool interpolant_is_false = is_false(&mcsat->assumptions_model->vtbl, v);
    if (!interpolant_is_false) {
      fprintf(trace_out(trace), "model:\n");
      model_print(trace_out(trace), mcsat->assumptions_model);
      fprintf(trace_out(trace), "interpolant:\n");
      trace_term_ln(trace, conflict.terms, interpolant);
    }
    assert(interpolant_is_false);
  }

  // Remove temps
  delete_ivector(&literals);
  conflict_destruct(&conflict);

  if (trace_enabled(trace, "mcsat::conflict")) {
    mcsat_trace_printf(trace, "interpolant:\n");
    trace_term_ln(trace, conflict.terms, interpolant);
  }

  return interpolant;
}

static inline
void mcsat_set_interpolant_from_internal(mcsat_solver_t* mcsat, term_t interpolant) {
  mcsat->interpolant = preprocessor_unblast_term(&mcsat->preprocessor, interpolant);
}

static
bool mcsat_flatten_model_value(mcsat_solver_t* mcsat, value_table_t* vtbl, type_t tau, value_t value, ivector_t* out) {
  type_table_t* types = mcsat->types;
  const type_kind_t kind = type_kind(types, tau);

  if (value < 0) {
    return false;
  }

  if (kind == TUPLE_TYPE) {
    const tuple_type_t* tuple = tuple_type_desc(types, tau);

    if (!object_is_tuple(vtbl, value)) {
      return false;
    }
    value_tuple_t* tuple_value = vtbl_tuple(vtbl, value);
    if (tuple_value->nelems != tuple->nelem) {
      return false;
    }
    for (uint32_t i = 0; i < tuple->nelem; ++i) {
      if (!mcsat_flatten_model_value(mcsat, vtbl, tuple->elem[i], tuple_value->elem[i], out)) {
        return false;
      }
    }
    return true;
  }

  ivector_push(out, value);
  return true;
}

static
void mcsat_value_construct_from_typed_model_value(mcsat_value_t* mcsat_value, value_table_t* vtbl,
                                                  type_table_t* types, type_t tau, value_t value) {
  if (type_kind(types, tau) == SCALAR_TYPE) {
    value_unint_t* c = vtbl_unint(vtbl, value);
    rational_t q;

    /* Scalar values are decided by the rational plugin; the scalar
     * constant index is the corresponding integer value. */
    q_init(&q);
    q_set32(&q, c->index);
    mcsat_value_construct_rational(mcsat_value, &q);
    q_clear(&q);
  } else {
    mcsat_value_construct_from_value(mcsat_value, vtbl, value);
  }
}

static
bool mcsat_conflict_with_assumptions(mcsat_solver_t* mcsat, uint32_t conflict_level) {
  // If we decided some assumptions, then backtracked under that level
  if ((int32_t) conflict_level <= mcsat->assumptions_decided_level) {
    return true;
  }
  // If we haven't decided any assumptions yet but there is a conflict
  if (trail_is_at_base_level(mcsat->trail) && mcsat->assumption_vars.size > 0) {
    return true;
  }
  return false;
}

static
void mcsat_assumption_conflict_calc_interpolant(mcsat_solver_t* mcsat)
{
  if (mcsat->plugin_in_conflict) {
    ivector_t reason;
    init_ivector(&reason, 0);

    const uint32_t plugin_i = mcsat->plugin_in_conflict->ctx.plugin_id;
    plugin_t* plugin = mcsat->plugins[plugin_i].plugin;
    const term_t t = plugin->explain_propagation(plugin, mcsat->variable_in_conflict, &reason);
    const term_t x = variable_db_get_term(mcsat->var_db, mcsat->variable_in_conflict);
    const term_t x_eq_t = mk_eq(&mcsat->tm, x, t);
    // reason => x_eq_t is valid
    // reason && x_eq_t evaluates to false with assumptions
    // but x_eq_t evaluates to true with trail
    ivector_push(&reason, opposite_term(x_eq_t));

    conflict_t conflict;
    conflict_construct(&conflict, &reason, false, mcsat_evaluator_get(mcsat), mcsat->var_db, mcsat->trail, &mcsat->tm, mcsat->ctx->trace);
    mcsat_set_interpolant_from_internal(mcsat, mcsat_analyze_final(mcsat, &conflict));
    conflict_destruct(&conflict);
    delete_ivector(&reason);
  } else {
    // an assertion, interpolant is !assertion
    const term_t interpolant = variable_db_get_term(mcsat->var_db, mcsat->variable_in_conflict);
    const bool value = trail_get_boolean_value(mcsat->trail, mcsat->variable_in_conflict);
    mcsat_set_interpolant_from_internal(mcsat, value ? interpolant : opposite_term(interpolant));
  }
}

static
void mcsat_analyze_conflicts(mcsat_solver_t* mcsat, uint32_t* restart_resource) {

  tracer_t* trace = mcsat->ctx->trace;

  if (trace_enabled(trace, "mcsat::conflict")) {
    mcsat_trace_printf(trace, "================= new conflict =================\n");
    if (mcsat->plugin_in_conflict) {
      mcsat_trace_printf(trace, "analyzing conflict from %s\n", mcsat->plugin_in_conflict->plugin_name);
    } else {
      mcsat_trace_printf(trace, "analyzing conflict from assertion\n");
    }
    mcsat_trace_printf(trace, "trail: ");
    trail_print(mcsat->trail, trace->file);
  }

  // Get the initial conflict
  if (mcsat->variable_in_conflict != variable_null) {
    // This conflict happened because an assumption conflicts with an already
    // propagated value. We're unsat here, but we need to produce a clause
    if (mcsat->ctx->mcsat_options.model_interpolation) {
      mcsat_assumption_conflict_calc_interpolant(mcsat);
      assert(mcsat->interpolant != NULL_TERM);
    }
    mcsat->status = YICES_STATUS_UNSAT;
    mcsat->variable_in_conflict = variable_null;
    // Assumption conflict can trigger this fast-path before the generic
    // assumption-conflict cleanup below. Restore the trail to base level so
    // context_pop remains valid after check-with-assumptions.
    if (mcsat->assumptions_decided_level >= 0) {
      mcsat->assumptions_decided_level = -1;
      mcsat_backtrack_to(mcsat, mcsat->trail->decision_level_base, false);
    }
    return;
  }

  // Plugin that's in conflict
  assert(mcsat->plugin_in_conflict);
  uint32_t plugin_i = mcsat->plugin_in_conflict->ctx.plugin_id;
  plugin_t* plugin = mcsat->plugins[plugin_i].plugin;

  // Get the conflict reasons
  ivector_t reason;
  init_ivector(&reason, 0);
  assert(plugin->get_conflict);
  plugin->get_conflict(plugin, &reason);

  // Construct the conflict
  conflict_t conflict;
  conflict_construct(&conflict, &reason, true, mcsat_evaluator_get(mcsat), mcsat->var_db, mcsat->trail, &mcsat->tm, mcsat->ctx->trace);
  if (trace_enabled(trace, "mcsat::conflict::check")) {
    // Don't check bool conflicts: they are implied by the formula (clauses)
    if (plugin_i != mcsat->bool_plugin_id) {
      conflict_check(&conflict);
    }
  }
  statistic_avg_add(mcsat->solver_stats.avg_conflict_size, conflict.disjuncts.element_list.size);

  if (trace_enabled(trace, "mcsat::conflict") || trace_enabled(trace, "mcsat::lemma")) {
    mcsat_trace_printf(trace, "conflict from %s\n", mcsat->plugins[plugin_i].plugin_name);
    conflict_print(&conflict, trace->file);
  }

  // Get the level of the conflict and backtrack to it
  uint32_t conflict_level = conflict_get_level(&conflict);
  // Backtrack max(base, assumptions, conflict)
  uint32_t backtrack_level = mcsat_compute_backtrack_level(mcsat, conflict_level);
  mcsat_backtrack_to(mcsat, backtrack_level, false);

  term_t decision_bound = NULL_TERM;

  // Analyze while at least one variable at conflict level
  while (true) {

    if (mcsat_conflict_with_assumptions(mcsat, conflict_level)) {
      // Resolved below assumptions, we're done
      break;
    }

    if (conflict_level <= mcsat->trail->decision_level_base) {
      // Resolved all the way
      break;
    }

    if (conflict_get_top_level_vars_count(&conflict) == 1) {
      // UIP-like situation, we can quit as long as we make progress, as in
      // the following cases:
      //
      // Assume finite basis B, with max{ term_size(t) | t in B } = M
      //
      // Termination based on weight(trail) = [..., weight(e), ...]
      // - weight(propagation) = M + 1
      // - weight(t -> d) = term_size(t)
      //
      // Max lex trail assuming finite basis:
      // - [prop, ..., prop, decide variables/terms by term size]
      //
      // Termination, after we resolve, the weight goes up:
      //
      // Examples:
      //   weight([b  , x -> T, y -> 0, (y + x < 0) -> 0]) =
      //          [M+1, 1     , 1     , 5]
      //
      // [backjump-learn]
      //   - Only one conflict literal contains the top variable.
      //   * weight increases by replacing decision with propagation (M+1)
      // [backjump-decide]
      //   - More than one conflict literal contains the top variable.
      //   - Top variable is decision t1 -> v
      //   - Replace with decision t2 -> v where t2 is larger than t1
      //   * weight increases by replacing decision with a heavier decision
      const variable_t top_var = conflict_get_top_level_var(&conflict);

      if (trace_enabled(trace, "mcsat::conflict")) {
        mcsat_trace_printf(trace, "--------------------------\n");
        mcsat_trace_printf(trace, "potential UIP:\n");
        variable_db_print_variable(mcsat->var_db, top_var, trace_out(trace));
        mcsat_trace_printf(trace, "\nconflict:\n");
        conflict_print(&conflict, trace->file);
        mcsat_trace_printf(trace, "trail:\n");
        trail_print(mcsat->trail, trace_out(trace));
        mcsat_trace_printf(trace, "--------------------------\n");
      }

      // [backjump-learn]
      const uint32_t top_var_lits = conflict_get_literal_count_of(&conflict, top_var);
      if (top_var_lits == 1) {
        (*mcsat->solver_stats.backjump_learn) ++;
        if (trace_enabled(trace, "mcsat::conflict"))
          mcsat_trace_printf(trace, "[backjump-learn]\n");
        break;
      }
      // [backjump-decide]
      const assignment_type_t top_var_type = trail_get_assignment_type(mcsat->trail, top_var);
      if (top_var_type == DECISION) {
        // assert(variable_db_get_term(mcsat->var_db, top_var) < conflict_get_max_literal_of(&conflict, top_var));
        decision_bound = variable_db_get_term(mcsat->var_db, top_var);
        (*mcsat->solver_stats.backjump_decide) ++;
        if (trace_enabled(trace, "mcsat::conflict"))
          mcsat_trace_printf(trace, "[backjump-decide]\n");
        break;
      }
    }

    if (trace_enabled(trace, "mcsat::conflict")) {
      mcsat_trace_printf(trace, "current trail:\n");
      trail_print(mcsat->trail, trace->file);
      mcsat_trace_printf(trace, "current conflict: ");
      conflict_print(&conflict, trace->file);
    }

    // Current variable
    const variable_t var = trail_back(mcsat->trail);
    assert(trail_get_assignment_type(mcsat->trail, var) != DECISION);

    // Resolve if in the conflict and current level
    if (conflict_contains(&conflict, var)) {
      assert(trail_get_assignment_type(mcsat->trail, var) == PROPAGATION);

      // Get the plugin that performed the propagation
      plugin_i = trail_get_source_id(mcsat->trail, var);
      plugin = mcsat->plugins[plugin_i].plugin;

      if (trace_enabled(trace, "mcsat::conflict")) {
        mcsat_trace_printf(trace, "resolving ");
        variable_db_print_variable(mcsat->var_db, var, trace->file);
        mcsat_trace_printf(trace, " with %s\n", mcsat->plugins[plugin_i].plugin_name);
        mcsat_trace_printf(trace, "current conflict:\n");
        conflict_print(&conflict, trace->file);
      }

      // Resolve the variable
      ivector_reset(&reason);
      assert(plugin->explain_propagation);
      const term_t substitution = plugin->explain_propagation(plugin, var, &reason);
      if (trace_enabled(trace, "mcsat::propagation::check")) {
        if (plugin_i != mcsat->bool_plugin_id) {
          term_t var_term = variable_db_get_term(mcsat->var_db, var);
          propagation_check(&reason, var_term, substitution);
        } else {
          mcsat_trace_printf(trace,"skipping propagation (bool)\n");
        }
      }
      conflict_resolve_propagation(&conflict, var, substitution, &reason);
      // The trail pops with the resolution step
    } else {
      // Have to pop the trail manually
      trail_pop_propagation(mcsat->trail);
      assert(!conflict_contains_as_top(&conflict, var));
    }

    if (conflict_get_top_level_vars_count(&conflict) == 0) {
      // We have resolved the conflict even lower
      conflict_recompute_level_info(&conflict);
      conflict_level = conflict_get_level(&conflict);
      backtrack_level = mcsat_compute_backtrack_level(mcsat, conflict_level);
      mcsat_backtrack_to(mcsat, backtrack_level, false);
    }
  }

  if (trace_enabled(trace, "mcsat::conflict")) {
    mcsat_trace_printf(trace, "current conflict: ");
    conflict_print(&conflict, trace->file);
  }

  if (mcsat_conflict_with_assumptions(mcsat, conflict_level)) {
    mcsat->status = YICES_STATUS_UNSAT;
    if (mcsat->ctx->mcsat_options.model_interpolation) {
      mcsat_set_interpolant_from_internal(mcsat, mcsat_analyze_final(mcsat, &conflict));
    }
    mcsat->assumptions_decided_level = -1;
    mcsat_backtrack_to(mcsat, mcsat->trail->decision_level_base, false);
  } else if (conflict_level <= mcsat->trail->decision_level_base) {
    mcsat->status = YICES_STATUS_UNSAT;
  } else {
    assert(conflict_get_top_level_vars_count(&conflict) == 1);
    // We should still be in conflict, so back out
    assert(conflict.level == mcsat->trail->decision_level);
    mcsat_backtrack_to(mcsat, mcsat->trail->decision_level - 1, true);

    // Get the literals
    ivector_t* conflict_disjuncts = conflict_get_literals(&conflict);

    if (trace_enabled(trace, "mcsat::conflict")) {
      mcsat_trace_printf(trace, "conflict_disjuncts:\n");
      for (uint32_t i = 0; i < conflict_disjuncts->size; ++i) {
        mcsat_trace_printf(trace, "[%u]: ", i);
        trace_term_ln(trace, mcsat->ctx->terms, conflict_disjuncts->data[i]);
      }
    }

    // Now add the lemma
    mcsat_add_lemma(mcsat, conflict_disjuncts, decision_bound);

    // Use resources based on conflict size
    *restart_resource += mcsat_get_lemma_weight(mcsat, conflict_disjuncts,
        mcsat->heuristic_params.lemma_restart_weight_type);

    // Bump the variables
    mcsat_bump_variables_mset(mcsat, conflict_get_variables_all(&conflict));

    if (trace_enabled(trace, "mcsat::conflict::trail")) {
      mcsat_trace_printf(trace, "trail: ");
      trail_print(mcsat->trail, trace->file);
    }
  }

  delete_ivector(&reason);
  conflict_destruct(&conflict);
}

static
bool mcsat_decide_assumption(mcsat_solver_t* mcsat, value_table_t* vtbl) {
  assert(!mcsat->trail->inconsistent);
  assert(mcsat->assumption_vars.size == mcsat->assumption_values.size);

  mcsat_value_t var_mdl_value;

  plugin_trail_token_t decision_token;

  bool assumption_decided = false;
  for (; !assumption_decided && mcsat->assumption_i < mcsat->assumption_vars.size; mcsat->assumption_i ++) {

    // Break if any conflicts
    if (mcsat->trail->inconsistent) {
      break;
    }
    if (mcsat->variable_in_conflict != variable_null) {
      break;
    }

    const variable_t var = mcsat->assumption_vars.data[mcsat->assumption_i];
    const term_t var_term = variable_db_get_term(mcsat->var_db, var);
    const value_t value = mcsat->assumption_values.data[mcsat->assumption_i];
    assert(var != variable_null);
    // Get the owner that will 'decide' the value of the variable
    const uint32_t plugin_i = mcsat->decision_makers[variable_db_get_type_kind(mcsat->var_db, var)];
    assert(plugin_i != MCSAT_MAX_PLUGINS);
    // The given value for the flattened assumption leaf
    mcsat_value_construct_from_typed_model_value(&var_mdl_value, vtbl, mcsat->types,
                                                 term_type(mcsat->terms, var_term), value);

    if (trace_enabled(mcsat->ctx->trace, "mcsat::decide")) {
      mcsat_trace_printf(mcsat->ctx->trace, "mcsat_decide_assumption(): with %s\n", mcsat->plugins[plugin_i].plugin_name);
      mcsat_trace_printf(mcsat->ctx->trace, "mcsat_decide_assumption(): variable ");
      variable_db_print_variable(mcsat->var_db, var, trace_out(mcsat->ctx->trace));
      mcsat_trace_printf(mcsat->ctx->trace, "\n");
    }

    // If the variable already has a value in the trail check for consistency
    if (trail_has_value(mcsat->trail, var)) {
      // If the value is different from given value, we are in conflict
      assert(trail_get_assignment_type(mcsat->trail, var) == PROPAGATION);
      const mcsat_value_t* var_trail_value = trail_get_value(mcsat->trail, var);
      const bool eq = mcsat_value_eq(&var_mdl_value, var_trail_value);
      if (!eq) {
        // Who propagated the value (MCSAT_MAX_PLUGINS if an assertion)
        const uint32_t prop_plugin_i = trail_get_source_id(mcsat->trail, var);
        if (prop_plugin_i == MCSAT_MAX_PLUGINS) {
          mcsat->plugin_in_conflict = NULL;
        } else {
          mcsat->plugin_in_conflict = mcsat->plugins[prop_plugin_i].plugin_ctx;
        }
        mcsat->variable_in_conflict = var;
      }
    } else {
      // Plugin used to check/decide
      plugin_t* plugin = mcsat->plugins[plugin_i].plugin;
      // Check if the decision is consistent (will report conflict if not)
      if (!mcsat->trail->inconsistent) {
        // Construct the token
        trail_token_construct(&decision_token, mcsat->plugins[plugin_i].plugin_ctx, var);
        // Decide with the owner plugin
        mcsat_push_internal(mcsat);
        assert(plugin->decide_assignment);
        plugin->decide_assignment(plugin, var, &var_mdl_value, (trail_token_t*) &decision_token);

        // If decided, we're done
        assert(decision_token.used);
        if (trace_enabled(mcsat->ctx->trace, "mcsat::decide")) {
          FILE* out = trace_out(mcsat->ctx->trace);
          fprintf(out, "mcsat_decide_assumption(): value = ");
          mcsat_value_print(trail_get_value(mcsat->trail, var), out);
          fprintf(out, "\n");
        }
        // We've decided something!
        assumption_decided = true;
        mcsat->assumptions_decided_level = mcsat->trail->decision_level;
      }
    }

    // Remove temp
    mcsat_value_destruct(&var_mdl_value);
  }

  return assumption_decided;
}

/**
 * Finds the correct plugin for var and asks it to make a decision.
 * Returns true if a decision was made on var.
 */
static
bool mcsat_decide_var(mcsat_solver_t* mcsat, variable_t var, bool force_decision) {
  // must be a valid variable that is not yet decided upon
  assert(var != variable_null);
  assert(!trail_has_value(mcsat->trail, var));

  plugin_trail_token_t decision_token;
  bool made_decision = false;

  // Get the owner that will decide that value of the variable
  const uint32_t i = mcsat->decision_makers[variable_db_get_type_kind(mcsat->var_db, var)];
  assert(i != MCSAT_MAX_PLUGINS);
  // Construct the token
  trail_token_construct(&decision_token, mcsat->plugins[i].plugin_ctx, var);
  // Decide
  if (trace_enabled(mcsat->ctx->trace, "mcsat::decide")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_decide(): with %s\n", mcsat->plugins[i].plugin_name);
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_decide(): variable ");
    variable_db_print_variable(mcsat->var_db, var, trace_out(mcsat->ctx->trace));
    mcsat_trace_printf(mcsat->ctx->trace, "\n");
  }
  plugin_t* plugin = mcsat->plugins[i].plugin;

  // Ask the owner to decide
  mcsat_push_internal(mcsat);
  assert(plugin->decide);
  plugin->decide(plugin, var, (trail_token_t*) &decision_token, force_decision);

  if (decision_token.used == 0) {
    // If not decided, remember and go on
    made_decision = false;
    mcsat_pop_internal(mcsat);
  } else {
    made_decision = true;
    // Decided, we can continue with the search
    (*mcsat->solver_stats.decisions)++;
    // Plugins are not allowed to cheat and decide on another variable
    assert(trail_has_value(mcsat->trail, var));
    if (trace_enabled(mcsat->ctx->trace, "mcsat::decide")) {
      FILE* out = trace_out(mcsat->ctx->trace);
      fprintf(out, "mcsat_decide(): value = ");
      mcsat_value_print(trail_get_value(mcsat->trail, var), out);
      fprintf(out, "\n");
    }
  }

  // a forced decision implies a made decision
  assert(!force_decision || made_decision);
  return made_decision;
}

/**
 * Decides a variable using one of the plugins. Returns true if a variable
 * has been decided, or a conflict detected.
 */
static
bool mcsat_decide(mcsat_solver_t* mcsat) {

  assert(!mcsat->trail->inconsistent);

  ivector_t skipped_variables; // Variables we took from the queue but plugin didn't decide
  init_ivector(&skipped_variables, 0);

  variable_t var;
  bool force_decision = false;
  const double rand_freq = mcsat->heuristic_params.random_decision_freq;

  while (true) {
    var = variable_null;
    bool aux_choice = true; // indicates that var was not taken from the queue

    // Use the top variables first
    for (uint32_t i = 0; i < mcsat->top_decision_vars.size; ++i) {
      var = mcsat->top_decision_vars.data[i];
      assert(var != variable_null);
      if (!trail_has_value(mcsat->trail, var)) {
        force_decision = true;
        break;
      }
      var = variable_null;
    }

    // If there is a fixed order that was passed in, try that
    if (var == variable_null) {
      const ivector_t* order = &mcsat->ctx->mcsat_var_order;
      if (order->size > 0) {
        if (trace_enabled(mcsat->ctx->trace, "mcsat::decide")) {
          FILE* out = trace_out(mcsat->ctx->trace);
          fprintf(out, "mcsat_decide(): var_order is ");
          for (uint32_t i = 0; i < order->size; ++ i) {
            term_print_to_file(out, mcsat->ctx->terms, order->data[i]);
            fprintf(out, " ");
          }
          fprintf(out, "\n");
        }
        for (uint32_t i = 0; var == variable_null && i < order->size; ++i) {
          term_t ovar_term = order->data[i];
          variable_t ovar = variable_db_get_variable_if_exists(mcsat->var_db, ovar_term);
          if (ovar == variable_null) continue; // Some variables are not used
          if (!trail_has_value(mcsat->trail, ovar)) {
            var = ovar;
            force_decision = true;
          }
        }
      }
    }

    // then try the variables a plugin requested
    if (var == variable_null) {
      while (!int_queue_is_empty(&mcsat->hinted_decision_vars)) {
        var = int_queue_pop(&mcsat->hinted_decision_vars);
        assert(var != variable_null);
        if (!trail_has_value(mcsat->trail, var)) {
          force_decision = true;
          break;
        }
        var = variable_null;
      }
    }

    // Random decision
    if (var == variable_null && rand_freq > 0.0) {
      double* seed = &mcsat->heuristic_params.random_decision_seed;
      if (drand(seed) < rand_freq && !var_queue_is_empty(&mcsat->var_queue)) {
        var = var_queue_random(&mcsat->var_queue, seed);
        if (trail_has_value(mcsat->trail, var)) {
          var = variable_null;
        }
      }
    }

    if (var == variable_null) {
      // No auxiliary choice performed
      aux_choice = false;
    }

    // Use the queue
    while (!var_queue_is_empty(&mcsat->var_queue) && var == variable_null) {
      // Get the next variable from the queue
      var = var_queue_pop(&mcsat->var_queue);
      // If already assigned go on
      if (trail_has_value(mcsat->trail, var)) {
        if (trace_enabled(mcsat->ctx->trace, "mcsat::decide")) {
          FILE *out = trace_out(mcsat->ctx->trace);
          fprintf(out, "mcsat_decide(): skipping ");
          variable_db_print_variable(mcsat->var_db, var, out);
          fprintf(out, "\n");
        }
        var = variable_null;
        continue;
      }
    }

    if (var != variable_null) {
      bool made_decision = mcsat_decide_var(mcsat, var, force_decision);
      if (made_decision) {
        break;
      } else if (!aux_choice) {
        ivector_push(&skipped_variables, var);
      }
    } else {
      assert(!aux_choice);
      // No variables left to decide
      if (skipped_variables.size == 0) {
        // Didn't skip any, we're done
        break;
      } else {
        // Put the skipped back in the queue, and continue but force next decision
        for (uint32_t i = 0; i < skipped_variables.size; ++ i) {
          var_queue_insert(&mcsat->var_queue, skipped_variables.data[i]);
        }
        ivector_reset(&skipped_variables);
        force_decision = true;
      }
    }
  }

  // Put any skipped variables back into the queue
  if (skipped_variables.size > 0) {
    // If we skipped some, we had to decided one, we put the skipped scores to
    // the decided score
    assert(var != variable_null);
    double var_score = var_queue_get_activity(&mcsat->var_queue, var);
    for (uint32_t i = 0; i < skipped_variables.size; ++ i) {
      variable_t skipped_var = skipped_variables.data[i];
      var_queue_set_activity(&mcsat->var_queue, skipped_var, var_score);
      var_queue_insert(&mcsat->var_queue, skipped_var);
    }
  }

  delete_ivector(&skipped_variables);

  return var != variable_null;
}

typedef struct {
  uint32_t u, v;
  uint32_t restart_threshold;
  uint32_t interval;
} luby_t;

static inline
void luby_init(luby_t* luby, uint32_t interval) {
  luby->u = 1;
  luby->v = 1;
  luby->restart_threshold = interval;
  luby->interval = interval;
}

static inline
void luby_next(luby_t* luby) {
  if ((luby->u & -luby->u) == luby->v) {
    luby->u ++;
    luby->v = 1;
  } else {
    luby->v <<= 1;
  }
  luby->restart_threshold = luby->v * luby->interval;
}

static
bool mcsat_check_model(mcsat_solver_t* mcsat, bool assert) {
  (void) assert;
  // Check models
  model_t model;
  init_model(&model, mcsat->terms, true);
  mcsat_build_model(mcsat, &model);
  bool assertion_is_true = true;
  for (uint32_t i = 0; i < mcsat->assertion_terms_original.size; ++i) {
    const term_t assertion = mcsat->assertion_terms_original.data[i];
    int32_t code = 0;
    assertion_is_true = formula_holds_in_model(&model, assertion, &code);
    if (code < 0) {
      // The evaluator can't decide the assertion
      trace_printf(mcsat->ctx->trace, 1, "Could not evaluate assertion in model (error %d): ", code);
      trace_pp_term(mcsat->ctx->trace, 1, mcsat->terms, assertion);
      assertion_is_true = true;
      continue;
    }
    if (!assertion_is_true) {
      FILE *out = trace_out(mcsat->ctx->trace);
      fprintf(out, "Assertion not true in model: ");
      trace_term_ln(mcsat->ctx->trace, mcsat->terms, assertion);
      fprintf(out, "In model:\n");
      model_print(out, &model);
      break;
    }
  }
  delete_model(&model);
  assert(!assert || assertion_is_true);
  return assertion_is_true;
}

static
void mcsat_assert_formulas_internal(mcsat_solver_t* mcsat, uint32_t n, const term_t *f, bool preprocess,
                                    bool assumption_obligation);

/**
 * Assert the lemmas that the plugins reported during the search and that are
 * not asserted yet. Example: the NA plugin reports (or (= d c0) ... (= d cn))
 * for a diff witness d of a scalar type that the UF plugin makes during the
 * search. Assertions are made at the base level, so this backtracks to the
 * base level first. Returns false if there is no such lemma.
 *
 * The lemmas are not preprocessed: their terms are already registered. The
 * preprocessor would solve (= d c0) for d, which it has not seen, and drop it.
 */
static
bool mcsat_assert_search_lemmas(mcsat_solver_t* mcsat) {
  if (mcsat->plugin_lemmas.size == 0 &&
      mcsat->plugin_definition_lemmas_i == mcsat->plugin_definition_lemmas.size) {
    return false;
  }
  mcsat->assumptions_decided_level = -1;
  mcsat->assumption_i = 0;
  mcsat_backtrack_to(mcsat, mcsat->trail->decision_level_base, false);
  mcsat_assert_formulas_internal(mcsat, 0, NULL, false, false);
  return true;
}

static
void mcsat_add_assumption_leaf(mcsat_solver_t* mcsat, term_t x, value_t value) {
  bool old_registration_roots_are_assumptions =
      equality_sensitivity_set_registration_roots_are_assumptions(&mcsat->eqsens, true);
  variable_t x_var = variable_db_get_variable(mcsat->var_db, unsigned_term(x));
  equality_sensitivity_note_assumption_root(&mcsat->eqsens, x);
  ivector_push(&mcsat->assumption_vars, x_var);
  ivector_push(&mcsat->assumption_values, value);
  mcsat_process_registration_queue(mcsat);
  equality_sensitivity_set_registration_roots_are_assumptions(&mcsat->eqsens,
      old_registration_roots_are_assumptions);
}

static
bool mcsat_collect_tuple_leaves_and_values(mcsat_solver_t* mcsat, model_t* mdl, term_t x,
                                           ivector_t* leaves, ivector_t* values) {
  value_table_t* vtbl = model_get_vtbl(mdl);

  preprocessor_tuple_blast(&mcsat->preprocessor, x, leaves);
  return mcsat_flatten_model_value(mcsat, vtbl, term_type(mcsat->terms, x),
                                   model_get_term_value(mdl, x), values) &&
         leaves->size == values->size;
}

static
void mcsat_add_tuple_assumption_leaves(mcsat_solver_t* mcsat, model_t* mdl, term_t x) {
  ivector_t leaves, values;

  init_ivector(&leaves, 0);
  init_ivector(&values, 0);

  if (!mcsat_collect_tuple_leaves_and_values(mcsat, mdl, x, &leaves, &values)) {
    /* Defensive path for malformed user models: API validation has already
     * rejected unsupported tuple leaf types before solver entry. */
    delete_ivector(&values);
    delete_ivector(&leaves);
    longjmp(*mcsat->exception, MCSAT_EXCEPTION_UNSUPPORTED_THEORY);
  }

  for (uint32_t i = 0; i < leaves.size; ++i) {
    const term_t leaf = leaves.data[i];
    const term_t leaf_pre = preprocessor_apply(&mcsat->preprocessor, leaf, NULL, true);
    if (leaf != leaf_pre) {
      /* As with scalar assumptions, keep the original public assumption leaf
       * decidable while preserving substitutions learned during preprocessing. */
      term_t eq = mk_eq(&mcsat->tm, leaf, leaf_pre);
      mcsat_assert_formulas_internal(mcsat, 1, &eq, false, true);
    }
    mcsat_add_assumption_leaf(mcsat, leaf, values.data[i]);
  }

  delete_ivector(&values);
  delete_ivector(&leaves);
}

static
void mcsat_set_hint_leaf(mcsat_solver_t* mcsat, value_table_t* vtbl, term_t x, value_t x_value) {
  variable_t x_var = variable_db_get_variable(mcsat->var_db, unsigned_term(x));
  mcsat_value_t value;

  mcsat_value_construct_from_typed_model_value(&value, vtbl, mcsat->types, term_type(mcsat->terms, x), x_value);
  trail_set_cached_value(mcsat->trail, x_var, &value);
  mcsat_value_destruct(&value);
}

static
void mcsat_set_tuple_hint_leaves(mcsat_solver_t* mcsat, model_t* mdl, term_t x) {
  value_table_t* vtbl = model_get_vtbl(mdl);
  ivector_t leaves, values;

  init_ivector(&leaves, 0);
  init_ivector(&values, 0);

  if (!mcsat_collect_tuple_leaves_and_values(mcsat, mdl, x, &leaves, &values)) {
    /* Defensive path for malformed user models: API validation has already
     * rejected unsupported tuple leaf types before solver entry. */
    delete_ivector(&values);
    delete_ivector(&leaves);
    longjmp(*mcsat->exception, MCSAT_EXCEPTION_UNSUPPORTED_THEORY);
  }

  /* Hints are advisory cache entries, not assumption decisions. No
   * preprocessor_apply/equality assertion is needed here: if a leaf was
   * substituted, search can ignore or overwrite the stale cached hint. */
  for (uint32_t i = 0; i < leaves.size; ++i) {
    mcsat_set_hint_leaf(mcsat, vtbl, leaves.data[i], values.data[i]);
  }

  delete_ivector(&values);
  delete_ivector(&leaves);
}

void mcsat_set_model_hint(mcsat_solver_t* mcsat, model_t* mdl, uint32_t n_mdl_filter,
                          const term_t mdl_filter[]) {
  bool old_record_registration_roots;

  if (n_mdl_filter == 0) {
    return;
  }

  assert(mdl != NULL);
  assert(mdl_filter != NULL);

  trail_clear_cache(mcsat->trail);
  trail_update_extra_cache(mcsat->trail);

  for (uint32_t i = 0; i < n_mdl_filter; ++i) {
    term_t x = mdl_filter[i];
    assert(term_kind(mcsat->terms, x) == UNINTERPRETED_TERM || term_kind(mcsat->terms, x) == VARIABLE);
    assert(is_pos_term(x));

    if (term_type_kind(mcsat->terms, x) == TUPLE_TYPE) {
      mcsat_set_tuple_hint_leaves(mcsat, mdl, x);
    } else {
      mcsat_set_hint_leaf(mcsat, model_get_vtbl(mdl), x, model_get_term_value(mdl, x));
    }
  }

  old_record_registration_roots =
      equality_sensitivity_set_record_registration_roots(&mcsat->eqsens, false);
  mcsat_process_registration_queue(mcsat);
  equality_sensitivity_set_record_registration_roots(&mcsat->eqsens,
      old_record_registration_roots);
}

static
void mcsat_set_initial_var_order(mcsat_solver_t* mcsat) {
  const ivector_t* vars = &mcsat->ctx->mcsat_initial_var_order;
  uint32_t n = vars->size;
  if (n == 0) {
    return;
  }

  assert(vars != NULL);

  for (uint32_t i = 0; i < n; ++i) {
    const term_t x = vars->data[i];
    assert(term_kind(mcsat->terms, x) == UNINTERPRETED_TERM || term_kind(mcsat->terms, x) == VARIABLE);
    const variable_t v = variable_db_get_variable(mcsat->var_db, unsigned_term(x));
    int_queue_push(&mcsat->hinted_decision_vars, v);
    mcsat_process_registration_queue(mcsat);
  }
}

void mcsat_solve(mcsat_solver_t* mcsat, const param_t *params, model_t* mdl, uint32_t n_assumptions, const term_t assumptions[]) {

  uint32_t restart_resource;
  luby_t luby;

  // Make sure we have variables for all the assumptions
  if (n_assumptions > 0) {
    if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
      mcsat_trace_printf(mcsat->ctx->trace, "solving with assumptions\n");
    }
    assert(mcsat->assumption_vars.size == 0);
    assert(mcsat->assumption_values.size == 0);
    for (uint32_t i = 0; i < n_assumptions; ++ i) {
      // Apply the pre-processor. If the variable is substituted, we
      // need to add the equality x = t
      term_t x = assumptions[i];
      assert(term_kind(mcsat->terms, x) == UNINTERPRETED_TERM || term_kind(mcsat->terms, x) == VARIABLE);
      assert(is_pos_term(x));
      if (term_type_kind(mcsat->terms, x) == TUPLE_TYPE) {
        mcsat_add_tuple_assumption_leaves(mcsat, mdl, x);
      } else {
        term_t x_pre = preprocessor_apply(&mcsat->preprocessor, x, NULL, true);
        if (x != x_pre) {
          // Assert x = t although we solved it already :(
          term_t eq = mk_eq(&mcsat->tm, x, x_pre);
          mcsat_assert_formulas_internal(mcsat, 1, &eq, false, true);
        }
        // Make sure the variable is registered (maybe it doesn't appear in assertions)
        mcsat_add_assumption_leaf(mcsat, x, model_get_term_value(mdl, x));
      }
    }
  }

  // Initialize assumption info
  mcsat->interpolant = NULL_TERM;
  mcsat->variable_in_conflict = variable_null;
  mcsat->assumption_i = 0;
  mcsat->assumptions_decided_level = -1;
  mcsat->assumptions_model = mdl;

  // Start the search
  mcsat->status = YICES_STATUS_SEARCHING;

  // If we're already unsat, just return
  if (!mcsat_is_consistent(mcsat)) {
    /* false_term is already in the public world */
    mcsat->interpolant = false_term;
    mcsat->status = YICES_STATUS_UNSAT;
    assert(int_queue_is_empty(&mcsat->registration_queue));
    goto solve_done;
  }

  if (trace_enabled(mcsat->ctx->trace, "mcsat::solve")) {
    static int count = 0;
    mcsat_trace_printf(mcsat->ctx->trace, "solve %d\n", count ++);
  }

  // Remember existing terms
  mcsat->terms_size_on_solver_entry = nterms(mcsat->terms);

  // Initialize for search
  mcsat_heuristics_init(mcsat, params);
  mcsat_set_initial_var_order(mcsat);
  mcsat_prepare_search(mcsat);
  mcsat_notify_plugins(mcsat, MCSAT_SOLVER_START);

  // Initialize the Luby sequence with interval 10
  restart_resource = 0;
  luby_init(&luby, mcsat->heuristic_params.restart_interval);

  // recache parameters
  uint32_t recache_limit = (*mcsat->solver_stats.conflicts) + mcsat->heuristic_params.recache_initial_delay;
  uint32_t recache_round = 0;

  // TODO decide whether to do a l2o at the beginning?
  //l2o_run(&mcsat->l2o, mcsat->trail, false);

  // Whether to run learning
  bool learning = true;

  while (!mcsat->stop_search) {

    // Do we restart
    if (mcsat_is_consistent(mcsat) && restart_resource > luby.restart_threshold) {
      restart_resource = 0;
      luby_next(&luby);
      mcsat_request_restart(mcsat);

    }

    // Process any outstanding requests
    mcsat_process_requests(mcsat);

    // Do propagation
    mcsat_propagate(mcsat, learning);
    learning = false;

    // If inconsistent, analyze the conflict
    if (!mcsat_is_consistent(mcsat)) {
      goto conflict;
    }

    if (trail_is_at_base_level(mcsat->trail) && (*mcsat->solver_stats.conflicts) > recache_limit) {
      // printf("\n*mcsat->solver_stats.conflicts: %d", *mcsat->solver_stats.conflicts);
      ++recache_round;
      mcsat_request_recache(mcsat);
      double l = log10(recache_round + 9);
      recache_limit = (*mcsat->solver_stats.conflicts) +
                      (recache_round * l * l * l *
                       mcsat->heuristic_params.recache_interval);
    }

    // If any requests, process them and go again
    if (mcsat->pending_requests) {
      continue;
    }

    // Should we decide on an assumption
    bool assumption_decided = mcsat_decide_assumption(mcsat, mdl != NULL ? model_get_vtbl(mdl) : NULL);
    if (assumption_decided) {
      continue;
    }

    // If inconsistent, analyze the conflict
    if (!mcsat_is_consistent(mcsat)) {
      goto conflict;
    }

    // Time to make a decision
    bool variable_decided = mcsat_decide(mcsat);

    // Decision made, continue with the search
    if (variable_decided) {
      continue;
    }

    // If inconsistent, analyze the conflict
    if (!mcsat_is_consistent(mcsat)) {
      goto conflict;
    }

    // Nothing to decide. The model must also satisfy the lemmas that the
    // plugins reported during the search: assert them and search again.
    if (mcsat_assert_search_lemmas(mcsat)) {
      if (!mcsat_is_consistent(mcsat)) {
        // Inconsistent at the base level
        mcsat->interpolant = false_term;
        mcsat->status = YICES_STATUS_UNSAT;
        break;
      }
      continue;
    }

    // Nothing to decide, we're satisfiable
    mcsat->status = YICES_STATUS_SAT;
    const bool model_check_assert = trace_enabled(mcsat->ctx->trace, "mcsat::model::check");
    if (mcsat->ctx->mcsat_options.check_model || model_check_assert) {
      const bool model_ok = mcsat_check_model(mcsat, model_check_assert);
      if (!model_ok) {
        error_report_t *error = get_yices_error();
        mcsat->status = YICES_STATUS_ERROR;
        error->code = MCSAT_ERROR_MODEL_CHECK_FAILED;
      }
    }

    break;

  conflict:
    //printf("\nn conflicts: %d",*mcsat->solver_stats.conflicts);
    //if(*mcsat->solver_stats.conflicts > 0 && *mcsat->solver_stats.conflicts % 1000 == 0){
    //  run_l2o = true;
    //}

    (*mcsat->solver_stats.conflicts)++;
    mcsat_notify_plugins(mcsat, MCSAT_SOLVER_CONFLICT);

    // If at level 0 we're unsat
    if (n_assumptions == 0 && trail_is_at_base_level(mcsat->trail)) {
      /* false_term is already in the public world */
      mcsat->interpolant = false_term;
      mcsat->status = YICES_STATUS_UNSAT;
      break;
    }

    // Analyze the conflicts
    mcsat_analyze_conflicts(mcsat, &restart_resource);

    // Analysis might have discovered base level conflict
    if (mcsat->status == YICES_STATUS_UNSAT) {
      if (n_assumptions == 0) {
        /* false_term is already in the public world */
        mcsat->interpolant = false_term;
      }
      break;
    }

    // update the variable selection heuristic
    var_queue_decay_activities(&mcsat->var_queue);
  }

  if (mcsat->stop_search) {
    if (mcsat->status == YICES_STATUS_SEARCHING) {
      mcsat->status = YICES_STATUS_INTERRUPTED;
    }
    mcsat->stop_search = false;
  }

  // Make sure any additional terms are registered
  mcsat_process_registration_queue(mcsat);

solve_done:
  ivector_reset(&mcsat->assumption_vars);
  ivector_reset(&mcsat->assumption_values);
  equality_sensitivity_clear_assumption_roots(&mcsat->eqsens);
  equality_sensitivity_unfreeze(&mcsat->eqsens);
}

void mcsat_pop_at_clear(mcsat_solver_t* mcsat) {
  mcsat->pop_at_clear = true;
}

void mcsat_cleanup_assumptions(mcsat_solver_t* mcsat) {
  mcsat->assumptions_decided_level = -1;
  equality_sensitivity_clear_assumption_roots(&mcsat->eqsens);
  equality_sensitivity_unfreeze(&mcsat->eqsens);
  if (!trail_is_at_base_level(mcsat->trail)) {
    mcsat_backtrack_to(mcsat, mcsat->trail->decision_level_base, false);
  }
}

void mcsat_set_tracer(mcsat_solver_t* mcsat, tracer_t* tracer) {
  // Update the contexts with the new tracer
  variable_db_set_tracer(mcsat->var_db, tracer);
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    mcsat_plugin_context_t* ctx = mcsat->plugins[i].plugin_ctx;
    ctx->ctx.tracer = tracer;
  }

  // Set the trace for the preprocessor
  preprocessor_set_tracer(&mcsat->preprocessor, tracer);

  // Set the trace for L2O
  l2o_set_tracer(&mcsat->l2o, tracer);
}

static
void mcsat_flush_lemmas(mcsat_solver_t* mcsat, ivector_t* out) {
  // Flush regular lemmas
  ivector_add(out, mcsat->plugin_lemmas.data, mcsat->plugin_lemmas.size);
  ivector_reset(&mcsat->plugin_lemmas);

  // Copy definition lemmas
  uint32_t i = mcsat->plugin_definition_lemmas_i;
  for (; i < mcsat->plugin_definition_lemmas.size; ++ i) {
    ivector_push(out, mcsat->plugin_definition_lemmas.data[i]);
  }
  mcsat->plugin_definition_lemmas_i = mcsat->plugin_definition_lemmas.size;
}

static
void mcsat_assert_formulas_internal(mcsat_solver_t* mcsat, uint32_t n, const term_t *f, bool preprocess,
                                    bool assumption_obligation) {
  // Remember the original assertions
  for (uint32_t i = 0; i < n; ++ i) {
    ivector_push(&mcsat->assertion_terms_original, f[i]);
  }

  // Add any leftover lemmas
  ivector_t* assertions = &mcsat->assertions_tmp;
  ivector_reset(assertions);
  mcsat_flush_lemmas(mcsat, assertions);
  const uint32_t permanent_limit = assertions->size;

  // Preprocess the formulas (preprocessor might throw)
  ivector_add(assertions, f, n);

  // Preprocess the formulas (preprocessor might throw)
  if (preprocess) {
    for (uint32_t i = 0; i < assertions->size; ++ i) {
      const term_t ff = assertions->data[i];
      const term_t ff_pre = preprocessor_apply(&mcsat->preprocessor, ff, assertions, true);
      assertions->data[i] = ff_pre;
    }
  }

  // Store assertions to L2O
  for (uint32_t i = 0; i < assertions->size; ++ i) {
    const term_t f_i = assertions->data[i];
    l2o_store_assertion(&mcsat->l2o, f_i);
  }

  // Assert individual formulas
  for (uint32_t i = 0; i < assertions->size; ++ i) {
    // Assert it
    mcsat_assert_formula(mcsat, assertions->data[i], assumption_obligation && i >= permanent_limit);
    // Add any lemmas that were added
    mcsat_flush_lemmas(mcsat, assertions);
  }

  // Delete the temp
  ivector_reset(assertions);
}

int32_t mcsat_assert_formulas(mcsat_solver_t* mcsat, uint32_t n, const term_t *f) {
  mcsat_assert_formulas_internal(mcsat, n, f, true, false);
  mcsat->interpolant = NULL_TERM;
  return CTX_NO_ERROR;
}

void mcsat_show_stats(mcsat_solver_t* mcsat, FILE* out) {
  int fd = fileno(out);
  assert(fd >= 0);
  statistics_print(&mcsat->stats, fd);
  statistics_print(&mcsat->l2o.stats, fd);
}

void mcsat_show_stats_fd(mcsat_solver_t* mcsat, int out) {
  statistics_print(&mcsat->stats, out);
  statistics_print(&mcsat->l2o.stats, out);
}

void mcsat_build_model(mcsat_solver_t* mcsat, model_t* model) {

  value_table_t* vtbl = model_get_vtbl(model);

  if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
    mcsat_trace_printf(mcsat->ctx->trace, "mcsat_build_model()\n");
    trail_print(mcsat->trail, trace_out(mcsat->ctx->trace));
  }

  // Just copy the trail into the model
  uint32_t i;
  ivector_t* trail_elements = &mcsat->trail->elements;
  for (i = 0; i < trail_elements->size; ++ i) {
    variable_t x = trail_elements->data[i];
    term_t x_term = variable_db_get_term(mcsat->var_db, x);
    term_kind_t x_kind = term_kind(mcsat->terms, x_term);

    if (x_kind == UNINTERPRETED_TERM &&
        term_type_kind(mcsat->terms, x_term) != FUNCTION_TYPE) {

      if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
        mcsat_trace_printf(mcsat->ctx->trace, "var = ");
        trace_term_ln(mcsat->ctx->trace, mcsat->terms, x_term);
      }

      // Type of the variable
      type_t x_type = term_type(mcsat->terms, x_term);

      // Get mcsat value (have to case to remove const because yices api doesn't care for const)
      mcsat_value_t* x_value_mcsat = (mcsat_value_t*) trail_get_value(mcsat->trail, x);

      if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
        mcsat_trace_printf(mcsat->ctx->trace, "value = ");
        mcsat_value_print(x_value_mcsat, trace_out(mcsat->ctx->trace));
        mcsat_trace_printf(mcsat->ctx->trace, "\n");
      }

      // Set up the yices value
      value_t x_value = mcsat_value_to_value(x_value_mcsat, mcsat->types, x_type, vtbl);

      if (trace_enabled(mcsat->ctx->trace, "mcsat")) {
        mcsat_trace_printf(mcsat->ctx->trace, "value = ");
        vtbl_print_object(trace_out(mcsat->ctx->trace), vtbl, x_value);
        mcsat_trace_printf(mcsat->ctx->trace, "\n");
      }

      // Add to model
      {
        int_hmap_pair_t *entry = int_hmap_get(&model->map, x_term);
        if (entry->val < 0) {
          model_map_term(model, x_term, x_value);
        } else {
          /*
           * Supplemental use may overlay values onto a model that already
           * contains assignments from other CDCL(T) satellites.
           */
          entry->val = x_value;
        }
      }
    }
  }

  // Let the plugins run add to the model (e.g. UF, division, ...)
  for (i = 0; i < mcsat->plugins_count; ++ i) {
    plugin_t* plugin = mcsat->plugins[i].plugin;
    if (plugin->build_model) {
      plugin->build_model(plugin, model);
    }
  }

  // Let the preprocessor add to the model
  preprocessor_build_model(&mcsat->preprocessor, model);
}

void mcsat_set_exception_handler(mcsat_solver_t* mcsat, jmp_buf* handler) {
  mcsat->exception = handler;
  preprocessor_set_exception_handler(&mcsat->preprocessor, handler);
  l2o_set_exception_handler(&mcsat->l2o, handler);
  for (uint32_t i = 0; i < mcsat->plugins_count; ++ i) {
    plugin_t* plugin = mcsat->plugins[i].plugin;
    plugin->set_exception_handler(plugin, handler);
  }
}

void mcsat_gc_mark(mcsat_solver_t* mcsat) {
  mcsat_clear(mcsat);
  mcsat_gc(mcsat, true);
}

void mcsat_stop_search(mcsat_solver_t* mcsat) {
  mcsat->stop_search = true;
}

term_t mcsat_get_unsat_model_interpolant(mcsat_solver_t* mcsat) {
  return mcsat->interpolant;
}

void mcsat_set_unsat_result_from_labeled_interpolant(mcsat_solver_t* mcsat, term_t interpolant,
                                                     uint32_t n, const term_t* labels,
                                                     const term_t* assumptions) {
  term_subst_t subst;

  mcsat->status = YICES_STATUS_UNSAT;
  /*
   * Called from check_context_with_term_assumptions after the check, and
   * after the label scope has been popped if the context has push/pop.
   * That is safe because:
   *   - the Boolean labels were created via new_uninterpreted_term in the
   *     global term table and remain valid: mcsat_pop sweeps mcsat-internal
   *     state (var_db, plugin/preprocessor caches) but does not invoke
   *     term_table_gc, so the labels' term ids are still good_term;
   *   - the input interpolant has already been unblasted by the
   *     mcsat_set_interpolant_from_internal writer, so it lives in the
   *     public/postprocessed world (see the contract on
   *     mcsat->interpolant in solver.h).
   * This routine just rewrites the public interpolant to replace each
   * label b_i with the caller's original assumption a_i.
   */
  init_term_subst(&subst, &mcsat->tm, n, labels, assumptions);
  interpolant = apply_term_subst(&subst, interpolant);
  delete_term_subst(&subst);
  /* Substituted interpolant remains in the public world */
  mcsat->interpolant = interpolant;
}
