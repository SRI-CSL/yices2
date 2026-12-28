/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <assert.h>
#include <stdint.h>

/*
 * This test reads the field rephase_interval of param_t, which is not
 * exposed through the public yices.h API.  The corresponding carve-out
 * for -Wpedantic / -Wextra lives in tests/api/Makefile.
 */
#include "api/search_parameters.h"
#include "context/context.h"
#include "solvers/cdcl/smt_core.h"
#include "yices.h"

static void test_param_default(void) {
  param_t *p;

  /* `yices_new_param_record` shall set `rephase-interval` to 1000 in the new record. */
  p = yices_new_param_record();
  assert(p != NULL);
  assert(p->rephase_interval == 1000);
  yices_free_param_record(p);
}

static void test_param_set_valid(void) {
  param_t *p;

  p = yices_new_param_record();
  assert(p != NULL);

  /*
   * When a caller passes the name `rephase-interval` and a decimal string of an integer
   * from 0 to 4294967295 to `yices_set_param`, `yices_set_param` shall set
   * `rephase-interval` of the record to that integer.
   *
   * When a caller passes the name `rephase-interval` and a decimal string of an integer
   * from 0 to 4294967295 to `yices_set_param`, `yices_set_param` shall return 0.
   */
  assert(yices_set_param(p, "rephase-interval", "0") == 0);
  assert(p->rephase_interval == 0);
  assert(yices_set_param(p, "rephase-interval", "4294967295") == 0);
  assert(p->rephase_interval == 4294967295u);

  yices_free_param_record(p);
}

static void check_invalid(param_t *p, const char *value) {
  uint32_t before;

  before = p->rephase_interval;

  /*
   * If a caller passes the name `rephase-interval` and a string that is not a decimal
   * integer from 0 to 4294967295 to `yices_set_param`, then `yices_set_param` shall
   * return -1.
   *
   * If a caller passes the name `rephase-interval` and a string that is not a decimal
   * integer from 0 to 4294967295 to `yices_set_param`, then `yices_set_param` shall
   * set the error code to `CTX_INVALID_PARAMETER_VALUE`.
   */
  assert(yices_set_param(p, "rephase-interval", value) == -1);
  assert(yices_error_code() == CTX_INVALID_PARAMETER_VALUE);
  assert(p->rephase_interval == before);
}

static void test_param_set_invalid(void) {
  param_t *p;

  p = yices_new_param_record();
  assert(p != NULL);

  check_invalid(p, "abc");
  check_invalid(p, "4294967296");
  check_invalid(p, "12x");

  yices_free_param_record(p);
}

static context_t *new_ctx(void) {
  context_t *ctx;

  ctx = yices_new_context(NULL);
  assert(ctx != NULL);
  return ctx;
}

static void test_best_phase_new_variable(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t x;

  /* When the DPLL(T) core creates a variable, the DPLL(T) core shall give that variable no best phase. */
  ctx = new_ctx();
  core = ctx->core;
  x = create_boolean_variable(core);
  assert(core->best_phase[x] == 2);
  assert(core->best_phase[const_bvar] == 2);
  yices_free_context(ctx);
}

static void test_best_phase_after_pop(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t x, y;

  /* When the DPLL(T) core creates a variable, the DPLL(T) core shall give that variable no best phase. */
  ctx = new_ctx();
  core = ctx->core;
  smt_push(core);
  x = create_boolean_variable(core);
  core->best_phase[x] = 1;
  smt_pop(core);
  y = create_boolean_variable(core);
  assert(y == x);
  assert(core->best_phase[x] == 2);
  yices_free_context(ctx);
}

static void test_best_phase_restart(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t a, b, c;
  uint32_t h0;

  ctx = new_ctx();
  core = ctx->core;
  a = create_boolean_variable(core);
  b = create_boolean_variable(core);
  c = create_boolean_variable(core);

  /* When a search starts, the DPLL(T) core shall set the best trail height to 0. */
  start_search(core, 0, NULL);
  assert(core->best_height == 0);
  h0 = core->stack.top;
  decide_literal(core, pos_lit(a));
  smt_process(core);
  decide_literal(core, neg_lit(b));
  smt_process(core);
  decide_literal(core, pos_lit(c));
  smt_process(core);

  /*
   * While a search runs and the conflict-free trail height is greater than the best trail
   * height, when the DPLL(T) core backtracks, the DPLL(T) core shall record the current
   * phase of each variable as its best phase.
   *
   * While a search runs and the conflict-free trail height is greater than the best trail
   * height, when the DPLL(T) core backtracks, the DPLL(T) core shall set the best trail
   * height to the conflict-free trail height.
   */
  smt_restart(core);
  assert(core->best_height == h0 + 2);
  assert(core->best_phase[a] == 1);
  assert(core->best_phase[b] == 0);

  /*
   * While a search runs and the conflict-free trail height is greater than the best trail
   * height, when the DPLL(T) core backtracks, the DPLL(T) core shall record the current
   * phase of each variable as its best phase.
   *
   * While a search runs and the conflict-free trail height is greater than the best trail
   * height, when the DPLL(T) core backtracks, the DPLL(T) core shall set the best trail
   * height to the conflict-free trail height.
   * The next backtrack has the same height as the best one: it records nothing.
   */
  decide_literal(core, neg_lit(a));
  smt_process(core);
  decide_literal(core, pos_lit(b));
  smt_process(core);
  decide_literal(core, neg_lit(c));
  smt_process(core);
  smt_restart(core);
  assert(core->best_height == h0 + 2);
  assert(core->best_phase[a] == 1);
  assert(core->best_phase[b] == 0);
  yices_free_context(ctx);
}

static void test_best_phase_conflict(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t a, b, c, d;
  uint32_t h0;

  ctx = new_ctx();
  core = ctx->core;
  a = create_boolean_variable(core);
  b = create_boolean_variable(core);
  c = create_boolean_variable(core);
  d = create_boolean_variable(core);
  add_binary_clause(core, neg_lit(c), pos_lit(d));
  add_binary_clause(core, neg_lit(c), neg_lit(d));

  start_search(core, 0, NULL);
  h0 = core->stack.top;
  decide_literal(core, pos_lit(a));
  smt_process(core);
  decide_literal(core, pos_lit(b));
  smt_process(core);
  decide_literal(core, pos_lit(c));

  /*
   * While a search runs and the conflict-free trail height is greater than the best trail
   * height, when the DPLL(T) core backtracks, the DPLL(T) core shall set the best trail
   * height to the conflict-free trail height.
   */
  smt_process(core);
  assert(core->best_height == h0 + 2);
  yices_free_context(ctx);
}

static void test_best_phase_search_start(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t a, b;

  ctx = new_ctx();
  core = ctx->core;
  a = create_boolean_variable(core);
  b = create_boolean_variable(core);
  start_search(core, 0, NULL);
  decide_literal(core, pos_lit(a));
  smt_process(core);
  decide_literal(core, pos_lit(b));
  smt_process(core);
  smt_restart(core);
  assert(core->best_height > 0);
  /* the restart is back at the base level: end the search by hand */
  core->status = YICES_STATUS_IDLE;

  /* When a search starts, the DPLL(T) core shall set the best trail height to 0. */
  start_search(core, 0, NULL);
  assert(core->best_height == 0);
  yices_free_context(ctx);
}

static void test_best_phase_not_outside_search(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[3];
  uint32_t i;

  ctx = new_ctx();
  core = ctx->core;
  for (i=0; i<3; i++) {
    x[i] = create_boolean_variable(core);
  }
  start_search(core, 0, NULL);
  for (i=0; i<3; i++) {
    decide_literal(core, pos_lit(x[i]));
    smt_process(core);
  }
  smt_final_check(core);
  assert(core->status == YICES_STATUS_SAT);
  assert(core->best_height == 0);

  /*
   * While a search runs and the conflict-free trail height is greater than the best trail
   * height, when the DPLL(T) core backtracks, the DPLL(T) core shall set the best trail
   * height to the conflict-free trail height.
   * The core backtracks from level 3 here with no search running, so it does not record.
   */
  smt_clear(core);
  assert(core->best_height == 0);
  for (i=0; i<3; i++) {
    assert(core->best_phase[x[i]] == 2);
  }
  yices_free_context(ctx);
}

#define NVARS 4

static void make_vars(smt_core_t *core, bvar_t *x, const uint8_t *phase) {
  uint32_t i;

  for (i=0; i<NVARS; i++) {
    x[i] = create_boolean_variable(core);
    core->value[x[i]] = phase[i] ? VAL_UNDEF_TRUE : VAL_UNDEF_FALSE;
  }
}

static void check_phases(smt_core_t *core, const bvar_t *x, const uint8_t *expected) {
  uint32_t i;

  for (i=0; i<NVARS; i++) {
    assert(core->value[x[i]] == (expected[i] ? VAL_UNDEF_TRUE : VAL_UNDEF_FALSE));
  }
}

static void test_rephase_cycle(void) {
  static const uint8_t init[NVARS] = { 1, 0, 1, 0 };
  static const uint8_t ones[NVARS] = { 1, 1, 1, 1 };
  static const uint8_t zeros[NVARS] = { 0, 0, 0, 0 };
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[NVARS];
  uint8_t before[NVARS];
  uint32_t i, k;

  ctx = new_ctx();
  core = ctx->core;
  make_vars(core, x, init);

  /*
   * When the DPLL(T) core rephases, the DPLL(T) core shall apply the phase type at
   * position k mod 8 of the cycle inverted, best, flip, best, random, best, original, best.
   *
   * When the DPLL(T) core applies the inverted type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable to true.
   *
   * When the DPLL(T) core applies the original type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable to false.
   *
   * When the DPLL(T) core applies the flip type, the DPLL(T) core shall invert the saved
   * phase of each unassigned variable.
   *
   * No variable has a best phase here, so the best type changes nothing.
   */
  for (k=0; k<9; k++) {
    for (i=0; i<NVARS; i++) {
      before[i] = core->value[x[i]] & 1;
    }
    smt_rephase(core);
    assert(core->stats.rephases == k + 1);
    assert(core->value[const_bvar] == VAL_TRUE);
    switch (k % 8) {
    case 0: check_phases(core, x, ones); break;
    case 2: check_phases(core, x, zeros); break;
    case 4: break;
    case 6: check_phases(core, x, zeros); break;
    default: check_phases(core, x, before); break;
    }
  }
  /* the 9th call is the inverted type again */
  check_phases(core, x, ones);
  yices_free_context(ctx);
}

static void test_rephase_flip(void) {
  static const uint8_t init[NVARS] = { 1, 0, 1, 0 };
  static const uint8_t flipped[NVARS] = { 0, 1, 0, 1 };
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[NVARS];

  ctx = new_ctx();
  core = ctx->core;
  make_vars(core, x, init);
  core->stats.rephases = 2;

  /*
   * When the DPLL(T) core applies the flip type, the DPLL(T) core shall invert the saved
   * phase of each unassigned variable.
   */
  smt_rephase(core);
  check_phases(core, x, flipped);
  yices_free_context(ctx);
}

static void test_rephase_best(void) {
  static const uint8_t init[NVARS] = { 0, 0, 1, 1 };
  static const uint8_t best[NVARS] = { 1, 1, 0, 0 };
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[NVARS];
  uint32_t i;

  ctx = new_ctx();
  core = ctx->core;
  make_vars(core, x, init);
  for (i=0; i<NVARS; i++) {
    core->best_phase[x[i]] = best[i];
  }
  core->best_height = 5;
  core->stats.rephases = 1;

  /*
   * When the DPLL(T) core applies the best type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable that has a best phase to that best phase.
   *
   * When the DPLL(T) core applies the best type, the DPLL(T) core shall set the best
   * trail height to 0.
   */
  smt_rephase(core);
  check_phases(core, x, best);
  assert(core->best_height == 0);
  yices_free_context(ctx);
}

static void test_rephase_best_partial(void) {
  static const uint8_t init[NVARS] = { 0, 0, 1, 1 };
  static const uint8_t expected[NVARS] = { 1, 0, 1, 0 };
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[NVARS];

  ctx = new_ctx();
  core = ctx->core;
  make_vars(core, x, init);
  core->best_phase[x[0]] = 1;
  core->best_phase[x[3]] = 0;
  core->best_height = 5;
  core->stats.rephases = 3;

  /*
   * When the DPLL(T) core applies the best type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable that has a best phase to that best phase.
   */
  smt_rephase(core);
  check_phases(core, x, expected);
  yices_free_context(ctx);
}

static void test_rephase_assigned_kept(void) {
  static const uint8_t init[NVARS] = { 0, 0, 0, 0 };
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[NVARS];

  ctx = new_ctx();
  core = ctx->core;
  make_vars(core, x, init);
  start_search(core, 0, NULL);
  decide_literal(core, pos_lit(x[0]));
  smt_process(core);
  core->base_level = core->decision_level;

  /*
   * When the DPLL(T) core applies the inverted type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable to true.
   *
   * The variable x[0] is assigned at the base level, so the rephase keeps its value.
   */
  smt_rephase(core);
  assert(core->value[x[0]] == VAL_TRUE);
  assert(core->value[x[1]] == VAL_UNDEF_TRUE);
  core->base_level = 0;
  yices_free_context(ctx);
}

static void test_rephase_random_same_seed(void) {
  static const uint8_t init[NVARS] = { 1, 0, 1, 0 };
  context_t *ctx1, *ctx2;
  bvar_t x1[NVARS], x2[NVARS];
  uint32_t i;

  ctx1 = new_ctx();
  ctx2 = new_ctx();
  make_vars(ctx1->core, x1, init);
  make_vars(ctx2->core, x2, init);
  ctx1->core->prng = 12345;
  ctx2->core->prng = 12345;
  ctx1->core->stats.rephases = 4;
  ctx2->core->stats.rephases = 4;

  /*
   * When the DPLL(T) core applies the random type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable to a pseudo-random value, such that two cores with
   * the same random seed and the same history set the same phases.
   */
  smt_rephase(ctx1->core);
  smt_rephase(ctx2->core);
  for (i=0; i<NVARS; i++) {
    assert(ctx1->core->value[x1[i]] == ctx2->core->value[x2[i]]);
  }
  yices_free_context(ctx1);
  yices_free_context(ctx2);
}

static void test_rephase_random_not_alternating(void) {
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[32];
  uint32_t i;
  bool same;

  ctx = new_ctx();
  core = ctx->core;
  for (i=0; i<32; i++) {
    x[i] = create_boolean_variable(core);
  }
  core->stats.rephases = 4;

  /*
   * When the DPLL(T) core applies the random type, the DPLL(T) core shall set the saved
   * phase of each unassigned variable to a pseudo-random value, such that two cores with
   * the same random seed and the same history set the same phases.
   *
   * The low bit of the core PRNG alternates, so the phases must not alternate.
   */
  smt_rephase(core);
  same = false;
  for (i=0; i+1<32; i++) {
    if ((core->value[x[i]] & 1) == (core->value[x[i+1]] & 1)) same = true;
  }
  assert(same);
  yices_free_context(ctx);
}

static void test_rephase_limit(void) {
  context_t *ctx;
  smt_core_t *core;

  ctx = new_ctx();
  core = ctx->core;
  core->rephase_interval = 1000;
  core->stats.conflicts = 5000;
  core->stats.rephases = 2;

  /*
   * When the DPLL(T) core rephases, the DPLL(T) core shall set the rephase limit to the
   * conflict count plus `rephase-interval` × (k + 1), where k counts this rephase.
   */
  smt_rephase(core);
  assert(core->rephase_limit == 5000 + 1000 * 4);
  yices_free_context(ctx);
}

static void test_rephase_limit_no_overflow(void) {
  context_t *ctx;
  smt_core_t *core;

  ctx = new_ctx();
  core = ctx->core;
  core->rephase_interval = 4294967295u;
  core->stats.conflicts = 10;
  core->stats.rephases = 0;

  /*
   * When the DPLL(T) core rephases, the DPLL(T) core shall set the rephase limit to the
   * conflict count plus `rephase-interval` × (k + 1), where k counts this rephase.
   */
  smt_rephase(core);
  assert(core->rephase_limit == 10 + 4294967295ULL * 2);
  yices_free_context(ctx);
}

static void test_try_rephase_boundary(void) {
  context_t *ctx;
  smt_core_t *core;

  ctx = new_ctx();
  core = ctx->core;
  core->rephase_interval = 100;
  core->rephase_limit = 100;

  /*
   * While `rephase-interval` is greater than 0, when the conflict count exceeds the
   * rephase limit, the DPLL(T) core shall rephase before the next decision of the search.
   */
  core->stats.conflicts = 100;
  assert(!smt_try_rephase(core));
  assert(core->stats.rephases == 0);
  core->stats.conflicts = 101;
  assert(smt_try_rephase(core));
  assert(core->stats.rephases == 1);

  /* While `rephase-interval` is 0, the DPLL(T) core shall not rephase. */
  core->rephase_interval = 0;
  core->stats.conflicts = 1000000;
  assert(!smt_try_rephase(core));
  assert(core->stats.rephases == 1);
  yices_free_context(ctx);
}

static void test_rephase_restarts(void) {
  static const uint8_t init[NVARS] = { 0, 0, 0, 0 };
  context_t *ctx;
  smt_core_t *core;
  bvar_t x[NVARS];

  ctx = new_ctx();
  core = ctx->core;
  make_vars(core, x, init);
  start_search(core, 0, NULL);
  decide_literal(core, pos_lit(x[0]));
  smt_process(core);
  assert(core->decision_level > core->base_level);

  /*
   * When the DPLL(T) core rephases above the base level, the DPLL(T) core shall
   * backtrack itself and the theory solver to the base level before it changes a saved
   * phase.
   */
  smt_rephase(core);
  assert(core->decision_level == core->base_level);
  assert(core->value[x[0]] == VAL_UNDEF_TRUE);
  assert(core->stats.restarts == 0);
  yices_free_context(ctx);
}

static void test_search_start_resets(void) {
  context_t *ctx;
  smt_core_t *core;

  ctx = new_ctx();
  core = ctx->core;
  core->rephase_interval = 77;
  core->rephase_limit = 5;
  core->stats.rephases = 3;

  /*
   * When a search starts, the DPLL(T) core shall set the rephase limit to
   * `rephase-interval`.
   *
   * When a search starts, the DPLL(T) core shall set k to 0.
   */
  start_search(core, 0, NULL);
  assert(core->rephase_limit == 77);
  assert(core->stats.rephases == 0);
  yices_free_context(ctx);
}

/*
 * Assert the pigeonhole clauses: 7 pigeons, 6 holes.
 * When guard is not NULL_TERM, each clause is `(or (not guard) clause)`.
 */
#define PIGEONS 7
#define HOLES 6

static void assert_pigeonhole(context_t *ctx, term_t guard) {
  term_t p[PIGEONS][HOLES];
  term_t args[HOLES + 1];
  term_t f;
  uint32_t i, j, k;

  for (i=0; i<PIGEONS; i++) {
    for (j=0; j<HOLES; j++) {
      p[i][j] = yices_new_uninterpreted_term(yices_bool_type());
      assert(p[i][j] != NULL_TERM);
    }
  }
  for (i=0; i<PIGEONS; i++) {
    for (j=0; j<HOLES; j++) {
      args[j] = p[i][j];
    }
    f = yices_or(HOLES, args);
    if (guard != NULL_TERM) {
      f = yices_or2(yices_not(guard), f);
    }
    assert(yices_assert_formula(ctx, f) == 0);
  }
  for (j=0; j<HOLES; j++) {
    for (i=0; i<PIGEONS; i++) {
      for (k=i+1; k<PIGEONS; k++) {
	f = yices_or2(yices_not(p[i][j]), yices_not(p[k][j]));
	if (guard != NULL_TERM) {
	  f = yices_or2(yices_not(guard), f);
	}
	assert(yices_assert_formula(ctx, f) == 0);
      }
    }
  }
}

static void test_search_rephases(void) {
  context_t *ctx;
  param_t *params;

  params = yices_new_param_record();
  assert(yices_set_param(params, "rephase-interval", "1") == 0);
  ctx = new_ctx();
  assert_pigeonhole(ctx, NULL_TERM);

  /*
   * While `rephase-interval` is greater than 0, when the conflict count exceeds the
   * rephase limit, the DPLL(T) core shall rephase before the next decision of the search.
   */
  assert(yices_check_context(ctx, params) == YICES_STATUS_UNSAT);
  assert(ctx->core->stats.rephases > 0);
  yices_free_context(ctx);

  assert(yices_set_param(params, "rephase-interval", "0") == 0);
  ctx = new_ctx();
  assert_pigeonhole(ctx, NULL_TERM);

  /* While `rephase-interval` is 0, the DPLL(T) core shall not rephase. */
  assert(yices_check_context(ctx, params) == YICES_STATUS_UNSAT);
  assert(ctx->core->stats.rephases == 0);
  yices_free_context(ctx);
  yices_free_param_record(params);
}

static void test_rephase_with_assumptions(void) {
  context_t *ctx;
  param_t *params;
  term_t g;
  term_vector_t core_terms;

  params = yices_new_param_record();
  assert(yices_set_param(params, "rephase-interval", "1") == 0);
  ctx = new_ctx();
  g = yices_new_uninterpreted_term(yices_bool_type());
  assert_pigeonhole(ctx, g);

  /*
   * While `rephase-interval` is greater than 0, when the conflict count exceeds the
   * rephase limit, the DPLL(T) core shall rephase before the next decision of the search.
   */
  assert(yices_check_context_with_assumptions(ctx, params, 1, &g) == YICES_STATUS_UNSAT);
  assert(ctx->core->stats.rephases > 0);
  yices_init_term_vector(&core_terms);
  assert(yices_get_unsat_core(ctx, &core_terms) == 0);
  assert(core_terms.size == 1 && core_terms.data[0] == g);
  yices_delete_term_vector(&core_terms);
  yices_free_context(ctx);
  yices_free_param_record(params);
}

int main(void) {
  yices_init();

  test_param_default();
  test_param_set_valid();
  test_param_set_invalid();
  test_best_phase_new_variable();
  test_best_phase_after_pop();
  test_best_phase_restart();
  test_best_phase_conflict();
  test_best_phase_search_start();
  test_best_phase_not_outside_search();
  test_rephase_cycle();
  test_rephase_flip();
  test_rephase_best();
  test_rephase_best_partial();
  test_rephase_assigned_kept();
  test_rephase_random_same_seed();
  test_rephase_random_not_alternating();
  test_rephase_limit();
  test_rephase_limit_no_overflow();
  test_try_rephase_boundary();
  test_rephase_restarts();
  test_search_start_resets();
  test_search_rephases();
  test_rephase_with_assumptions();

  yices_exit();
  return 0;
}
