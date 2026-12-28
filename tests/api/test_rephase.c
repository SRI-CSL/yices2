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

  yices_exit();
  return 0;
}
