/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

/*
 * This test reads the field unsat_phase_reset of param_t, which is not
 * exposed through the public yices.h API.  The corresponding carve-out
 * for -Wpedantic / -Wextra lives in tests/api/Makefile.
 */
#include "api/search_parameters.h"
#include "context/context.h"
#include "yices.h"

static void test_param_default(void) {
  param_t *p;

  /* `yices_new_param_record` shall set `unsat-phase-reset` to true in the new record. */
  p = yices_new_param_record();
  assert(p != NULL);
  assert(p->unsat_phase_reset);
  yices_free_param_record(p);
}

static void check_context_default(const char *logic) {
  ctx_config_t *config;
  context_t *ctx;
  param_t *p;

  config = NULL;
  if (logic != NULL) {
    config = yices_new_config();
    assert(config != NULL);
    assert(yices_default_config_for_logic(config, logic) == 0);
  }
  ctx = yices_new_context(config);
  assert(ctx != NULL);
  p = yices_new_param_record();
  assert(p != NULL);
  p->unsat_phase_reset = false;

  /* `yices_default_params_for_context` shall set `unsat-phase-reset` to true in the record. */
  yices_default_params_for_context(ctx, p);
  assert(p->unsat_phase_reset);

  yices_free_param_record(p);
  yices_free_context(ctx);
  if (config != NULL) yices_free_config(config);
}

static void test_context_default(void) {
  check_context_default(NULL);
  check_context_default("QF_BV");
  check_context_default("QF_AUFBV");
}

static void check_valid(param_t *p, const char *value, bool expected) {
  p->unsat_phase_reset = !expected;

  /*
   * When a caller passes the name `unsat-phase-reset` and the string `true`, `TRUE`,
   * `false`, or `FALSE` to `yices_set_param`, `yices_set_param` shall set
   * `unsat-phase-reset` of the record to that Boolean value.
   *
   * When a caller passes the name `unsat-phase-reset` and the string `true`, `TRUE`,
   * `false`, or `FALSE` to `yices_set_param`, `yices_set_param` shall return 0.
   */
  assert(yices_set_param(p, "unsat-phase-reset", value) == 0);
  assert(p->unsat_phase_reset == expected);
}

static void test_param_set_valid(void) {
  param_t *p;

  p = yices_new_param_record();
  assert(p != NULL);
  check_valid(p, "true", true);
  check_valid(p, "TRUE", true);
  check_valid(p, "false", false);
  check_valid(p, "FALSE", false);
  yices_free_param_record(p);
}

static void check_invalid(param_t *p, const char *value) {
  bool before;

  before = p->unsat_phase_reset;
  yices_clear_error();

  /*
   * If a caller passes the name `unsat-phase-reset` and a string other than `true`,
   * `TRUE`, `false`, or `FALSE` to `yices_set_param`, then `yices_set_param` shall
   * return -1.
   *
   * If a caller passes the name `unsat-phase-reset` and a string other than `true`,
   * `TRUE`, `false`, or `FALSE` to `yices_set_param`, then `yices_set_param` shall
   * set the error code to `CTX_INVALID_PARAMETER_VALUE`.
   *
   * If a caller passes the name `unsat-phase-reset` and a string other than `true`,
   * `TRUE`, `false`, or `FALSE` to `yices_set_param`, then `yices_set_param` shall
   * keep the value of `unsat-phase-reset` in the record.
   */
  assert(yices_set_param(p, "unsat-phase-reset", value) == -1);
  assert(yices_error_code() == CTX_INVALID_PARAMETER_VALUE);
  assert(p->unsat_phase_reset == before);
}

static void test_param_set_invalid(void) {
  param_t *p;

  p = yices_new_param_record();
  assert(p != NULL);

  check_invalid(p, "yes");
  check_invalid(p, "1");
  check_invalid(p, "True");
  check_invalid(p, "");

  p->unsat_phase_reset = false;
  check_invalid(p, "yes");
  check_invalid(p, "1");
  check_invalid(p, "True");
  check_invalid(p, "");

  yices_free_param_record(p);
}

/*
 * Scenario for the search tests.  The core variable x is in no clause, so a
 * search decides it with its saved phase.  After a SAT check, the value of x
 * shows the saved phase at the start of that search.
 */
static context_t *new_search_context(void) {
  context_t *ctx;

  ctx = yices_new_context(NULL);
  assert(ctx != NULL);
  return ctx;
}

static param_t *new_search_params(bool unsat_phase_reset) {
  param_t *p;

  p = yices_new_param_record();
  assert(p != NULL);
  assert(yices_set_param(p, "randomness", "0") == 0);
  assert(yices_set_param(p, "branching", "default") == 0);
  assert(yices_set_param(p, "unsat-phase-reset", unsat_phase_reset ? "true" : "false") == 0);
  return p;
}

// push, assert four clauses that no assignment satisfies, check: UNSAT from a search
static void unsat_search_in_scope(context_t *ctx, const param_t *p) {
  term_t a, b;

  a = yices_new_uninterpreted_term(yices_bool_type());
  b = yices_new_uninterpreted_term(yices_bool_type());
  assert(a != NULL_TERM && b != NULL_TERM);
  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, yices_or2(a, b)) == 0);
  assert(yices_assert_formula(ctx, yices_or2(a, yices_not(b))) == 0);
  assert(yices_assert_formula(ctx, yices_or2(yices_not(a), b)) == 0);
  assert(yices_assert_formula(ctx, yices_or2(yices_not(a), yices_not(b))) == 0);
  assert(yices_check_context(ctx, p) == YICES_STATUS_UNSAT);
  // the UNSAT comes from a search, not from the assertions
  assert(ctx->core->stats.conflicts > 0);
}

// run a SAT check with the saved phase of x set to true
static void check_saved_phase(context_t *ctx, const param_t *p, bvar_t x, bval_t expected) {
  ctx->core->value[x] = VAL_UNDEF_TRUE;
  assert(yices_check_context(ctx, p) == YICES_STATUS_SAT);
  assert(bvar_value(ctx->core, x) == expected);
}

static void test_reset_after_unsat_pop(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;

  ctx = new_search_context();
  p = new_search_params(true);
  x = create_boolean_variable(ctx->core);
  unsat_search_in_scope(ctx, p);
  assert(yices_pop(ctx) == 0);

  /*
   * While `unsat-phase-reset` is true in the parameters of a check and the
   * last core start on the context was a search that ended UNSAT, when that
   * check starts a search, `solve()` shall set the saved phase of each
   * unassigned Boolean variable to false.
   */
  check_saved_phase(ctx, p, x, VAL_FALSE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_reset_after_unsat_assumption(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;
  term_t c;

  ctx = new_search_context();
  p = new_search_params(true);
  x = create_boolean_variable(ctx->core);
  c = yices_new_uninterpreted_term(yices_bool_type());
  assert(c != NULL_TERM);
  assert(yices_assert_formula(ctx, yices_not(c)) == 0);
  assert(yices_check_context_with_assumptions(ctx, p, 1, &c) == YICES_STATUS_UNSAT);

  /*
   * While `unsat-phase-reset` is true in the parameters of a check and the
   * last core start on the context was a search that ended UNSAT, when that
   * check starts a search, `solve()` shall set the saved phase of each
   * unassigned Boolean variable to false.
   */
  check_saved_phase(ctx, p, x, VAL_FALSE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_keep_after_sat(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;

  ctx = new_search_context();
  p = new_search_params(true);
  x = create_boolean_variable(ctx->core);
  unsat_search_in_scope(ctx, p);
  assert(yices_pop(ctx) == 0);
  assert(yices_check_context(ctx, p) == YICES_STATUS_SAT);
  context_clear(ctx);

  /*
   * While the last core start on the context was a search that ended
   * with a status other than UNSAT, when a check starts a search,
   * `solve()` shall keep the saved phase of each Boolean variable.
   */
  check_saved_phase(ctx, p, x, VAL_TRUE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_keep_when_parameter_false(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;

  ctx = new_search_context();
  p = new_search_params(false);
  x = create_boolean_variable(ctx->core);
  unsat_search_in_scope(ctx, p);
  assert(yices_pop(ctx) == 0);

  /*
   * While `unsat-phase-reset` is false in the parameters of a check, when
   * that check starts a search, `solve()` shall keep the saved phase of each
   * Boolean variable.
   */
  check_saved_phase(ctx, p, x, VAL_TRUE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_keep_after_precheck(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;

  ctx = new_search_context();
  p = new_search_params(true);
  x = create_boolean_variable(ctx->core);
  unsat_search_in_scope(ctx, p);
  assert(yices_pop(ctx) == 0);
  assert(precheck_context(ctx) == YICES_STATUS_UNKNOWN);
  context_clear(ctx);

  /*
   * While the last core start on the context was a delegate check,
   * `precheck_context`, or a DIMACS export, when a check starts a search,
   * `solve()` shall keep the saved phase of each Boolean variable.
   */
  check_saved_phase(ctx, p, x, VAL_TRUE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_keep_without_core_start(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;

  ctx = new_search_context();
  p = new_search_params(true);
  x = create_boolean_variable(ctx->core);

  /*
   * While no core start occurred on the context since
   * `yices_new_context` or `yices_reset_context`, when a check starts a search,
   * `solve()` shall keep the saved phase of each Boolean variable.
   */
  check_saved_phase(ctx, p, x, VAL_TRUE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_keep_after_reset_context(void) {
  context_t *ctx;
  param_t *p;
  bvar_t x;

  ctx = new_search_context();
  p = new_search_params(true);
  unsat_search_in_scope(ctx, p);
  yices_reset_context(ctx);
  x = create_boolean_variable(ctx->core);

  /*
   * While no core start occurred on the context since
   * `yices_new_context` or `yices_reset_context`, when a check starts a search,
   * `solve()` shall keep the saved phase of each Boolean variable.
   */
  check_saved_phase(ctx, p, x, VAL_TRUE);

  yices_free_param_record(p);
  yices_free_context(ctx);
}

static void test_reset_reads_parameter_of_starting_check(void) {
  context_t *ctx;
  param_t *p_false, *p_true;
  bvar_t x;

  ctx = new_search_context();
  p_false = new_search_params(false);
  p_true = new_search_params(true);
  x = create_boolean_variable(ctx->core);
  unsat_search_in_scope(ctx, p_false);
  assert(yices_pop(ctx) == 0);

  /*
   * While `unsat-phase-reset` is true in the parameters of a check and the
   * last core start on the context was a search that ended UNSAT, when that
   * check starts a search, `solve()` shall set the saved phase of each
   * unassigned Boolean variable to false.
   */
  check_saved_phase(ctx, p_true, x, VAL_FALSE);

  yices_free_param_record(p_false);
  yices_free_param_record(p_true);
  yices_free_context(ctx);
}

int main(void) {
  yices_init();

  test_param_default();
  test_context_default();
  test_param_set_valid();
  test_param_set_invalid();
  test_reset_after_unsat_pop();
  test_reset_after_unsat_assumption();
  test_keep_after_sat();
  test_keep_when_parameter_false();
  test_keep_after_precheck();
  test_keep_without_core_start();
  test_keep_after_reset_context();
  test_reset_reads_parameter_of_starting_check();

  yices_exit();
  return 0;
}
