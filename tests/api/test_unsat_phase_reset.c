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

int main(void) {
  yices_init();

  test_param_default();
  test_context_default();
  test_param_set_valid();
  test_param_set_invalid();

  yices_exit();
  return 0;
}
