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

int main(void) {
  yices_init();

  test_param_default();
  test_param_set_valid();
  test_param_set_invalid();

  yices_exit();
  return 0;
}
