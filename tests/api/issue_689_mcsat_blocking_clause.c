/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Regression test for issue #689.
 *
 * MCSAT contexts do not use the clause database that blocking clauses are
 * added to. yices_assert_blocking_clause must report an error on such a
 * context instead of silently doing nothing.
 */

#include <stdio.h>
#include <stdint.h>

#include <yices.h>

int main(void) {
  ctx_config_t *config;
  context_t *ctx;
  term_t x;
  int32_t code;
  int result = 0;

  yices_init();

  if (!yices_has_mcsat()) {
    yices_exit();
    return 1; // skipped
  }

  config = yices_new_config();
  yices_set_config(config, "solver-type", "mcsat");
  yices_set_config(config, "mode", "multi-checks");
  ctx = yices_new_context(config);
  yices_free_config(config);

  x = yices_new_uninterpreted_term(yices_real_type());
  yices_assert_formula(ctx, yices_arith_gt_atom(x, yices_zero()));

  if (yices_check_context(ctx, NULL) != YICES_STATUS_SAT) {
    fprintf(stderr, "expected sat\n");
    result = 2;
  } else {
    code = yices_assert_blocking_clause(ctx);
    if (code != -1 || yices_error_code() != CTX_OPERATION_NOT_SUPPORTED) {
      fprintf(stderr, "expected CTX_OPERATION_NOT_SUPPORTED, got code %d, error %d\n",
              (int) code, (int) yices_error_code());
      result = 3;
    }
  }

  yices_free_context(ctx);
  yices_exit();
  return result;
}
