/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #748: a variable made by yices_new_variable is a valid term, but it is
 * not an uninterpreted term. The debug build crashed in the two check functions.
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <stdlib.h>

#include "assert.h"

#include <yices.h>

static context_t* make_context(void) {
  ctx_config_t* config = yices_new_config();
  yices_default_config_for_logic(config, "QF_NRA");
  context_t* ctx = yices_new_context(config);
  yices_free_config(config);
  assert(ctx != NULL);
  return ctx;
}

int main(void)
{
  if (! yices_has_mcsat()) {
    return 1; // skipped
  }
  yices_init();

  context_t* ctx = make_context();
  model_t* mdl = yices_new_model();
  term_t v = yices_new_variable(yices_real_type());
  assert(v != NULL_TERM);

  // While the context has the MCSAT solver, if a term in the array of
  // `yices_check_context_with_model` is a valid term that is not an
  // uninterpreted term, then `yices_check_context_with_model` shall return
  // `YICES_STATUS_ERROR` with the error code
  // `MCSAT_ERROR_ASSUMPTION_TERM_NOT_SUPPORTED`.
  yices_clear_error();
  smt_status_t status = yices_check_context_with_model(ctx, NULL, mdl, 1, &v);
  assert(status == YICES_STATUS_ERROR);
  assert(yices_error_code() == MCSAT_ERROR_ASSUMPTION_TERM_NOT_SUPPORTED);
  assert(yices_error_report()->term1 == v);

  // While the context has the MCSAT solver, if a term in the array of
  // `yices_check_context_with_model_and_hint` is a valid term that is not an
  // uninterpreted term, then `yices_check_context_with_model_and_hint` shall
  // return `YICES_STATUS_ERROR` with the error code
  // `MCSAT_ERROR_ASSUMPTION_TERM_NOT_SUPPORTED`.
  yices_clear_error();
  status = yices_check_context_with_model_and_hint(ctx, NULL, mdl, 1, &v, 0);
  assert(status == YICES_STATUS_ERROR);
  assert(yices_error_code() == MCSAT_ERROR_ASSUMPTION_TERM_NOT_SUPPORTED);
  assert(yices_error_report()->term1 == v);

  yices_free_model(mdl);
  yices_free_context(ctx);
  yices_exit();

  return 0;
}
