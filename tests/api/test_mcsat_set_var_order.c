/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <stdlib.h>

#include "assert.h"

#include <yices.h>

void check_fixed_order(void) {
  ctx_config_t* config = yices_new_config();
  yices_default_config_for_logic(config, "QF_NIA");
  context_t* ctx = yices_new_context(config);

  term_t x = yices_new_uninterpreted_term(yices_int_type());
  yices_set_term_name(x, "x");

  term_t y = yices_new_uninterpreted_term(yices_int_type());
  yices_set_term_name(y, "y");

  assert(!yices_error_code());

  // assertion
  term_t a = yices_arith_gt_atom(x, yices_mul(y, y));
  yices_assert_formula(ctx, a);

  // variable order
  term_t order_vars[2];
  order_vars[0] = y;
  order_vars[1] = x;
  yices_mcsat_set_fixed_var_order(ctx, 2, order_vars);

  // model hint
  model_t* mdl = yices_new_model();
  int32_t code;
  code = yices_model_set_int32(mdl, y, 4);
  if (code < 0) {
    yices_print_error(stderr);
    exit(1);
  }

  term_t vars[2];
  vars[0] = y;
  vars[1] = x;
  
  smt_status_t status;
  status = yices_check_context_with_model_and_hint(ctx, NULL,  mdl, 1, vars, 0);
  assert(!yices_error_code());

  assert(status == YICES_STATUS_SAT);

  model_t* res_mdl = yices_get_model(ctx, 1);
  // we should have decided y first and because of the hint its value should be 4
  assert(yices_formula_true_in_model(res_mdl, yices_arith_eq_atom(y, yices_int32(4))));
  // x value should be greater than 16 (because x > y*y and y is assigned 4)
  assert(yices_formula_true_in_model(res_mdl, yices_arith_gt_atom(x, yices_int32(16))));
  
  yices_free_model(mdl);
  yices_free_context(ctx);

}

void check_initial_order(void) {
  ctx_config_t* config = yices_new_config();
  yices_default_config_for_logic(config, "QF_NIA");
  context_t* ctx = yices_new_context(config);

  term_t x = yices_new_uninterpreted_term(yices_int_type());
  yices_set_term_name(x, "x");

  term_t y = yices_new_uninterpreted_term(yices_int_type());
  yices_set_term_name(y, "y");

  assert(!yices_error_code());

  // assertion
  term_t a = yices_arith_gt_atom(x, yices_mul(y, y));
  yices_assert_formula(ctx, a);

  // variable order
  term_t order_vars[2];
  order_vars[0] = y;
  order_vars[1] = x;
  yices_mcsat_set_initial_var_order(ctx, 2, order_vars);

  // model hint
  model_t* mdl = yices_new_model();
  int32_t code;
  code = yices_model_set_int32(mdl, y, 4);
  if (code < 0) {
    yices_print_error(stderr);
    exit(1);
  }

  term_t vars[2];
  vars[0] = y;
  vars[1] = x;
  
  smt_status_t status;
  status = yices_check_context_with_model_and_hint(ctx, NULL,  mdl, 1, vars, 0);
  assert(!yices_error_code());

  assert(status == YICES_STATUS_SAT);

  model_t* res_mdl = yices_get_model(ctx, 1);
  // we should have decided y first and because of the hint its value should be 4
  assert(yices_formula_true_in_model(res_mdl, yices_arith_eq_atom(y, yices_int32(4))));
  // x value should be greater than 16 (because x > y*y and y is assigned 4)
  assert(yices_formula_true_in_model(res_mdl, yices_arith_gt_atom(x, yices_int32(16))));
  
  yices_free_model(mdl);
  yices_free_context(ctx);

}

typedef smt_status_t (*set_order_fun_t)(context_t *ctx, uint32_t n, const term_t t[]);

/*
 * Issue #743: yices_garbage_collect deleted a term when only a variable order of the context stored the term.
 * The test asserts (> x 0) in a scope and then pops that scope. After the pop, only the order stores x.
 */
void check_order_term_after_gc(set_order_fun_t set_order) {
  ctx_config_t* config = yices_new_config();
  yices_set_config(config, "solver-type", "mcsat");
  yices_set_config(config, "mode", "push-pop");
  context_t* ctx = yices_new_context(config);
  yices_free_config(config);
  assert(ctx != NULL);

  term_t x = yices_new_uninterpreted_term(yices_real_type());
  term_t y = yices_new_uninterpreted_term(yices_real_type());

  smt_status_t status;
  status = set_order(ctx, 1, &x);
  assert(status == YICES_STATUS_IDLE);

  yices_push(ctx);
  yices_assert_formula(ctx, yices_arith_gt0_atom(x));
  status = yices_check_context(ctx, NULL);
  assert(status == YICES_STATUS_SAT);
  yices_pop(ctx);

  // The collection keeps only y
  yices_garbage_collect(&y, 1, NULL, 0, 0);

  // While an MCSAT context stores a term in its initial variable order or in its fixed variable order,
  // `yices_garbage_collect` shall not delete that term.
  assert(yices_type_of_term(x) == yices_real_type());

  // The next check reads the order again
  yices_assert_formula(ctx, yices_arith_gt0_atom(y));
  status = yices_check_context(ctx, NULL);
  assert(status == YICES_STATUS_SAT);

  yices_free_context(ctx);
}

/*
 * Issue #748: a variable made by yices_new_variable is a valid term, but it is not an uninterpreted term.
 */
void check_order_variable(set_order_fun_t set_order) {
  ctx_config_t* config = yices_new_config();
  yices_default_config_for_logic(config, "QF_NRA");
  context_t* ctx = yices_new_context(config);
  yices_free_config(config);
  assert(ctx != NULL);

  term_t v = yices_new_variable(yices_real_type());
  assert(v != NULL_TERM);

  yices_clear_error();
  smt_status_t status = set_order(ctx, 1, &v);

  assert(status == YICES_STATUS_ERROR);
  assert(yices_error_code() == VARIABLE_REQUIRED);
  assert(yices_error_report()->term1 == v);

  yices_free_context(ctx);
}

int main(void)
{
  if (! yices_has_mcsat()) {
    return 1; // skipped
  }
  yices_init();

  check_fixed_order();
  check_initial_order();
  check_order_term_after_gc(yices_mcsat_set_fixed_var_order);
  check_order_term_after_gc(yices_mcsat_set_initial_var_order);

  // While the context has the MCSAT solver, if a term in the array of
  // `yices_mcsat_set_fixed_var_order` is a valid term that is not an
  // uninterpreted term, then `yices_mcsat_set_fixed_var_order` shall return
  // `YICES_STATUS_ERROR` with the error code `VARIABLE_REQUIRED`.
  check_order_variable(yices_mcsat_set_fixed_var_order);

  // While the context has the MCSAT solver, if a term in the array of
  // `yices_mcsat_set_initial_var_order` is a valid term that is not an
  // uninterpreted term, then `yices_mcsat_set_initial_var_order` shall return
  // `YICES_STATUS_ERROR` with the error code `VARIABLE_REQUIRED`.
  check_order_variable(yices_mcsat_set_initial_var_order);

  yices_exit();

  return 0;
}
