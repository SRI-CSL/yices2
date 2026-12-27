/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #708: yices_check_formula and yices_check_formulas first evaluate
 * the formulas in a default model. If each formula is true in that model,
 * they return sat. Each problem below is unsat: if gi and gr are equal, then
 * a tuple or an array that holds gi is equal to the same tuple or array that
 * holds gr. gi has type (-> bool int) and gr has type (-> bool real).
 *
 * When yices_check_formula, yices_check_formulas,
 * yices_export_formula_to_dimacs or yices_export_formulas_to_dimacs of yices2
 * master returns a correct sat or unsat status on a list of formulas, the
 * same API function shall return the same status.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include <yices.h>

static int check_unsat(term_t *f, uint32_t n, const char *what) {
  smt_status_t st;
  int ok;

  ok = 1;
  st = yices_check_formulas(f, n, NULL, NULL, NULL);
  if (st != YICES_STATUS_UNSAT) {
    printf("%s: yices_check_formulas returned %d, expected unsat\n", what, (int) st);
    ok = 0;
  }
  st = yices_check_formula(yices_and(n, f), NULL, NULL, NULL);
  if (st != YICES_STATUS_UNSAT) {
    printf("%s: yices_check_formula returned %d, expected unsat\n", what, (int) st);
    ok = 0;
  }

  /*
   * The DIMACS export supports no tuples and no functions: master returns
   * an error before it writes the file. It must not return sat from the
   * evaluation in the default model.
   */
  st = YICES_STATUS_UNKNOWN;
  if (yices_export_formulas_to_dimacs(f, n, "issue_708_check_status.cnf", false, &st) == 0 &&
      st == YICES_STATUS_SAT) {
    printf("%s: yices_export_formulas_to_dimacs returned sat\n", what);
    ok = 0;
  }
  st = YICES_STATUS_UNKNOWN;
  if (yices_export_formula_to_dimacs(yices_and(n, f), "issue_708_check_status.cnf", false, &st) == 0 &&
      st == YICES_STATUS_SAT) {
    printf("%s: yices_export_formula_to_dimacs returned sat\n", what);
    ok = 0;
  }
  return ok;
}

int main(void) {
  type_t b, i, r, ti, tr, tc;
  term_t gi, gr, c, one, zero, a[2], e[2], f[2];
  int ok;

  yices_init();
  b = yices_bool_type();
  i = yices_int_type();
  r = yices_real_type();
  ti = yices_function_type1(b, i);
  tr = yices_function_type1(b, r);
  tc = yices_function_type1(i, tr);
  gi = yices_new_uninterpreted_term(ti);
  gr = yices_new_uninterpreted_term(tr);
  c = yices_new_uninterpreted_term(tc);
  one = yices_int32(1);
  zero = yices_zero();

  // a tuple that holds gi and a tuple that holds gr
  f[0] = yices_eq(gi, gr);
  a[0] = gi; a[1] = one;
  e[0] = gr; e[1] = one;
  f[1] = yices_neq(yices_tuple(2, a), yices_tuple(2, e));
  ok = check_unsat(f, 2, "tuple");

  // an array that holds gi and an array that holds gr
  f[1] = yices_neq(yices_update1(c, zero, gi), yices_update1(c, zero, gr));
  ok &= check_unsat(f, 2, "array");

  yices_exit();

  if (!ok) {
    printf("FAILED\n");
    return 2; // run_test.sh reads exit code 1 as a skip
  }
  printf("PASSED\n");
  return 0;
}
