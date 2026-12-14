/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #756: unit types with more than one term.
 *
 * yices_new_uninterpreted_term makes a term of a unit type and does not
 * register it as the representative of the type. A debug build stopped on an
 * assertion in store_unit_type_rep (yices_tuple) and in delete_term
 * (yices_garbage_collect) for such a term. Run this test on a debug build.
 */

#include <stdio.h>
#include <stdlib.h>

#include <yices.h>

static void fail(const char *msg) {
  yices_print_error(stderr);
  fprintf(stderr, "%s\n", msg);
  exit(2);
}

/*
 * When yices_tuple builds a second term of a tuple type that has one value, the
 * term table shall keep the first term as the representative of that type.
 */
static void test_tuple(void) {
  type_t u, tt, ft;
  term_t only, k, t1, t2, f;

  u = yices_new_scalar_type(1);
  only = yices_constant(u, 0);
  k = yices_new_uninterpreted_term(u);

  t1 = yices_tuple(1, &only);
  t2 = yices_tuple(1, &k);   // second term of the tuple type
  if (t1 < 0 || t2 < 0) fail("yices_tuple failed");
  if (t2 == t1) fail("expected a second tuple term");

  // f : u -> tt has one value, so an application of f returns the
  // representative of tt, which must be the first term t1
  tt = yices_type_of_term(t1);
  ft = yices_function_type1(u, tt);
  f = yices_new_uninterpreted_term(ft);
  if (f < 0) fail("setup failed");
  if (yices_application1(f, k) != t1) fail("the representative of the tuple type is not the first term");
}

/*
 * When yices_garbage_collect deletes a term of a unit type that is not the
 * representative of that type, the term table shall keep the representative of
 * that type.
 */
static void test_gc(void) {
  type_t u, ft;
  term_t only, k, f, roots[2];

  u = yices_new_scalar_type(1);
  ft = yices_function_type1(u, u);
  only = yices_constant(u, 0);          // the representative of u
  k = yices_new_uninterpreted_term(u);  // a second term of u
  f = yices_new_uninterpreted_term(ft);
  if (only < 0 || k < 0 || f < 0 || k == only) fail("setup failed");

  // keep only and f; delete k
  roots[0] = only;
  roots[1] = f;
  yices_garbage_collect(roots, 2, NULL, 0, 0);

  // an application of f returns the representative of u, if it is still there
  if (yices_application1(f, only) != only) fail("the representative of u is lost");
}

int main(void) {
  yices_init();
  test_tuple();
  test_gc();
  yices_exit();
  return 0;
}
