/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #771: yices_term_is_ground keeps the set of free variables of each
 * term in a cache, by term index. After a garbage collection, the cache kept
 * the records of deleted terms. When a new term got the index of a deleted
 * term, yices_term_is_ground used the set of the deleted term. If that set
 * held a deleted variable, the collection had also freed the set.
 *
 * The term table gives the freed indices to new terms before it uses new
 * slots. Thus each new term below gets the index of a deleted term.
 */

#include <stdio.h>
#include <stdlib.h>

#include <yices.h>

#define NUM_TERMS 500

static void check(int cond, const char *msg) {
  if (!cond) {
    fprintf(stderr, "test_issue_771_fvar_gc: %s\n", msg);
    exit(2);
  }
}

static term_t new_fun(type_t tau) {
  term_t f;

  f = yices_new_uninterpreted_term(yices_function_type1(tau, tau));
  yices_incref_term(f);
  return f;
}

static term_t new_constant(type_t tau) {
  term_t c;

  c = yices_new_uninterpreted_term(tau);
  yices_incref_term(c);
  return c;
}

// The cached set of the deleted term (f x) is {x}, and the collection frees it.
static void test_ground_term_after_gc(void) {
  type_t I = yices_int_type();
  term_t f = new_fun(I);
  term_t c = new_constant(I);
  term_t x, t;

  x = yices_new_variable(I);
  t = yices_application1(f, x);
  check(yices_term_is_ground(t) == 0, "(f x) is ground");

  yices_garbage_collect(NULL, 0, NULL, 0, 0);

  t = yices_application1(f, c);
  check(yices_term_is_ground(t) == 1, "(f c) is not ground after the GC");
}

// The cached set of the deleted term (f c) is empty, and the collection keeps it.
static void test_term_with_variable_after_gc(void) {
  type_t I = yices_int_type();
  term_t f = new_fun(I);
  term_t c = new_constant(I);
  term_t x, t;

  x = yices_new_variable(I);
  yices_incref_term(x);
  t = yices_application1(f, c);
  check(yices_term_is_ground(t) == 1, "(f c) is not ground");

  yices_garbage_collect(NULL, 0, NULL, 0, 0);

  t = yices_application1(f, x);
  check(yices_term_is_ground(t) == 0, "(f x) is ground after the GC");
}

static void check_kept_terms(const term_t *kept) {
  int32_t i;

  for (i=0; i<NUM_TERMS; i+=5) {
    check(yices_term_is_ground(kept[i]) == 0, "a kept (f x_i) is ground after the GC");
  }
}

/*
 * Many deleted records: the cleanup must examine every record of the cache.
 * The cleanup must also keep the records of the live terms. Every fifth
 * term (f x_i) stays live.
 */
static void test_many_terms_after_gc(void) {
  type_t I = yices_int_type();
  term_t f = new_fun(I);
  term_t c = new_constant(I);
  term_t kept[NUM_TERMS];
  term_t t;
  int32_t i;

  for (i=0; i<NUM_TERMS; i++) {
    t = yices_application1(f, yices_new_variable(I));
    check(yices_term_is_ground(t) == 0, "(f x_i) is ground");
    if (i % 5 == 0) yices_incref_term(t);
    kept[i] = t;
  }

  yices_garbage_collect(NULL, 0, NULL, 0, 0);
  check_kept_terms(kept);

  for (i=0; i<NUM_TERMS; i++) {
    t = yices_application1(f, yices_add(c, yices_int32(i)));
    check(yices_term_is_ground(t) == 1, "(f (+ c i)) is not ground after the GC");
  }

  yices_garbage_collect(NULL, 0, NULL, 0, 0);
  check_kept_terms(kept);

  for (i=0; i<NUM_TERMS; i++) {
    t = yices_application1(f, yices_new_variable(I));
    check(yices_term_is_ground(t) == 0, "(f y_i) is ground after the GC");
  }
}

int main(void) {
  yices_init();
  test_ground_term_after_gc();
  test_term_with_variable_after_gc();
  test_many_terms_after_gc();
  yices_exit();

  return 0;
}
