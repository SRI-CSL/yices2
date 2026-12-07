/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #739: MCSAT stores a definition lemma, and mcsat_pop asserts the lemma again.
 * If yices_garbage_collect deletes the lemma term, the pop does not assert the lemma. When a
 * new term gets the id of the lemma, the pop asserts the new term in place of the lemma.
 *
 * Issue #741: during a check, a plugin can send a plain lemma, and MCSAT stores the lemma until
 * the next assertion. If yices_garbage_collect deletes the lemma term, a new term can get the id
 * of the lemma. Then the next assertion asserts the new term in place of the lemma.
 */

#include <stdio.h>
#include <stdlib.h>

#include <yices.h>

/*
 * The term table gives freed ids to new terms before it uses new slots. Without the fixes, the
 * collection frees 14 terms in each division case, 1 term in the update case, and 6 terms in the
 * plain-lemma case. Thus the new terms get all the freed ids, and the ids of the lemmas are among
 * them.
 */
#define NUM_NEW_TERMS 50

static void fail(const char *msg) {
  fprintf(stderr, "test_issue_739_mcsat_gc_definition_lemma: %s\n", msg);
  yices_print_error(stderr);
  exit(2);
}

static context_t *make_mcsat_context(void) {
  ctx_config_t *config;
  context_t *ctx;

  config = yices_new_config();
  if (yices_set_config(config, "solver-type", "mcsat") < 0 ||
      yices_set_config(config, "mode", "push-pop") < 0) {
    fail("failed to configure an MCSAT context");
  }
  ctx = yices_new_context(config);
  yices_free_config(config);
  if (ctx == NULL) {
    fail("yices_new_context failed");
  }
  return ctx;
}

static void assert_formula(context_t *ctx, term_t f) {
  if (yices_assert_formula(ctx, f) < 0) {
    fail("yices_assert_formula failed");
  }
}

/*
 * Push a scope, and assert p and (and (not p) f) in the scope. The scope becomes inconsistent:
 * MCSAT stores the definition lemmas of the terms in f for the next pop, but the lemmas get no
 * variable.
 */
static void assert_in_inconsistent_scope(context_t *ctx, term_t p, term_t f) {
  if (yices_push(ctx) < 0) {
    fail("yices_push failed");
  }
  assert_formula(ctx, p);
  assert_formula(ctx, yices_and2(yices_not(p), f));
}

/*
 * Run yices_garbage_collect, which keeps the n terms in keep. Then make the new terms q, and
 * pop the scope.
 */
static void collect_and_pop(context_t *ctx, const term_t *keep, uint32_t n, term_t *q) {
  uint32_t k;

  yices_garbage_collect(keep, n, NULL, 0, 0);
  for (k = 0; k < NUM_NEW_TERMS; k++) {
    q[k] = yices_new_uninterpreted_term(yices_bool_type());
  }
  if (yices_pop(ctx) < 0) {
    fail("yices_pop failed");
  }
}

/*
 * After the collection and the pop, assert the negation of each new term. If the pop asserts a
 * new term, the answer is unsat. The right answer is sat.
 */
static void check_pop_asserts_no_new_term(term_t f) {
  context_t *ctx;
  term_t p, keep[1], q[NUM_NEW_TERMS];
  uint32_t k;

  ctx = make_mcsat_context();
  p = yices_new_uninterpreted_term(yices_bool_type());
  assert_in_inconsistent_scope(ctx, p, f);
  keep[0] = p;
  collect_and_pop(ctx, keep, 1, q);
  for (k = 0; k < NUM_NEW_TERMS; k++) {
    assert_formula(ctx, yices_not(q[k]));
  }
  // While an MCSAT context stores a definition lemma, when `yices_garbage_collect` runs,
  // the context shall keep the lemma.
  if (yices_check_context(ctx, NULL) != YICES_STATUS_SAT) {
    fail("the check after the collection and the pop did not return sat");
  }

  yices_free_context(ctx);
}

/*
 * The NA plugin sends the lemmas of an integer division as definition lemmas.
 */
static void test_integer_division(void) {
  term_t x, y;

  x = yices_new_uninterpreted_term(yices_int_type());
  y = yices_new_uninterpreted_term(yices_int_type());
  check_pop_asserts_no_new_term(yices_arith_eq_atom(yices_idiv(x, y), yices_int32(1)));
}

/*
 * After the pop, (div x y) keeps its variable, so the NA plugin does not send the lemmas of
 * (div x y) again. When x is 5 and y is 2, only the lemmas that the pop asserts again make
 * (div x y) equal to 2. Thus, if the collection deletes the lemmas, the answer is sat. The right
 * answer is unsat. The check uses bounds on x and y, not equalities. With equalities, MCSAT
 * answers unsat also when the collection deletes the lemmas.
 */
static void test_integer_division_lemmas_after_pop(void) {
  context_t *ctx;
  term_t p, x, y, keep[3], q[NUM_NEW_TERMS];

  ctx = make_mcsat_context();
  p = yices_new_uninterpreted_term(yices_bool_type());
  x = yices_new_uninterpreted_term(yices_int_type());
  y = yices_new_uninterpreted_term(yices_int_type());
  assert_in_inconsistent_scope(ctx, p, yices_arith_eq_atom(yices_idiv(x, y), yices_int32(1)));
  keep[0] = p;
  keep[1] = x;
  keep[2] = y;
  collect_and_pop(ctx, keep, 3, q);
  assert_formula(ctx, yices_arith_geq_atom(x, yices_int32(5)));
  assert_formula(ctx, yices_arith_leq_atom(x, yices_int32(5)));
  assert_formula(ctx, yices_arith_geq_atom(y, yices_int32(2)));
  assert_formula(ctx, yices_arith_leq_atom(y, yices_int32(2)));
  assert_formula(ctx, yices_arith_geq_atom(yices_idiv(x, y), yices_int32(7)));
  // While an MCSAT context stores a definition lemma, when `yices_garbage_collect` runs,
  // the context shall keep the lemma.
  if (yices_check_context(ctx, NULL) != YICES_STATUS_UNSAT) {
    fail("the check of (div x y) after the collection and the pop did not return unsat");
  }

  yices_free_context(ctx);
}

/*
 * The UF plugin sends the index lemma of an update term as a definition lemma.
 */
static void test_update(void) {
  type_t int_type, fun_type;
  term_t a, b, i, v;

  int_type = yices_int_type();
  fun_type = yices_function_type1(int_type, int_type);
  a = yices_new_uninterpreted_term(fun_type);
  b = yices_new_uninterpreted_term(fun_type);
  i = yices_new_uninterpreted_term(int_type);
  v = yices_new_uninterpreted_term(int_type);
  check_pop_asserts_no_new_term(yices_eq(a, yices_update1(b, i, v)));
}

/*
 * During the check, the UF plugin makes a diff witness for (/= f g). The witness has a scalar
 * type, so the NA plugin sends the range lemma of the witness as a plain lemma. MCSAT stores the
 * plain lemma until the next assertion. If the collection deletes the lemma, the next assertion
 * asserts a new term in place of the lemma, and the answer is unsat. The right answer is sat.
 */
static void test_plain_lemma_after_check(void) {
  context_t *ctx;
  type_t scalar_type, fun_type;
  term_t f, g, keep[2], q[NUM_NEW_TERMS];
  uint32_t k;

  ctx = make_mcsat_context();
  scalar_type = yices_new_scalar_type(2);
  fun_type = yices_function_type1(scalar_type, yices_bool_type());
  f = yices_new_uninterpreted_term(fun_type);
  g = yices_new_uninterpreted_term(fun_type);
  assert_formula(ctx, yices_neq(f, g));
  if (yices_check_context(ctx, NULL) != YICES_STATUS_SAT) {
    fail("the check before the collection did not return sat");
  }
  keep[0] = f;
  keep[1] = g;
  yices_garbage_collect(keep, 2, NULL, 0, 0);
  for (k = 0; k < NUM_NEW_TERMS; k++) {
    q[k] = yices_new_uninterpreted_term(yices_bool_type());
  }
  for (k = 0; k < NUM_NEW_TERMS; k++) {
    assert_formula(ctx, yices_not(q[k]));
  }
  // While an MCSAT context stores a plain lemma that MCSAT has not asserted yet, when
  // `yices_garbage_collect` runs, the context shall keep the lemma.
  if (yices_check_context(ctx, NULL) != YICES_STATUS_SAT) {
    fail("the check after the collection did not return sat");
  }

  yices_free_context(ctx);
}

int main(void) {
  if (! yices_has_mcsat()) {
    return 1; // skipped: build without MCSAT
  }

  yices_init();
  test_integer_division();
  // Delete all terms between two cases, so that the collection in each case frees only the
  // terms of that case.
  yices_reset();
  test_integer_division_lemmas_after_pop();
  yices_reset();
  test_update();
  yices_reset();
  test_plain_lemma_after_check();
  yices_exit();
  return 0;
}
