/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #738: after a pop, an if-then-else term can keep its MCSAT variable, and then the ite plugin does not
 * send its lemmas again. The ite plugin also sends the lemmas as definition lemmas, and mcsat_pop asserts them
 * again.
 *
 * The first case runs yices_garbage_collect before the pop, in a scope that is inconsistent (#739). The second
 * case has no user push and no user pop. Its pop is the pop of the internal scope of a check with assumptions.
 */

#include <stdio.h>
#include <stdlib.h>

#include <yices.h>

/*
 * The term table gives freed ids to new terms before it uses new slots. If the collection deleted the lemmas,
 * the new terms would get the ids of the lemmas, and the pop would assert the new terms.
 */
#define NUM_NEW_TERMS 50

static void fail(const char *msg) {
  fprintf(stderr, "test_issue_738_mcsat_ite_lemmas: %s\n", msg);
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
 * After the collection and the pop, only the stored definition lemmas define t.
 */
static void test_collection_in_inconsistent_scope(void) {
  context_t *ctx;
  type_t u, keep_types[1];
  term_t a, b, c, p, t, keep[5], q[NUM_NEW_TERMS];
  uint32_t k;

  ctx = make_mcsat_context();
  u = yices_new_uninterpreted_type();
  a = yices_new_uninterpreted_term(u);
  b = yices_new_uninterpreted_term(u);
  c = yices_new_uninterpreted_term(yices_bool_type());
  p = yices_new_uninterpreted_term(yices_bool_type());
  t = yices_ite(c, a, b);

  // The second assertion makes the scope inconsistent, so MCSAT does not assert the lemmas of t in the scope.
  if (yices_push(ctx) < 0) {
    fail("yices_push failed");
  }
  assert_formula(ctx, p);
  assert_formula(ctx, yices_and2(yices_not(p), yices_neq(a, t)));

  keep[0] = a;
  keep[1] = b;
  keep[2] = c;
  keep[3] = p;
  keep[4] = t;
  keep_types[0] = u;
  yices_garbage_collect(keep, 5, keep_types, 1, 0);
  for (k = 0; k < NUM_NEW_TERMS; k++) {
    q[k] = yices_new_uninterpreted_term(yices_bool_type());
  }

  if (yices_pop(ctx) < 0) {
    fail("yices_pop failed");
  }
  for (k = 0; k < NUM_NEW_TERMS; k++) {
    assert_formula(ctx, yices_not(q[k]));
  }
  assert_formula(ctx, yices_neq(a, t));

  // While an MCSAT context stores a definition lemma, when `yices_garbage_collect` runs, the context shall keep
  // the lemma.
  if (yices_check_context(ctx, NULL) != YICES_STATUS_SAT) {
    fail("the check after the collection and the pop did not return sat");
  }

  // While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
  // formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
  assert_formula(ctx, c);
  if (yices_check_context(ctx, NULL) != YICES_STATUS_UNSAT) {
    fail("the check with c did not return unsat");
  }

  yices_free_context(ctx);
}

/*
 * In a context that supports push and pop, an MCSAT check with assumptions asserts the assumptions in an internal
 * scope. When the check returns sat, the next call pops that scope. Thus t gets its variable in the scope of the
 * first check, and the second check pops that scope.
 */
static void test_check_with_assumptions(void) {
  context_t *ctx;
  type_t u;
  term_t a, b, c, t, assumptions[2];

  ctx = make_mcsat_context();
  u = yices_new_uninterpreted_type();
  a = yices_new_uninterpreted_term(u);
  b = yices_new_uninterpreted_term(u);
  c = yices_new_uninterpreted_term(yices_bool_type());
  t = yices_ite(c, a, b);

  assumptions[0] = yices_neq(a, t);
  if (yices_check_context_with_assumptions(ctx, NULL, 1, assumptions) != YICES_STATUS_SAT) {
    fail("the check with the assumption (/= a t) did not return sat");
  }

  // While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
  // formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
  assumptions[0] = c;
  assumptions[1] = yices_neq(a, t);
  if (yices_check_context_with_assumptions(ctx, NULL, 2, assumptions) != YICES_STATUS_UNSAT) {
    fail("the check with the assumptions c and (/= a t) did not return unsat");
  }

  yices_free_context(ctx);
}

int main(void) {
  if (! yices_has_mcsat()) {
    return 1; // skipped: build without MCSAT
  }

  yices_init();
  test_collection_in_inconsistent_scope();
  // Delete all terms between the two cases.
  yices_reset();
  test_check_with_assumptions();
  yices_exit();
  return 0;
}
