/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <assert.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

/*
 * This test reaches into internal headers to inspect
 * sat_delegate_stats_t and context_get_sat_delegate_stats, which are
 * not exposed through the public yices.h API.  The corresponding
 * carve-out for -Wpedantic / -Wextra lives in tests/api/Makefile.
 */
#include "context/context.h"
#include "solvers/bv/dimacs_printer.h"
#include "solvers/cdcl/delegate.h"
#include "solvers/cdcl/new_sat_solver.h"
#include "yices.h"

static void expect_status(context_t *ctx, const param_t *params, smt_status_t expected) {
  smt_status_t stat;

  stat = yices_check_context(ctx, params);
  assert(stat == expected);
  assert(yices_error_code() == YICES_NO_ERROR);
}

static bool is_incremental_delegate_name(const char *delegate) {
  return strcmp(delegate, "cadical") == 0 || strcmp(delegate, "cryptominisat") == 0;
}

static bool supports_append_mode(const char *delegate) {
  return strcmp(delegate, "y2sat") == 0 || is_incremental_delegate_name(delegate);
}

static context_t *new_qfbv_context_with_delegate(const char *mode, const char *delegate,
                                                 const char *incremental_mode) {
  ctx_config_t *config;
  context_t *ctx;

  config = yices_new_config();
  assert(config != NULL);

  assert(yices_default_config_for_logic(config, "QF_BV") == 0);
  assert(yices_set_config(config, "mode", mode) == 0);
  assert(yices_set_config(config, "sat-delegate", delegate) == 0);
  if (incremental_mode != NULL) {
    assert(yices_set_config(config, "sat-delegate-incremental-mode", incremental_mode) == 0);
  }

  ctx = yices_new_context(config);
  assert(ctx != NULL);

  yices_free_config(config);
  return ctx;
}

static context_t *new_qfbv_pushpop_context_with_delegate(const char *delegate, const char *incremental_mode) {
  return new_qfbv_context_with_delegate("push-pop", delegate, incremental_mode);
}

static term_t new_branching_sat_formula(void) {
  type_t bv8;
  term_t x, y, f0, f1;

  bv8 = yices_bv_type(8);
  x = yices_new_uninterpreted_term(bv8);
  y = yices_new_uninterpreted_term(bv8);
  f0 = yices_bveq_atom(yices_bvand2(x, y), yices_bvconst_uint32(8, 0x0f));
  f1 = yices_bveq_atom(yices_bvor2(x, y), yices_bvconst_uint32(8, 0xff));

  return yices_and2(f0, f1);
}

static term_t new_bool_assumption(void) {
  return yices_new_uninterpreted_term(yices_bool_type());
}

static void check_default_mode_stats_case(const char *delegate) {
  term_t f;
  context_t *ctx;
  sat_delegate_stats_t stats;

  f = new_branching_sat_formula();

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, NULL);
  assert(yices_assert_formula(ctx, f) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  context_get_sat_delegate_stats(ctx, &stats);
  if (strcmp(delegate, "y2sat") == 0) {
    assert(stats.append_checks == 1);
    assert(stats.rebuild_checks == 0);
    assert(stats.selector_frame_checks == 0);
  } else if (is_incremental_delegate_name(delegate)) {
    assert(stats.selector_frame_checks == 1);
    assert(stats.rebuild_checks == 0);
    assert(stats.append_checks == 0);
  } else {
    assert(stats.rebuild_checks == 1);
    assert(stats.append_checks == 0);
    assert(stats.selector_frame_checks == 0);
  }

  yices_free_context(ctx);
}

static void check_rebuild_mode_stats_case(const char *delegate) {
  term_t f0, f1;
  context_t *ctx;
  sat_delegate_stats_t stats;

  f0 = new_branching_sat_formula();
  f1 = new_branching_sat_formula();

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, "rebuild");
  assert(yices_assert_formula(ctx, f0) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  assert(yices_assert_formula(ctx, f1) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.rebuild_checks == 2);
  assert(stats.append_checks == 0);
  assert(stats.selector_frame_checks == 0);

  yices_free_context(ctx);
}

static void check_append_mode_add_after_solve_case(const char *delegate) {
  term_t f0, f1;
  context_t *ctx;
  sat_delegate_stats_t stats;
  smt_status_t stat;
  term_t a;

  if (!supports_append_mode(delegate)) {
    return;
  }

  f0 = new_branching_sat_formula();
  f1 = new_branching_sat_formula();

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, "append");
  assert(yices_assert_formula(ctx, f0) == 0);
  if (strcmp(delegate, "y2sat") == 0) {
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  } else {
    a = new_bool_assumption();
    stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
    assert(stat == YICES_STATUS_SAT);
  }
  assert(yices_assert_formula(ctx, f1) == 0);
  if (strcmp(delegate, "y2sat") == 0) {
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  } else {
    stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
    assert(stat == YICES_STATUS_SAT);
  }

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.append_checks == 2);
  assert(stats.rebuild_checks == 0);
  assert(stats.selector_frame_checks == 0);
  if (strcmp(delegate, "y2sat") != 0) {
    assert(stats.delegate_initializations == 1);
    assert(stats.post_check_clause_forwards > 0);
  }

  yices_free_context(ctx);
}

static void check_y2sat_append_add_sat_clause_after_solve_case(void) {
  type_t bv8;
  term_t x, y, u, v, zero, a, b, p, d, hard, f0, f1;
  model_t *mdl;
  context_t *ctx;
  sat_delegate_stats_t stats;
  int32_t pval, dval;

  bv8 = yices_bv_type(8);
  x = yices_new_uninterpreted_term(bv8);
  y = yices_new_uninterpreted_term(bv8);
  u = yices_new_uninterpreted_term(bv8);
  v = yices_new_uninterpreted_term(bv8);
  zero = yices_bvconst_uint32(8, 0);
  a = yices_bveq_atom(yices_bvadd(x, yices_bvconst_uint32(8, 1)), x);
  b = yices_bveq_atom(y, zero);
  p = yices_bveq_atom(u, zero);
  d = yices_bveq_atom(v, zero);
  hard = yices_or2(a, b);
  f0 = yices_and2(hard, yices_or2(p, d));

  ctx = new_qfbv_pushpop_context_with_delegate("y2sat", "append");
  assert(yices_assert_formula(ctx, f0) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  mdl = yices_get_model(ctx, 1);
  assert(mdl != NULL);
  pval = yices_formula_true_in_model(mdl, p);
  assert(pval == 0 || pval == 1);
  dval = yices_formula_true_in_model(mdl, d);
  assert(dval == 0 || dval == 1);
  yices_free_model(mdl);

  f1 = yices_or2(pval ? yices_not(p) : p, dval ? yices_not(d) : d);

  assert(yices_assert_formula(ctx, f1) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.append_checks == 2);
  assert(stats.rebuild_checks == 0);

  yices_free_context(ctx);
}

static term_t block_current_model_on_atoms(context_t *ctx, uint32_t n, term_t *atoms) {
  term_t lits[4];
  model_t *mdl;
  uint32_t i;
  int32_t val;

  assert(n <= 4);

  mdl = yices_get_model(ctx, 1);
  assert(mdl != NULL);

  for (i=0; i<n; i++) {
    val = yices_formula_true_in_model(mdl, atoms[i]);
    assert(val == 0 || val == 1);
    lits[i] = val ? yices_not(atoms[i]) : atoms[i];
  }

  yices_free_model(mdl);
  return yices_or(n, lits);
}

static void check_y2sat_append_three_round_blocking_case(void) {
  type_t bv8;
  term_t x, y, u[3], zero, a, b, hard, atoms[3], f0, block;
  context_t *ctx;
  sat_delegate_stats_t stats;
  uint32_t i;

  bv8 = yices_bv_type(8);
  zero = yices_bvconst_uint32(8, 0);

  x = yices_new_uninterpreted_term(bv8);
  y = yices_new_uninterpreted_term(bv8);
  a = yices_bveq_atom(yices_bvadd(x, yices_bvconst_uint32(8, 1)), x);
  b = yices_bveq_atom(y, zero);
  hard = yices_or2(a, b);

  for (i=0; i<3; i++) {
    u[i] = yices_new_uninterpreted_term(bv8);
    atoms[i] = yices_bveq_atom(u[i], zero);
  }
  f0 = yices_and2(hard, yices_or(3, atoms));

  ctx = new_qfbv_pushpop_context_with_delegate("y2sat", "append");
  assert(yices_assert_formula(ctx, f0) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  for (i=0; i<3; i++) {
    block = block_current_model_on_atoms(ctx, 3, atoms);
    assert(yices_assert_formula(ctx, block) == 0);
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  }

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.append_checks == 4);
  assert(stats.rebuild_checks == 0);

  yices_free_context(ctx);
}

static void check_y2sat_delegate_multi_check_add_clause_after_sat_case(void) {
  delegate_t delegate;
  literal_t clause[2];
  bval_t v1, v2;

  assert(init_delegate_incremental(&delegate, "y2sat", 3));

  clause[0] = pos_lit(1);
  clause[1] = pos_lit(2);
  delegate.add_clause(delegate.solver, 2, clause);
  assert(delegate.check(delegate.solver) == YICES_STATUS_SAT);

  v1 = delegate_get_value(&delegate, 1);
  v2 = delegate_get_value(&delegate, 2);
  assert(bval_is_def(v1));
  assert(bval_is_def(v2));

  clause[0] = (v1 == VAL_TRUE) ? neg_lit(1) : pos_lit(1);
  clause[1] = (v2 == VAL_TRUE) ? neg_lit(2) : pos_lit(2);
  delegate.add_clause(delegate.solver, 2, clause);
  assert(delegate.check(delegate.solver) == YICES_STATUS_SAT);

  delete_delegate(&delegate);
}

static void check_y2sat_delegate_append_substituted_literal_case(void) {
  delegate_t delegate;
  sat_solver_t *solver;
  bvar_t subst;
  literal_t l;
  bval_t v;

  assert(init_delegate_incremental(&delegate, "y2sat", 3));

  delegate.add_binary_clause(delegate.solver, neg_lit(1), pos_lit(2));
  delegate.add_binary_clause(delegate.solver, pos_lit(1), neg_lit(2));
  assert(delegate.check(delegate.solver) == YICES_STATUS_SAT);

  solver = delegate.solver;
  /*
   * The two binary clauses make x1 and x2 equivalent, so current SCC
   * simplification substitutes one by the other. If that heuristic changes
   * and neither variable is substituted, this white-box regression is not
   * applicable.
   */
  if (solver->ante_tag[1] == ATAG_SUBST) {
    subst = 1;
  } else if (solver->ante_tag[2] == ATAG_SUBST) {
    subst = 2;
  } else {
    delete_delegate(&delegate);
    return;
  }

  v = delegate_get_value(&delegate, subst);
  assert(bval_is_def(v));

  l = (v == VAL_TRUE) ? neg_lit(subst) : pos_lit(subst);
  delegate.add_unit_clause(delegate.solver, l);
  assert(delegate.check(delegate.solver) == YICES_STATUS_SAT);

  delete_delegate(&delegate);
}

static void check_append_mode_rebuild_after_pop_case(const char *delegate) {
  term_t f0, f1;
  context_t *ctx;
  sat_delegate_stats_t stats;
  smt_status_t stat;
  term_t a;

  if (!supports_append_mode(delegate)) {
    return;
  }

  f0 = new_branching_sat_formula();
  f1 = new_branching_sat_formula();

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, "append");
  assert(yices_assert_formula(ctx, f0) == 0);
  if (strcmp(delegate, "y2sat") == 0) {
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  } else {
    a = new_bool_assumption();
    stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
    assert(stat == YICES_STATUS_SAT);
  }
  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, f1) == 0);
  if (strcmp(delegate, "y2sat") == 0) {
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  } else {
    stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
    assert(stat == YICES_STATUS_SAT);
  }
  assert(yices_pop(ctx) == 0);
  if (strcmp(delegate, "y2sat") == 0) {
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  } else {
    stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
    assert(stat == YICES_STATUS_SAT);
  }

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.append_checks == 3);
  if (strcmp(delegate, "y2sat") != 0) {
    assert(stats.delegate_initializations == 2);
    assert(stats.delegate_reinitializations == 1);
  }

  yices_free_context(ctx);
}

static void check_selector_mode_add_after_solve_case(const char *delegate) {
  term_t f0, f1;
  context_t *ctx;
  sat_delegate_stats_t stats;
  smt_status_t stat;
  term_t a;

  if (!is_incremental_delegate_name(delegate)) {
    return;
  }

  f0 = new_branching_sat_formula();
  f1 = new_branching_sat_formula();

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, "selector-frames");
  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, f0) == 0);
  a = new_bool_assumption();
  stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
  assert(stat == YICES_STATUS_SAT);
  assert(yices_assert_formula(ctx, f1) == 0);
  stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
  assert(stat == YICES_STATUS_SAT);

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.selector_frame_checks == 2);
  assert(stats.rebuild_checks == 0);
  assert(stats.append_checks == 0);
  assert(stats.selector_variables == 1);
  assert(stats.selector_assumptions == 2);
  assert(stats.post_check_clause_forwards > 0);

  yices_free_context(ctx);
}

static void check_selector_mode_long_pushpop_case(const char *delegate) {
  context_t *ctx;
  sat_delegate_stats_t stats;
  uint32_t i;

  if (!is_incremental_delegate_name(delegate)) {
    return;
  }

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, "selector-frames");

  for (i=0; i<24; i++) {
    term_t f, a;
    smt_status_t stat;

    f = new_branching_sat_formula();
    a = new_bool_assumption();
    assert(yices_push(ctx) == 0);
    assert(yices_assert_formula(ctx, f) == 0);
    stat = yices_check_context_with_assumptions(ctx, NULL, 1, &a);
    assert(stat == YICES_STATUS_SAT);
    assert(yices_pop(ctx) == 0);
  }

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.selector_variables == 24);
  assert(stats.selector_retirements == 24);
  assert(stats.selector_assumptions == 24);

  yices_free_context(ctx);
}

/*
 * Assert (or a l1 l2 l3) for each sign pattern i of v[0], v[1], v[2] such that first <= i < last.
 * Pattern 7 is (or a (not v[0]) (not v[1]) (not v[2])). If a is NULL_TERM, a is left out.
 *
 * Patterns 0 to 6 with no a force v[0], v[1], and v[2] to be true. The search finds this
 * only after a conflict, so the check calls the delegate.
 */
static void assert_sign_patterns(context_t *ctx, term_t a, const term_t v[3], uint32_t first, uint32_t last) {
  term_t lit[4];
  uint32_t i, j, n;

  for (i=first; i<last; i++) {
    for (j=0; j<3; j++) {
      lit[j] = ((i >> j) & 1) != 0 ? yices_not(v[j]) : v[j];
    }
    n = 3;
    if (a != NULL_TERM) {
      lit[n ++] = a;
    }
    assert(yices_assert_formula(ctx, yices_or(n, lit)) == 0);
  }
}

static void new_bool_terms(uint32_t n, term_t *v) {
  uint32_t i;

  for (i=0; i<n; i++) {
    v[i] = yices_new_uninterpreted_term(yices_bool_type());
  }
}

static void check_delegate_was_called(context_t *ctx) {
  sat_delegate_stats_t stats;

  context_get_sat_delegate_stats(ctx, &stats);
  assert(stats.delegate_initializations > 0);
}

/*
 * When Yices copies a clause that the core marked as true to a SAT delegate, Yices shall add
 * the original literals of the clause to the delegate.
 *
 * After a push, the core keeps the clauses that are true at the base level,
 * but it marks them. A marked clause must not make the delegate answer unsat.
 */
static void check_true_clause_after_push_case(const char *delegate, const char *mode) {
  context_t *ctx;
  term_t a, u[3], v[3];

  a = new_bool_assumption();
  new_bool_terms(3, u);
  new_bool_terms(3, v);

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, mode);
  assert_sign_patterns(ctx, a, u, 0, 1);
  assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, a) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  check_delegate_was_called(ctx);

  yices_free_context(ctx);
}

/*
 * When Yices copies a clause that the core marked as true to a SAT delegate, Yices shall add
 * the original literals of the clause to the delegate.
 *
 * The clauses that contain a are true in the first check and not in the second check.
 * The delegate must have them in the second check.
 */
static void check_true_clause_restored_by_pop_case(const char *delegate, const char *mode) {
  context_t *ctx;
  term_t a, u[3], v[3];

  a = new_bool_assumption();
  new_bool_terms(3, u);
  new_bool_terms(3, v);

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, mode);
  assert_sign_patterns(ctx, a, u, 0, 8);
  assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, a) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  check_delegate_was_called(ctx);
  assert(yices_pop(ctx) == 0);

  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, yices_not(a)) == 0);
  expect_status(ctx, NULL, YICES_STATUS_UNSAT);

  yices_free_context(ctx);
}

/*
 * When a check uses a SAT delegate from an earlier check, the context shall add to the delegate
 * each clause that the core received after the earlier check.
 *
 * At base level 0, the core deletes the clauses that contain a when a is asserted.
 * The delegate must still receive the clause that is asserted after a.
 */
static void check_new_clause_after_deletion_case(const char *delegate, const char *mode) {
  context_t *ctx;
  term_t a, u[3], v[3];

  a = new_bool_assumption();
  new_bool_terms(3, u);
  new_bool_terms(3, v);

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, mode);
  assert_sign_patterns(ctx, a, u, 0, 4);
  assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  check_delegate_was_called(ctx);

  assert(yices_assert_formula(ctx, a) == 0);
  assert_sign_patterns(ctx, NULL_TERM, v, 7, 8);
  expect_status(ctx, NULL, YICES_STATUS_UNSAT);

  yices_free_context(ctx);
}

/*
 * While a SAT delegate is live, the context shall not map a core variable to the delegate
 * variable of a selector.
 *
 * The delegate keeps the selector of a popped level false forever.
 *
 * Each level forces all its variables to be true. The second level has more variables than
 * the first level, so its variables use the indices that follow the first level.
 */
static void check_selector_index_not_reused_case(const char *delegate, uint32_t depth) {
  context_t *ctx;
  term_t v[3];
  uint32_t i, j;

  ctx = new_qfbv_pushpop_context_with_delegate(delegate, "selector-frames");
  for (i=0; i<depth; i++) {
    new_bool_terms(3, v);
    assert(yices_push(ctx) == 0);
    assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  }
  check_delegate_was_called(ctx);
  for (i=0; i<depth; i++) {
    assert(yices_pop(ctx) == 0);
  }

  assert(yices_push(ctx) == 0);
  for (j=0; j<4 * depth; j++) {
    new_bool_terms(3, v);
    assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
  }
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  yices_free_context(ctx);
}

/*
 * When `smt_clear` is called, `smt_clear` shall remove from the core each value that came from
 * the model of a SAT delegate.
 *
 * Here, a can be true or false. We assert the opposite of its value.
 */
static void check_interactive_assert_after_model_case(const char *delegate, const char *mode) {
  context_t *ctx;
  model_t *model;
  term_t a, u[3], v[3];
  int32_t val;

  a = new_bool_assumption();
  new_bool_terms(3, u);
  new_bool_terms(3, v);

  ctx = new_qfbv_context_with_delegate("interactive", delegate, mode);
  assert_sign_patterns(ctx, a, u, 0, 1);
  assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  check_delegate_was_called(ctx);

  model = yices_get_model(ctx, true);
  assert(model != NULL);
  assert(yices_get_bool_value(model, a, &val) == 0);
  yices_free_model(model);

  assert(yices_assert_formula(ctx, val ? yices_not(a) : a) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);

  yices_free_context(ctx);
}

/*
 * Formula x * y = c with 1 < x < y, on fresh 8-bit variables and with no overflow
 * - it is satisfiable if c is 35 or 77
 * - it is unsatisfiable if c is a prime number
 */
static term_t new_factoring_formula(uint32_t c) {
  type_t bv8;
  term_t x, y, f[3];

  bv8 = yices_bv_type(8);
  x = yices_new_uninterpreted_term(bv8);
  y = yices_new_uninterpreted_term(bv8);
  f[0] = yices_bveq_atom(yices_bvmul(yices_zero_extend(x, 8), yices_zero_extend(y, 8)),
                         yices_bvconst_uint32(16, c));
  f[1] = yices_bvgt_atom(x, yices_bvconst_uint32(8, 1));
  f[2] = yices_bvgt_atom(y, x);
  return yices_and(3, f);
}

/*
 * When the core removes the level that a check pushed, the context shall exclude the clauses of
 * that level from later checks of the SAT delegate.
 *
 * In interactive mode, each check bit-blasts inside such a level.
 */
static void check_interactive_repeated_checks_case(const char *delegate, const char *mode) {
  context_t *ctx;
  uint32_t i;

  ctx = new_qfbv_context_with_delegate("interactive", delegate, mode);
  for (i=0; i<3; i++) {
    assert(yices_assert_formula(ctx, new_factoring_formula(35)) == 0);
    expect_status(ctx, NULL, YICES_STATUS_SAT);
  }
  check_delegate_was_called(ctx);

  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, new_factoring_formula(37)) == 0);
  expect_status(ctx, NULL, YICES_STATUS_UNSAT);
  assert(yices_pop(ctx) == 0);

  assert(yices_assert_formula(ctx, new_factoring_formula(77)) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  assert(yices_assert_formula(ctx, new_factoring_formula(41)) == 0);
  expect_status(ctx, NULL, YICES_STATUS_UNSAT);

  yices_free_context(ctx);
}

/*
 * When the core removes the level that a check pushed, the context shall exclude the clauses of
 * that level from later checks of the SAT delegate.
 *
 * Here, yices_pop removes the level of the unsat check.
 */
static void check_interactive_pop_after_unsat_case(const char *delegate, const char *mode) {
  context_t *ctx;

  ctx = new_qfbv_context_with_delegate("interactive", delegate, mode);

  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, new_factoring_formula(37)) == 0);
  expect_status(ctx, NULL, YICES_STATUS_UNSAT);
  check_delegate_was_called(ctx);
  assert(yices_pop(ctx) == 0);

  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, new_factoring_formula(35)) == 0);
  expect_status(ctx, NULL, YICES_STATUS_SAT);
  assert(yices_pop(ctx) == 0);

  yices_free_context(ctx);
}

/*
 * When `dimacs_print_clause` prints a clause that the core marked as true, `dimacs_print_clause`
 * shall print the original literals of the clause.
 */
static void check_dimacs_export_after_push_case(void) {
  context_t *ctx;
  term_t a, u[3], v[3];
  FILE *f;
  char line[200];

  a = new_bool_assumption();
  new_bool_terms(3, u);
  new_bool_terms(3, v);

  ctx = new_qfbv_pushpop_context_with_delegate("y2sat", "rebuild");
  assert_sign_patterns(ctx, a, u, 0, 1);
  assert_sign_patterns(ctx, NULL_TERM, v, 0, 7);
  assert(yices_push(ctx) == 0);
  assert(yices_assert_formula(ctx, a) == 0);
  yices_check_context(ctx, NULL);

  f = tmpfile();
  assert(f != NULL);
  dimacs_print_core(f, ctx->core);
  rewind(f);
  while (fgets(line, sizeof(line), f) != NULL) {
    assert(strcmp(line, "0\n") != 0);
  }
  fclose(f);

  yices_free_context(ctx);
}

static void check_clause_forwarding_cases(const char *delegate, const char *mode) {
  check_true_clause_after_push_case(delegate, mode);
  check_true_clause_restored_by_pop_case(delegate, mode);
  check_new_clause_after_deletion_case(delegate, mode);
  check_interactive_assert_after_model_case(delegate, mode);
  check_interactive_repeated_checks_case(delegate, mode);
  check_interactive_pop_after_unsat_case(delegate, mode);
}

int main(void) {
  const char *delegates[] = { "y2sat", "cadical", "cryptominisat", "kissat" };
  uint32_t i;

  yices_init();
  assert(yices_has_delegate("y2sat"));

  for (i=0; i<sizeof(delegates)/sizeof(delegates[0]); i++) {
    if (yices_has_delegate(delegates[i])) {
      check_default_mode_stats_case(delegates[i]);
      check_rebuild_mode_stats_case(delegates[i]);
      check_append_mode_add_after_solve_case(delegates[i]);
      check_append_mode_rebuild_after_pop_case(delegates[i]);
      check_selector_mode_add_after_solve_case(delegates[i]);
      check_selector_mode_long_pushpop_case(delegates[i]);
      check_clause_forwarding_cases(delegates[i], "rebuild");
      if (supports_append_mode(delegates[i])) {
        check_clause_forwarding_cases(delegates[i], "append");
      }
      if (is_incremental_delegate_name(delegates[i])) {
        check_clause_forwarding_cases(delegates[i], "selector-frames");
        check_selector_index_not_reused_case(delegates[i], 1);
        check_selector_index_not_reused_case(delegates[i], 3);
      }
    }
  }
  check_dimacs_export_after_push_case();
  check_y2sat_append_add_sat_clause_after_solve_case();
  check_y2sat_append_three_round_blocking_case();
  check_y2sat_delegate_multi_check_add_clause_after_sat_case();
  check_y2sat_delegate_append_substituted_literal_case();

  yices_exit();
  return 0;
}
