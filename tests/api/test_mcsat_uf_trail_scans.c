/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * The MCSAT UF plugin scans the trail for explicit function disequalities in each propagate call. The scan must not
 * visit again the trail positions that it visited since the last pop.
 *
 * The problem: one distinct atom over 9 functions with a finite domain gives 36 function disequalities. That is
 * more than UF_FUN_DISEQ_WITNESS_CAP (16), so the explicit-disequality scan gets capped pairs. 200 Boolean variables
 * then add trail positions in many propagate calls.
 *
 * On master 0bbc7930, the scan visits about 680 trail positions per decision on this problem, because it visits the
 * same positions again in each call. When the scan visits a position only one time between two pops, it visits about
 * 14 positions per decision.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "yices.h"

#include "context/context_types.h"
#include "mcsat/solver.h"

#define NUM_FUNS 9
#define NUM_BOOLS 200
#define MAX_VISITS_PER_DECISION 100

static void fail(const char *msg) {
  fprintf(stderr, "test_mcsat_uf_trail_scans: %s\n", msg);
  yices_print_error(stderr);
  exit(2);
}

static context_t *make_mcsat_context(void) {
  ctx_config_t *config;
  context_t *ctx;

  config = yices_new_config();
  if (config == NULL || yices_set_config(config, "solver-type", "mcsat") < 0) {
    fail("cannot make an MCSAT configuration");
  }
  ctx = yices_new_context(config);
  yices_free_config(config);
  if (ctx == NULL) {
    fail("cannot make an MCSAT context");
  }
  return ctx;
}

/*
 * Value of the MCSAT statistic name, or -1 if the statistics have no such line.
 */
static int64_t mcsat_stat_value(context_t *ctx, const char *name) {
  FILE *tmp;
  char line[256];
  char needle[160];
  int64_t value;

  tmp = tmpfile();
  if (tmp == NULL) {
    fail("cannot open a temporary file");
  }
  mcsat_show_stats(ctx->mcsat, tmp);
  fflush(tmp);
  rewind(tmp);

  snprintf(needle, sizeof(needle), ":%s ", name);
  value = -1;
  while (fgets(line, sizeof(line), tmp) != NULL) {
    char *p = strstr(line, needle);
    if (p != NULL) {
      value = strtoll(p + strlen(needle), NULL, 10);
      break;
    }
  }
  fclose(tmp);
  return value;
}

static void test_scans_visit_each_position_once_between_pops(void) {
  type_t domain, fun_type;
  term_t funs[NUM_FUNS];
  term_t bools[NUM_BOOLS];
  context_t *ctx;
  int64_t decisions, explicit_visits;
  uint32_t i;

  domain = yices_bv_type(3);
  fun_type = yices_function_type1(domain, yices_bool_type());
  for (i = 0; i < NUM_FUNS; i ++) {
    funs[i] = yices_new_uninterpreted_term(fun_type);
  }
  for (i = 0; i < NUM_BOOLS; i ++) {
    bools[i] = yices_new_uninterpreted_term(yices_bool_type());
  }

  ctx = make_mcsat_context();
  if (yices_assert_formula(ctx, yices_distinct(NUM_FUNS, funs)) < 0) {
    fail("cannot assert the distinct atom");
  }
  for (i = 0; i + 1 < NUM_BOOLS; i ++) {
    if (yices_assert_formula(ctx, yices_or2(bools[i], bools[i + 1])) < 0) {
      fail("cannot assert a clause");
    }
  }
  /*
   * When a pop or a change of the equality-sensitivity generation occurs, the UF plugin shall clear the prefix of
   * the explicit-disequality scan.
   *
   * The search backjumps, and each backjump pops. In a debug build, a prefix that a pop does not clear fails an
   * assert in the next scan.
   */
  if (yices_check_context(ctx, NULL) != YICES_STATUS_SAT) {
    fail("expected sat");
  }

  decisions = mcsat_stat_value(ctx, "mcsat::decisions");
  explicit_visits = mcsat_stat_value(ctx, "mcsat::uf::fun_diseq_trail_visits");
  if (decisions <= 0) {
    fail("expected decisions");
  }

  /*
   * The UF plugin shall add the number of trail positions that each explicit-disequality scan visits to the
   * statistic mcsat::uf::fun_diseq_trail_visits.
   */
  if (explicit_visits <= 0) {
    fail("mcsat::uf::fun_diseq_trail_visits is missing or 0");
  }

  /*
   * While the explicit-disequality scan has a prefix, when the UF plugin runs an explicit-disequality scan, the UF
   * plugin shall visit each trail position from the end of that prefix to the trail size at the start of the scan,
   * and no other position.
   */
  if (explicit_visits > MAX_VISITS_PER_DECISION * decisions) {
    fprintf(stderr, "explicit-disequality scan: %lld visits for %lld decisions\n",
            (long long) explicit_visits, (long long) decisions);
    fail("the explicit-disequality scan visits trail positions again");
  }
  // Each decision adds a trail position that a later scan visits.
  if (explicit_visits < decisions) {
    fprintf(stderr, "explicit-disequality scan: %lld visits for %lld decisions\n",
            (long long) explicit_visits, (long long) decisions);
    fail("the explicit-disequality scan skips trail positions");
  }

  yices_free_context(ctx);
}

/*
 * The UF plugin has no cardinality check for true distinct atoms, because no distinct term can have more arguments
 * than the exact cardinality of their type. If this test fails, a distinct term can again be true and too large,
 * and the UF plugin needs that check again.
 */
static void test_distinct_over_cardinality_is_false(void) {
  type_t fun_type;
  term_t funs[5];
  term_t d;
  uint32_t i;

  // Bool -> Bool has 4 values.
  fun_type = yices_function_type1(yices_bool_type(), yices_bool_type());
  for (i = 0; i < 5; i ++) {
    funs[i] = yices_new_uninterpreted_term(fun_type);
  }

  /*
   * When mk_distinct gets more arguments than the exact cardinality of the type of its arguments, mk_distinct shall
   * return false_term.
   */
  if (yices_distinct(5, funs) != yices_false()) {
    fail("distinct of 5 functions Bool -> Bool is not false");
  }
  d = yices_distinct(4, funs);
  if (d == NULL_TERM || d == yices_false()) {
    fail("distinct of 4 functions Bool -> Bool is false or an error");
  }
}

int main(void) {
  if (! yices_has_mcsat()) {
    return 1; // skipped: build without MCSAT
  }

  yices_init();
  test_scans_visit_each_position_once_between_pops();
  test_distinct_over_cardinality_is_false();
  yices_exit();
  return 0;
}
