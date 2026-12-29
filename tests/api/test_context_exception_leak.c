/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * The context code uses longjmp to leave an assertion that is trivially
 * unsat or that it cannot process. This test makes sure that the temporary
 * objects of such an assertion do not stay in memory. It also makes sure that
 * a reset of the context frees the auxiliary polynomial.
 *
 * The test measures the heap in use, so it needs no sanitizer. It is skipped
 * on systems that do not give this number.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include <yices.h>

#if defined(__SANITIZE_ADDRESS__)
#define USE_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define USE_ASAN 1
#endif
#endif

#if defined(USE_ASAN)

// The address sanitizer keeps freed blocks, so the system numbers are too large.
// This function is in the sanitizer runtime.
extern size_t __sanitizer_get_current_allocated_bytes(void);
#define HAVE_HEAP_IN_USE 1

static size_t heap_in_use(void) {
  return __sanitizer_get_current_allocated_bytes();
}

#elif defined(__APPLE__)

#include <malloc/malloc.h>
#define HAVE_HEAP_IN_USE 1

static size_t heap_in_use(void) {
  malloc_statistics_t stats;

  malloc_zone_statistics(NULL, &stats);
  return stats.size_in_use;
}

#elif defined(__GLIBC__)

#include <malloc.h>
#define HAVE_HEAP_IN_USE 1

static size_t heap_in_use(void) {
#if __GLIBC_PREREQ(2, 33)
  return mallinfo2().uordblks;
#else
  return (unsigned) mallinfo().uordblks;
#endif
}

#else

#define HAVE_HEAP_IN_USE 0

static size_t heap_in_use(void) {
  return 0;
}

#endif

/*
 * A leaked descriptor costs at least 80 bytes. The limit is 10 bytes per round.
 */
#define WARMUP 100
#define ROUNDS 10000
#define MAX_GROWTH (10 * ROUNDS)

static int failures = 0;

static void fail(const char *msg) {
  yices_print_error(stderr);
  fprintf(stderr, "%s\n", msg);
  exit(2);
}

static context_t *new_context(const char *logic) {
  ctx_config_t *cfg;
  context_t *ctx;

  cfg = yices_new_config();
  if (yices_default_config_for_logic(cfg, logic) < 0 ||
      yices_set_config(cfg, "mode", "push-pop") < 0) {
    fail("bad configuration");
  }
  ctx = yices_new_context(cfg);
  yices_free_config(cfg);
  if (ctx == NULL) fail("failed to create context");
  return ctx;
}

static void check_growth(const char *name, size_t before, size_t after) {
  if (after > before && after - before > MAX_GROWTH) {
    fprintf(stderr, "%s: heap in use grew by %zu bytes in %d rounds\n",
            name, after - before, ROUNDS);
    failures ++;
  }
}

/*
 * If an exception stops the processing of a formula, then the context shall free the
 * temporary objects that it allocated for this formula.
 *
 * x = 2, not q, (ite (x = 1) p (ite (x = 2) q r)) is trivially unsat.
 * The nested ite becomes a conditional descriptor because x is wider than 64 bits.
 */
static void test_trivially_unsat_ite(void) {
  context_t *ctx;
  type_t tau;
  term_t x, p, q, r, eq1, eq2, ite;
  size_t before;
  int i;

  ctx = new_context("QF_BV");
  tau = yices_bv_type(96);
  x = yices_new_uninterpreted_term(tau);
  p = yices_new_uninterpreted_term(yices_bool_type());
  q = yices_new_uninterpreted_term(yices_bool_type());
  r = yices_new_uninterpreted_term(yices_bool_type());
  eq1 = yices_bveq_atom(x, yices_bvconst_uint32(96, 1));
  eq2 = yices_bveq_atom(x, yices_bvconst_uint32(96, 2));
  ite = yices_ite(eq1, p, yices_ite(eq2, q, r));

  if (yices_assert_formula(ctx, eq2) < 0 ||
      yices_assert_formula(ctx, yices_not(q)) < 0) {
    fail("assert failed");
  }

  before = 0;
  for (i=0; i<WARMUP + ROUNDS; i++) {
    if (i == WARMUP) before = heap_in_use();
    if (yices_push(ctx) < 0) fail("push failed");
    if (yices_assert_formula(ctx, ite) < 0) fail("assert failed");
    if (yices_context_status(ctx) != YICES_STATUS_UNSAT) fail("expected unsat");
    if (yices_pop(ctx) < 0) fail("pop failed");
  }
  check_growth("trivially unsat ite", before, heap_in_use());

  yices_free_context(ctx);
}

/*
 * If an exception stops the processing of a formula, then the context shall free the
 * temporary objects that it allocated for this formula.
 *
 * The assumption (h (ite p (ite b x y) z)) > 0 has a bitvector atom b.
 * A QF_UFLRA context rejects b when it flattens the nested ite.
 */
static void test_rejected_assumption(void) {
  context_t *ctx;
  type_t u, bv;
  term_t h, x, y, z, p, b, a;
  size_t before;
  int i;

  ctx = new_context("QF_UFLRA");
  u = yices_new_uninterpreted_type();
  bv = yices_bv_type(8);
  h = yices_new_uninterpreted_term(yices_function_type1(u, yices_real_type()));
  x = yices_new_uninterpreted_term(u);
  y = yices_new_uninterpreted_term(u);
  z = yices_new_uninterpreted_term(u);
  p = yices_new_uninterpreted_term(yices_bool_type());
  b = yices_bvge_atom(yices_new_uninterpreted_term(bv), yices_bvconst_uint32(8, 5));
  a = yices_arith_gt0_atom(yices_application1(h, yices_ite(p, yices_ite(b, x, y), z)));

  before = 0;
  for (i=0; i<WARMUP + ROUNDS; i++) {
    if (i == WARMUP) before = heap_in_use();
    if (yices_push(ctx) < 0) fail("push failed");
    if (yices_check_context_with_assumptions(ctx, NULL, 1, &a) != YICES_STATUS_ERROR) {
      fail("expected an error");
    }
    yices_clear_error();
    if (yices_pop(ctx) < 0) fail("pop failed");
  }
  check_growth("rejected assumption", before, heap_in_use());

  yices_free_context(ctx);
}

/*
 * If an exception stops the processing of a formula, then the context shall free the
 * temporary objects that it allocated for this formula.
 *
 * f contains the product a * b, which a QF_LIA context rejects. The divisor K is too
 * large for a 64bit rational, so a copy of K uses heap memory.
 */
#define K "1000000000000000000000000000001"

static void test_rejected_division(const char *name, const char *f) {
  context_t *ctx;
  term_t t;
  size_t before;
  int i;

  ctx = new_context("QF_LIA");
  t = yices_parse_term(f);
  if (t < 0) fail("parse failed");

  before = 0;
  for (i=0; i<WARMUP + ROUNDS; i++) {
    if (i == WARMUP) before = heap_in_use();
    if (yices_push(ctx) < 0) fail("push failed");
    if (yices_assert_formula(ctx, t) >= 0) fail("expected an error");
    yices_clear_error();
    if (yices_pop(ctx) < 0) fail("pop failed");
  }
  check_growth(name, before, heap_in_use());

  yices_free_context(ctx);
}

static void test_rejected_divisions(void) {
  yices_set_term_name(yices_new_uninterpreted_term(yices_int_type()), "a");
  yices_set_term_name(yices_new_uninterpreted_term(yices_int_type()), "b");
  yices_set_term_name(yices_new_uninterpreted_term(yices_bool_type()), "p");

  test_rejected_division("div", "(> (div (* a b) " K ") 0)");
  test_rejected_division("mod", "(> (mod (* a b) " K ") 0)");
  test_rejected_division("divides", "(divides " K " (* a b))");
  test_rejected_division("nested divides", "(or p (divides " K " (* a b)))");
}

/*
 * When the context frees its auxiliary polynomial, the context shall free each
 * coefficient that the polynomial holds.
 *
 * The context stores K in a polynomial of three terms, then reuses this polynomial for
 * two terms.
 */
static void test_reset_after_divides(void) {
  context_t *ctx;
  term_t t;
  size_t before;
  int i;

  ctx = new_context("QF_LIA");
  t = yices_parse_term("(divides " K " a)");
  if (t < 0) fail("parse failed");

  before = 0;
  for (i=0; i<WARMUP + ROUNDS; i++) {
    if (i == WARMUP) before = heap_in_use();
    if (yices_assert_formula(ctx, t) < 0) fail("assert failed");
    yices_reset_context(ctx);
  }
  check_growth("reset after divides", before, heap_in_use());

  yices_free_context(ctx);
}

int main(void) {
  if (!HAVE_HEAP_IN_USE) {
    return 1; /* skipped */
  }
  yices_init();
  test_trivially_unsat_ite();
  test_rejected_assumption();
  test_rejected_divisions();
  test_reset_after_divides();
  yices_exit();
  if (failures > 0) return 2;
  printf("ok\n");
  return 0;
}
