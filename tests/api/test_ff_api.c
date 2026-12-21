/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * API coverage test for finite-field constructors, deconstructors, and model accessors.
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <assert.h>
#include <gmp.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "yices.h"

static void fail(const char *msg) {
  fprintf(stderr, "FAIL: %s\n", msg);
  yices_print_error(stderr);
  exit(2);
}

static void check(bool cond, const char *msg) {
  if (!cond) {
    fail(msg);
  }
}

static void check_mpz_si(const mpz_t z, long x, const char *msg) {
  if (mpz_cmp_si(z, x) != 0) {
    fail(msg);
  }
}

static void test_ff_type_and_constants(void) {
  mpz_t p, bad, v, z;
  type_t tau;
  term_t c;

  mpz_init_set_si(p, 7);
  mpz_init_set_si(bad, 8);
  mpz_init_set_si(v, 15);
  mpz_init(z);

  tau = yices_ff_type(p);
  check(tau != NULL_TYPE, "yices_ff_type(7) failed");

  check(yices_type_is_ff(tau) == 1, "yices_type_is_ff should hold for an ff type");
  check(yices_type_is_ff(yices_int_type()) == 0, "yices_type_is_ff should fail for int");
  check(yices_type_is_ff(yices_bv_type(8)) == 0, "yices_type_is_ff should fail for bv");
  check(yices_type_is_ff(NULL_TYPE) == 0, "yices_type_is_ff should fail for NULL_TYPE");
  check(yices_error_code() == INVALID_TYPE, "expected INVALID_TYPE");
  check(yices_error_report()->type1 == NULL_TYPE, "expected type1 = NULL_TYPE");
  check(yices_ff_type_order(tau, z) == 0, "yices_ff_type_order failed");
  check_mpz_si(z, 7, "expected order 7");
  check(yices_ff_type_order(yices_int_type(), z) == -1, "yices_ff_type_order should fail for int");
  check(yices_error_code() == FFTYPE_REQUIRED, "expected FFTYPE_REQUIRED");
  check(yices_error_report()->type1 == yices_int_type(), "expected type1 = int");
  {
    char *msg = yices_error_string();
    check(strcmp(msg, "finite field type required") == 0, "unexpected FFTYPE_REQUIRED message");
    yices_free_string(msg);
  }
  check(yices_ff_type_order(NULL_TYPE, z) == -1, "yices_ff_type_order should fail for NULL_TYPE");
  check(yices_error_code() == INVALID_TYPE, "expected INVALID_TYPE");
  check(yices_error_report()->type1 == NULL_TYPE, "expected type1 = NULL_TYPE");
  check_mpz_si(z, 7, "order must be unchanged after failed calls");

  {
    // multi-limb prime: 2^127 - 1
    mpz_t big, got;
    type_t tb;
    mpz_init(big);
    mpz_init(got);
    mpz_ui_pow_ui(big, 2, 127);
    mpz_sub_ui(big, big, 1);
    tb = yices_ff_type(big);
    check(tb != NULL_TYPE, "yices_ff_type(2^127-1) failed");
    check(yices_type_is_ff(tb) == 1, "yices_type_is_ff failed for large order");
    check(yices_ff_type_order(tb, got) == 0, "yices_ff_type_order failed for large order");
    check(mpz_cmp(got, big) == 0, "large order mismatch");
    mpz_clear(big);
    mpz_clear(got);
  }

  check(yices_ff_type(bad) == NULL_TYPE, "yices_ff_type(8) should fail");
  check(yices_error_code() == INVALID_FFSIZE, "expected INVALID_FFSIZE for non-prime order");

  c = yices_ff_const(v, p);
  check(c != NULL_TERM, "yices_ff_const(15,7) failed");
  check(yices_term_constructor(c) == YICES_FF_CONSTANT, "expected YICES_FF_CONSTANT");
  check(yices_ff_const_value(c, z) == 0, "yices_ff_const_value failed");
  check_mpz_si(z, 1, "expected 15 mod 7 = 1");
  check(yices_type_of_term(c) == tau, "ff constant has wrong type");

  mpz_set_si(v, -1);
  c = yices_ff_const(v, p);
  check(c != NULL_TERM, "yices_ff_const(-1,7) failed");
  check(yices_ff_const_value(c, z) == 0, "yices_ff_const_value(-1 mod 7) failed");
  check_mpz_si(z, 6, "expected -1 mod 7 = 6");

  mpz_clear(z);
  mpz_clear(v);
  mpz_clear(bad);
  mpz_clear(p);
}

static void test_ff_term_builders_and_deconstruction(void) {
  mpz_t p, z;
  type_t tau;
  term_t x, y, c3;
  term_t t[2], s, pprod;
  term_t eq, neq, eq0, neq0;
  term_t comp;
  mpq_t q;
  uint32_t n;
  int seen_x, seen_y;
  int has_const;

  mpz_init_set_si(p, 7);
  mpz_init(z);
  mpq_init(q);

  tau = yices_ff_type(p);
  check(tau != NULL_TYPE, "ff type creation failed");
  x = yices_new_uninterpreted_term(tau);
  y = yices_new_uninterpreted_term(tau);
  check(x != NULL_TERM && y != NULL_TERM, "failed to create ff variables");

  check(yices_ff_add(x, y) != NULL_TERM, "yices_ff_add failed");
  check(yices_ff_sub(x, y) != NULL_TERM, "yices_ff_sub failed");
  check(yices_ff_neg(x) != NULL_TERM, "yices_ff_neg failed");
  check(yices_ff_mul(x, y) != NULL_TERM, "yices_ff_mul failed");
  check(yices_ff_square(x) != NULL_TERM, "yices_ff_square failed");
  check(yices_ff_power(x, 3) != NULL_TERM, "yices_ff_power failed");

  t[0] = x;
  t[1] = y;
  s = yices_ff_sum(2, t);
  check(s != NULL_TERM, "yices_ff_sum failed");
  check(yices_type_of_term(s) == tau, "yices_ff_sum wrong type");
  check(yices_term_constructor(s) == YICES_FF_SUM, "yices_ff_sum should build YICES_FF_SUM");

  pprod = yices_ff_product(2, t);
  check(pprod != NULL_TERM, "yices_ff_product failed");
  check(yices_type_of_term(pprod) == tau, "yices_ff_product wrong type");

  eq = yices_ff_eq_atom(x, y);
  neq = yices_ff_neq_atom(x, y);
  eq0 = yices_ff_eq0_atom(x);
  neq0 = yices_ff_neq0_atom(x);
  check(eq != NULL_TERM, "yices_ff_eq_atom failed");
  check(neq != NULL_TERM, "yices_ff_neq_atom failed");
  check(eq0 != NULL_TERM, "yices_ff_eq0_atom failed");
  check(neq0 != NULL_TERM, "yices_ff_neq0_atom failed");
  check(yices_term_is_bool(eq) == 1, "ff eq atom must be bool");
  check(yices_term_is_bool(neq) == 1, "ff neq atom must be bool");
  check(yices_term_is_bool(eq0) == 1, "ff eq0 atom must be bool");
  check(yices_term_is_bool(neq0) == 1, "ff neq0 atom must be bool");

  n = yices_term_num_children(s);
  check(n == 2, "expected 2 monomials in ff sum x+y");

  seen_x = 0;
  seen_y = 0;
  for (uint32_t i = 0; i < n; i++) {
    check(yices_ffsum_component(s, (int32_t)i, z, &comp) == 0, "yices_ffsum_component failed");
    check_mpz_si(z, 1, "expected coefficient 1 in x+y");
    if (comp == x) {
      seen_x = 1;
    } else if (comp == y) {
      seen_y = 1;
    } else {
      fail("unexpected monomial term in ff sum");
    }
  }
  check(seen_x && seen_y, "ffsum components should include x and y");

  check(yices_sum_component(s, 0, q, &comp) < 0, "yices_sum_component should reject ff sums");

  mpz_set_si(z, 3);
  c3 = yices_ff_const(z, p);
  check(c3 != NULL_TERM, "ff constant 3 failed");
  t[0] = c3;
  t[1] = x;
  s = yices_ff_sum(2, t);
  check(s != NULL_TERM, "ff sum with constant failed");
  n = yices_term_num_children(s);
  check(n >= 1, "unexpected empty ff sum");

  has_const = 0;
  for (uint32_t i = 0; i < n; i++) {
    check(yices_ffsum_component(s, (int32_t)i, z, &comp) == 0, "ffsum component (const+var) failed");
    if (comp == NULL_TERM) {
      check_mpz_si(z, 3, "expected standalone constant 3 in ff sum");
      has_const = 1;
    }
  }
  check(has_const, "expected NULL_TERM component for constant part");

  check(yices_ffsum_component(s, (int32_t)n, z, &comp) < 0, "ffsum out-of-bounds should fail");

  mpq_clear(q);
  mpz_clear(z);
  mpz_clear(p);
}

static void test_ff_model_accessors(void) {
  mpz_t p, z, val, out_val, out_mod, out_val2, out_mod2, rem;
  type_t tau;
  term_t v, i0;
  model_t *m;
  yval_t yv_nonff;

  mpz_init_set_si(p, 7);
  mpz_init_set_si(val, 6);
  mpz_init_set_si(z, 0);
  mpz_init(out_val);
  mpz_init(out_mod);
  mpz_init(out_val2);
  mpz_init(out_mod2);
  mpz_init(rem);

  tau = yices_ff_type(p);
  check(tau != NULL_TYPE, "ff type creation failed");
  v = yices_new_uninterpreted_term(tau);
  check(v != NULL_TERM, "failed to create ff model variable");

  m = yices_new_model();
  check(m != NULL, "failed to create model");

  check(yices_model_set_ff_mpz(m, v, val) == 0, "yices_model_set_ff_mpz failed");
  check(yices_get_ff_value(m, v, out_val, out_mod) == 0, "yices_get_ff_value failed");
  check_mpz_si(out_mod, 7, "model ff modulus should be 7");
  mpz_mod(rem, out_val, out_mod);
  check_mpz_si(rem, 6, "model ff value should be congruent to 6 mod 7");

  i0 = yices_int32(0);
  check(i0 != NULL_TERM, "yices_int32(0) failed");
  check(yices_get_value(m, i0, &yv_nonff) == 0, "yices_get_value(int const) failed");
  check(yices_val_get_ff(m, &yv_nonff, out_val2, out_mod2) < 0, "yices_val_get_ff should fail on non-FF yval");
  check(yices_error_code() == YVAL_INVALID_OP, "expected YVAL_INVALID_OP");

  check(yices_model_set_ff_mpz(m, v, z) < 0, "reassigning ff variable should fail");

  yices_free_model(m);
  mpz_clear(rem);
  mpz_clear(out_mod2);
  mpz_clear(out_val2);
  mpz_clear(out_mod);
  mpz_clear(out_val);
  mpz_clear(z);
  mpz_clear(val);
  mpz_clear(p);
}

/*
 * Model values are reduced into [0, p): -1 and p-1 must be the same value.
 * Unreduced, (= x p-1) was false in a model where x is -1.
 */
static void test_ff_model_values_reduced(void) {
  mpz_t p, z, out_val, out_mod;
  type_t tau;
  term_t x, c0, c1, c2, x_is_2;
  model_t *m;

  mpz_init_set_si(p, 3);
  mpz_init(z);
  mpz_init(out_val);
  mpz_init(out_mod);

  tau = yices_ff_type(p);
  check(tau != NULL_TYPE, "ff type creation failed");
  x = yices_new_uninterpreted_term(tau);
  mpz_set_si(z, 0);
  c0 = yices_ff_const(z, p);
  mpz_set_si(z, 1);
  c1 = yices_ff_const(z, p);
  mpz_set_si(z, 2);
  c2 = yices_ff_const(z, p);
  x_is_2 = yices_eq(x, c2);
  check(x_is_2 != NULL_TERM, "ff equality failed");

  // user model given -1
  m = yices_new_model();
  check(m != NULL, "failed to create model");
  mpz_set_si(z, -1);
  check(yices_model_set_ff_mpz(m, x, z) == 0, "yices_model_set_ff_mpz(-1) failed");
  check(yices_formula_true_in_model(m, x_is_2) == 1, "x = -1 should satisfy x = 2 mod 3");
  check(yices_get_ff_value(m, x, out_val, out_mod) == 0, "yices_get_ff_value failed");
  check_mpz_si(out_val, 2, "user model value -1 should read back as 2");
  yices_free_model(m);

  // MCSAT model: x*x = 1 and x + 1 = 0 force x = 2, which MCSAT computes as -1
  if (yices_has_mcsat()) {
    ctx_config_t *config = yices_new_config();
    context_t *ctx;

    yices_set_config(config, "solver-type", "mcsat");
    ctx = yices_new_context(config);
    yices_free_config(config);
    check(ctx != NULL, "failed to create mcsat context");
    check(yices_assert_formula(ctx, yices_eq(yices_ff_mul(x, x), c1)) == 0, "assert x*x = 1 failed");
    check(yices_assert_formula(ctx, yices_eq(yices_ff_add(x, c1), c0)) == 0, "assert x + 1 = 0 failed");
    check(yices_check_context(ctx, NULL) == YICES_STATUS_SAT, "x*x = 1, x + 1 = 0 should be sat");
    m = yices_get_model(ctx, true);
    check(m != NULL, "failed to get mcsat model");
    check(yices_formula_true_in_model(m, x_is_2) == 1, "mcsat model should satisfy x = 2");
    check(yices_get_ff_value(m, x, out_val, out_mod) == 0, "yices_get_ff_value (mcsat) failed");
    check_mpz_si(out_val, 2, "mcsat model value should be 2");
    yices_free_model(m);
    yices_free_context(ctx);
  }

  mpz_clear(out_mod);
  mpz_clear(out_val);
  mpz_clear(z);
  mpz_clear(p);
}

/*
 * When yices_application applies a lambda term whose body contains a
 * finite-field term, yices_application shall return the term that the API
 * builds for the body with each parameter replaced by its argument.
 *
 * When yices_subst_term substitutes terms in a term that contains a
 * finite-field term, yices_subst_term shall return the term that the API
 * builds for that term with each variable replaced by its substitute.
 */
static term_t ff_unary(int op, term_t a) {
  switch (op) {
  case 0: return yices_ff_neg(a);
  case 1: return yices_ff_square(a);
  case 2: return yices_ff_eq0_atom(a);
  default: return yices_ff_neq0_atom(a);
  }
}

static term_t ff_binary(int op, term_t a, term_t b) {
  switch (op) {
  case 0: return yices_ff_add(a, b);
  case 1: return yices_ff_sub(a, b);
  case 2: return yices_ff_mul(a, b);
  case 3: return yices_ff_eq_atom(a, b);
  default: return yices_ff_neq_atom(a, b);
  }
}

static void test_ff_application_and_subst(void) {
  mpz_t p, v;
  type_t tau;
  term_t arg[4], x, y, body, lam, app, sub, expected, three, y2;
  term_t params[2], vars[2], vals[2];
  int op, k, i;

  mpz_init_set_si(p, 17);
  mpz_init(v);
  tau = yices_ff_type(p);
  check(tau != NULL_TYPE, "yices_ff_type(17) failed");

  // 0 is the zero of the field; the others are nonzero
  for (i = 0; i < 4; i++) {
    static const long c[4] = {0, 5, 7, 16};
    mpz_set_si(v, c[i]);
    arg[i] = yices_ff_const(v, p);
    check(arg[i] != NULL_TERM, "yices_ff_const failed");
  }

  x = yices_new_variable(tau);
  y = yices_new_variable(tau);
  params[0] = x;
  params[1] = y;

  for (op = 0; op < 4; op++) {
    for (k = 0; k < 4; k++) {
      body = ff_unary(op, x);
      check(body != NULL_TERM, "unary ff body failed");
      lam = yices_lambda(1, params, body);
      check(lam != NULL_TERM, "unary ff lambda failed");
      app = yices_application1(lam, arg[k]);
      check(app != NULL_TERM, "yices_application1 failed on an ff body");
      expected = ff_unary(op, arg[k]);
      check(app == expected, "yices_application1 differs from the direct ff term");

      vars[0] = x;
      vals[0] = arg[k];
      sub = yices_subst_term(1, vars, vals, body);
      check(sub == expected, "yices_subst_term differs on a unary ff term");
    }
  }

  for (op = 0; op < 5; op++) {
    for (k = 0; k < 4; k++) {
      for (i = 0; i < 4; i++) {
        body = ff_binary(op, x, y);
        check(body != NULL_TERM, "binary ff body failed");
        lam = yices_lambda(2, params, body);
        check(lam != NULL_TERM, "binary ff lambda failed");
        app = yices_application2(lam, arg[k], arg[i]);
        check(app != NULL_TERM, "yices_application2 failed on an ff body");
        expected = ff_binary(op, arg[k], arg[i]);
        check(app == expected, "yices_application2 differs from the direct ff term");

        vars[0] = x;
        vars[1] = y;
        vals[0] = arg[k];
        vals[1] = arg[i];
        sub = yices_subst_term(2, vars, vals, body);
        check(sub == expected, "yices_subst_term differs on a binary ff term");
      }
    }
  }

  // A polynomial with a constant term and a coefficient other than 1: 3*x + 5
  mpz_set_si(v, 3);
  three = yices_ff_const(v, p);
  check(three != NULL_TERM, "yices_ff_const(3) failed");
  body = yices_ff_add(yices_ff_mul(three, x), arg[1]);
  check(body != NULL_TERM, "3*x + 5 failed");
  lam = yices_lambda(1, params, body);
  check(lam != NULL_TERM, "3*x + 5 lambda failed");
  for (k = 0; k < 4; k++) {
    app = yices_application1(lam, arg[k]);
    expected = yices_ff_add(yices_ff_mul(three, arg[k]), arg[1]);
    check(app == expected, "yices_application1 differs on 3*x + 5");
    vars[0] = x;
    vals[0] = arg[k];
    sub = yices_subst_term(1, vars, vals, body);
    check(sub == expected, "yices_subst_term differs on 3*x + 5");
  }

  // A substitute that is not a constant: x := y*y in 3*x + 5
  y2 = yices_ff_mul(y, y);
  check(y2 != NULL_TERM, "y*y failed");
  app = yices_application1(lam, y2);
  expected = yices_ff_add(yices_ff_mul(three, y2), arg[1]);
  check(app == expected, "yices_application1 differs on 3*(y*y) + 5");
  vars[0] = x;
  vals[0] = y2;
  sub = yices_subst_term(1, vars, vals, body);
  check(sub == expected, "yices_subst_term differs on 3*(y*y) + 5");

  mpz_clear(v);
  mpz_clear(p);
}

int main(void) {
  yices_init();

  test_ff_type_and_constants();
  test_ff_term_builders_and_deconstruction();
  test_ff_model_accessors();
  test_ff_model_values_reduced();
  test_ff_application_and_subst();

  yices_exit();
  return 0;
}
