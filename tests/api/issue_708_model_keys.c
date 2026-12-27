/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * Issue #708: a model function whose keys are arrays. On a finite domain,
 * one array value can have more than one object in the value table. A key
 * that enters a model through the API, or through a model copy, must match
 * each argument that has the same value.
 *
 * When the model evaluator evaluates an application of a function to an
 * argument that is equal to a key of a mapping of that function in the
 * model, the model evaluator shall return the value of that mapping.
 */
#include <stdio.h>
#include <stdint.h>
#include <yices.h>

static int check_value(model_t *m, term_t t, int32_t expected, const char *what) {
  int32_t v;

  if (yices_get_int32_value(m, t, &v) < 0) {
    printf("%s: no value\n", what);
    yices_print_error(stdout);
    return 0;
  }
  if (v != expected) {
    printf("%s: expected %d, got %d\n", what, (int) expected, (int) v);
    return 0;
  }
  return 1;
}

/*
 * The key of f is the value of (update (update c true true) false true),
 * an update object. The model sets that key with yices_model_make_mapping.
 * d is the constant function true: it has the value of the key, as
 * another object.
 */
static int test_make_mapping(void) {
  type_t b, k;
  term_t c, d, f, t, fl, u, app;
  model_t *m;
  yval_t vf, vt, v9, v0, vu, map;
  int ok;

  b = yices_bool_type();
  k = yices_function_type1(b, b);
  c = yices_new_uninterpreted_term(k);
  d = yices_new_uninterpreted_term(k);
  f = yices_new_uninterpreted_term(yices_function_type1(k, yices_int_type()));
  t = yices_true();
  fl = yices_false();

  m = yices_new_model();
  yices_get_value(m, fl, &vf);
  yices_get_value(m, t, &vt);
  yices_model_set_function(m, c, 0, NULL, &vf);
  yices_model_set_function(m, d, 0, NULL, &vt);

  u = yices_update(yices_update(c, 1, &t, t), 1, &fl, t);
  yices_get_value(m, u, &vu);
  yices_get_value(m, yices_int32(9), &v9);
  yices_get_value(m, yices_int32(0), &v0);
  yices_model_make_mapping(m, 1, &vu, &v9, &map);
  yices_model_set_function(m, f, 1, &map, &v0);

  app = yices_application(f, 1, &u);
  ok = check_value(m, app, 9, "make_mapping (f u)");
  app = yices_application(f, 1, &d);
  ok &= check_value(m, app, 9, "make_mapping (f d)");

  yices_free_model(m);
  return ok;
}


/*
 * The key of f is the value of (update c true 7), an update object. e maps
 * true to 7 and false to 5: it has the value of the key, as another
 * object. A projection copies the model to a new value table, in two
 * orders of the terms.
 */
static int test_project(void) {
  type_t b, i, k;
  term_t x, c, e, f, t, u, app, appe;
  term_t dom1[4], dom2[4];
  model_t *m, *d;
  yval_t v5, v7, v9, v0, vt, vu, map, map7;
  int ok;

  b = yices_bool_type();
  i = yices_int_type();
  k = yices_function_type1(b, i);
  x = yices_new_uninterpreted_term(i);
  c = yices_new_uninterpreted_term(k);
  e = yices_new_uninterpreted_term(k);
  f = yices_new_uninterpreted_term(yices_function_type1(k, i));
  t = yices_true();

  m = yices_new_model();
  yices_get_value(m, yices_int32(5), &v5);
  yices_get_value(m, yices_int32(7), &v7);
  yices_get_value(m, t, &vt);
  yices_model_set_function(m, c, 0, NULL, &v5);
  yices_model_make_mapping(m, 1, &vt, &v7, &map7);
  yices_model_set_function(m, e, 1, &map7, &v5);
  yices_model_set_int32(m, x, 7);

  u = yices_update(c, 1, &t, yices_int32(7));
  yices_get_value(m, u, &vu);
  yices_get_value(m, yices_int32(9), &v9);
  yices_get_value(m, yices_int32(0), &v0);
  yices_model_make_mapping(m, 1, &vu, &v9, &map);
  yices_model_set_function(m, f, 1, &map, &v0);

  app = yices_application(f, 1, &u);
  appe = yices_application(f, 1, &e);
  ok = check_value(m, app, 9, "source (f u)");
  ok &= check_value(m, appe, 9, "source (f e)");

  dom1[0] = x; dom1[1] = c; dom1[2] = e; dom1[3] = f;
  d = yices_model_project(m, 4, dom1);
  if (d == NULL) {
    yices_print_error(stdout);
    return 0;
  }
  ok &= check_value(d, app, 9, "projection {x, c, e, f} (f u)");
  ok &= check_value(d, appe, 9, "projection {x, c, e, f} (f e)");
  yices_free_model(d);

  dom2[0] = f; dom2[1] = e; dom2[2] = c; dom2[3] = x;
  d = yices_model_project(m, 4, dom2);
  if (d == NULL) {
    yices_print_error(stdout);
    return 0;
  }
  ok &= check_value(d, app, 9, "projection {f, e, c, x} (f u)");
  ok &= check_value(d, appe, 9, "projection {f, e, c, x} (f e)");
  yices_free_model(d);

  yices_free_model(m);
  return ok;
}

/*
 * Mappings with equal keys: kint is the constant function 1 of type
 * (-> bool int) and kreal is the constant function 1 of type
 * (-> bool real). The two keys are equal.
 *
 * If a call of yices_model_make_function or yices_model_set_function has
 * two mappings with equal arguments and results that are not known to be
 * equal, then that API function shall return -1 with the error code
 * MDL_CONSTRUCTION_FAILED.
 *
 * When a call of yices_model_make_function has two mappings with equal
 * arguments and equal results, yices_model_make_function shall set *fun to
 * a function value that maps those arguments to that result.
 *
 * When a call of yices_model_set_function has two mappings with equal
 * arguments and equal results, yices_model_set_function shall give var a
 * function value that maps those arguments to that result.
 */
static int test_conflicts(void) {
  type_t b, ti, tr, th;
  term_t x, y, h1, h2, h3, h4;
  model_t *m;
  yval_t v0, v1, v2, kint, kreal, maps[2], fun;
  int ok;

  b = yices_bool_type();
  ti = yices_function_type1(b, yices_int_type());
  tr = yices_function_type1(b, yices_real_type());
  th = yices_function_type1(tr, yices_int_type());
  x = yices_new_uninterpreted_term(ti);
  y = yices_new_uninterpreted_term(tr);
  h1 = yices_new_uninterpreted_term(th);
  h2 = yices_new_uninterpreted_term(th);
  h3 = yices_new_uninterpreted_term(th);
  h4 = yices_new_uninterpreted_term(th);

  m = yices_new_model();
  yices_get_value(m, yices_int32(0), &v0);
  yices_get_value(m, yices_int32(1), &v1);
  yices_get_value(m, yices_int32(2), &v2);
  yices_model_set_function(m, x, 0, NULL, &v1);
  yices_model_set_function(m, y, 0, NULL, &v1);
  yices_get_value(m, x, &kint);
  yices_get_value(m, y, &kreal);

  ok = 1;

  // equal keys, results 1 and 2
  yices_model_make_mapping(m, 1, &kint, &v1, maps);
  yices_model_make_mapping(m, 1, &kreal, &v2, maps + 1);
  if (yices_model_set_function(m, h1, 2, maps, &v0) >= 0 ||
      yices_error_code() != MDL_CONSTRUCTION_FAILED) {
    printf("conflict: equal keys with results 1 and 2 were accepted\n");
    ok = 0;
  }

  // one key object two times, results 1 and 2
  yices_model_make_mapping(m, 1, &kint, &v1, maps);
  yices_model_make_mapping(m, 1, &kint, &v2, maps + 1);
  if (yices_model_set_function(m, h2, 2, maps, &v0) >= 0 ||
      yices_error_code() != MDL_CONSTRUCTION_FAILED) {
    printf("conflict: one key with results 1 and 2 was accepted\n");
    ok = 0;
  }

  // equal keys, equal results
  yices_model_make_mapping(m, 1, &kint, &v1, maps);
  yices_model_make_mapping(m, 1, &kreal, &v1, maps + 1);
  if (yices_model_set_function(m, h3, 2, maps, &v0) < 0) {
    printf("no conflict: equal keys with result 1 were rejected\n");
    yices_print_error(stdout);
    ok = 0;
  } else {
    ok &= check_value(m, yices_application1(h3, x), 1, "no conflict (h3 x)");
    ok &= check_value(m, yices_application1(h3, y), 1, "no conflict (h3 y)");
  }

  // yices_model_make_function: equal keys, results 1 and 2
  yices_model_make_mapping(m, 1, &kint, &v1, maps);
  yices_model_make_mapping(m, 1, &kreal, &v2, maps + 1);
  if (yices_model_make_function(m, th, 2, maps, &v0, &fun) >= 0 ||
      yices_error_code() != MDL_CONSTRUCTION_FAILED) {
    printf("make_function: equal keys with results 1 and 2 were accepted\n");
    ok = 0;
  }

  // yices_model_make_function: equal keys, equal results
  yices_model_make_mapping(m, 1, &kint, &v1, maps);
  yices_model_make_mapping(m, 1, &kreal, &v1, maps + 1);
  if (yices_model_make_function(m, th, 2, maps, &v0, &fun) < 0 ||
      yices_model_set_yval(m, h4, &fun) < 0) {
    printf("make_function: equal keys with result 1 were rejected\n");
    yices_print_error(stdout);
    ok = 0;
  } else {
    ok &= check_value(m, yices_application1(h4, x), 1, "make_function (h4 x)");
    ok &= check_value(m, yices_application1(h4, y), 1, "make_function (h4 y)");
  }

  yices_free_model(m);
  return ok;
}

int main(void) {
  int ok;

  yices_init();
  ok = test_make_mapping();
  ok &= test_project();
  ok &= test_conflicts();
  yices_exit();

  if (!ok) {
    printf("FAILED\n");
    return 2; // run_test.sh reads exit code 1 as a skip
  }
  printf("PASSED\n");
  return 0;
}
