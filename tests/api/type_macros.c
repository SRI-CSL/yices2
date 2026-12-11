/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/* Achieves the following additional coverage:
 * api/yices_api.c:yices_type_variable(),
 *                 yices_type_constructor(),
 *                 yices_type_macro(),
 *                 yices_instance_type(),     
 *                 yices_get_macro_by_name(),
 *                 yices_remove_type_macro_name(),
 *                 yices_delete_type_macro()
 */

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <assert.h>
#include <string.h>

#include "yices_limits.h"
#include "yices.h"

void check_type_variable(void) 
{
    type_t tv0 = yices_type_variable(0);
    assert(!yices_error_code());

    type_t tv1 = yices_type_variable(1);
    assert(!yices_error_code());

    type_t tv0_1 = yices_type_variable(0);
    assert(tv0 == tv0_1);
    assert(tv0 != tv1);
}

void check_type_constructor(void)
{
    yices_type_constructor("tc0", 0);
    assert(yices_error_code() == POS_INT_REQUIRED);
    yices_clear_error();

    yices_type_constructor("tc1", 1);
    assert(!yices_error_code());

    yices_type_constructor("tc2", TYPE_MACRO_MAX_ARITY+1);
    assert(yices_error_code() == TOO_MANY_MACRO_PARAMS);
    yices_clear_error();

    yices_remove_type_macro_name("tc0");
    yices_remove_type_macro_name("tc1");
    yices_remove_type_macro_name("tc2");
}

void check_type_macro(void)
{
    type_t tv0 = yices_type_variable(0);
    type_t tv1 = yices_type_variable(1);

    type_t tc1 = yices_type_constructor("tc0", 1);
    type_t tc2 = yices_type_constructor("tc1", 2);

    type_t vars_0[1] = { tv0 };
    yices_type_macro("tm0", 1, vars_0, tc1);
    assert(!yices_error_code());

    type_t vars_1[2] = { tv0, tv1 };
    yices_type_macro("tm1", 2, vars_1, tc2);
    assert(!yices_error_code());

    yices_type_macro("tm2", 0, NULL, tv0);
    assert(yices_error_code() == POS_INT_REQUIRED);
    yices_clear_error();

    yices_type_macro("tm3", TYPE_MACRO_MAX_ARITY+1, NULL, tc2);
    assert(yices_error_code() == TOO_MANY_MACRO_PARAMS);
    yices_clear_error();

    yices_type_macro("tm4", 1, vars_0, 1000);
    assert(yices_error_code() == INVALID_TYPE);
    yices_clear_error();

    type_t vars_5[1] = { yices_bool_type() };
    yices_type_macro("tm5", 1, vars_5, tv0);
    assert(yices_error_code() == TYPE_VAR_REQUIRED);
    yices_clear_error();

    type_t vars_6[2] = { tv0, tv0 };
    yices_type_macro("tm6", 2, vars_6, tv0);
    assert(yices_error_code() == DUPLICATE_TYPE_VAR);
    yices_clear_error();

    yices_remove_type_macro_name("tc0");
    yices_remove_type_macro_name("tc1");
    yices_remove_type_macro_name("tm0");
    yices_remove_type_macro_name("tm1");
    yices_remove_type_macro_name("tm2");
    yices_remove_type_macro_name("tm3");
    yices_remove_type_macro_name("tm4");
    yices_remove_type_macro_name("tm5");
    yices_remove_type_macro_name("tm6");
}

void check_yices_instance_type(void)
{
    int32_t tc1 = yices_type_constructor("tc1", 1);
    int32_t tc2 = yices_type_constructor("tc2", 2);

    type_t types_0[1] = { yices_bool_type() };
    yices_instance_type(tc1, 1, types_0);
    assert(!yices_error_code());

    type_t types_1[2] = { yices_bool_type(), yices_bool_type() };
    yices_instance_type(tc2, 2, types_1);
    assert(!yices_error_code());

    type_t tv0 = yices_type_variable(0);
    type_t tv_args[1] = { tv0 };
    int32_t tm0 = yices_type_macro("tm0", 1, tv_args, tv0);
    yices_instance_type(tm0, 1, types_0);
    assert(!yices_error_code());

    yices_instance_type(1000, 1, types_0);
    assert(yices_error_code() == INVALID_MACRO);
    yices_clear_error();

    type_t vars_2[1] = { yices_bool_type() };
    yices_instance_type(tc1, 2, vars_2);
    assert(yices_error_code() == WRONG_NUMBER_OF_ARGUMENTS);
    yices_clear_error();

    type_t vars_3[1] = { 1000 };
    yices_instance_type(tc1, 1, vars_3);
    assert(yices_error_code() == INVALID_TYPE);
    yices_clear_error();

    yices_remove_type_macro_name("tc1");
    yices_remove_type_macro_name("tc2");
    yices_remove_type_macro_name("tm0");
}

void check_yices_macro_names(void)
{
    int32_t tc0 = yices_type_constructor("tc0", 1);

    type_t tv0 = yices_type_variable(0);
    type_t tv_args[1] = { tv0 };
    int32_t tm0 = yices_type_macro("tm0", 1, tv_args, tv0);
    assert(!yices_error_code());

    int32_t tm0_get = yices_get_macro_by_name("tm0");
    assert(tm0_get == tm0 && !yices_error_code());
    int32_t tc0_get = yices_get_macro_by_name("tc0");
    assert(tc0_get == tc0 && !yices_error_code());  

    yices_remove_type_macro_name("tm0");
    assert(yices_get_macro_by_name("tm0") == -1 && !yices_error_code());

    yices_delete_type_macro(tm0);
    type_t types_0[1] = { yices_bool_type() };
    tm0_get = yices_get_macro_by_name("tm0");
    yices_instance_type(tm0_get, 1, types_0);
    assert(yices_error_code());
    yices_clear_error();

    yices_delete_type_macro(tc0);
    assert(yices_get_macro_by_name("tc0") == -1 && !yices_error_code());
}

/*
 * A deleted macro id must be rejected (not dereferenced) by
 * yices_instance_type and yices_delete_type_macro.
 */
void check_deleted_macro_ids(void)
{
    type_t tv0 = yices_type_variable(0);
    type_t bool_tau = yices_bool_type();
    int32_t tm0 = yices_type_macro("del_tm0", 1, &tv0, tv0);
    assert(tm0 >= 0 && !yices_error_code());

    yices_delete_type_macro(tm0);
    assert(!yices_error_code());
    assert(yices_get_macro_by_name("del_tm0") == -1);

    // the id is not valid any more
    assert(yices_instance_type(tm0, 1, &bool_tau) == NULL_TYPE);
    assert(yices_error_code() == INVALID_MACRO);
    assert(yices_error_report()->badval == tm0);
    yices_clear_error();

    // deleting twice, a negative id, an out-of-range id: reported, no crash
    yices_delete_type_macro(tm0);
    assert(yices_error_code() == INVALID_MACRO);
    assert(yices_error_report()->badval == tm0);
    yices_clear_error();

    yices_delete_type_macro(-1);
    assert(yices_error_code() == INVALID_MACRO);
    assert(yices_error_report()->badval == -1);
    yices_clear_error();

    yices_delete_type_macro(1000000);
    assert(yices_error_code() == INVALID_MACRO);
    assert(yices_error_report()->badval == 1000000);
    yices_clear_error();
}

/*
 * Types built from a constructor are not removed when the constructor is
 * deleted. They must stay valid and keep printing with the name of the
 * deleted constructor, and the id must not be reused: otherwise, instantiating
 * a later constructor would return the old type.
 */
void check_delete_constructor_with_instances(void)
{
    type_t bool_tau = yices_bool_type();
    type_t int_tau = yices_int_type();

    int32_t old_c = yices_type_constructor("del_old_c", 1);
    assert(old_c >= 0 && !yices_error_code());
    type_t old_inst = yices_instance_type(old_c, 1, &bool_tau);
    assert(old_inst != NULL_TYPE && !yices_error_code());

    yices_delete_type_macro(old_c);
    assert(!yices_error_code());

    // the old instance survives, and it still prints with its own name
    char *s = yices_type_to_string(old_inst, 80, 1, 0);
    assert(s != NULL);
    assert(strcmp(s, "(del_old_c bool)") == 0);
    yices_free_string(s);

    // a new constructor never gets the id of the deleted one
    int32_t new_c = yices_type_constructor("del_new_c", 1);
    assert(new_c >= 0 && new_c != old_c && !yices_error_code());
    type_t new_inst = yices_instance_type(new_c, 1, &bool_tau);
    assert(new_inst != NULL_TYPE && new_inst != old_inst);
    assert(!yices_error_code());

    // the old instance was not affected
    s = yices_type_to_string(old_inst, 80, 1, 0);
    assert(s != NULL);
    assert(strcmp(s, "(del_old_c bool)") == 0);
    yices_free_string(s);
    s = yices_type_to_string(new_inst, 80, 1, 0);
    assert(s != NULL);
    assert(strcmp(s, "(del_new_c bool)") == 0);
    yices_free_string(s);

    // a macro whose body contains an instance of a constructor that is deleted later
    type_t tv0 = yices_type_variable(0);
    int32_t body_c = yices_type_constructor("del_body_c", 1);
    assert(body_c >= 0);
    type_t body_inst = yices_instance_type(body_c, 1, &tv0);
    assert(body_inst != NULL_TYPE);
    int32_t m = yices_type_macro("del_body_m", 1, &tv0, body_inst);
    assert(m >= 0 && !yices_error_code());
    yices_delete_type_macro(body_c);
    assert(!yices_error_code());
    // instantiating the macro substitutes in an instance of the deleted constructor
    type_t inst = yices_instance_type(m, 1, &int_tau);
    assert(inst != NULL_TYPE && !yices_error_code());
    s = yices_type_to_string(inst, 80, 1, 0);
    assert(s != NULL);
    assert(strcmp(s, "(del_body_c int)") == 0);
    yices_free_string(s);
    yices_delete_type_macro(m);
    assert(!yices_error_code());

    yices_delete_type_macro(new_c);
    assert(!yices_error_code());
}

/*
 * Deleting a macro must not remove the mapping of another macro with the
 * same name, and removing a name must not invalidate the macro itself.
 */
void check_delete_shadowed_name(void)
{
    type_t tv0 = yices_type_variable(0);
    int32_t old_m = yices_type_macro("shadow", 1, &tv0, tv0);
    int32_t new_m = yices_type_constructor("shadow", 1);
    assert(old_m >= 0 && new_m >= 0 && old_m != new_m);
    assert(yices_get_macro_by_name("shadow") == new_m);

    // deleting the hidden macro leaves the visible mapping alone
    yices_delete_type_macro(old_m);
    assert(!yices_error_code());
    assert(yices_get_macro_by_name("shadow") == new_m);

    // once the name is removed, the old (deleted) mapping must not come back
    yices_remove_type_macro_name("shadow");
    assert(yices_get_macro_by_name("shadow") == -1);

    // the macro survives the removal of its name, and can still be deleted
    yices_delete_type_macro(new_m);
    assert(!yices_error_code());
}

/*
 * The body and the parameters of a macro must survive garbage collection
 */
void check_macro_survives_gc(void)
{
    type_t tv0 = yices_type_variable(0);
    type_t bool_tau = yices_bool_type();
    type_t u;

    // body = (-> tv0 bool), only referenced by the macro
    type_t body = yices_function_type1(tv0, bool_tau);
    int32_t m = yices_type_macro("gc_pred", 1, &tv0, body);
    assert(m >= 0 && !yices_error_code());

    yices_garbage_collect(NULL, 0, NULL, 0, 0);

    // u is created after the GC call (it would not survive it)
    u = yices_new_uninterpreted_type();
    type_t inst = yices_instance_type(m, 1, &u);
    assert(inst != NULL_TYPE && !yices_error_code());
    assert(yices_type_is_function(inst));
    assert(inst == yices_function_type1(u, bool_tau));

    yices_delete_type_macro(m);
    assert(!yices_error_code());

    // A parameter that the body does not mention is referenced only by the macro: it must survive
    // the garbage collection too (otherwise the instance below is built with a dead type variable)
    type_t tv1 = yices_type_variable(1);
    type_t vars[2] = { tv0, tv1 };
    type_t int_tau = yices_int_type();
    type_t body2 = yices_function_type1(tv0, int_tau);
    int32_t m2 = yices_type_macro("gc_ignores_second", 2, vars, body2);
    assert(m2 >= 0 && !yices_error_code());

    yices_garbage_collect(NULL, 0, NULL, 0, 0);

    type_t args[2] = { int_tau, bool_tau };
    inst = yices_instance_type(m2, 2, args);
    assert(inst != NULL_TYPE && !yices_error_code());
    assert(inst == yices_function_type1(int_tau, int_tau));

    yices_delete_type_macro(m2);
    assert(!yices_error_code());
}

/*
 * Removing the name of a constructor must not free the name that its instances are printed with
 * (this is what a pop does in the SMT2 front end). Without the fix, the name is read after it is freed.
 * With the macOS allocator the freed name is overwritten, so the strcmp below fails even without MallocScribble;
 * where freed memory keeps its content, only a scribbling malloc or a sanitizer build (make MODE=sanitize)
 * shows the bug.
 */
void check_removed_name_is_printed(void)
{
    type_t bool_tau = yices_bool_type();
    int32_t c = yices_type_constructor("dangling_c", 1);
    assert(c >= 0 && !yices_error_code());
    type_t inst = yices_instance_type(c, 1, &bool_tau);
    assert(inst != NULL_TYPE && !yices_error_code());

    yices_remove_type_macro_name("dangling_c");
    assert(yices_get_macro_by_name("dangling_c") == -1);

    char *s = yices_type_to_string(inst, 80, 1, 0);
    assert(s != NULL && strcmp(s, "(dangling_c bool)") == 0);
    yices_free_string(s);

    yices_delete_type_macro(c);
    assert(!yices_error_code());
}

int main(void) {
    yices_init();

    check_type_variable();
    check_type_constructor();
    check_type_macro();
    check_yices_instance_type();
    check_yices_macro_names();
    check_deleted_macro_ids();
    check_delete_constructor_with_instances();
    check_delete_shadowed_name();
    check_macro_survives_gc();
    check_removed_name_is_printed();

    yices_exit();
    return 0;
}
