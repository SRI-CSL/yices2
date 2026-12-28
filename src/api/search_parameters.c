/*
 * Copyright (c) 2026, SRI International
 * SPDX-License-Identifier: BSD-3-Clause
 */

/*
 * THE SEARCH PARAMETERS/OPTIONS USED BY THE SOLVER
 */

#include <float.h>
#include <assert.h>

#include "api/search_parameters.h"
#include "solvers/funs/fun_solver.h"
#include "solvers/simplex/simplex.h"
#include "solvers/quant/quant_solver.h"
#include "utils/string_utils.h"



/*******************************
 *  DEFAULT SEARCH PARAMETERS  *
 ******************************/

/*
 * Default restart parameters for SMT solving
 * Minisat-like behavior
 */
#define DEFAULT_FAST_RESTART false
#define DEFAULT_C_THRESHOLD  100
#define DEFAULT_D_THRESHOLD  100
#define DEFAULT_C_FACTOR     1.5
#define DEFAULT_D_FACTOR     1.5

/*
 * Restart parameters if option --fast-restarts is set
 */
#define FAST_RESTART_C_THRESHOLD 100
#define FAST_RESTART_D_THRESHOLD 100
#define FAST_RESTART_C_FACTOR    1.1
#define FAST_RESTART_D_FACTOR    1.1

/*
 * Default clause deletion parameters
 */
#define DEFAULT_R_INITIAL_THRESHOLD   300
#define DEFAULT_R_INTERVAL    25


/*
 * The default SMT parameters are copied from smt_core.h
 * - VAR_DECAY_FACTOR  = 0.95
 * - VAR_RANDOM_FACTOR = 0.02
 * - CLAUSE_DECAY_FACTOR = 0.999
 * - clause caching is disabled
 */
#define DEFAULT_VAR_DECAY      VAR_DECAY_FACTOR
#define DEFAULT_RANDOMNESS     VAR_RANDOM_FACTOR
#define DEFAULT_CLAUSE_DECAY   CLAUSE_DECAY_FACTOR
#define DEFAULT_CACHE_TCLAUSES false
#define DEFAULT_TCLAUSE_SIZE   0

/*
 * Reset the saved phases after an unsat search
 *
 * `yices_new_param_record` shall set `unsat-phase-reset` to true in the
 * new record.
 *
 * `yices_default_params_for_context` shall set `unsat-phase-reset` to
 * true in the record.
 */
#define DEFAULT_UNSAT_PHASE_RESET true


/*
 * Default random seed as in smt_core.d
 */
#define DEFAULT_RANDOM_SEED    0xabcdef98

/*
 * Default branching = the smt_core default
 */
#define DEFAULT_BRANCHING  BRANCHING_DEFAULT
#define DEFAULT_SAT_DELEGATE SAT_DELEGATE_NONE

/*
 * The default EGRAPH parameters are defined in egraph_types.h
 * - DEFAULT_MAX_ACKERMANN = 1000
 * - DEFAULT_MAX_BOOLACKERMANN = 600000
 * - DEFAULT_AUX_EQ_QUOTA = 100
 * - DEFAULT_ACKERMANN_THRESHOLD = 8
 * - DEFAULT_BOOLACK_THRESHOLD = 8
 * - DEFAULT_MAX_INTERFACE_EQS = 200
 *
 * The dynamic ackermann heuristic is disabled for both
 * boolean and non-boolean terms.
 */
#define DEFAULT_USE_DYN_ACK           false
#define DEFAULT_USE_BOOL_DYN_ACK      false
#define DEFAULT_USE_OPTIMISTIC_FCHECK true
#define DEFAULT_AUX_EQ_RATIO          0.3
#define DEFAULT_MCSAT_SUPPLEMENT_CHECK MCSAT_SUPPLEMENT_CHECK_BOTH


/*
 * Default SIMPLEX parameters defined in simplex_types.h
 * - SIMPLEX_DEFAULT_BLAND_THRESHOLD = 1000
 * - SIMPLEX_DEFAULT_PROP_ROW_SIZE = 30
 * - SIMPLEX_DEFAULT_CHECK_PERIOD = infinity
 * - propagation is disabled by default
 * - model adjustment is also disabled
 * - integer check is disabled too
 */
#define DEFAULT_SIMPLEX_PROP_FLAG     false
#define DEFAULT_SIMPLEX_ADJUST_FLAG   false
#define DEFAULT_SIMPLEX_ICHECK_FLAG   false

/*
 * Default parameters for the array solver (defined in fun_solver.h
 * - MAX_UPDATE_CONFLICTS = 20
 * - MAX_EXTENSIONALITY = 1
 */


/*
 * All default parameters
 */
static const param_t default_settings = {
  DEFAULT_FAST_RESTART,
  DEFAULT_C_THRESHOLD,
  DEFAULT_D_THRESHOLD,
  DEFAULT_C_FACTOR,
  DEFAULT_D_FACTOR,

  DEFAULT_R_INITIAL_THRESHOLD,
  DEFAULT_R_INTERVAL,

  DEFAULT_VAR_DECAY,
  DEFAULT_RANDOMNESS,
  DEFAULT_RANDOM_SEED,
  DEFAULT_BRANCHING,
  DEFAULT_CLAUSE_DECAY,
  DEFAULT_CACHE_TCLAUSES,
  DEFAULT_TCLAUSE_SIZE,
  DEFAULT_SAT_DELEGATE,
  DEFAULT_UNSAT_PHASE_RESET,

  DEFAULT_USE_DYN_ACK,
  DEFAULT_USE_BOOL_DYN_ACK,
  DEFAULT_USE_OPTIMISTIC_FCHECK,
  DEFAULT_MAX_ACKERMANN,
  DEFAULT_MAX_BOOLACKERMANN,
  DEFAULT_AUX_EQ_QUOTA,
  DEFAULT_AUX_EQ_RATIO,
  DEFAULT_ACKERMANN_THRESHOLD,
  DEFAULT_BOOLACK_THRESHOLD,
  DEFAULT_MAX_INTERFACE_EQS,

  DEFAULT_SIMPLEX_PROP_FLAG,
  DEFAULT_SIMPLEX_ADJUST_FLAG,
  DEFAULT_SIMPLEX_ICHECK_FLAG,
  SIMPLEX_DEFAULT_PROP_ROW_SIZE,
  SIMPLEX_DEFAULT_BLAND_THRESHOLD,
  SIMPLEX_DEFAULT_CHECK_PERIOD,

  DEFAULT_MAX_UPDATE_CONFLICTS,
  DEFAULT_MAX_EXTENSIONALITY,
  DEFAULT_MCSAT_SUPPLEMENT_CHECK,
};



/*************************************
 *  GLOBAL TABLES: PARAMETER NAMES   *
 ************************************/

/*
 * Search parameters and options can be set individually.
 *
 * We use an integer code to identify the parameters + a table of
 * parameter names in lexicographic order. Each parameter
 * is described in context.h
 */
typedef enum param_key {
  // restart parameters
  PARAM_FAST_RESTART,
  PARAM_C_THRESHOLD,
  PARAM_D_THRESHOLD,
  PARAM_C_FACTOR,
  PARAM_D_FACTOR,
  PARAM_DELEGATE,
  PARAM_UNSAT_PHASE_RESET,
  // clause deletion heuristic
  PARAM_R_INITIAL_THRESHOLD,
  PARAM_R_INTERVAL,
  // branching heuristic
  PARAM_VAR_DECAY,
  PARAM_RANDOMNESS,
  PARAM_RANDOM_SEED,
  PARAM_BRANCHING,
  // learned clauses
  PARAM_CLAUSE_DECAY,
  PARAM_CACHE_TCLAUSES,
  PARAM_TCLAUSE_SIZE,
  // egraph parameters
  PARAM_DYN_ACK,
  PARAM_DYN_BOOL_ACK,
  PARAM_OPTIMISTIC_FCHECK,
  PARAM_MAX_ACK,
  PARAM_MAX_BOOL_ACK,
  PARAM_AUX_EQ_QUOTA,
  PARAM_AUX_EQ_RATIO,
  PARAM_DYN_ACK_THRESHOLD,
  PARAM_DYN_BOOL_ACK_THRESHOLD,
  PARAM_MAX_INTERFACE_EQS,
  // simplex parameters
  PARAM_SIMPLEX_PROP,
  PARAM_SIMPLEX_ADJUST,
  PARAM_SIMPLEX_ICHECK,
  PARAM_PROP_THRESHOLD,
  PARAM_BLAND_THRESHOLD,
  PARAM_ICHECK_PERIOD,
  // array solver
  PARAM_MAX_UPDATE_CONFLICTS,
  PARAM_MAX_EXTENSIONALITY,
  PARAM_MCSAT_SUPPLEMENT_CHECK,
} param_key_t;

#define NUM_PARAM_KEYS (PARAM_MCSAT_SUPPLEMENT_CHECK+1)

// parameter names in lexicographic ordering
static const char *const param_key_names[NUM_PARAM_KEYS] = {
  "aux-eq-quota",
  "aux-eq-ratio",
  "bland-threshold",
  "branching",
  "c-factor",
  "c-threshold",
  "cache-tclauses",
  "clause-decay",
  "d-factor",
  "d-threshold",
  "delegate",
  "dyn-ack",
  "dyn-ack-threshold",
  "dyn-bool-ack",
  "dyn-bool-ack-threshold",
  "fast-restarts",
  "icheck",
  "icheck-period",
  "max-ack",
  "max-bool-ack",
  "max-extensionality",
  "max-interface-eqs",
  "max-update-conflicts",
  "mcsat-supplement-check",
  "optimistic-final-check",
  "prop-threshold",
  "r-initial-threshold",
  "r-interval",
  "random-seed",
  "randomness",
  "simplex-adjust",
  "simplex-prop",
  "tclause-size",
  "unsat-phase-reset",
  "var-decay",
};

// corresponding parameter codes in order
static const int32_t param_code[NUM_PARAM_KEYS] = {
  PARAM_AUX_EQ_QUOTA,
  PARAM_AUX_EQ_RATIO,
  PARAM_BLAND_THRESHOLD,
  PARAM_BRANCHING,
  PARAM_C_FACTOR,
  PARAM_C_THRESHOLD,
  PARAM_CACHE_TCLAUSES,
  PARAM_CLAUSE_DECAY,
  PARAM_D_FACTOR,
  PARAM_D_THRESHOLD,
  PARAM_DELEGATE,
  PARAM_DYN_ACK,
  PARAM_DYN_ACK_THRESHOLD,
  PARAM_DYN_BOOL_ACK,
  PARAM_DYN_BOOL_ACK_THRESHOLD,
  PARAM_FAST_RESTART,
  PARAM_SIMPLEX_ICHECK,
  PARAM_ICHECK_PERIOD,
  PARAM_MAX_ACK,
  PARAM_MAX_BOOL_ACK,
  PARAM_MAX_EXTENSIONALITY,
  PARAM_MAX_INTERFACE_EQS,
  PARAM_MAX_UPDATE_CONFLICTS,
  PARAM_MCSAT_SUPPLEMENT_CHECK,
  PARAM_OPTIMISTIC_FCHECK,
  PARAM_PROP_THRESHOLD,
  PARAM_R_INITIAL_THRESHOLD,
  PARAM_R_INTERVAL,
  PARAM_RANDOM_SEED,
  PARAM_RANDOMNESS,
  PARAM_SIMPLEX_ADJUST,
  PARAM_SIMPLEX_PROP,
  PARAM_TCLAUSE_SIZE,
  PARAM_UNSAT_PHASE_RESET,
  PARAM_VAR_DECAY,
};



/*
 * Names of each branching mode (in lexicographic order)
 */
static const char * const branching_modes[NUM_BRANCHING_MODES] = {
  "default",
  "negative",
  "positive",
  "th-neg",
  "th-pos",
  "theory",
};

static const int32_t branching_code[NUM_BRANCHING_MODES] = {
  BRANCHING_DEFAULT,
  BRANCHING_NEGATIVE,
  BRANCHING_POSITIVE,
  BRANCHING_TH_NEG,
  BRANCHING_TH_POS,
  BRANCHING_THEORY,
};

/*
 * Supplementary MCSAT checking modes (in lexicographic order)
 */
static const char * const mcsat_supplement_check_modes[NUM_MCSAT_SUPPLEMENT_CHECK_MODES] = {
  "both",
  "final-only",
};

static const int32_t mcsat_supplement_check_code[NUM_MCSAT_SUPPLEMENT_CHECK_MODES] = {
  MCSAT_SUPPLEMENT_CHECK_BOTH,
  MCSAT_SUPPLEMENT_CHECK_FINAL_ONLY,
};

/*
 * Names of delegate solvers (in lexicographic order)
 */
static const char * const sat_delegate_modes[NUM_SAT_DELEGATES] = {
  "cadical",
  "cryptominisat",
  "kissat",
  "none",
  "y2sat",
};

static const int32_t sat_delegate_code[NUM_SAT_DELEGATES] = {
  SAT_DELEGATE_CADICAL,
  SAT_DELEGATE_CRYPTOMINISAT,
  SAT_DELEGATE_KISSAT,
  SAT_DELEGATE_NONE,
  SAT_DELEGATE_Y2SAT,
};

static const char * const sat_delegate_incremental_mode_names[NUM_SAT_DELEGATE_INCREMENTAL_MODES] = {
  "append",
  "rebuild",
  "selector-frames",
};

static const int32_t sat_delegate_incremental_mode_code[NUM_SAT_DELEGATE_INCREMENTAL_MODES] = {
  SAT_DELEGATE_MODE_APPEND,
  SAT_DELEGATE_MODE_REBUILD,
  SAT_DELEGATE_MODE_SELECTOR_FRAMES,
};

const char *sat_delegate_name(sat_delegate_t mode) {
  switch (mode) {
  case SAT_DELEGATE_Y2SAT:
    return "y2sat";
  case SAT_DELEGATE_CADICAL:
    return "cadical";
  case SAT_DELEGATE_CRYPTOMINISAT:
    return "cryptominisat";
  case SAT_DELEGATE_KISSAT:
    return "kissat";
  case SAT_DELEGATE_NONE:
  default:
    return NULL;
  }
}

int32_t parse_sat_delegate(const char *value, sat_delegate_t *v) {
  int32_t k;

  k = parse_as_keyword(value, sat_delegate_modes, sat_delegate_code, NUM_SAT_DELEGATES);
  assert(k >= 0 || k == -1);

  if (k >= 0) {
    assert(SAT_DELEGATE_NONE <= k && k <= SAT_DELEGATE_KISSAT);
    *v = (sat_delegate_t) k;
    return 0;
  }

  return -2;
}

const char *sat_delegate_incremental_mode_name(sat_delegate_incremental_mode_t mode) {
  switch (mode) {
  case SAT_DELEGATE_MODE_REBUILD:
    return "rebuild";
  case SAT_DELEGATE_MODE_APPEND:
    return "append";
  case SAT_DELEGATE_MODE_SELECTOR_FRAMES:
    return "selector-frames";
  default:
    return NULL;
  }
}

int32_t parse_sat_delegate_incremental_mode(const char *value, sat_delegate_incremental_mode_t *v) {
  int32_t k;

  k = parse_as_keyword(value, sat_delegate_incremental_mode_names,
                       sat_delegate_incremental_mode_code, NUM_SAT_DELEGATE_INCREMENTAL_MODES);
  assert(k >= 0 || k == -1);

  if (k >= 0) {
    assert(SAT_DELEGATE_MODE_REBUILD <= k && k <= SAT_DELEGATE_MODE_SELECTOR_FRAMES);
    *v = (sat_delegate_incremental_mode_t) k;
    return 0;
  }

  return -2;
}

sat_delegate_incremental_mode_t sat_delegate_default_incremental_mode(sat_delegate_t delegate, bool one_check) {
  if (one_check) {
    return SAT_DELEGATE_MODE_REBUILD;
  }

  switch (delegate) {
  case SAT_DELEGATE_Y2SAT:
    return SAT_DELEGATE_MODE_APPEND;
  case SAT_DELEGATE_CADICAL:
  case SAT_DELEGATE_CRYPTOMINISAT:
    return SAT_DELEGATE_MODE_SELECTOR_FRAMES;
  case SAT_DELEGATE_KISSAT:
  case SAT_DELEGATE_NONE:
  default:
    return SAT_DELEGATE_MODE_REBUILD;
  }
}

bool sat_delegate_incremental_mode_supported(sat_delegate_t delegate, sat_delegate_incremental_mode_t mode) {
  switch (mode) {
  case SAT_DELEGATE_MODE_REBUILD:
    return true;
  case SAT_DELEGATE_MODE_APPEND:
    return delegate == SAT_DELEGATE_Y2SAT ||
           delegate == SAT_DELEGATE_CADICAL ||
           delegate == SAT_DELEGATE_CRYPTOMINISAT;
  case SAT_DELEGATE_MODE_SELECTOR_FRAMES:
    return delegate == SAT_DELEGATE_CADICAL ||
           delegate == SAT_DELEGATE_CRYPTOMINISAT;
  default:
    return false;
  }
}

bool effective_sat_delegate_incremental_mode(sat_delegate_t delegate,
                                             sat_delegate_incremental_mode_t config_mode,
                                             bool config_mode_set,
                                             bool one_check_context,
                                             bool one_shot_delegate,
                                             sat_delegate_incremental_mode_t *mode) {
  if (one_shot_delegate) {
    *mode = SAT_DELEGATE_MODE_REBUILD;
    return true;
  }

  if (config_mode_set) {
    *mode = config_mode;
    return !(one_check_context && *mode != SAT_DELEGATE_MODE_REBUILD) &&
           sat_delegate_incremental_mode_supported(delegate, *mode);
  }

  *mode = sat_delegate_default_incremental_mode(delegate, one_check_context);
  return true;
}

sat_delegate_t effective_sat_delegate_mode(sat_delegate_t config_delegate, const param_t *params, bool *one_shot) {
  sat_delegate_t req;

  req = SAT_DELEGATE_NONE;
  if (params != NULL) {
    req = params->delegate;
  }

  if (req != SAT_DELEGATE_NONE) {
    if (one_shot != NULL) {
      *one_shot = (req != config_delegate || config_delegate == SAT_DELEGATE_NONE);
    }
    return req;
  }

  if (one_shot != NULL) {
    *one_shot = false;
  }
  return config_delegate;
}



/****************
 *  FUNCTIONS   *
 ***************/

/*
 * Initialize params with a copy of default_settings
 */
void init_params_to_defaults(param_t *parameters) {
  *parameters = default_settings;
}


/*
 * Return the default parameters
 */
const param_t *get_default_params(void) {
  return &default_settings;
}


/*
 * Parse value as a boolean. Store the result in *v
 * - return 0 if this works
 * - return -2 otherwise
 */
static int32_t set_bool_param(const char *value, bool *v) {
  int32_t k;

  k = parse_as_boolean(value, v);
  return (k == valid_boolean) ? 0 : -2;
}


/*
 * Parse value as a branching mode. Store the result in *v
 * - return 0 if this works
 * - return -2 otherwise
 */
static int32_t set_branching_param(const char *value, branch_t *v) {
  int32_t k;

  k = parse_as_keyword(value, branching_modes, branching_code, NUM_BRANCHING_MODES);
  assert(k >= 0 || k == -1);

  if (k >= 0) {
    assert(BRANCHING_DEFAULT <= k && k <= BRANCHING_TH_POS);
    *v = (branch_t) k;
    k = 0;
  } else {
    k = -2;
  }

  return k;
}

/*
 * Parse value as supplementary MCSAT check mode. Store the result in *v.
 * - return 0 if this works
 * - return -2 otherwise
 */
static int32_t set_mcsat_supplement_check_param(const char *value, mcsat_supplement_check_t *v) {
  int32_t k;

  k = parse_as_keyword(value, mcsat_supplement_check_modes, mcsat_supplement_check_code,
                       NUM_MCSAT_SUPPLEMENT_CHECK_MODES);
  assert(k >= 0 || k == -1);

  if (k >= 0) {
    assert(MCSAT_SUPPLEMENT_CHECK_BOTH <= k && k <= MCSAT_SUPPLEMENT_CHECK_FINAL_ONLY);
    *v = (mcsat_supplement_check_t) k;
    k = 0;
  } else {
    k = -2;
  }
  return k;
}

/*
 * Parse value as a SAT delegate mode. Store the result in *v
 * - return 0 if this works
 * - return -2 otherwise
 */
static int32_t set_sat_delegate_param(const char *value, sat_delegate_t *v) {
  return parse_sat_delegate(value, v);
}


/*
 * Parse val as a signed 32bit integer. Check whether
 * the result is in the interval [low, high].
 * - if so, store the result into *v and return 0
 * - if val is not an integer, return -2
 * - if the result is not in the interval, return -2
 */
static int32_t set_int32_param(const char *value, int32_t *v, int32_t low, int32_t high) {
  integer_parse_code_t k;
  int32_t aux;

  k = parse_as_integer(value, &aux);
  switch (k) {
  case valid_integer:
    if (low <= aux && aux <= high) {
      *v = aux;
      aux = 0;
    } else {
      aux = -2;
    }
    break;

  case integer_overflow:
  case invalid_integer:
  default: // prevent GCC warning
    aux = -2;
    break;
  }

  return aux;
}


/*
 * Parse value as an unsigned integer
 * - no interval check
 * - if val is not an unsigned integer, return -2
 */
static int32_t set_uint32_param(const char *value, uint32_t *v) {
  integer_parse_code_t k;
  int32_t code;

  k = parse_as_uint(value, v);
  switch (k) {
  case valid_integer:
    code = 0;
    break;

  case integer_overflow:
  case invalid_integer:
  default:
    code = -2;
    break;
  }

  return code;
}



/*
 * Parse value as a double. Check whether
 * the result is in the interval [low, high].
 * - if so, store the result into *v and return 0
 * - if the string can't be parse as a double, return -1
 * - if the result is not in the interval, return -2
 */
static int32_t set_double_param(const char *value, double *v, double low, double high) {
  double_parse_code_t k;
  double aux;
  int32_t result;

  k = parse_as_double(value, &aux);
  switch (k) {
  case valid_double:
    if (low <= aux && aux <= high) {
      *v = aux;
      result = 0;
    } else {
      result = -2;
    }
    break;

  case double_overflow:
  case invalid_double:
  default: // prevent GCC warning
    result = -1;
    break;
  }

  return result;
}




/*
 * Set a field in the parameter record.
 * - key = field name
 * - value = value for that field
 *
 * Return code:
 *   -1 if the key is not recognized
 *   -2 if the value is not recognized
 *   -3 if the value has the wrong type for the key
 *    0 otherwise (i.e., success)
 */
int32_t params_set_field(param_t *parameters, const char *key, const char *value) {
  int32_t k, r;
  int32_t z;
  double x;

  z = 0; // to prevent GCC warning

  k = parse_as_keyword(key, param_key_names, param_code, NUM_PARAM_KEYS);
  switch (k) {
  case PARAM_FAST_RESTART:
    r = set_bool_param(value, &parameters->fast_restart);
    break;

  case PARAM_C_THRESHOLD:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->c_threshold = (uint32_t) z;
    }
    break;

  case PARAM_D_THRESHOLD:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->d_threshold = (uint32_t) z;
    }
    break;

  case PARAM_C_FACTOR:
    r = set_double_param(value, &parameters->c_factor, 1.0, DBL_MAX);
    break;

  case PARAM_D_FACTOR:
    r = set_double_param(value, &parameters->d_factor, 1.0, DBL_MAX);
    break;

  case PARAM_DELEGATE:
    r = set_sat_delegate_param(value, &parameters->delegate);
    break;

  case PARAM_R_INITIAL_THRESHOLD: {
    uint32_t u;
    r = set_uint32_param(value, &u);
    if (r == 0) {
      if (u == 0) r = -2;
      else parameters->r_initial_threshold = u;
    }
    break;
  }

  case PARAM_R_INTERVAL: {
    uint32_t u;
    r = set_uint32_param(value, &u);
    if (r == 0) {
      if (u == 0) r = -2;
      else parameters->r_interval = u;
    }
    break;
  }

  /*
   * When a caller passes the name `unsat-phase-reset` and the string `true`, `TRUE`,
   * `false`, or `FALSE` to `yices_set_param`, `yices_set_param` shall set
   * `unsat-phase-reset` of the record to that Boolean value.
   *
   * When a caller passes the name `unsat-phase-reset` and the string `true`, `TRUE`,
   * `false`, or `FALSE` to `yices_set_param`, `yices_set_param` shall return 0.
   *
   * If a caller passes the name `unsat-phase-reset` and a string other than `true`,
   * `TRUE`, `false`, or `FALSE` to `yices_set_param`, then `yices_set_param` shall
   * return -1.
   *
   * If a caller passes the name `unsat-phase-reset` and a string other than `true`,
   * `TRUE`, `false`, or `FALSE` to `yices_set_param`, then `yices_set_param` shall
   * set the error code to `CTX_INVALID_PARAMETER_VALUE`.
   *
   * If a caller passes the name `unsat-phase-reset` and a string other than `true`,
   * `TRUE`, `false`, or `FALSE` to `yices_set_param`, then `yices_set_param` shall
   * keep the value of `unsat-phase-reset` in the record.
   */
  case PARAM_UNSAT_PHASE_RESET:
    r = set_bool_param(value, &parameters->unsat_phase_reset);
    break;

  case PARAM_VAR_DECAY:
    r = set_double_param(value, &parameters->var_decay, 0.0, 1.0);
    break;

  case PARAM_RANDOMNESS:
    r = set_double_param(value, &x, 0.0, 1.0);
    if (r == 0) {
      parameters->randomness = (float) x;
    }
    break;

  case PARAM_RANDOM_SEED:
    r = set_uint32_param(value, &parameters->random_seed);
    break;

  case PARAM_BRANCHING:
    r = set_branching_param(value, &parameters->branching);
    break;

  case PARAM_CLAUSE_DECAY:
    r = set_double_param(value, &x, 0.0, 1.0);
    if (r == 0) {
      parameters->clause_decay = (float) x;
    }
    break;

  case PARAM_CACHE_TCLAUSES:
    r = set_bool_param(value, &parameters->cache_tclauses);
    break;

  case PARAM_TCLAUSE_SIZE:
    r = set_int32_param(value, &z, 2, INT32_MAX);
    if (r == 0) {
      parameters->tclause_size = (uint32_t) z;
    }
    break;

  case PARAM_DYN_ACK:
    r = set_bool_param(value, &parameters->use_dyn_ack);
    break;

  case PARAM_DYN_BOOL_ACK:
    r = set_bool_param(value, &parameters->use_bool_dyn_ack);
    break;

  case PARAM_OPTIMISTIC_FCHECK:
    r = set_bool_param(value, &parameters->use_optimistic_fcheck);
    break;

  case PARAM_MAX_ACK:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->max_ackermann = (uint32_t) z;
    }
    break;

  case PARAM_MAX_BOOL_ACK:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->max_boolackermann = (uint32_t) z;
    }
    break;

  case PARAM_AUX_EQ_QUOTA:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->aux_eq_quota = (uint32_t) z;
    }
    break;

  case PARAM_AUX_EQ_RATIO:
    r = set_double_param(value, &x, 0.0, (double) FLT_MAX);
    if (r == 0) {
      if (x > 0.0) {
        parameters->aux_eq_ratio = (float) x;
      } else {
        r = -2;
      }
    }
    break;

  case PARAM_DYN_ACK_THRESHOLD:
    r = set_int32_param(value, &z, 1, (int32_t) UINT16_MAX);
    if (r == 0) {
      parameters->dyn_ack_threshold = (uint16_t) z;
    }
    break;


  case PARAM_DYN_BOOL_ACK_THRESHOLD:
    r = set_int32_param(value, &z, 1, (int32_t) UINT16_MAX);
    if (r == 0) {
      parameters->dyn_bool_ack_threshold = (uint16_t) z;
    }
    break;

  case PARAM_MAX_INTERFACE_EQS:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->max_interface_eqs = (uint32_t) z;
    }
    break;

  case PARAM_SIMPLEX_PROP:
    r = set_bool_param(value, &parameters->use_simplex_prop);
    break;

  case PARAM_SIMPLEX_ADJUST:
    r = set_bool_param(value, &parameters->adjust_simplex_model);
    break;

  case PARAM_SIMPLEX_ICHECK:
    r = set_bool_param(value, &parameters->integer_check);
    break;

  case PARAM_PROP_THRESHOLD:
    r = set_int32_param(value, &z, 0, INT32_MAX);
    if (r == 0) {
      parameters->max_prop_row_size = (uint32_t) z;
    }
    break;

  case PARAM_BLAND_THRESHOLD:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->bland_threshold = (uint32_t) z;
    }
    break;

  case PARAM_ICHECK_PERIOD:
    r = set_int32_param(value, &parameters->integer_check_period, 1, INT32_MAX);
    break;

  case PARAM_MAX_UPDATE_CONFLICTS:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->max_update_conflicts = (uint32_t) z;
    }
    break;

  case PARAM_MAX_EXTENSIONALITY:
    r = set_int32_param(value, &z, 1, INT32_MAX);
    if (r == 0) {
      parameters->max_extensionality = (uint32_t) z;
    }
    break;

  case PARAM_MCSAT_SUPPLEMENT_CHECK:
    r = set_mcsat_supplement_check_param(value, &parameters->mcsat_supplement_check);
    break;

  default:
    assert(k == -1);
    r = -1;
    break;
  }

  return r;
}


/*
 * Utility function: so that yices and yices_smt2
 * can keep a copy of the initial random seed
 */
uint32_t params_default_random_seed(void) {
  return DEFAULT_RANDOM_SEED;
}
