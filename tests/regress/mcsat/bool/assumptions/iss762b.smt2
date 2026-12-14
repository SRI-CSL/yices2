; While the context of `yices_smt2` uses MCSAT, `:produce-unsat-cores` is true,
; and the last `check-sat` returned unsat, when `yices_smt2` receives
; `get-unsat-core`, `yices_smt2` shall print a list of named assertions that is
; unsatisfiable together with the unnamed assertions.
(set-option :produce-unsat-cores true)
(set-logic QF_NRA)
(declare-const p Bool)
(assert p)
(assert (! (not p) :named b))
(check-sat)
(get-unsat-core)
