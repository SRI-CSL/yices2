; Requirement:
; When `yices_smt2` reads a term `(/ t1 ... tn)` with n > 2, `yices_smt2` shall
; give that term the value of `(/ (/ t1 ... tn-1) tn)` in every model.
; Constant divisors: (/ x 2.0 3.0) is (/ x 6.0).
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (not (= (/ x 2.0 3.0) (/ x 6.0))))
(check-sat)
