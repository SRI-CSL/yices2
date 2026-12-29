; Requirement:
; When `yices_smt2` reads a term `(/ t1 ... tn)` with n > 2, `yices_smt2` shall
; give that term the value of `(/ (/ t1 ... tn-1) tn)` in every model.
; The first divisor is 0. Both sides are the same term.
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (not (= (/ 1.0 0.0 2.0) (/ (/ 1.0 0.0) 2.0))))
(check-sat)
