; Requirement:
; When `yices_smt2` reads a term `(/ t1 ... tn)` with n > 2, `yices_smt2` shall
; give that term the value of `(/ (/ t1 ... tn-1) tn)` in every model.
; A constant divisor and a variable divisor. Both sides are the same term.
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (not (= (/ x 2.0 y) (/ (/ x 2.0) y))))
(check-sat)
