; Requirement:
; When `yices_smt2` reads a term `(/ t1 ... tn)` with n > 2, `yices_smt2` shall
; give that term the value of `(/ (/ t1 ... tn-1) tn)` in every model.
; y = 0 and x = 1 give (/ (/ 1 0) z) on the left and (/ 1 0) on the right.
; The value of (/ 1 0) is free, so the two sides can differ.
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (not (= (/ x y z) (/ x (* y z)))))
(check-sat)
