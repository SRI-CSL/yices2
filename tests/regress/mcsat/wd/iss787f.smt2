; Requirement:
; When `yices_smt2` reads a term `(/ t1 ... tn)` with n > 2, `yices_smt2` shall
; give that term the value of `(/ (/ t1 ... tn-1) tn)` in every model.
; When y and z are not 0, (/ x y z) is x / (y * z).
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (not (= y 0.0)))
(assert (not (= z 0.0)))
(assert (not (= (/ x y z) (/ x (* y z)))))
(check-sat)
