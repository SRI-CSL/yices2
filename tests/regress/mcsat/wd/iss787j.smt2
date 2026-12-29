; Requirement:
; When `yices_smt2` reads a term `(/ t1 ... tn)` with n > 2, `yices_smt2` shall
; give that term the value of `(/ (/ t1 ... tn-1) tn)` in every model.
; Int arguments. Both sides are the same term.
(set-logic QF_NIRA)
(declare-const i Int)
(declare-const j Int)
(declare-const k Int)
(assert (not (= (/ i j k) (/ (/ i j) k))))
(check-sat)
