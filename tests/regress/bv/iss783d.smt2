; Requirement:
; `assert_factored_inequality` shall assert only a disequality that holds for
; every value of the variables where the asserted disequality holds.
; x = #x01, y = #x80 gives (bvshl x y) = #x00, so s * s = 0 and x * x = 1.
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(define-fun s () (_ BitVec 8) (bvshl x y))
(assert (distinct (bvmul s s) (bvmul x x)))
(assert (bvuge y #x80))
(assert (bvule y #x80))
(check-sat)
