; Requirement:
; `assert_factored_inequality` shall assert only a disequality that holds for
; every value of the variables where the asserted disequality holds.
; Width 96: x = 1, y = 2^95 gives (bvshl x y) = 0, so s * s = 0 and x * x = 1.
(set-logic QF_BV)
(declare-const x (_ BitVec 96))
(declare-const y (_ BitVec 96))
(define-fun s () (_ BitVec 96) (bvshl x y))
(assert (distinct (bvmul s s) (bvmul x x)))
(assert (bvuge y #x800000000000000000000000))
(assert (bvule y #x800000000000000000000000))
(check-sat)
