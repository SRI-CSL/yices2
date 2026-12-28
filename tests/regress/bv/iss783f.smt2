; Requirement:
; `assert_factored_inequality` shall assert only a disequality that holds for
; every value of the variables where the asserted disequality holds.
; x = #x01, y = z = #x80 gives (bvshl (bvshl x y) z) = #x00, so the left product is 0 and x * x = 1.
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-const z (_ BitVec 8))
(assert (distinct (bvmul (bvshl (bvshl x y) z) x) (bvmul x x)))
(assert (bvuge y #x80))
(assert (bvule y #x80))
(assert (bvuge z #x80))
(assert (bvule z #x80))
(check-sat)
