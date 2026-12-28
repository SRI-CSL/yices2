; Requirement:
; `assert_factored_inequality` shall assert only a disequality that holds for
; every value of the variables where the asserted disequality holds.
; b = #x01, y = z = #x80: the left side is #x00 and the right side is #x01.
(set-logic QF_BV)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-const z (_ BitVec 8))
(assert (distinct (bvshl (bvadd a (bvshl b z)) y) (bvadd (bvshl a y) b)))
(assert (bvuge y #x80))
(assert (bvule y #x80))
(assert (bvuge z #x80))
(assert (bvule z #x80))
(assert (bvuge b #x01))
(assert (bvule b #x01))
(check-sat)
