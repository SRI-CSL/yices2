; Requirement:
; `assert_factored_inequality` shall assert only a disequality that holds for
; every value of the variables where the asserted disequality holds.
; Width 72 version of iss783h: b = 1, y = z = 2^71 makes the left side 0 and the right side 1.
(set-logic QF_BV)
(declare-const a (_ BitVec 72))
(declare-const b (_ BitVec 72))
(declare-const y (_ BitVec 72))
(declare-const z (_ BitVec 72))
(assert (distinct (bvshl (bvadd a (bvshl b z)) y) (bvadd (bvshl a y) b)))
(assert (bvuge y #x800000000000000000))
(assert (bvule y #x800000000000000000))
(assert (bvuge z #x800000000000000000))
(assert (bvule z #x800000000000000000))
(assert (bvuge b #x000000000000000001))
(assert (bvule b #x000000000000000001))
(check-sat)
