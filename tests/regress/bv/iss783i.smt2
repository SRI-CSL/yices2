; Requirement:
; `assert_factored_inequality` shall assert only a disequality that the input
; disequality implies.
; iss783h at width 72: b = 1, y = z = 2^71 gives 0 on the left and 1 on the right.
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
