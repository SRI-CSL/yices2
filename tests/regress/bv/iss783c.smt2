; Requirement:
; `try_bitvector_factoring` shall report two bit-vector terms as equal only if
; the two terms are equal for every value of their variables.
; Same as iss783a, with the equality inside a disjunction.
; x = y = #b1 and w < v satisfy both assertions.
(set-logic QF_BV)
(declare-const x (_ BitVec 1))
(declare-const y (_ BitVec 1))
(declare-const v (_ BitVec 4))
(declare-const w (_ BitVec 4))
(define-fun s () (_ BitVec 1) (bvshl x y))
(assert (or (not (= (bvmul s s) (bvmul x x))) (bvult w v)))
(assert (bvuge w v))
(check-sat)
