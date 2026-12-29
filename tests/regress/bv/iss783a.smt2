; Requirement:
; `try_bitvector_factoring` shall report two bit-vector terms as equal only if
; the two terms are equal for every value of their variables.
; x = y = #b1 gives (bvshl x y) = #b0, so the two products differ.
(set-logic QF_BV)
(declare-const x (_ BitVec 1))
(declare-const y (_ BitVec 1))
(define-fun s () (_ BitVec 1) (bvshl x y))
(assert (distinct (bvmul s s) (bvmul x x)))
(check-sat)
