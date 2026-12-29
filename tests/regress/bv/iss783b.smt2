; Requirement:
; `try_bitvector_factoring` shall report two bit-vector terms as equal only if
; the two terms are equal for every value of their variables.
; x = #b01, y = #b10 gives (bvshl x y) = #b00, so s^4 = 0 and x^4 = 1.
(set-logic QF_BV)
(declare-const x (_ BitVec 2))
(declare-const y (_ BitVec 2))
(define-fun s () (_ BitVec 2) (bvshl x y))
(assert (distinct (bvmul s s s s) (bvmul x x x x)))
(check-sat)
