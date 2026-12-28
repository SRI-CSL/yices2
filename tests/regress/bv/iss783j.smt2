; Requirement:
; When `factor_bvterm` factors a product whose only `bvshl` factor has
; exponent 1, `factor_bvterm` shall put the shifted term in the product and
; the shift amount in the exponent.
; The factoring proves this identity before search. Without it, the
; bit-blasted 32-bit products take longer than the 5 s time limit.
(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(assert (distinct (bvmul (bvshl x y) x) (bvshl (bvmul x x) y)))
(check-sat)
