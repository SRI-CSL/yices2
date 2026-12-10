; Issue #716: a debug build failed the assert in conflict_disjunct_get_variables (conflict.c).
; While a Boolean equality has no value on the trail and both of its arguments have a value on the trail,
; when the MCSAT evaluator asks the bool plugin whether a literal of that equality evaluates to a Boolean
; value, the bool plugin shall report an answer of yes exactly when the values of the two arguments give
; that literal that value, and a variable set of exactly the variables of the two arguments.
(set-logic QF_AUFLIA)
(declare-fun b0 () Bool)
(declare-fun b1 () Bool)
(declare-fun b2 () Bool)
(declare-fun i1 () Int)
(declare-fun i2 () Int)
(declare-fun a0 () (Array Bool Bool))
(declare-fun a1 () (Array Bool Bool))
(declare-fun a2 () (Array Bool Bool))
(declare-fun j0 () (Array Int Int))
(declare-fun k0 () (Array (Array Bool Bool) Bool))
(declare-fun k2 () (Array (Array Bool Bool) Bool))
(declare-fun h ((Array Bool Bool) (Array Bool Bool) Bool) Bool)
(declare-fun ii2 (Int Int) Int)
(declare-fun jj2 ((Array Int Int) Int) (Array Int Int))
(assert (= j0 (store (jj2 j0 i2) i1 (ii2 1 0))))
(assert (= (store k0 a0 true) (store k2 a1 b2)))
(assert (= a1 a2))
(assert (= (h a0 a2 b2) true))
(assert (not b2))
(assert b0)
(assert (not (= k2 (store k0 a0 b1))))
(check-sat)
