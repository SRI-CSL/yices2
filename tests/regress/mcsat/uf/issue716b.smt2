; Issue #716, a second input: a debug build failed the assert in conflict_disjunct_get_variables (conflict.c).
; While a Boolean equality has no value on the trail and both of its arguments have a value on the trail,
; when the MCSAT evaluator asks the bool plugin whether a literal of that equality evaluates to a Boolean
; value, the bool plugin shall answer yes exactly when the values of the two arguments give that literal
; that value.
; While a Boolean equality has no value on the trail and both of its arguments have a value on the trail,
; when the MCSAT evaluator asks the bool plugin whether a literal of that equality evaluates to a Boolean
; value, the bool plugin shall report the variables of the two arguments, and no other variable, as its
; variable set.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun v0_0 () (_ BitVec 1))
(declare-fun v0_1 () (_ BitVec 1))
(declare-fun v0_2 () (_ BitVec 1))
(declare-fun v1_0 () Bool)
(declare-fun v1_1 () Bool)
(declare-fun v2_0 () (Array (_ BitVec 1) Bool))
(declare-fun v2_1 () (Array (_ BitVec 1) Bool))
(declare-fun v2_2 () (Array (_ BitVec 1) Bool))
(declare-fun v3_0 () (Array (Array (_ BitVec 1) Bool) Bool))
(declare-fun v3_1 () (Array (Array (_ BitVec 1) Bool) Bool))
(declare-fun v3_2 () (Array (Array (_ BitVec 1) Bool) Bool))
(declare-fun f0 ((_ BitVec 1)) (Array (_ BitVec 1) Bool))
(define-fun chk_0 () Bool (distinct (store (f0 v0_0) #b1 (=> v1_1 v1_1)) (store v2_0 #b0 (select v3_0 v2_1))))
(assert chk_0)
(define-fun chk_1 () Bool (= (store v3_2 v2_2 v1_1) v3_1))
(assert chk_1)
(define-fun chk_2 () Bool (and (ite v1_1 true v1_0) (= v2_0 v2_2)))
(assert chk_2)
(define-fun chk_3 () Bool (= (store v3_2 v2_0 v1_1) (store v3_2 v2_0 v1_1)))
(assert chk_3)
(check-sat)
