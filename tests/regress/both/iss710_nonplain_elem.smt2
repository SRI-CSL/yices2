; Issue #710: the elements of C are arrays indexed by arrays. x0 and u are
; equal arrays, so the equality below is true in each model. The test runs
; on DPLL(T) only: on master, the MCSAT model of this problem breaks the
; assertion (distinct k1 k2 k3 k4) (#672).
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
(set-option :produce-models true)
(set-logic QF_AUFLIA)
(define-sort X () (Array (Array Bool Bool) Bool))
(declare-fun C () (Array Int X))
(declare-fun x0 () X)
(declare-fun x1 () X)
(declare-fun k1 () (Array Bool Bool))
(declare-fun k2 () (Array Bool Bool))
(declare-fun k3 () (Array Bool Bool))
(declare-fun k4 () (Array Bool Bool))
(assert (distinct k1 k2 k3 k4))
(assert (select x0 k1))
(assert (select x0 k2))
(assert (select x0 k3))
(assert (select x0 k4))
(assert (not (select x1 k1)))
(assert (not (select x1 k2)))
(assert (not (select x1 k3)))
(assert (not (select x1 k4)))
(define-fun u () X (store (store (store (store x1 k1 true) k2 true) k3 true) k4 true))
(check-sat)
(get-value ((= (store (store C 0 x0) 1 u) (store (store C 0 u) 1 u))))
