; Array keys that are arrays: K and k0 are equal arrays, so a store at K and a
; select at k0 use one key. The values: (select (store A K 7) k0) = 7, the
; select through M = 7, (select (store (store A K 7) k0 8) K) = 8, (select
; (store (store A k0 8) K 7) k0) = 7, and the last store has one key for K and
; k0, with value 8.
;
; When get-value evaluates a select on an array whose index sort contains an
; array sort, the model evaluator shall print the value of that select in the
; printed model.
;
; When get-value evaluates a store on an array whose index sort contains an
; array sort, the model evaluator shall print a value that is equal to the
; value of that store in the printed model.
;
; While the model gives one result to each key value of an array whose index
; sort contains an array sort, when get-model, show-model or get-value prints
; the value of that array, the model printer shall print each key value at
; most one time.
;
; While the printed model satisfies all assertions, when get-value evaluates a
; term for which yices2 master prints the value of that term in the printed
; model, the model evaluator shall print a value that is equal to that value.
(set-option :produce-models true)
(set-logic QF_AUFLIA)
(declare-fun A () (Array (Array Bool Int) Int))
(declare-fun M () (Array Int (Array (Array Bool Int) Int)))
(declare-fun k0 () (Array Bool Int))
(declare-fun k1 () (Array Bool Int))
(declare-fun i () Int)
(assert (= i 0))
(assert (= (select k0 true) 5))
(assert (= (select k0 false) 5))
(assert (= (select k1 true) 3))
(assert (= (select k1 false) 3))
(assert (= (select A k0) 1))
(define-fun K () (Array Bool Int) (store (store k1 true 5) false 5))
(check-sat)
(get-value ((select (store A K 7) k0)))
(get-value ((select (select (store M i (store A K 7)) 0) k0)))
(get-value ((= (select (store A K 7) k0) (select (select (store M i (store A K 7)) 0) k0))))
(get-value ((select (store (store A K 7) k0 8) K)))
(get-value ((select (store (store A k0 8) K 7) k0)))
(get-value ((store (store A K 7) k0 8)))
