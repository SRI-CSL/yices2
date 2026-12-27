; The key of the select is a store on k whose index is a store on c. The
; normal form of that key is not a canonical object. In the model, a has no
; mapping for that key, so the select gives the default value of a. Master
; prints ??? for the select. The gold value was checked with z3 against the
; printed model.
;
; When get-value evaluates a select on an array whose index sort contains an
; array sort, the model evaluator shall print the value of that select in the
; printed model.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun c () (Array Bool Bool))
(declare-fun a () (Array (Array (Array Bool Bool) (_ BitVec 1)) (_ BitVec 1)))
(declare-fun k () (Array (Array Bool Bool) (_ BitVec 1)))
(assert (= (select c true) false))
(assert (= (select c false) false))
(check-sat)
(get-value ((select a (store k (store c true true) #b1))))
