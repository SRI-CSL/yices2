; The assertions make (store c true true) and (store d false false) equal:
; each array maps true to true and false to false. The value table can hold
; the two arrays as two objects, one for each form. The model maps that key
; of a to #b1, so each select must give #b1. Master prints ??? for one of the
; two selects. When vtbl_eval_application did not put the argument in normal
; form, the MCSAT run printed #b0 for the first select. The gold values were
; checked with z3 against the printed model.
;
; When the model evaluator evaluates an application of a function to an
; argument that is equal to a key of a mapping of that function in the model,
; the model evaluator shall return the value of that mapping.
;
; When get-value evaluates a select on an array whose index sort contains an
; array sort, the model evaluator shall print the value of that select in the
; printed model.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun c () (Array Bool Bool))
(declare-fun d () (Array Bool Bool))
(declare-fun a () (Array (Array Bool Bool) (_ BitVec 1)))
(assert (= (select c true) false))
(assert (= (select c false) false))
(assert (= (select d true) true))
(assert (= (select d false) true))
(assert (= (select a (store c true true)) #b1))
(check-sat)
(get-value ((select a (store d false false))))
(get-value ((select a (store c true true))))
