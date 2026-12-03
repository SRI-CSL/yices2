; A key that holds an array of an Int subtype: K has the index sort (Array
; Int (Array Bool Real)), and u1 has sort (Array Bool Int). The yices
; frontend accepts (store F 0 u1) as an index of K. The assertion gives
; the value 7 to the select.
;
; When the model evaluator evaluates an application of a function to an
; argument that is equal to a key of a mapping of that function in the
; model, the model evaluator shall return the value of that mapping.
;
; When get-value evaluates a select on an array whose index sort contains an
; array sort, the model evaluator shall print the value of that select in the
; printed model.
(set-option :produce-models true)
(set-logic QF_AUFLIRA)
(declare-fun g () (Array Bool Int))
(declare-fun F () (Array Int (Array Bool Real)))
(declare-fun K () (Array (Array Int (Array Bool Real)) Int))
(assert (= (select g true) 5))
(assert (= (select g false) 5))
(define-fun u1 () (Array Bool Int) (store (store g true 1) false 2))
(assert (= (select K (store F 0 u1)) 7))
(check-sat)
(get-value ((select K (store F 0 u1))))
(get-value ((= (select K (store F 0 u1)) 7)))
