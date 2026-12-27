; Issue #708: MCSAT printed ??? for an equality of two arrays with a finite
; index sort.
;
; When get-value evaluates an equality between two arrays that have elements
; that are not equal at one index or more, the model evaluator shall print
; false.
(set-option :produce-models true)
(set-logic QF_ALIA)
(declare-fun a () (Array Bool Int))
(declare-fun c () (Array Bool Int))
(assert (not (= a c)))
(check-sat)
(get-value ((= a c)))
