; Array keys of Int and Real subtypes: ki has sort (Array Bool Int) and the
; index sort of a is (Array Bool Real). The yices frontend accepts an
; (Array Bool Int) term where it expects an (Array Bool Real) term. The
; assertions make ki and (store kr false 1.0) equal: both map each index to
; 1. Thus each select below is 9 and each equality is true.
;
; When the model evaluator evaluates an application of a function to an
; argument that is equal to a key of a mapping of that function in the
; model, the model evaluator shall return the value of that mapping.
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
(set-option :produce-models true)
(set-logic QF_AUFLIRA)
(declare-fun ki () (Array Bool Int))
(declare-fun kr () (Array Bool Real))
(declare-fun a () (Array (Array Bool Real) Int))
(assert (= (select ki true) 1))
(assert (= (select ki false) 1))
(assert (= (select kr true) 1.0))
(assert (= (select kr false) 2.0))
(assert (= (select a kr) 7))
(assert (= (select a ki) 9))
(check-sat)
(get-value ((select a ki)))
(get-value ((select a (store kr false 1.0))))
(get-value ((select a (store ki true 1))))
(get-value ((= (select a (store kr false 1.0)) 9)))
(get-value ((= ki (store kr false 1.0))))
