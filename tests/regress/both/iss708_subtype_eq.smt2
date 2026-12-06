; Arrays of Int and Real subtypes inside an array: gi has sort (Array Bool
; Int) and gr has sort (Array Bool Real). The assertions make gi and gr
; map each index to 1. Thus gi and gr are equal, and the two stores are
; equal.
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
;
; When get-value evaluates a distinct term on arrays, two of which have equal
; elements at each index, the model evaluator shall print false.
(set-option :produce-models true)
(set-logic QF_AUFLIRA)
(declare-fun gi () (Array Bool Int))
(declare-fun gr () (Array Bool Real))
(declare-fun C () (Array Int (Array Bool Real)))
(assert (= (select gi true) 1))
(assert (= (select gi false) 1))
(assert (= (select gr true) 1.0))
(assert (= (select gr false) 1.0))
(check-sat)
(get-value ((= gi gr)))
(get-value ((= (store C 0 gi) (store C 0 gr))))
(get-value ((distinct (store C 0 gi) (store C 0 gr))))
