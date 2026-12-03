; Issue #710: get-value printed false for a true equality between a store and
; an array on a finite index sort.
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
;
; When get-value evaluates an equality between two arrays that have elements
; that are not equal at one index or more, the model evaluator shall print
; false.
;
; When get-value evaluates a distinct term on arrays, two of which have equal
; elements at each index, the model evaluator shall print false.
;
; When get-value evaluates a distinct term on arrays that have elements that
; are not equal at one index or more for each pair, the model evaluator shall
; print true.
;
; While the printed model satisfies all assertions, when get-value evaluates a
; term for which yices2 master prints the value of that term in the printed
; model, the model evaluator shall print a value that is equal to that value.
;
; When get-value evaluates a term at a later time with no change of the
; context after the first call, the model evaluator shall print the output of
; the first call.
;
; The assertions fix a and b at each index, so each query below has the same
; value in each model.
(set-option :produce-models true)
(set-logic QF_ABV)
(declare-fun a () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
(assert (= (select a #b0) #b1))
(assert (= (select a #b1) #b1))
(assert (= (select b #b0) #b0))
(assert (= (select b #b1) #b1))
(assert (= (store a #b0 #b0) b))
(check-sat)
(get-value ((= (store a #b0 #b0) b)))
(get-value ((distinct (store a #b0 #b0) b)))
(get-value ((= (store a #b0 #b0) (store b #b1 #b0))))
(get-value ((= (store a #b0 #b0) a)))
(get-value ((distinct (store a #b0 #b0) a (store b #b1 #b0))))
(get-value ((= (store a #b0 #b0) b)))
