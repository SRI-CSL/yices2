; Issue #710: equality between arrays whose elements are arrays, on finite
; index sorts.
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
;
; When get-value evaluates an equality between two arrays that have elements
; that are not equal at one index or more, the model evaluator shall print
; false.
;
; The assertions fix m, n and r at each index, so each query below has the
; same value in each model.
(set-option :produce-models true)
(set-logic QF_ABV)
(declare-fun m () (Array (_ BitVec 1) (Array (_ BitVec 1) Bool)))
(declare-fun n () (Array (_ BitVec 1) (Array (_ BitVec 1) Bool)))
(declare-fun r () (Array (_ BitVec 1) Bool))
(assert (select (select m #b0) #b0))
(assert (select (select m #b0) #b1))
(assert (not (select (select m #b1) #b0)))
(assert (not (select (select m #b1) #b1)))
(assert (select (select n #b0) #b0))
(assert (select (select n #b0) #b1))
(assert (not (select (select n #b1) #b0)))
(assert (not (select (select n #b1) #b1)))
(assert (select r #b0))
(assert (not (select r #b1)))
(assert (= (store m #b1 (store r #b0 false)) n))
(check-sat)
(get-value ((= (store m #b1 (store r #b0 false)) n)))
(get-value ((= (store m #b1 (store r #b0 false)) (store n #b0 r))))
(get-value ((= (store m #b0 (store r #b1 true)) (store n #b1 (store r #b0 false)))))
