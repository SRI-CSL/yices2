; Guard: the index sort of a is A2 = (Array A Bool), and the index sort of A2
; is an array sort. The output, the model included, must stay the output of
; yices2 master, which is right. The test runs on DPLL(T) only: the MCSAT
; output of this sort changes with #706.
;
; While the model gives one result to each key value of an array whose index
; sort contains an array sort, when get-model, show-model or get-value prints
; the value of that array, the model printer shall print each key value at
; most one time.
;
; While the printed model satisfies all assertions, when get-value evaluates a
; term for which yices2 master prints the value of that term in the printed
; model, the model evaluator shall print a value that is equal to that value.
;
; While the printed model satisfies all assertions, when get-value evaluates a
; term for which yices2 master prints unknown, the model evaluator shall print
; unknown or the value of that term in the printed model.
(set-option :produce-models true)
(set-logic QF_ABV)
(define-sort A () (Array (_ BitVec 1) (_ BitVec 1)))
(define-sort A2 () (Array A Bool))
(declare-fun k1 () A)
(declare-fun k2 () A)
(declare-fun k3 () A)
(declare-fun k4 () A)
(declare-fun b () A2)
(declare-fun d () A2)
(declare-fun a () (Array A2 (_ BitVec 1)))
(assert (distinct k1 k2 k3 k4))
(assert (select b k1))
(assert (select b k2))
(assert (select b k3))
(assert (select b k4))
(assert (not (select d k1)))
(assert (select d k2))
(assert (select d k3))
(assert (select d k4))
(assert (= (select a b) #b0))
(define-fun c () A2 (store d k1 true))
(check-sat)
(get-value ((= c b)))
(get-value ((=> (= c b) (= (select (store a c #b1) b) #b1))))
(get-value ((select (store a c #b1) b)))
(get-model)
