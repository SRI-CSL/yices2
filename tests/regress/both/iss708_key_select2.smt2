; Array keys of sort G = (Array A Bool): c and b are equal arrays of sort G,
; but c is a store chain on e and b is a declared array. A select on aa at c
; and at b must give one value. The values: (= c b) is true, the two selects
; on aa are equal, the select through the store is #b1, and the two
; implications are true.
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
;
; When get-value evaluates a select on an array whose index sort contains an
; array sort, the model evaluator shall print the value of that select in the
; printed model.
;
; While the printed model satisfies all assertions, when get-value evaluates a
; term for which yices2 master prints the value of that term in the printed
; model, the model evaluator shall print a value that is equal to that value.
(set-option :produce-models true)
(set-logic QF_ABV)
(define-sort A () (Array (_ BitVec 1) (_ BitVec 1)))
(define-sort G () (Array A Bool))
(declare-fun k1 () A)
(declare-fun k2 () A)
(declare-fun k3 () A)
(declare-fun k4 () A)
(declare-fun b () G)
(declare-fun e () G)
(declare-fun aa () (Array G (_ BitVec 1)))
(assert (distinct k1 k2 k3 k4))
(assert (select b k1))
(assert (select b k2))
(assert (select b k3))
(assert (select b k4))
(assert (not (select e k1)))
(assert (not (select e k2)))
(assert (not (select e k3)))
(assert (not (select e k4)))
(assert (= (select aa b) #b0))
(define-fun c () G (store (store (store (store e k1 true) k2 true) k3 true) k4 true))
(check-sat)
(get-value ((= c b)))
(get-value ((= (select aa c) (select aa b))))
(get-value ((select (store aa c #b1) b)))
(get-value ((=> (= c b) (= (select (store aa c #b1) b) #b1))))
(get-value ((=> (= c b) (= (select aa c) (select aa b)))))
