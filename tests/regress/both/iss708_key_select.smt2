; Array keys that are arrays: i = (store c #b0 #b0) and b are equal arrays, so
; a select on a at i and at b must give one value. The assertions fix c and b,
; so each query below is true in each model.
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
(declare-fun c () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun a () (Array (Array (_ BitVec 1) (_ BitVec 1)) (_ BitVec 1)))
(assert (= (select c #b0) #b1))
(assert (= (select c #b1) #b1))
(assert (= (select b #b0) #b0))
(assert (= (select b #b1) #b1))
(assert (= (select a b) #b0))
(check-sat)
(get-value ((= (store c #b0 #b0) b)))
(get-value ((= (select a (store c #b0 #b0)) (select a b))))
(get-value ((=> (= (store c #b0 #b0) b) (= (select a (store c #b0 #b0)) (select a b)))))
(get-value ((= (select (store a (store c #b0 #b0) #b1) b) #b1)))
(get-value ((=> (= (store c #b0 #b0) b) (= (select (store a (store c #b0 #b0) #b1) b) #b1))))
(get-value ((ite (= (store c #b0 #b0) b) (= (select (store a (store c #b0 #b0) #b1) b) #b1) true)))
(get-value ((or (distinct (store c #b0 #b0) b) (= (select (store a (store c #b0 #b0) #b1) b) #b1))))
(get-value ((=> (= (store c #b0 #b0) b) (= (store a (store c #b0 #b0) #b1) (store a b #b1)))))
(get-value ((=> (= (store c #b0 #b0) b) (= (select (store a b #b1) (store c #b0 #b0)) #b1))))
