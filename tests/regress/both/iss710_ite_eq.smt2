; Issue #710: get-value printed false for an asserted equality between a store
; chain and an array ite, on a finite index sort.
;
; When get-value evaluates an equality between two arrays that have equal
; elements at each index, the model evaluator shall print true.
;
; While the model of yices2 master satisfies all assertions, when check-sat
; returns sat, yices_smt2 shall print a model that satisfies all assertions.
;
; Each chk_N is asserted, so get-value must print true for each one.
(set-option :produce-models true)
(set-logic QF_ABV)
(declare-fun a () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun c () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun p () Bool)
(define-fun chk_0 () Bool (= (select a #b0) #b1))
(define-fun chk_1 () Bool (= (select a #b1) #b1))
(define-fun chk_2 () Bool (= (select b #b0) #b0))
(define-fun chk_3 () Bool (= (select b #b1) #b1))
(define-fun chk_4 () Bool (= (store (store a #b1 #b1) #b0 #b0) (ite (= b c) b c)))
(define-fun chk_5 () Bool (not p))
(define-fun chk_6 () Bool (or p (= (store (store a #b1 #b1) #b0 #b0) c)))
(assert chk_0)
(assert chk_1)
(assert chk_2)
(assert chk_3)
(assert chk_4)
(assert chk_5)
(assert chk_6)
(check-sat)
(get-value (chk_0 chk_1 chk_2 chk_3 chk_4 chk_5 chk_6))
