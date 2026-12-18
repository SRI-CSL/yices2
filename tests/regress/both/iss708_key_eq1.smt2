; Equality between arrays whose index sort is an array sort. The store keys
; are store terms, so two equal keys can be different objects. The assertions
; fix a0, a1, a2, h0, h1, g0 and g1 at each index, so the query has the value
; false in each model.
;
; When get-value evaluates an equality between two arrays that have elements
; that are not equal at one index or more, the model evaluator shall print
; false.
(set-option :produce-models true)
(set-logic QF_AUFBV)
(declare-fun a0 () (Array (_ BitVec 1) Bool))
(assert (= (select a0 #b0) false))
(assert (= (select a0 #b1) true))
(declare-fun a1 () (Array (_ BitVec 1) Bool))
(assert (= (select a1 #b0) true))
(assert (= (select a1 #b1) true))
(declare-fun a2 () (Array (_ BitVec 1) Bool))
(assert (= (select a2 #b0) false))
(assert (= (select a2 #b1) false))
(declare-fun g0 () (Array (Array (_ BitVec 1) Bool) Bool))
(declare-fun g1 () (Array (Array (_ BitVec 1) Bool) Bool))
(declare-fun h0 () (Array Bool (Array (_ BitVec 1) Bool)))
(assert (= (select h0 true) a0))
(assert (= (select h0 false) a1))
(declare-fun h1 () (Array Bool (Array (_ BitVec 1) Bool)))
(assert (= (select h1 true) a1))
(assert (= (select h1 false) a2))
(declare-fun H0 () (Array (_ BitVec 4) (Array (Array (_ BitVec 1) Bool) Bool)))
(declare-fun k0 () (_ BitVec 4))
(declare-fun k1 () (_ BitVec 4))
(assert (= k0 (bvadd k1 #x0)))
(assert (= (select g0 (store (store a0 #b0 false) #b1 false)) false))
(assert (= (select g0 (store (store a0 #b0 false) #b1 true)) true))
(assert (= (select g0 (store (store a0 #b0 true) #b1 false)) false))
(assert (= (select g0 (store (store a0 #b0 true) #b1 true)) true))
(assert (= (select g1 (store (store a0 #b0 false) #b1 false)) false))
(assert (= (select g1 (store (store a0 #b0 false) #b1 true)) false))
(assert (= (select g1 (store (store a0 #b0 true) #b1 false)) false))
(assert (= (select g1 (store (store a0 #b0 true) #b1 true)) true))
(check-sat)
(get-value ((= (store (store g0 (select (store h0 true a1) false) false) (store a1 #b0 false) true) (store (store (store g0 (store a0 #b1 false) true) (store (select h1 false) #b0 true) true) (store (select h1 true) #b1 false) false))))
