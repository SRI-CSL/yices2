; When get-value asks for the value of an equality between two array terms that have a finite index sort and known values in the model, the model evaluator shall return true if the two array values are equal at each index, and false if they differ at an index.
(set-option :produce-models true)
(set-logic QF_ALIA)
(declare-fun a () (Array Bool Int))
(declare-fun c () (Array Bool Int))
(assert (not (= a c)))
(check-sat)
(get-value ((= a c) (= (store (store a true 1) false 2) (store (store c false 2) true 1))))
