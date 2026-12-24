; The UF model builder changed a and b to keep them apart, after it built the value of g from the old value of b.
; The printed model then broke (= (g x) b).
; When the value table evaluates to false the equality between the values of the two terms of a function
; disequality on the MCSAT trail, the MCSAT UF model builder shall not change the value of either term to
; separate the two terms.
; z3 accepts the model in the gold file.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun a () (Array Int Int))
(declare-fun b () (Array Int Int))
(declare-fun x () Int)
(declare-fun g (Int) (Array Int Int))
(assert (not (= a b)))
(assert (= (g x) b))
(check-sat)
(get-model)
