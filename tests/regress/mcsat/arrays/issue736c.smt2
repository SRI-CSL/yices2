; Issue #736, a third input (an update of an Int array and the other if-then-else order): MCSAT answered sat to the
; second check-sat. The new update gets the value (ite c t (a i)), where t is the variable that replaces (+ v 1).
; That value is not negated, so no assert fails.
; When the MCSAT preprocessor rebuilds an if-then-else term of function type into an update term, the MCSAT
; preprocessor shall replace each argument of that update term that is negated, or that is not a variable, a
; constant, an application or an update term, with a variable that the MCSAT preprocessor asserts equal to
; that argument.
; After the pop, (not (= a (ite c b a))) needs c. With c, the last assertion makes b equal to a, so the second
; check-sat is unsat.
(set-logic ALL)
(declare-fun c () Bool)
(declare-fun i () Int)
(declare-fun v () Int)
(declare-fun a () (Array Int Int))
(declare-fun b () (Array Int Int))
(assert (= (store a i (+ v 1)) b))
(push 1)
(assert (not (= a (ite c b a))))
(check-sat)
(pop 1)
(assert (not (= a (ite c b a))))
(assert (or (not c) (= (+ v 1) (select a i))))
(check-sat)
