; Issue #736: MCSAT answered sat to the second check-sat, and a debug build failed an assert at the pop (variable_db.c).
; When the MCSAT preprocessor rebuilds an if-then-else term of function type into an update term, the MCSAT
; preprocessor shall replace each argument of that update term that is negated, or that is not a variable, a
; constant, an application or an update term, with a variable that the MCSAT preprocessor asserts equal to
; that argument.
; The last two assertions force c, so (ite c a b) is a and the second check-sat is unsat.
(set-logic ALL)
(declare-fun c () Bool)
(declare-fun i () Bool)
(declare-fun a () (Array Bool Bool))
(declare-fun b () (Array Bool Bool))
(assert (= (store a i c) b))
(push 1)
(assert (not (= a (ite c a b))))
(assert (or c (not (select a i))))
(check-sat)
(pop 1)
(assert (not (= a (ite c a b))))
(assert (or c i))
(assert (or c (not i)))
(check-sat)
