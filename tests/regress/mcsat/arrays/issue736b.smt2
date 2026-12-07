; Issue #736, a second input (an if-then-else of two updates): MCSAT answered sat to the second check-sat, and a
; debug build failed an assert at the pop (variable_db.c).
; When the MCSAT preprocessor rebuilds an if-then-else term of function type into an update term, the MCSAT
; preprocessor shall replace each argument of that update term that is negated, or that is not a variable, a
; constant, an application or an update term, with a variable that the MCSAT preprocessor asserts equal to
; that argument.
; After the pop, c is true and d is (select a i), so (ite c b g) is a and the second check-sat is unsat.
(set-logic ALL)
(declare-fun c () Bool)
(declare-fun d () Bool)
(declare-fun i () Bool)
(declare-fun a () (Array Bool Bool))
(declare-fun b () (Array Bool Bool))
(declare-fun g () (Array Bool Bool))
(assert (= (store a i d) b))
(assert (= (store a i c) g))
(push 1)
(assert (not (= a (ite c b g))))
(assert (or c (not d)))
(assert (= d (select a i)))
(check-sat)
(pop 1)
(assert (not (= a (ite c b g))))
(assert (= d (select a i)))
(assert (or c i))
(assert (or c (not i)))
(check-sat)
