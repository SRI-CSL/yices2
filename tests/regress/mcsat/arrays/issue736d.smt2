; Issue #736, a fourth input (an array of arrays): (ite c b g) becomes (update a i (update r j (and c d))), and the
; value of that update is a new update too. MCSAT answered sat to the second check-sat, and a debug build failed an
; assert (variable_db.c).
; When the MCSAT preprocessor rebuilds an if-then-else term of function type into an update term, the MCSAT
; preprocessor shall replace each argument of that update term that is negated, or that is not a variable, a
; constant, an application or an update term, with a variable that the MCSAT preprocessor asserts equal to
; that argument.
; After the pop, c is true and d is (select r j), so (store r j d) is r. Then (select a i) is r, so b is a. Thus
; (ite c b g) is a and the second check-sat is unsat.
(set-logic ALL)
(declare-fun c () Bool)
(declare-fun d () Bool)
(declare-fun i () Int)
(declare-fun j () Int)
(declare-fun a () (Array Int (Array Int Bool)))
(declare-fun b () (Array Int (Array Int Bool)))
(declare-fun g () (Array Int (Array Int Bool)))
(declare-fun r () (Array Int Bool))
(assert (= (store a i (store r j d)) b))
(assert (= (store a i (store r j c)) g))
(push 1)
(assert (not (= a (ite c b g))))
(check-sat)
(pop 1)
(assert (not (= a (ite c b g))))
(assert (= (select a i) (store r j d)))
(assert (= d (select r j)))
(assert c)
(check-sat)
