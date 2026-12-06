; Issue #738, the same input with an if-then-else term of type Int. Before the fix, MCSAT also gave the right
; answers here: each pop removes the variable of (ite c a b), the next assertion gives the term a new variable, and
; the ite plugin then sends its lemmas again. This test guards that path.
; While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
; formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
; After the first pop, each check-sat needs some of these formulas to answer unsat:
; - The second check-sat asserts c. The first formula makes t equal to a.
; - The third check-sat asserts (not c). The second formula makes t equal to b.
; - The last check-sat makes t different from a and from b. The third formula, or the first two together, make t
;   equal to a or to b.
(set-logic ALL)
(declare-fun c () Bool)
(declare-fun a () Int)
(declare-fun b () Int)
(push 1)
(assert (not (= a (ite c a b))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= a (ite c a b))))
(assert c)
(check-sat)
(pop 1)
(push 1)
(assert (not (= b (ite c a b))))
(assert (not c))
(check-sat)
(pop 1)
(assert (not (= a (ite c a b))))
(assert (not (= b (ite c a b))))
(check-sat)
