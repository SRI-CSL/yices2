; Issue #738: MCSAT answered sat to the last three check-sats. The UF plugin keeps (ite c a b) and its variable
; alive across a pop. The pop removed the lemmas that the ite plugin sent for that term, and nothing sent them again.
; While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
; formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
; After the first pop, each check-sat needs some of these formulas to answer unsat:
; - The second check-sat asserts c. The first formula makes t equal to a.
; - The third check-sat asserts (not c). The second formula makes t equal to b.
; - The last check-sat makes t different from a and from b. The third formula, or the first two together, make t
;   equal to a or to b.
(set-logic ALL)
(declare-fun c () Bool)
(declare-fun a () (Array Int Int))
(declare-fun b () (Array Int Int))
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
