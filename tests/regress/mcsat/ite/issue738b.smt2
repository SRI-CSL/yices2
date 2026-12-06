; Issue #738, the same input with an if-then-else term of an uninterpreted sort: MCSAT answered sat to the last
; three check-sats.
; While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
; formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
; After the first pop, each check-sat needs some of these formulas to answer unsat:
; - The second check-sat asserts c. The first formula makes t equal to a.
; - The third check-sat asserts (not c). The second formula makes t equal to b.
; - The last check-sat makes t different from a and from b. The third formula, or the first two together, make t
;   equal to a or to b.
(set-logic ALL)
(declare-sort U 0)
(declare-fun c () Bool)
(declare-fun a () U)
(declare-fun b () U)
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
