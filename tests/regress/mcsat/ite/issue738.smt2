; Issue #738: MCSAT answered sat to the last three check-sats. A pop removed the lemmas of (ite c a b), but the UF
; plugin kept the variable of the term, so the ite plugin did not send the lemmas again.
; While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
; formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
; Each check-sat after the first pop needs some of these formulas to answer unsat.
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
