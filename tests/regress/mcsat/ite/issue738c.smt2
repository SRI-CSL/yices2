; Issue #738 with (ite c a b) of type Int. MCSAT gave the right answers before the fix too: each pop removes the
; variable of the term, the next assertion gives the term a new variable, and the ite plugin sends the lemmas again.
; The test covers that path.
; While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
; formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
; Each check-sat after the first pop needs some of these formulas to answer unsat.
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
