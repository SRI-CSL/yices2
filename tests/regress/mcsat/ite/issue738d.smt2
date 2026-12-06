; Issue #738, with a popped scope that is inconsistent: MCSAT answered sat to the last check-sat.
; While a non-Boolean if-then-else term t = (ite c a b) has an MCSAT variable, the MCSAT solver shall keep the
; formulas (=> c (= t a)), (=> (not c) (= t b)) and (or (= t a) (= t b)) asserted.
; The second assertion of the scope makes the scope inconsistent, so MCSAT does not assert the formulas in the
; scope. After the pop, t keeps its variable, and mcsat_pop asserts the formulas. The last check-sat asserts c, and
; the first formula then makes t equal to a. Thus the answer is unsat.
(set-logic ALL)
(declare-sort U 0)
(declare-fun c () Bool)
(declare-fun p () Bool)
(declare-fun a () U)
(declare-fun b () U)
(push 1)
(assert p)
(assert (and (not p) (not (= a (ite c a b)))))
(check-sat)
(pop 1)
(assert (not (= a (ite c a b))))
(assert c)
(check-sat)
