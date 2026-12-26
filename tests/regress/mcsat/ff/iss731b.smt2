; Issue 731: the first finite-field term comes inside a scope.
; While an MCSAT context has no finite-field term, when the context
; pushes a scope, the FF plugin shall record that scope.
; When an MCSAT context pops a scope, the FF plugin shall remove the
; finite-field variables and constraints that it added in that scope.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(push 1)
(assert (= (ff.mul x x) x))
(check-sat)
(pop 1)
(check-sat)
(push 1)
(assert (= (ff.add x x) (as ff2 (_ FiniteField 13))))
(check-sat)
(pop 1)
(check-sat)
