; Issue #727: MCSAT answered sat.
; While the literal of a one-literal clause is not false and that clause is not stale, when a backjump
; removes the value of that literal, the bool plugin shall make that literal true at the current decision
; level before the next decision.
; p is true, so at index true the left array is false and the right array is true: unsat.
(set-logic QF_AX)
(declare-fun p () Bool)
(declare-fun a () (Array Bool Bool))
(declare-fun b () (Array Bool Bool))
(assert (= (store (store a p false) false true) (store b p true)))
(assert p)
(check-sat)
