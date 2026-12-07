; Issue #727: MCSAT answered sat.
; While the literal of a one-literal clause is not false and that clause is not stale, when a backjump
; removes the value of that literal, the bool plugin shall make that literal true at the current decision
; level before the next decision.
; If a = b, the store gives true at a. Otherwise the store keeps (select f a), which is true. Both cases
; contradict the first assertion, so the answer is unsat.
(set-logic ALL)
(declare-fun f () (Array Int Bool))
(declare-fun a () Int)
(declare-fun b () Int)
(assert (not (select (store f b true) a)))
(assert (select f a))
(check-sat)
