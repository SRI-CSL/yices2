; Issue 732: same as iss732, with an ite whose branches are a finite-field
; term and a Boolean term.
(set-logic QF_FFA)
(declare-fun f0 () (_ FiniteField 13))
(assert (= f0 (ite true f0 false)))
