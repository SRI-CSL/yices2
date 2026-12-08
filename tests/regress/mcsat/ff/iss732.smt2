; Issue 732: an equality between a finite-field term and a Boolean term
; must report a type error. It used to crash.
(set-logic QF_FFA)
(declare-fun f0 () (_ FiniteField 13))
(assert (= f0 true))
