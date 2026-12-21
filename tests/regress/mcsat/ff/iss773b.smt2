; Issue 773: the finite field changes from 7 to 13 in a new scope, then
; back to 7 after the last pop. 2 is a square modulo 7 but not modulo 13, so
; the second check is unsat and the third check is sat. Each assertion is not
; linear, because the MCSAT preprocessor solves a linear equality before the
; FF plugin gets it.
; While the FF plugin has a finite field and no MCSAT variable of that
; finite field exists, when the FF plugin receives a term over another
; finite field, the FF plugin shall solve the constraints of that term in
; the finite field of that term.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(declare-fun y () (_ FiniteField 7))
(push 1)
(push 1)
(assert (= (ff.mul y y) y))
(check-sat)
(pop 2)
(push 1)
(assert (= (ff.mul x x) (as ff2 (_ FiniteField 13))))
(check-sat)
(pop 1)
(assert (= (ff.mul y y) (as ff2 (_ FiniteField 7))))
(check-sat)
