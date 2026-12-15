; Issue 773: after a pop, a base-level assertion still uses the first finite field.
; While an MCSAT variable of the finite field of the FF plugin exists, if
; the FF plugin receives a term over another finite field, then the FF
; plugin shall raise the MCSAT unsupported-theory exception.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(declare-fun y () (_ FiniteField 7))
(assert (= (ff.mul y y) y))
(push 1)
(assert (= (ff.mul y y y) y))
(check-sat)
(pop 1)
(assert (= (ff.mul x x) x))
(check-sat)
