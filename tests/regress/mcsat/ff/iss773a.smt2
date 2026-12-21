; Issue 773: a pop removes the only scope that uses the first finite field.
; While the FF plugin has a finite field and no MCSAT variable of that
; finite field exists, when the FF plugin receives a term over another
; finite field, the FF plugin shall solve the constraints of that term in
; the finite field of that term.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(declare-fun y () (_ FiniteField 7))
(push 1)
(assert (= (ff.mul y y) y))
(check-sat)
(pop 1)
(assert (= (ff.mul x x) x))
(check-sat)
