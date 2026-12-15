; Issue 773: the finite field changes from 7 to 13 at scope level 3, then
; back to 7 after the last pop. Each get-value constraint has one solution:
; (x + 8)^2 = 0 gives x = 5 modulo 13, and (y + 4)^2 = 0 gives y = 3 modulo 7.
; While the FF plugin has a finite field and no MCSAT variable of that
; finite field exists, when the FF plugin receives a term over another
; finite field, the FF plugin shall solve the constraints of that term in
; the finite field of that term.
(set-option :produce-models true)
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(declare-fun y () (_ FiniteField 7))
(push 1)
(assert (= (ff.mul y y) y))
(check-sat)
(pop 1)
(push 1)
(push 1)
(push 1)
(assert (= (ff.mul (ff.add x (as ff8 (_ FiniteField 13))) (ff.add x (as ff8 (_ FiniteField 13)))) (as ff0 (_ FiniteField 13))))
(check-sat)
(get-value (x))
(push 1)
(assert (= (ff.mul x x) (as ff2 (_ FiniteField 13))))
(check-sat)
(pop 1)
(check-sat)
(pop 3)
(assert (= (ff.mul (ff.add y (as ff4 (_ FiniteField 7))) (ff.add y (as ff4 (_ FiniteField 7)))) (as ff0 (_ FiniteField 7))))
(check-sat)
(get-value (y))
