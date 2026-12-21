; Issue 678: define-fun with a finite-field term in its body.
; When yices_smt2 applies a function that define-fun defines with a
; finite-field term in its body, yices_smt2 shall print the check-sat
; answer that it prints for the body written in place of the application.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(declare-fun y () (_ FiniteField 13))
(define-fun f ((a (_ FiniteField 13)) (b (_ FiniteField 13))) Bool
  (and (= (ff.add a b) (as ff5 (_ FiniteField 13)))
       (= (ff.mul a b) (as ff6 (_ FiniteField 13)))
       (not (= a (as ff0 (_ FiniteField 13))))))
(assert (f x y))
(assert (= x (as ff0 (_ FiniteField 13))))
(check-sat)
