; Issue 678: define-fun with a finite-field term in its body.
; When yices_smt2 applies a function that define-fun defines with a
; finite-field term in its body, yices_smt2 shall print the check-sat
; answer that it prints for the body written in place of the application.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(define-fun f ((a (_ FiniteField 13)) (b (_ FiniteField 13))) Bool
  (= (ff.add a b) (as ff5 (_ FiniteField 13))))
(define-fun g ((a (_ FiniteField 13)) (b (_ FiniteField 13))) Bool
  (= (ff.mul a b) (as ff4 (_ FiniteField 13))))
(assert (f x (as ff2 (_ FiniteField 13))))
(assert (g x (as ff2 (_ FiniteField 13))))
(check-sat)
