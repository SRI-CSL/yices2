; Issue 678: define-fun with a finite-field term in its body.
; When yices_smt2 applies a function that define-fun defines with a
; finite-field term in its body, yices_smt2 shall print the check-sat
; answer that it prints for the body written in place of the application.
; The first argument is the zero of the field.
(set-logic QF_FFA)
(declare-fun x () (_ FiniteField 13))
(define-fun h ((a (_ FiniteField 13)) (b (_ FiniteField 13))) Bool
  (= (ff.mul a b) a))
(assert (h (as ff0 (_ FiniteField 13)) x))
(check-sat)
