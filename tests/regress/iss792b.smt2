; Requirement:
; If `simplex_try_naive_integer_search` returns false, then
; `simplex_try_naive_integer_search` shall leave the value of every variable as
; it was when it was called.
; A model: x2 = x0 = 1, x3 = 2, f(2) = 1.
(set-logic QF_UFLIA)
(declare-const x0 Int)
(declare-const x2 Int)
(declare-const x3 Int)
(declare-fun f (Int) Int)
(assert (= (* 3 x3) (+ (* 5 x2) 1)))
(assert (= x2 x0))
(assert (= x0 (f x3)))
(check-sat)
