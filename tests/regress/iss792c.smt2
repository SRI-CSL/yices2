; Requirement:
; If `simplex_try_naive_integer_search` returns false, then
; `simplex_try_naive_integer_search` shall leave the value of every variable as
; it was when it was called.
; A model: x0 = 0, x1 = -14, x2 = 6, x3 = 0, f(0) = -14.
(set-logic QF_UFLIA)
(declare-const x0 Int)
(declare-const x1 Int)
(declare-const x2 Int)
(declare-const x3 Int)
(declare-fun f (Int) Int)
(assert (= (+ (* (- 2) x1) (* (- 7) x0) (* 2 x3) 3) (+ (* 2 x3) (* (- 2) x1) (* 2 x2) (- 9))))
(assert (= (+ (* (- 2) x2) (- 6)) (+ (* 6 x3) x1 (- 4))))
(assert (= x1 (f x3)))
(check-sat)
