; Requirement:
; If `simplex_try_naive_integer_search` returns false, then
; `simplex_try_naive_integer_search` shall leave the value of every variable as
; it was when it was called.
; A model: x0 = 6, x1 = -1, x2 = 6, x3 = 0, g(-1, 6) = -31, g(6, -1) = -25.
(set-logic QF_UFLIA)
(declare-const x0 Int)
(declare-const x1 Int)
(declare-const x2 Int)
(declare-const x3 Int)
(declare-fun g (Int Int) Int)
(assert (= (g x1 x0) (+ (* (- 5) x0) (- 1))))
(assert (= (+ x2 x3 (* (- 3) x0) x1 (- 4)) (+ x3 (* 5 x2) (* (- 3) x1) (* (- 7) x0) (- 8))))
(assert (= (+ (* (- 6) x3) x1 (* 5 x2) (* (- 5) x0) 9) (+ (* 6 x3) (* (- 5) x1) (* (- 6) x2) (* 5 x0) 9)))
(assert (= (g x0 x1) (+ (* (- 3) x0) (* 5 x3) (- 7))))
(check-sat)
