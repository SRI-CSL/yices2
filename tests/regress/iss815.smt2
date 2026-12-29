; Requirement:
; While the divisor r1 of `q_divides` is non-zero, if r2/r1 is not an integer,
; then `q_divides` shall return false.
(set-logic QF_LIRA)
(declare-fun b () Int)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun r () Real)
(assert (<= 1 y))
(assert (<= y 2))
(assert (or (= r 1) (= r 4)))
(assert (= (* 15 b) (+ (* 3 x) (* 12 y) (* 5 r) 10)))
(check-sat)
