; Issue #719: an equality between stores on (Array Int Int) and (Array Int Real)
; used to fail an assertion in debug builds.
(set-logic ALL)
(declare-fun a () (Array Int Int))
(declare-fun r () (Array Int Real))
(assert (= (store a 0 1) (store r 0 1.5)))
(check-sat)
