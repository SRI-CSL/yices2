; Issue #750: k differs from i and from j, so the store equality gives
; (select a k) = (select b k), but (select a k) = 0 and (select b k) = -1.
; The MCSAT array checks skipped the pair (select a k), (select b k) because
; one has type int and the other has type real, and MCSAT answered sat.
(set-logic ALL)
(declare-fun a () (Array (_ BitVec 2) Int))
(declare-fun b () (Array (_ BitVec 2) Real))
(declare-fun i () (_ BitVec 2))
(declare-fun j () (_ BitVec 2))
(declare-fun k () (_ BitVec 2))
(assert (= (store a i 0) (store b j 1.0)))
(assert (not (= i k)))
(assert (not (= j k)))
(assert (= (select b k) (- 1.0)))
(assert (= (select a k) 0))
(check-sat)
