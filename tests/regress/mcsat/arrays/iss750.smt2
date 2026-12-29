; Requirement:
; The MCSAT solver shall not return sat for a context whose assertions have no
; model.
; k is different from i and from j, so the first assertion gives
; (select a k) = (select b k). The last two assertions give 0 and -1.
(set-logic ALL)
(declare-fun a () (Array (_ BitVec 2) Int))
(declare-fun b () (Array (_ BitVec 2) Real))
(declare-fun i () (_ BitVec 2))
(declare-fun j () (_ BitVec 2))
(declare-fun k () (_ BitVec 2))
(assert (= (store a i 0) (store b j 1)))
(assert (distinct i k))
(assert (distinct j k))
(assert (= (select b k) (- 1)))
(assert (= (select a k) 0))
(check-sat)
