; Issue #750, extensionality: the stores are equal and write the same index,
; and a and b agree at that index, so a = b.
(set-logic ALL)
(declare-fun a () (Array (_ BitVec 2) Int))
(declare-fun b () (Array (_ BitVec 2) Real))
(declare-fun i () (_ BitVec 2))
(declare-fun j () (_ BitVec 2))
(assert (= (store a i 0) (store b j 0.0)))
(assert (= i j))
(assert (= (select a i) 1))
(assert (= (select b j) 1.0))
(assert (not (= a b)))
(check-sat)
