; Issue #730: wrong sat after push/check-sat/pop/check-sat.
; reset_bvc_dag did not clear the flip bits, so the next compilation
; read stale flip bits for reused node ids.
(set-logic QF_BV)
(declare-fun r () (_ BitVec 4))
(declare-fun j () (_ BitVec 4))
(declare-fun k () (_ BitVec 4))
(assert (= (bvsub k j) r))
(assert (= (bvadd (_ bv1 4) j (bvneg k)) (_ bv0 4)))
(assert (not (= (bvmul (_ bv4 4) r) (_ bv4 4))))
(push 1)
(check-sat)
(pop 1)
(check-sat)
