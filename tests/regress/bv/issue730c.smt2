; Issue #730, 70-bit version: bit-vectors wider than 64 bits go through a
; different path of the bvpoly compiler (bvc_dag_poly instead of
; bvc_dag_poly64), with the same stale flip bits.
(set-logic QF_BV)
(declare-fun r () (_ BitVec 70))
(declare-fun j () (_ BitVec 70))
(declare-fun k () (_ BitVec 70))
(assert (= (bvsub k j) r))
(assert (= (bvadd (_ bv1 70) j (bvneg k)) (_ bv0 70)))
(assert (not (= (bvmul (_ bv4 70) r) (_ bv4 70))))
(push 1)
(check-sat)
(pop 1)
(check-sat)
