; Issue #730, no push/pop needed: a satisfiable block over fresh variables
; is compiled by the first check-sat, then the unsatisfiable block over
; r, j, k is added and must be reported unsat by the second check-sat.
(set-logic QF_BV)
(declare-fun a () (_ BitVec 4))
(declare-fun b () (_ BitVec 4))
(declare-fun c () (_ BitVec 4))
(declare-fun r () (_ BitVec 4))
(declare-fun j () (_ BitVec 4))
(declare-fun k () (_ BitVec 4))
(assert (= (bvsub c b) a))
(assert (= (bvadd (_ bv1 4) b (bvneg c)) (_ bv0 4)))
(assert (not (= (bvmul (_ bv4 4) a) (_ bv8 4))))
(check-sat)
(assert (= (bvsub k j) r))
(assert (= (bvadd (_ bv1 4) j (bvneg k)) (_ bv0 4)))
(assert (not (= (bvmul (_ bv4 4) r) (_ bv4 4))))
(check-sat)
