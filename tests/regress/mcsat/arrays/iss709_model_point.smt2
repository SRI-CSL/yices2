; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; In the MCSAT trail, v7_0 and v7_1 have the same value. The model builder skipped (select v7_0 #b01) when it
; made the value of (store v7_1 #b11 v1_0), and the first assertion was false. The gold model was checked with z3.
(set-option :produce-models true)
(set-logic ALL)
(declare-sort U 0)
(declare-fun v1_0 () Bool)
(declare-fun v6_0 () (Array (_ BitVec 2) Real))
(declare-fun v7_0 () (Array (_ BitVec 2) Bool))
(declare-fun v7_1 () (Array (_ BitVec 2) Bool))
(declare-fun f0 ((Array (_ BitVec 2) Real) (Array (_ BitVec 2) Bool)) U)
(assert (= (f0 v6_0 (store v7_1 #b11 v1_0)) (f0 v6_0 v7_0)))
(assert v1_0)
(assert (select v7_0 #b01))
(check-sat)
(get-model)
