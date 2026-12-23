; The bool plugin attached a new clause whose literals were all false, and it propagated a false literal of
; that clause. A debug build stops at the assert in bool_plugin_propagate_literal.
; If every literal of a new clause is false when the bool plugin adds that clause, then the bool plugin shall
; not assign a value to a literal of that clause during the addition of that clause.
; Only the random decisions of the options file reach this case: seed 53 with frequency 1.0.
(set-logic ALL)
(declare-sort U 0)
(declare-fun v0_0 () (_ BitVec 2))
(declare-fun v0_1 () (_ BitVec 2))
(declare-fun v0_2 () (_ BitVec 2))
(declare-fun v1_0 () Bool)
(declare-fun v1_1 () Bool)
(declare-fun v3_0 () U)
(declare-fun v3_2 () U)
(declare-fun v4_0 () (Array (_ BitVec 2) U))
(declare-fun v4_1 () (Array (_ BitVec 2) U))
(declare-fun v4_2 () (Array (_ BitVec 2) U))
(declare-fun v5_1 () (Array (_ BitVec 2) (Array (_ BitVec 2) U)))
(declare-fun v5_2 () (Array (_ BitVec 2) (Array (_ BitVec 2) U)))
(declare-fun v6_1 () (Array (_ BitVec 2) Bool))
(assert (distinct (store v6_1 v0_0 v1_0) (store (store v6_1 v0_2 v1_1) (ite v1_1 v0_0 v0_1) (= v6_1 v6_1))))
(assert (and v1_1 (select v6_1 (_ bv2 2))))
(assert (distinct (store (select v5_1 v0_2) (_ bv3 2) v3_2) (ite (and v1_0 v1_1) (store v4_0 (_ bv3 2) v3_0) v4_1)))
(assert (distinct (store v4_2 v0_1 v3_2) (store (select v5_2 v0_2) (_ bv2 2) v3_2)))
(check-sat)
