; Issue #683: a debug build stopped on the assert "WEQ generated equality on non-sensitive type" at the
; second check-sat. After the pop, the array type of v4_2 is not equality sensitive. The UF plugin gave
; v4_2 and (store v4_2 v0_1 v1_1) the same function id from the value cache of each term. The
; weak-equality check then explained an equality of the two terms with a new atom of that type.
; The random-decision seed in the options file selects this path. A change to the search can hide it.
; When the UF plugin decides the value of a function term t whose type is not equality sensitive, the UF
; plugin shall assign to t a function id such that, for each other term z in the equality-graph class
; that holds that id before the assignment, the equality (= t z) is the true term or has an MCSAT
; variable.
(set-logic ALL)
(declare-fun v0_0 () (_ BitVec 1))
(declare-fun v0_1 () (_ BitVec 1))
(declare-fun v0_2 () (_ BitVec 1))
(declare-fun v1_0 () Bool)
(declare-fun v1_1 () Bool)
(declare-fun v2_2 () Int)
(declare-fun v3_0 () (Array (_ BitVec 1) Int))
(declare-fun v3_1 () (Array (_ BitVec 1) Int))
(declare-fun v3_2 () (Array (_ BitVec 1) Int))
(declare-fun v4_0 () (Array (_ BitVec 1) Bool))
(declare-fun v4_1 () (Array (_ BitVec 1) Bool))
(declare-fun v4_2 () (Array (_ BitVec 1) Bool))
(declare-fun f0 ((_ BitVec 1) (Array (_ BitVec 1) Int)) Bool)
(declare-fun f1 ((Array (_ BitVec 1) Int) (_ BitVec 1)) (_ BitVec 1))
(declare-fun f2 ((_ BitVec 1) (_ BitVec 1)) (_ BitVec 1))
(assert (select (store v4_2 v0_1 v1_1) (f2 v0_0 v0_0)))
(push 1)
(assert (distinct (store v4_1 (_ bv1 1) v1_0) (store (store v4_2 v0_2 v1_0) (f1 v3_0 v0_0) (= v1_0 true))))
(assert (and (f0 (f2 v0_1 v0_1) (store v3_2 v0_1 v2_2)) (select (store v4_0 v0_2 v1_1) (f1 v3_1 v0_0))))
(check-sat)
(pop 1)
(assert v1_0)
(check-sat)
