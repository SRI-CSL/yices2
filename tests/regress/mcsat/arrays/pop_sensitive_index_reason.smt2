; Issue #683: the weak-equality check explains an equality of two arrays at the second check-sat. After
; the pop, their array type is not equality sensitive. Each array reason of the explanation already has a
; variable. The only reason with no variable is the index equality (= v0_2 (f1 v3_0 v0_0)), and the index
; type (_ BitVec 1) is equality sensitive. A debug build stopped when the assert tested the array type.
; The random-decision seed in the options file selects this path. A change to the search can hide it.
; Where the build is a debug build, when the weak-equality check explains an equality with a new equality
; atom whose type is equality sensitive, the weak-equality check shall not stop on the equality-sensitivity
; assert for that atom.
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
