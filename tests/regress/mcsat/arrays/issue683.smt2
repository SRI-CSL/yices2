; Issue #683: a debug build stopped on the assert "WEQ generated equality on non-sensitive type" at the
; second check-sat. The atom (= mp (store m c (store (select m c) co 0))) came from the popped scope and
; still had a variable. After the pop, its array type is not equality sensitive.
; Where the build is a debug build, when the weak-equality check explains an equality with an equality atom
; that already has a variable, the weak-equality check shall not stop on the equality-sensitivity assert for
; that atom.
(set-logic QF_ALIA)
(declare-fun m () (Array Int (Array Int Int)))
(declare-fun mp () (Array Int (Array Int Int)))
(declare-fun valid () (Array Int Int))
(declare-fun len () (Array Int Int))
(declare-fun x () Int) (declare-fun xo () Int) (declare-fun y () Int)
(declare-fun yo () Int) (declare-fun c () Int) (declare-fun co () Int)
(push 1)
(assert (and (<= (+ 4 co) (select len c)) (not (= (select valid c) 0))
             (= mp (store m c (store (select m c) co 0)))))
(assert (not (= (select (select mp y) yo) (select (select mp x) xo))))
(check-sat)
(pop 1)
(push 1)
(assert (not (<= 1 (select (select m y) yo))))
(check-sat)
(pop 1)
