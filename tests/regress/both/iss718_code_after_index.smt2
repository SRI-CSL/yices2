; Issue #718: on this problem, the function solver of master made more
; particles of sort (_ BitVec 1) than the sort has values. The printed answer
; does not change. A debug build checks the count at the end of
; fun_solver_build_model. This check fails on this problem when
; fun_solver_build_model does not call fun_solver_make_first_particles.
;
; When the function solver builds the maps of a model, the function solver
; shall keep the number of particles of each finite type that has a fresh
; particle at or below the number of values of that type.
;
; To make the maps of v13 and v14 differ, the function solver made a fresh
; (_ BitVec 1) index. Then the function solver made two more (_ BitVec 1)
; particles for the default values of the arrays of sort
; (Array Int (_ BitVec 1)), with no check of the count.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun v13 () (Array (_ BitVec 1) Bool))
(declare-fun v14 () (Array (_ BitVec 1) Bool))
(declare-fun v6 () Int)
(declare-fun v9 () Int)
(declare-fun v3 () (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 1))))
(declare-fun v11 () (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 1))))
(declare-fun v7 () (Array Int (_ BitVec 1)))
(declare-fun v8 () (Array Int (_ BitVec 1)))
(declare-fun v10 () (Array (Array (_ BitVec 2) (Array (_ BitVec 2) (_ BitVec 1))) (Array Int (_ BitVec 1))))
(assert (= (select v10 v3) (select v10 v11)))
(assert (= 2 (ite true (ite (= v13 v14) v6 v9) v6)))
(assert (= (ite (= v8 v7) 0 v6) v9))
(check-sat)
(get-value ((= (select v10 v3) (select v10 v11))))
