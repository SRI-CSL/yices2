; Issue #718: the egraph holds five classes of sort
; (Array (_ BitVec 1) (_ BitVec 1)), which has four values. The egraph does
; not merge two classes of function type that get equal values. Thus the
; particle store holds five labeled particles of that sort, and no fresh
; particle of that sort. The answer and the model are correct. A debug build
; checks the count at the end of fun_solver_build_model, and the check must
; not fail on this problem.
;
; When the function solver builds the maps of a model, the function solver
; shall keep the number of particles of each finite type that has a fresh
; particle at or below the number of values of that type.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun G () (Array Int (Array (_ BitVec 1) (_ BitVec 1))))
(declare-fun v () (Array (_ BitVec 1) (_ BitVec 1)))
(assert (= (select G 0) (store v #b0 #b0)))
(assert (= (select G 1) (store v #b0 #b1)))
(assert (= (select G 2) (store v #b1 #b0)))
(assert (= (select G 3) (store v #b1 #b1)))
(assert (= (select G 4) v))
(check-sat)
(get-value ((or (= v (select G 0)) (= v (select G 1))
                (= v (select G 2)) (= v (select G 3)))))
