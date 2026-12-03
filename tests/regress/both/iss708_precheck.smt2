; Issue #708: master returned sat for this unsat problem, with DPLL(T) and
; with MCSAT. Before the search, yices_smt2 evaluates the assertions in a
; default model. In that model, gi and gr are equal at both Bool indices,
; but master compared the two arrays by object and evaluated (= gi gr) as
; false. Thus each assertion was true in the default model, and master
; returned sat with no search.
;
; gi has sort (Array Bool Int) and gr has sort (Array Bool Real). If gi and
; gr are equal at both Bool indices, then gi and gr are equal. Thus the
; problem is unsat.
(set-logic QF_AUFLIRA)
(declare-fun gi () (Array Bool Int))
(declare-fun gr () (Array Bool Real))
(assert (= (select gi true) (select gr true)))
(assert (= (select gi false) (select gr false)))
(assert (not (= gi gr)))
(check-sat)
