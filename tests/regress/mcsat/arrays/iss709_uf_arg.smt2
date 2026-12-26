; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; In the MCSAT trail, v2_0 and v2_4 have the same value. The read-over-write check skipped a select on v2_4,
; because v2_4 is only an argument of f2. The gold model was checked with z3.
; The options file adds --incremental. Without that option, the pre-check of yices_smt2 finds that the
; default model satisfies the assertion, and the MCSAT solver does not run.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun v1_0 () Bool)
(declare-fun v1_1 () Bool)
(declare-fun v2_0 () (Array Bool Bool))
(declare-fun v2_4 () (Array Bool Bool))
(declare-fun f2 ((Array Bool Bool)) (_ BitVec 1))
(assert (= (ite v1_1 (f2 v2_4) #b0) (f2 (store v2_0 v1_0 true))))
(check-sat)
(get-model)
