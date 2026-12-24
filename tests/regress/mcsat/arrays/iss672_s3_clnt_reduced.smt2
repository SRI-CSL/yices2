; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; A reduced form of mcsat/s3_clnt.blast.01_false-unreach-call.i.cil.c_0.smt2. Master printed a model that broke the first assertion.
; The gold model was checked with z3.
(set-option :produce-models true)
(set-logic QF_ALIA)
(declare-fun i () Int)
(declare-fun j () Int)
(declare-fun a () (Array Int (Array Int Int)))
(declare-fun b () (Array Int (Array Int Int)))
(declare-fun c () (Array Int (Array Int Int)))
(declare-fun d () (Array Int (Array Int Int)))
(assert (= d (store b j (store (select b j) i (select (select d j) i)))))
(assert (= c (store a j (store (select a j) i 4384))))
(check-sat)
(get-model)
