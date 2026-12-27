; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; In the MCSAT trail, a and b have the same value. The read-over-write check skipped a select on b,
; because b is only an argument of f. The gold model was checked with z3.
; The options file adds --incremental. Without that option, the pre-check of yices_smt2 finds that the
; default model satisfies the assertion, and the MCSAT solver does not run.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun i () (_ BitVec 8))
(declare-fun p () Bool)
(declare-fun a () (Array (_ BitVec 8) Bool))
(declare-fun b () (Array (_ BitVec 8) Bool))
(declare-fun f ((Array (_ BitVec 8) Bool)) (_ BitVec 1))
(assert (= (ite p (f b) #b0) (f (store a i true))))
(check-sat)
(get-model)
