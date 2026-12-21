; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; In the MCSAT trail, a and b have the same value. The read-over-write check skipped a select on b,
; because b is only an argument of f. The gold model was checked with z3.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun i () (_ BitVec 8))
(declare-fun p () Bool)
(declare-fun a () (Array (_ BitVec 8) Bool))
(declare-fun b () (Array (_ BitVec 8) Bool))
(declare-fun f ((Array (_ BitVec 8) Bool)) (_ BitVec 1))
(define-fun chk_1 () Bool (= (ite p (f b) #b0) (f (store a i true))))
(assert chk_1)
(check-sat)
(get-value (chk_1))
(get-model)
