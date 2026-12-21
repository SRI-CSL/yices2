; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; In the MCSAT trail, v2_0 and v2_4 have the same value, and f2 gives v2_4 and the store the same value.
; The read-over-write check skipped a select on v2_4, because v2_4 is only an argument of f2.
; The gold model was checked with z3.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun v1_0 () Bool)
(declare-fun v1_1 () Bool)
(declare-fun v2_0 () (Array Bool Bool))
(declare-fun v2_4 () (Array Bool Bool))
(declare-fun f2 ((Array Bool Bool)) (_ BitVec 1))
(define-fun chk_1 () Bool (= (ite v1_1 (f2 v2_4) #b1) (f2 (store v2_0 v1_0 true))))
(assert chk_1)
(check-sat)
(get-value (chk_1))
(get-model)
