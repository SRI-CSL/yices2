; When the MCSAT solver returns sat, the model shall give different values to two array terms that an asserted disequality or a false equality atom in the MCSAT trail separates.
; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
(set-option :produce-models true)
(set-logic QF_ALIA)
(declare-fun a () (Array Int Bool))
(declare-fun b () (Array Int Bool))
(declare-fun j () Int)
(define-fun chk_0 () Bool (= b (store a j true)))
(assert chk_0)
(define-fun chk_1 () Bool (not (= a b)))
(assert chk_1)
(check-sat)
(get-model)
(get-value (chk_0 chk_1))
