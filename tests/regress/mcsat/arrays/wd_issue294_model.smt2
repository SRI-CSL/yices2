; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; The gold model was checked with z3.
(set-option :produce-models true)
(set-logic QF_ALIA)
(declare-fun x0 () (Array Bool Bool))
(declare-const v16 Bool)
(declare-const A1 (Array Bool Bool))
(declare-const A2 (Array Bool Bool))
(declare-const A3 (Array (Array Bool Bool) Bool))

(define-fun chk_0 () Bool (= (select (store (store A1 false false) true true) v16) true))
(assert chk_0)
(define-fun chk_1 () Bool (= (select (store (store A3 A2 (select A1 true)) x0 true) (store (store A1 false false) true true)) true))
(assert chk_1)
(define-fun chk_2 () Bool (select A3 (store A1 v16 false)))
(assert chk_2)
(check-sat)
(get-model)
