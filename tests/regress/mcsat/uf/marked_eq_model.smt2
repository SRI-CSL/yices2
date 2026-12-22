; The preprocessor marks the equality (= x (g x)) for solving, but it cannot eliminate x, because x also occurs
; in (g x). The equality stays an atom, and MCSAT gives x a value that is more than 1. If the model lost that
; value, x would get the default value 0.
; When MCSAT builds a model, the preprocessor shall not change the value of any term that it did not eliminate.
(set-option :produce-models true)
(set-logic QF_UFLRA)
(declare-fun x () Real)
(declare-fun g (Real) Real)
(assert (= x (g x)))
(assert (> x 1.0))
(check-sat)
(get-value ((= x (g x)) (> x 1.0)))
