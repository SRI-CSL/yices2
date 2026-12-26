; Issue #707: the pop keeps the MCSAT variables of a0 and a1. After the pop, the preprocessor eliminates a0 with
; the equality (= a0 a1), but the search still decides the stale variable of a0. The model builder kept that
; stale value and did not use the substitution, so (= a0 a1) was false in the model.
; When MCSAT builds a model, the preprocessor shall set the value of each term that it eliminated by solving an
; equality to the value that the replacing term has in that model.
(set-option :produce-models true)
(set-logic QF_UF)
(declare-sort E 0)
(declare-fun a0 () E)
(declare-fun a1 () E)
(push 1)
(assert (not (= a0 a1)))
(pop 1)
(assert (= a0 a1))
(check-sat)
(get-value ((= a0 a1)))
; The same case with a push before the equality.
(declare-fun b0 () E)
(declare-fun b1 () E)
(push 1)
(assert (not (= b0 b1)))
(pop 1)
(push 1)
(assert (= b0 b1))
(check-sat)
(get-value ((= b0 b1)))
(pop 1)
