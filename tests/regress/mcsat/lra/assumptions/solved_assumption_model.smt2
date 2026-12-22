; The preprocessor eliminates a with the equality (= a d). The model assumption for a gives a an MCSAT
; variable, so MCSAT asserts (= a d) again and copies the assumed value of a into the model.
; When MCSAT builds a model, the preprocessor shall set the value of each term that it eliminated by solving an
; equality to the value that the replacing term has in that model.
(set-option :produce-models true)
(set-logic QF_LRA)
(declare-fun a () Real)
(declare-fun d () Real)
(assert (= a d))
(assert (< d 10))
(check-sat-assuming-model (a) (3))
(get-value (a d))
