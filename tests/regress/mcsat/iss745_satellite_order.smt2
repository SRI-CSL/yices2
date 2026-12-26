; Issue #745: the MCSAT satellite of a CDCL(T) context read the variable order only at its creation.
; In incremental mode the context exists before set-option, so the order (y x) had no effect.
(set-logic QF_NRA)
(declare-fun x () Real)
(declare-fun y () Real)
; While a CDCL(T) context has an MCSAT satellite, when `yices_smt2`
; processes `check-sat`, the satellite shall use the current fixed variable
; order of the context.
(set-option :yices-mcsat-var-order (y x))
(assert (> (* x y) 1.0))
(check-sat)
(get-value (x y))
