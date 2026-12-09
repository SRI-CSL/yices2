; Issue #747, without --incremental: the context does not exist yet when the option is set.
(set-logic QF_NRA)
(declare-fun x () Real)
(declare-fun y () Real)
(set-option :yices-mcsat-var-order (x))
(set-option :yices-mcsat-var-order (y))
(get-option :yices-mcsat-var-order)
