; Issue #747: a second :yices-mcsat-var-order replaces the first. It used to append to it.
(set-logic QF_NRA)
(declare-fun x () Real)
(declare-fun y () Real)
(set-option :yices-mcsat-var-order (x))
(set-option :yices-mcsat-var-order (y))
(get-option :yices-mcsat-var-order)
(set-option :yices-mcsat-var-order ())
(get-option :yices-mcsat-var-order)
