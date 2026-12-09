; Issue #747: a list given to another Yices option must not change :yices-mcsat-var-order.
(set-logic QF_NRA)
(declare-fun x () Real)
(declare-fun y () Real)
(set-option :yices-mcsat-var-order (x))
(set-option :yices-random-seed (y))
(get-option :yices-mcsat-var-order)
