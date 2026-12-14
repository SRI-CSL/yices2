; While an MCSAT context has the status sat from an MCSAT check with assumptions,
; the `get-model` command of `yices_smt2` shall print a model that gives true to
; each assertion and to each assumption.
(set-option :produce-unsat-cores true)
(set-option :produce-models true)
(set-logic QF_NRA)
(declare-const x Real)
(declare-const p Bool)
(assert (=> p (> x 0)))
(assert (! p :named a))
(check-sat)
(get-model)
