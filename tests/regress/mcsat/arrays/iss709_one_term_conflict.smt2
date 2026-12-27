; When the read-over-write check of the MCSAT array solver finds a conflict that has one term, the read-over-write check shall report that conflict to its caller.
; When the MCSAT solver returns sat, `yices_smt2` shall print, for `get-model`, a model under which each assertion of the context is true.
; The read-over-write check builds the conflict (not (= (select a #b00) (select (store a #b01 #b1) #b00))).
; The indices #b00 and #b01 are different constants, so the conflict has no index disequality.
; The debug build stopped on an assert that a conflict has two terms or more. The gold model was checked with z3.
(set-option :produce-models true)
(set-logic QF_ABV)
(declare-fun a () (Array (_ BitVec 2) (_ BitVec 1)))
(declare-fun b () (Array (_ BitVec 2) (_ BitVec 1)))
(declare-fun p () Bool)
(declare-fun c () (Array (_ BitVec 2) (_ BitVec 1)))
(assert (= (select a #b00) #b1))
(assert (= (select a #b01) #b1))
(assert (= (store (store a #b01 #b1) #b00 #b0) (ite p b c)))
(check-sat)
(get-model)
