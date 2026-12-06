; Arrays of Int and Real subtypes inside an array: gi has sort (Array Int
; Int) and gr has sort (Array Int Real). The yices frontend accepts gi
; where it expects an (Array Int Real) term. If gi and gr are equal, then
; the two stores are equal. Thus the problem is unsat.
;
; When yices2 master returns a correct sat or unsat answer on a problem with a
; set of options, yices_smt2 shall return the same answer with the same
; options.
(set-logic QF_AUFLIRA)
(declare-fun gi () (Array Int Int))
(declare-fun gr () (Array Int Real))
(declare-fun C () (Array Int (Array Int Real)))
(assert (= gi gr))
(assert (not (= (store C 0 gi) (store C 0 gr))))
(check-sat)
