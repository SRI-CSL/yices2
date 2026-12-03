; The MCSAT equality graph adds (f g true) through the pair (g, true), and
; the select (g true) is also the pair (g, true). The selects of g and h
; are false, but g and h can differ, so (f g true) and (f h true) can
; differ: sat.
;
; When yices_smt2 --mcsat checks a satisfiable problem in which an
; application has an argument of an array sort, yices_smt2 shall return sat.
;
; If two applications have heads in different classes or arguments in
; different classes at one position, then the MCSAT equality graph shall
; not merge the two applications by congruence.
(set-logic QF_AUF)
(declare-fun g () (Array Bool Bool))
(declare-fun h () (Array Bool Bool))
(declare-fun f ((Array Bool Bool) Bool) Bool)
(declare-fun z () Bool)
(assert z)
(assert (not (select g true)))
(assert (not (select h true)))
(assert (not (= (f g true) (f h true))))
(check-sat)
