; The MCSAT equality graph adds (f g 0) through the pair (g, 0), and the
; select (g 0) is also the pair (g, 0). The selects of g and h are 5, but g
; and h can differ, so (f g 0) and (f h 0) can differ: sat.
;
; When yices_smt2 --mcsat checks a satisfiable problem in which an
; application has an argument of an array sort, yices_smt2 shall return sat.
;
; If two applications have heads in different classes or arguments in
; different classes at one position, then the MCSAT equality graph shall
; not merge the two applications by congruence.
(set-logic QF_AUFLIA)
(declare-fun g () (Array Int Int))
(declare-fun h () (Array Int Int))
(declare-fun f ((Array Int Int) Int) Int)
(declare-fun z () Bool)
(assert z)
(assert (= (select g 0) 5))
(assert (= (select h 0) 5))
(assert (not (= (f g 0) (f h 0))))
(check-sat)
