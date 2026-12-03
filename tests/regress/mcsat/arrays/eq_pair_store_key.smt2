; The MCSAT equality graph adds (store k i v) as the application of k to
; i and v, through the pair (i, v). The index i is an array, and the
; select (i true) is also the pair (i, true). The two selects are false,
; but the two keys can differ, so the two stores can differ: sat.
;
; When yices_smt2 --mcsat checks a satisfiable problem in which an
; application has an argument of an array sort, yices_smt2 shall return sat.
;
; If two applications have heads in different classes or arguments in
; different classes at one position, then the MCSAT equality graph shall
; not merge the two applications by congruence.
;
; When the MCSAT equality graph explains an equality between two terms that
; it merged, the equality graph shall return a chain of edges from the first
; term to the second term.
(set-logic QF_AX)
(declare-fun a () (Array Bool Bool))
(declare-fun b () (Array Bool Bool))
(declare-fun k () (Array (Array Bool Bool) Bool))
(declare-fun z () Bool)
(assert z)
(assert (not (= (store k (store a true false) true) (store k (store b true false) true))))
(check-sat)
