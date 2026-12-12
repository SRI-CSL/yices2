; Issue #759: a command between (check-sat-assuming ...) and
; (get-unsat-assumptions) wrote its string over the name of an assumption.
; The echo and the get-info commands put a string on the term stack.
;
; While the result of the last (check-sat-assuming ...) is unsat, when the
; SMT2 front end runs (get-unsat-assumptions), the SMT2 front end shall print
; each assumption of the unsat subset in the form that the
; (check-sat-assuming ...) command gave for it.
(set-option :produce-unsat-assumptions true)
(set-logic QF_LIRA)
(declare-const p Bool)
(declare-const q Bool)
(declare-const t Bool)
(assert (=> p q))
(check-sat-assuming (p (not q) t))
(echo "MARK1")
(get-unsat-assumptions)
(check-sat-assuming (p (not q) t))
(get-info :name)
(get-unsat-assumptions)
