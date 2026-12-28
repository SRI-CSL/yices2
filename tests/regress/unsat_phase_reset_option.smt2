; When an SMT-LIB 2 script sets `:yices-unsat-phase-reset` to `true` or `false`, yices_smt2 shall set the current value of `unsat-phase-reset` to that value.
; When an SMT-LIB 2 script runs `(get-option :yices-unsat-phase-reset)`, yices_smt2 shall print the current value of `unsat-phase-reset` as `true` or `false` on its own line.
; If an SMT-LIB 2 script sets `:yices-unsat-phase-reset` to a value other than `true` or `false`, then yices_smt2 shall print an `(error ...)` response.
; If an SMT-LIB 2 script sets `:yices-unsat-phase-reset` to a value other than `true` or `false`, then yices_smt2 shall keep the previous value of `unsat-phase-reset`.
(set-logic QF_BV)
(get-option :yices-unsat-phase-reset)
(set-option :yices-unsat-phase-reset false)
(get-option :yices-unsat-phase-reset)
(set-option :yices-unsat-phase-reset 1)
(get-option :yices-unsat-phase-reset)
(set-option :yices-unsat-phase-reset abc)
(get-option :yices-unsat-phase-reset)
(set-option :yices-unsat-phase-reset true)
(get-option :yices-unsat-phase-reset)
(declare-const x (_ BitVec 8))
(assert (= (bvadd x #x01) #x05))
(check-sat)
