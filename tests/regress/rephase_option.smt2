; When an SMT-LIB 2 script sets `:yices-rephase-interval` to an integer from 0 to 2147483647, yices_smt2 shall set the current value of `rephase-interval` to that integer.
; When an SMT-LIB 2 script runs `(get-option :yices-rephase-interval)`, yices_smt2 shall print the current value of `rephase-interval` as a decimal integer on its own line.
; If an SMT-LIB 2 script sets `:yices-rephase-interval` to a value that is not an integer from 0 to 2147483647, then yices_smt2 shall print an `(error ...)` response.
; If an SMT-LIB 2 script sets `:yices-rephase-interval` to a value that is not an integer from 0 to 2147483647, then yices_smt2 shall keep the previous value of `rephase-interval`.
(set-logic QF_BV)
(get-option :yices-rephase-interval)
(set-option :yices-rephase-interval 0)
(get-option :yices-rephase-interval)
(set-option :yices-rephase-interval 7)
(get-option :yices-rephase-interval)
(set-option :yices-rephase-interval -1)
(get-option :yices-rephase-interval)
(set-option :yices-rephase-interval abc)
(get-option :yices-rephase-interval)
(declare-const x (_ BitVec 8))
(assert (= (bvadd x #x01) #x05))
(check-sat)
