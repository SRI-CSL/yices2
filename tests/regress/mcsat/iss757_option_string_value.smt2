; Issue #757: a string or a bit-vector constant as the value of a :yices-* option.
; Before the fix, a debug build stopped on an assertion for each set-option below.
(set-logic QF_NRA)
(declare-fun x () Real)
(set-option :yices-mcsat-var-order (x))
; If the value of a `:yices-*` option in `set-option` is a string or a
; bit-vector constant, then `yices_smt2` shall print an `(error ...)` line for
; that `set-option` command.
; If the value of a `:yices-*` option in `set-option` is a string or a
; bit-vector constant, then `yices_smt2` shall keep the previous value of that
; option.
(set-option :yices-mcsat-var-order "x")
(get-option :yices-mcsat-var-order)
(set-option :yices-mcsat-var-order #x7fffffff)
(get-option :yices-mcsat-var-order)
(set-option :yices-mcsat-var-order #b101)
(get-option :yices-mcsat-var-order)
(set-option :yices-ef-max-iters 5)
(set-option :yices-ef-max-iters "3")
(get-option :yices-ef-max-iters)
(set-option :yices-ef-max-iters #x7fffffff)
(get-option :yices-ef-max-iters)
(set-option :yices-ef-max-iters #b101)
(get-option :yices-ef-max-iters)
