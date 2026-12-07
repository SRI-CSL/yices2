; Issue #743: when :global-declarations is true, (reset-assertions) keeps every term.
; After the reset, (get-option :yices-mcsat-var-order) prints the same order as before.
(set-option :global-declarations true)
(set-logic QF_NRA)
(declare-fun x () Real)
(declare-fun y () Real)
(set-option :yices-mcsat-var-order (x y))
(reset-assertions)
; While `:global-declarations` is true, when the SMT-LIB front end executes
; `(reset-assertions)`, the SMT-LIB front end shall keep the value of
; `:yices-mcsat-var-order`.
(get-option :yices-mcsat-var-order)
