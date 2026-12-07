; Issue #743: when :global-declarations is false, (reset-assertions) deletes every term.
; After the reset, (get-option :yices-mcsat-var-order) prints the empty list.
; Before the fix, it printed the deleted terms, and then the new terms that took their ids.
(set-logic QF_NRA)
(declare-fun x () Real)
(declare-fun y () Real)
(set-option :yices-mcsat-var-order (x y))
(get-option :yices-mcsat-var-order)
(reset-assertions)
; While `:global-declarations` is false, when the SMT-LIB front end executes
; `(reset-assertions)`, the SMT-LIB front end shall set the value of
; `:yices-mcsat-var-order` to the empty list.
(get-option :yices-mcsat-var-order)
(declare-fun z () Real)
(declare-fun w () Real)
(get-option :yices-mcsat-var-order)
