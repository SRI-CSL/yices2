; Issue #771: while :global-declarations is false, (reset-assertions) resets
; the term table, and new terms take the term indices from 0 again. The cache
; behind yices_term_is_ground kept the free variables of the old terms. Thus a
; new ground term got the free variables of an old term, and the :named check
; failed.
(set-logic ALL)
(declare-fun d () Int)
(define-fun p () Bool (! (forall ((x Int)) (> x d)) :named q))
(reset-assertions)
(declare-fun d () Int)
(declare-fun e () Int)
(assert (! (> d 1) :named a))
(assert (! (> e 2) :named b))
(assert (! (> (+ d e) 3) :named c))
(check-sat)
