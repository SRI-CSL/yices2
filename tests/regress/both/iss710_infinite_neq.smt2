; Issue #710: guard for an answer that yices2 master already gives right. The
; index sort is infinite.
;
; While the printed model satisfies all assertions, when get-value evaluates a
; term for which yices2 master prints the value of that term in the printed
; model, the model evaluator shall print a value that is equal to that value.
;
; The assertion (not (= A C)) makes (= A C) false in each model.
(set-option :produce-models true)
(set-logic QF_AUFLRA)
(declare-sort U 0)
(declare-fun A () (Array U Real))
(declare-fun B () (Array U Real))
(declare-fun C () (Array U Real))
(declare-fun u () U)
(declare-fun w () U)
(declare-fun x () Real)
(assert (= (* 2.0 x) 1.0))
(assert (= B (store A u x)))
(assert (not (= u w)))
(assert (not (= A C)))
(assert (= (select C w) (select A w)))
(assert (= (select B w) (+ x 1.0)))
(check-sat)
(get-value ((= A C)))
