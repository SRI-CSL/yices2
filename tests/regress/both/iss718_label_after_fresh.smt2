; Issue #718: master returned a model with a2_0 = a2_2 for this problem, with
; DPLL(T). MCSAT returned a correct model.
;
; When the function solver builds the maps of a model, the function solver
; shall keep the number of particles of each finite type that has a fresh
; particle at or below the number of values of that type.
;
; When the egraph builds a model, the egraph shall give different values to
; two classes of function type between which the egraph holds a disequality.
;
; To make the maps of a0_0, a0_1 and a0_2 differ, the function solver made
; a fresh Bool index before it made the particles of the labels true and
; false. Thus the store held three Bool particles, and two of them got one
; value. The arrays a2_0 and a2_2 differed only at those two particles.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun a0_0 () (Array Bool (_ BitVec 1)))
(declare-fun a0_1 () (Array Bool (_ BitVec 1)))
(declare-fun a0_2 () (Array Bool (_ BitVec 1)))
(declare-fun a2_0 () (Array Int Bool))
(declare-fun a2_1 () (Array Int Bool))
(declare-fun a2_2 () (Array Int Bool))
(assert (distinct a0_0 a0_1 a0_2))
(assert (distinct a2_0 a2_1 a2_2))
(check-sat)
(get-value ((= a2_0 a2_1) (= a2_0 a2_2) (= a2_1 a2_2)))
