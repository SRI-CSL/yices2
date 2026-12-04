; Issue #718: master returned a model with a = b for this problem, with
; DPLL(T). MCSAT returned a correct model.
;
; When the egraph builds a model, the egraph shall give different values to
; two classes of function type between which the egraph holds a disequality.
;
; While the particle store holds no more particles of a finite type than the
; type has values, when the egraph builds a model, the egraph shall give each
; fresh particle of that type a value that no other particle of that type has.
;
; a and b differ only by their default values: the default of b is #b0 (the
; class of the constant #b0), and the default of a is a fresh value of sort
; (_ BitVec 1). The assertion on g comes first, so the egraph builds the value
; of g before the values of a and b. The value of g makes the object #b1 as a
; map key. Thus no (_ BitVec 1) value was left that the value table did not
; hold, and master gave a the default #b0.
(set-option :produce-models true)
(set-logic ALL)
(declare-fun g ((_ BitVec 1)) Int)
(declare-fun a () (Array (_ BitVec 1) (_ BitVec 1)))
(declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
(assert (= (g #b0) 0))
(assert (not (= a b)))
(check-sat)
(get-value ((= a b)))
(get-value ((or (distinct (select a #b0) (select b #b0))
                (distinct (select a #b1) (select b #b1)))))
