; MCSAT solved the store equality for b, an array with range Real, and replaced b by
; (store a k 2), an array with range Int. (store b i (- 1.5)) then became a store of
; -1.5 into an Int array, and MCSAT answered unsat. Satisfiable: k = i, (select a j) = 0.
(set-logic ALL)
(declare-fun a () (Array (_ BitVec 1) Int))
(declare-fun b () (Array (_ BitVec 1) Real))
(declare-fun i () (_ BitVec 1))
(declare-fun j () (_ BitVec 1))
(declare-fun k () (_ BitVec 1))
(assert (= (store a k 2) b))
(assert (not (= i j)))
(assert (= (select (store b i (- 1.5)) j) 0.0))
(check-sat)
