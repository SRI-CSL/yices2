; Issue #726: a debug build failed the assert in bool_plugin_propagate_literal at the second check-sat.
; When the bool plugin adds a new clause that has a true literal, the bool plugin shall not assign a value
; to a literal of that clause during the addition of that clause.
(set-logic ALL)
(declare-fun a () (Array Bool Bool))
(declare-fun b () (Array Bool Bool))
(declare-fun x () Bool)
(declare-fun y () Bool)
(assert (not (= (store a x (not y)) b)))
(check-sat)
(push 1)
(pop 1)
(check-sat)
