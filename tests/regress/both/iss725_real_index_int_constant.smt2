; Issue #725: the index constant 0.0 has type int, and the array checks make
; an equality between it and the index x of type real. A debug build failed
; the assert "WEQ generated equality on mismatched types".
(set-logic QF_AUFLIRA)
(declare-fun a () (Array Real Real))
(declare-fun b () (Array Real Real))
(declare-fun x () Real)
(assert (= (select a 0.0) 1.0))
(assert (= a (store b 0.0 (select b x))))
(check-sat)
