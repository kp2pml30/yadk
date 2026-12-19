# List sums against bk_sum: induction on a list for every Nat, then 1 sum (c_p4c_size_sum) over list_take
(define-library (SX bridge nat lsum)
	(import (owl toplevel)
		(core file)
		(SX bridge nat tac)
		(only (SX bridge nat arith) up)
		(prefix (only (SX bridge nat lcase) F) SX/bridge/nat/lcase:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/lsum"))
		(import-unit F SX/bridge/nat/lcase:F)
		(theorem F sxa_qcL ((P A class) (bound x y set))
			#"x = A -> (A. y (sx_isNat y -> ws_pr x y e. P) <-> A. y (sx_isNat y -> ws_pr A y e. P))"
			'(!! aleqd y (imeqd (La1i biid) (Lsyl sxx_elEq (sylc ws_prEq Lid (La1i mEqId))))))
		(def F local sxa_qL ((P class) (dummy q y set)) class #"{q | A. y (sx_isNat y -> ws_pr q y e. P)}")
		(define abE-q '(!! sx_abE q v (!! sxa_qcL q y)))
		(define beta-q '(bi1i (!! mBeta q (Lsyl (!! sxa_qcL q y) (bi2i mSetEq)))))
		(define (to-u ih) `(!! iald u (exp @ sylc sxa_allAt ,(up ih) anr)))
		# induction on a list for every Nat
		(theorem F pub sxa_listAll ((T P L Y class) (bound x l y u set)
				(hN #"sx_isNat y -> ws_pr sx_Nil y e. P")
				(hC #"x ec. T -> sx_isList T l -> A. u (sx_isNat u -> ws_pr l u e. P) -> sx_isNat y -> ws_pr (sx_Cons x l) y e. P"))
			#"sx_isList T L -> sx_isNat Y -> ws_pr L Y e. P"
			`(exp @ sylc sxa_allAt
				(Lsyl ,abE-q (Lsyl
					(! sx_isListInd T (sxa_qL P) L x l
						(ax_mp (!! ax_gen y hN) (ax_mp sx_Nil_set (!! sx_abI q v (!! sxa_qcL q y))))
						(exp @ exp @ sylc (!! sx_abI q v (!! sxa_qcL q y)) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
							(!! iald y (exp ,(mp* 'hC (an 'l 'l 'l) (an 'l 'l 'r) (to-u `(Lsyl ,beta-q ,(an 'l 'r))) 'anr)))))
					anl))
				anr))))
