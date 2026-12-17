# Transpiled once from R3.1.3/stage/R2.3.2b/yair/sumTransfer.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 stage R2.3.2b yair sumTransfer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R2.3.2b yair sumDen) F) R3.1.3/stage/R2.3.2b/yair/sumDen:)
		(prefix (only (R3.1.3 stage R2.3.2b yair sumValid) F) R3.1.3/stage/R2.3.2b/yair/sumValid:)
		(prefix (only (R3.1.3 stage R2.3.2b yair irTyping) F) R3.1.3/stage/R2.3.2b/yair/irTyping:)
		(prefix (only (R2.3.3 yair sum) F) R2.3.3/yair/sum:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R2.3.2b/yair/sumTransfer"))
		(import-unit F R3.1.3/stage/R2.3.2b/yair/sumDen:F)
		(import-unit F R3.1.3/stage/R2.3.2b/yair/sumValid:F)
		(import-unit F R3.1.3/stage/R2.3.2b/yair/irTyping:F)
		(import-unit F R2.3.3/yair/sum:F)
		(theorem F tr_hAt
			((bound c o set) (P Q D class) (a set) (h #"yHas D c -> (yRun Q c o <-> yRun P c o)"))
			#"yHas D a -> (yRun Q a o <-> yRun P a o)"
			'(ax_mp (ax_gen h) (!! get c @ bi1d @ imeqd hasCong (bieqd runCongC runCongC))))
		(theorem F tr_has ((P D class) (c set)) #"~ yBad P D c -> yHas D c"
			(with-dummies (aux1) '(ax_mp (Lsyl orl orl) Lcon1)))
		(theorem F tr_step
			((bound o b set) (P Q D class) (a set) (h #"yHas D a -> (yRun Q a o <-> yRun P a o)"))
			#"ySafeAt P D a -> yStep Q a b -> yStep P a b"
			'(Lsyl (!! eximd o @ anim1d @ bi1d h) (Lsyl tr_has safeNotBad)))
		(theorem F tr_mem ((bound y set) (P D class) (c set)) #"c ec. {y | ySafeAt P D y} <-> ySafeAt P D c"
			'(clabE safeAtCong))
		(theorem F tr_inv
			((bound o b y set) (P Q D class) (a set) (h #"yHas D a -> (yRun Q a o <-> yRun P a o)"))
			#"a ec. {y | ySafeAt P D y} -> yStep Q a b -> b ec. {y | ySafeAt P D y}"
			'(sylbi tr_mem @ syl6 (bi2i tr_mem) @ exp @ sylc safeStep anl (imp (tr_step h))))
		(theorem F tr_badEq
			((bound o v set) (P Q D E class) (a set) (h #"yHas D a -> (yRun Q a o <-> yRun P a o)")
				(hd #"v ec. D <-> v ec. E"))
			#"yHas D a -> (yBad Q E a <-> yBad P D a)"
			'(oreqd
				(oreqd (La1i @ noteqi @ !! exeqi v @ !! exeqi e @ aneq2i @ ax_mp hd bicom)
					(!! exeqd o @ aneq1d h)) (noteqd @ !! exeqd o h)))
		(theorem F tr_end
			((bound o v set) (P Q D E class) (a set) (h #"yHas D a -> (yRun Q a o <-> yRun P a o)")
				(hd #"v ec. D <-> v ec. E"))
			#"~ yBad P D a -> ~ yBad Q E a"
			'(mtbird (Lsyl (tr_badEq h hd) tr_has) Lid))
		# Safety moves to a program with the same runs at configurations with code
		(theorem F ir_safeAtTransfer
			((bound c o v set) (P Q D E class) (x set) (h #"yHas D c -> (yRun Q c o <-> yRun P c o)")
				(hd #"v ec. D <-> v ec. E"))
			#"ySafeAt P D x -> ySafeAt Q E x"
			'(!! iald d @ exp @ Lsyl (tr_end (tr_hAt h) hd) @ Lsyl safeNotBad @ Lsyl (bi1i tr_mem) @ sylc
				(!! reachInd aux2 aux1 (!! tr_inv _ _ aux3 (tr_hAt h))) (Lsyl (bi2i tr_mem) anl) anr))
		(theorem F ir_safeTransfer
			((bound c o v x set) (P Q D E C C2 class) (h #"yHas D c -> (yRun Q c o <-> yRun P c o)")
				(hd #"v ec. D <-> v ec. E") (hc #"x ec. C2 -> x ec. C"))
			#"ySafe P D C -> ySafe Q E C2"
			'(!! iald x @ syl5 hc @ syl6 (ir_safeAtTransfer h hd) safeE))
		# The contract of `sum`, stated over the executed term: its continuation is a code pointer of the machine,
		# and the type of `ret` is the code type of the signature `(bv 64)`
		(def F sum_codeOf ((V P S class) (dummy t x set)) class
			#"{x | E. t (t = ir_tCode S /\ ir_val V P t x)}")
		(def F sum_contract ((V class) (heap asum aret set) (dummy z set)) class
			#"{z | z ec. sumCA V (ir_machine V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) (sum_codeOf V (sum_prog heap asum aret) sum_sigRet) heap asum \/ z ec. sumCB V aret}")
		(theorem F tr_runM ((V class) (heap asum aret c o set))
			#"yRun (ir_machine V (sum_prog heap asum aret)) c o <-> yRun (ir_den V (sum_prog heap asum aret)) c o"
			'(bitr ir_machineRun (ax_mp sum_valid bian1)))
		(theorem F tr_runEq ((V class) (heap asum aret c o set) (hL #"sumLaws V"))
			#"yHas (sumD asum aret) c -> (yRun (ir_machine V (sum_prog heap asum aret)) c o <-> yRun (sumPc V heap asum aret) c o)"
			'(syl5bb tr_runM (sum_den hL)))
		(theorem F tr_runEq2 ((V class) (heap asum aret c o set) (hL #"sumLaws V"))
			#"yHas (ir_dom (sum_prog heap asum aret)) c -> (yRun (sumPc V heap asum aret) c o <-> yRun (ir_machine V (sum_prog heap asum aret)) c o)"
			'(bicomd @ Lsyl (tr_runEq hL) (!! hasMono aux1 @ bi1i sum_dom)))
		(theorem F tr_safeEq ((V class) (heap asum aret y set) (hL #"sumLaws V"))
			#"ySafeAt (ir_machine V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) y <-> ySafeAt (sumPc V heap asum aret) (sumD asum aret) y"
			'(ibii (!! ir_safeAtTransfer aux1 aux2 aux3 (tr_runEq2 hL) sum_dom)
				(!! ir_safeAtTransfer aux4 aux5 aux6 (tr_runEq hL) (ax_mp sum_dom bicom))))
		(theorem F tr_codeEq ((V class) (heap asum aret r set) (hL #"sumLaws V"))
			#"yCode (ir_machine V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) r (qRet V) <-> yCode (sumPc V heap asum aret) (sumD asum aret) r (qRet V)"
			'(ax_mp (!! aleqi x @ imeq2i @ !! aleqi c @ imeq2i (tr_safeEq hL)) (ax_mp sum_dom aneq)))
		(theorem F tr_retEq ((V class) (heap asum aret r set))
			#"r ec. sum_codeOf V (sum_prog heap asum aret) sum_sigRet <-> r ec. yAt1 aret"
			'(!! clabE aux1 @ syl5bb
				(bitr (rexeqa sum_codeRet) @ ibii (!! eex t anr)
					(mpi (ir_pairIsSet (ir_sIsSet ir_czIsSet) den_sigRetSet) @ !! eximd t @ Lcom12 ian))
				clCong))
		(theorem F tr_decAEq
			((bound x r set) (e set) (W W2 class) (K K2 (wff x r)) (hw #"x ec. W <-> x ec. W2")
				(hk #"K <-> K2"))
			#"yDecA e W x r K <-> yDecA e W2 x r K2"
			'(ax_mp (!! aleqi x @ !! aleqi r @ imeq2i @ imeqi hw hk)
				(ax_mp (!! exeqi x @ !! exeqi r @ aneq2i hw) aneq)))
		(theorem F tr_preEq
			((bound ret set) (V Pc D R Pc2 D2 R2 class) (heap e set) (hr #"ret ec. R <-> ret ec. R2")
				(hc #"yCode Pc D ret (qRet V) <-> yCode Pc2 D2 ret (qRet V)"))
			#"sumPre V Pc D R heap e <-> sumPre V Pc2 D2 R2 heap e"
			'(!! tr_decAEq aux1 aux3 Lbiid @ !! tr_decAEq aux2 aux5 Lbiid @ !! tr_decAEq aux4 aux6 Lbiid @ tr_decAEq hr @ ! tr_decAEq aux7 aux8 aux9 _ _ _ _ Lbiid @
				aneq2i @ aneq2i hc))
		(theorem F tr_caEq
			((bound e set) (V Pc D R Pc2 D2 R2 class) (heap asum c set)
				(h #"sumPre V Pc D R heap e <-> sumPre V Pc2 D2 R2 heap e"))
			#"c ec. sumCA V Pc D R heap asum <-> c ec. sumCA V Pc2 D2 R2 heap asum"
			'(bitr4gi ctrMem ctrMem @ aneq2i @ !! aleqi v @ !! aleqi e @ imeq2i @ aneq2i h))
		(theorem F sum_contractEq ((V class) (heap asum aret z set) (hL #"sumLaws V"))
			#"z ec. sum_contract V heap asum aret <-> z ec. sumC V heap asum aret"
			'(bitr4gi (!! uMem aux1) (!! uMem aux2) @ oreq1i @ !! tr_caEq aux3 @ !! tr_preEq aux4 tr_retEq (tr_codeEq hL)))
		(theorem F pub sum_machineSafe ((V class) (heap asum aret set) (hL #"sumLaws V"))
			#"ySafe (ir_machine V (sum_prog heap asum aret)) (ir_dom (sum_prog heap asum aret)) (sum_contract V heap asum aret)"
			'(ax_mp (sumSafe hL)
				(!! ir_safeTransfer aux1 aux2 aux3 aux4 (tr_runEq hL) (ax_mp sum_dom bicom) (bi1i (sum_contractEq hL)))))))
