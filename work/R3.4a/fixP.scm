# Transpiled once from R3.4a/fixP.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixP)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixH) F) R3.4a/fixH:)
		(only (R3.1.2 fe xcompile) fex-negX))
	(export F r34f-push r34f-pop)
	(begin
		(define F (unit "R3.4a/fixP"))
		(import-unit F R3.4a/fixH:F)
		(def F r34f_push0 ((W class)) class #"ir_pair mz (ir_pair mz (ir_pair mz (ir_pair mz W)))")
		(theorem F r34f_push
			((C W class) (r #"r34_s1 C = mz") (b #"~ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop)")
				(i #"~ fe_op C = ws_tBrIf") (j #"~ fe_op C = ws_tBr"))
			#"r34_push C W = r34f_push0 W"
			'(ir_pairEq r
				(ir_pairEq (mEqTr (ws_ifF b) r)
					(ir_pairEq (mEqTr (ws_ifF i) r) (ir_pairEq (mEqTr (ws_ifF (mt anl j)) r) mEqId)))))
		(define (r34f-push op tag rest)
			(list 'r34f_push (list 'fex_set rest 'fex_sMz) (fex-negX op tag '(12 13)) (fex-negX op tag '(15))
				(fex-negX op tag '(14))))
		(theorem F r34f_pushInvoke ((W class)) #"r34_push fe_cInvoke W = r34f_push0 W"
			(r34f-push 'fex_op 16 'fex_rest))
		(theorem F r34f_pushEmpty ((W class)) #"r34_push mz W = r34f_push0 W"
			(r34f-push 'fex_opMz 0 'fex_sndMz))
		(theorem F r34f_pushRet ((W class)) #"r34_push fe_cRet W = r34f_push0 W"
			(r34f-push 'fex_op 17 'fex_rest))
		(define (r34f-pop st)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-formula #"ir_isSet (ir_pair C W)")
						(lambda (%v9) (mm1-have 'sP %v9 '(ir_pairIsSet sC sW))))
					(lambda (%_)
						(tac-bind
							(tac-bind (mm1-formula #"r34_B (r34_st B (ir_pair C W) I) = B")
								(lambda (%v10) (mm1-have 'hB %v10 '(r34_stB sB sP sI))))
							(lambda (%_)
								(tac-bind (tac-bind (mm1-formula #"r34_W (r34_st B (ir_pair C W) I) = ir_pair C W") (lambda (%v11) (mm1-have 'hW %v11 '(r34_stW sB sP sI)))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"bk_fst (r34_W (r34_st B (ir_pair C W) I)) = C") (lambda (%v12) (mm1-have 'hC %v12 '(Teqtr (bkS_ffstCong hW) (r34t_ffst sC sW))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"bk_snd (r34_W (r34_st B (ir_pair C W) I)) = W") (lambda (%v13) (mm1-have 'hT %v13 '(Teqtr (bkS_fsndCong hW) (r34t_fsnd sC sW))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"r34_I (r34_st B (ir_pair C W) I) = I") (lambda (%v14) (mm1-have 'hI %v14 '(r34_stI sB sP sI)))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"~ r34_W (r34_st B (ir_pair C W) I) = cz") (lambda (%v15) (mm1-have 'nz %v15 '(mtbir (Teqeq1 hW) (ir_pairNeCz sC))))) (lambda (%_) (tac-bind (tac-bind (mm1-formula #"r34_seen (r34_B (r34_st B (ir_pair C W) I)) (bk_fst (r34_W (r34_st B (ir_pair C W) I))) <-> r34_seen B C") (lambda (%v16) (mm1-have 'hv %v16 '(bitr (r34h_seenCong hB) (r34t_seenCongC hC))))) (lambda (%_) (mm1-refine st)))))))))))))))))))
		(theorem F r34f_drop
			((M B C W I class) (sB #"ir_isSet B") (sC #"ir_isSet C") (sW #"ir_isSet W") (sI #"ir_isSet I")
				(v #"r34_seen B C"))
			#"r34_next M (r34_st B (ir_pair C W) I) = r34_st B W I"
			(mm1-proof
				(mm1-focus
					(tac-bind (r34f-pop '(Teqtr (r34_nextD nz (mpbir hv v)) (ir_pairEq hB (ir_pairEq hT hI))))
						mm1-refine-value))))
		(theorem F r34f_emit
			((M B C W I class) (sB #"ir_isSet B") (sC #"ir_isSet C") (sW #"ir_isSet W") (sI #"ir_isSet I")
				(v #"~ r34_seen B C") (p #"r34_push C W = r34f_push0 W"))
			#"r34_next M (r34_st B (ir_pair C W) I) = r34_st (ir_pair (r34_blk M C) B) (r34f_push0 W) I"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(r34f-pop
							'(Teqtr (r34_nextA nz (mtbir hv v))
								(ir_pairEq (ir_pairEq (r34t_blkEq hC) hB) (ir_pairEq (Teqtr (r34t_pushEq hC) (Teqtr (r34t_pushEqW hT) p)) hI))))
						mm1-refine-value))))
		(theorem F r34f_notSeen0 ((C class)) #"~ r34_seen cz C"
			(fresh '(!! nexi j @ !! nexi s @ !! nexi t r34t_nthCz)))
		(theorem F r34f_seenCons
			((B C D P class) (sB #"ir_isSet B") (sC #"ir_isSet C") (sD #"ir_isSet D") (sP #"ir_isSet P"))
			#"r34_seen (ir_pair (ir_pair D P) B) C -> C = D \/ r34_seen B C"
			(fresh
				'(!! eex j @ !! eex s @ !! eex t @ Lsyl
					(eori
						(Lsyl orl
							(Lsyl (Lsyl anl (ir_pairInjC sC (ir_pairIsSet ir_setIsSet ir_setIsSet) sD sP)) anr))
						(!! eex k @ Lsyl orr @ Lsyl (!! iex k) @ Lsyl (!! iex s) @ Lsyl (!! iex t) anrr))
					(r34t_nthPair (ir_pairIsSet sD sP) sB))))
		(theorem F r34f_notSeenCons
			((B C D P class) (sB #"ir_isSet B") (sC #"ir_isSet C") (sD #"ir_isSet D") (sP #"ir_isSet P")
				(n #"~ C = D") (b #"~ r34_seen B C"))
			#"~ r34_seen (ir_pair (ir_pair D P) B) C"
			'(mt (r34f_seenCons sB sC sD sP) (mpbir notor (iani n b))))))
