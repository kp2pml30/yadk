# Transpiled once from R3.1.3/stage/R3.1.2/fg/layS.mm1 at 53d8059; this is the source
(define-library (frontend wasm module layS)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module defs) F) frontend/wasm/module/defs:)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(prefix (only (frontend wasm module arith) F) frontend/wasm/module/arith:)
		(only (model wasm core cong) ws-cc ws-cw))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/layS"))
		(import-unit F frontend/wasm/module/defs:F)
		(import-unit F frontend/wasm/module/ty:F)
		(import-unit F frontend/wasm/module/arith:F)
		# Sequences, sets and words
		(theorem F fgl_sSeqLen ((A class)) #"fg_isSeq A -> seq_of A (ws_len A) seq_univ"
			'(!! eex aux1 @ mpbird (Lsyl seq_lenCong ws_lenOf) Lid))
		(theorem F fgl_sIsSeqI ((S N V class)) #"seq_of S N V -> fg_isSeq S"
			'(Lsyl (!! ws_seqEx aux1) ws_univSeq))
		(theorem F fgl_sStkSeqK ((A K class)) #"fg_stk A K -> seq_of K (ws_len K) seq_univ"
			'(Lsyl fgl_sSeqLen (Lsyl fgl_sIsSeqI fg_stkSeq)))
		(theorem F fgl_sStkSeqA ((A K class)) #"fg_stk A K -> seq_of A (ws_len A) seq_univ"
			'(Lsyl fg_tysSeq fg_stkTys))
		(theorem F fgl_sSetEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			'(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F fgl_sTySet ((T class)) #"T = mz \/ T = ms mz -> ws_isSet T"
			'(eori (sylc fgl_sSetEq Teqcom (La1i (ws_natSet pZeroNat)))
				(sylc fgl_sSetEq Teqcom (La1i (ws_natSet (pSuccNat pZeroNat))))))
		(theorem F fgl_sWordT ((T X T2 class)) #"T = T2 -> fg_word T X = fg_word T2 X"
			(mm1-proof (ws-cc '(fg_word T X) 'T)))
		(theorem F fgl_sWordX ((T X X2 class)) #"X = X2 -> fg_word T X = fg_word T X2"
			(mm1-proof (ws-cc '(fg_word T X) 'X)))
		(theorem F fgl_sWordEq ((T X T2 X2 class)) #"T = T2 -> X = X2 -> fg_word T X = fg_word T2 X2"
			'(exp @ mEqTrd (Lsyl fgl_sWordT anl) (Lsyl fgl_sWordX anr)))
		# Cells
		(theorem F fgl_sClEq ((w set) (H I X I2 X2 class))
			#"fe_cl w H I X -> I2 = I -> X2 = X -> fe_cl w H I2 X2"
			'(!! eex h @ !! eex i @ !! eex x @ exp @ exp @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
				(iand (iand (Lsyl an3l anll) (sylc ir_eqtr4 (Lsyl anllr anll) anlr))
					(sylc ir_eqtr4 (Lsyl anlr anll) anr)) (Lsyl anr anll)))
		(theorem F fgl_sUpGet ((w d set) (H I X class)) #"fe_up w H I X d -> fe_cl d H I X"
			'(Lmpd (La1i mEqId) (bi2d fe_upSame)))
		# Order
		(theorem F fgl_sNe ((G wff) (J N class) (nj #"G -> pNat J") (lt #"G -> paLT J N")) #"G -> ~ J = N"
			'(mtd (Lsyl ordIrrefl nj) (exp @ mpbird (Lsyl ordLtCongR anr) (anwl lt))))
		(theorem F fgl_sOffNe
			((G wff) (B J N class) (nb #"G -> pNat B") (nj #"G -> pNat J") (nn #"G -> pNat N")
				(lt #"G -> paLT J N"))
			#"G -> ~ pAdd B J = pAdd B N"
			'(mtd (fgl_sNe nj lt) (Lmpd nb @ sylc word_cancel nj nn)))
		# Lookups
		(theorem F fgl_sAtPw
			((G wff) (S T J class) (bound i b set) (h #"G -> i = J -> (bytes_at S i b <-> bytes_at T i b)"))
			#"G -> ws_at S J = ws_at T J"
			(mm1-proof
				(let* ((sp '(Lmpd anrl (Lsyl h anl))))
					(refine
						`(!! iald x
							(bitrd (La1i (!! ws_atAt i b))
								(bitr4d (!! exeqd i (!! exeqd b (aneq1d (ibid (exp (iand anrl (mpbid ,sp anrr))) (exp (iand anrl (mpbird ,sp anrr))))))) (La1i (!! ws_atAt i b)))))))))
		(theorem F fgl_sAtIdx
			((G wff) (S T I J class) (bound i j c set) (ni #"G -> pNat I") (nj #"G -> pNat J")
				(h #"G /\ i = I /\ j = J -> (bytes_at S i c <-> bytes_at T j c)"))
			#"G -> ws_at S I = ws_at T J"
			'(!! opsUseNat i ni @ !! opsUseNat j (anwl nj) @ !! iald x @ bitrd
				(Lsyl ws_atPt (Lsyl anrr anl)) @ bitr4d
				(!! exeqd c @ aneq1d @ Lsyl h @ iand (iand anll (Lsyl anrr anl)) anrr) (Lsyl ws_atPt anrr)))
		(theorem F fgl_sAtAppL ((A B I class))
			#"fg_isSeq B -> pNat I -> paLT I (ws_len A) -> ws_at (ws_app A B) I = ws_at A I"
			'(exp @ exp @ !! fgl_sAtPw aux2 aux1 @ exp @ sylc seq_catLeftAt (Lsyl fgl_sSeqLen an3l)
				(mpbird (Lsyl fer_belowEq anr) (iand anllr anlr))))
		(theorem F fgl_sAtAppR ((A B I class))
			#"fg_isSeq A -> fg_isSeq B -> pNat I -> ws_at (ws_app A B) (pAdd (ws_len A) I) = ws_at B I"
			'(exp @ exp @ !! fgl_sAtIdx aux1 aux2 aux3 (sylc pAddNat (Lsyl seq_nat (Lsyl fgl_sSeqLen anll)) anr) anr @ Lmpd
				(mEqTrd (Taddeq2d anr) (opsSym anlr)) @ Lmpd (mpbird (Lsyl fer_finEq anr) anllr) @ sylc
				seq_catRightAt (Lsyl fgl_sSeqLen an4l) (Lsyl fgl_sSeqLen an3lr)))
		(theorem F fgl_sAtRep ((N J class)) #"pNat J -> paLT J N -> ws_at (seq_rep mz N) J = mz"
			'(exp @ !! opsUseNat j anl @ !! opsUse e (La1i emptySet) @ mEqTrd
				(!! ws_atU aux1 (Lsyl anrr anl)
					(exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr @ Lsyl (bi1i seq_repAt) anr)
						(opsSym @ Lsyl mZeroBridge anlr))
					(exp @ Lsyl (bi2i seq_repAt) @ iand
						(mpbird (Lsyl fer_belowEq (Lsyl anr anllr)) (iand (Lsyl anl an3l) (Lsyl anr an3l)))
						(mEqTrd (Lsyl (bi2i mSetEq) anr) (Lsyl mZeroBridge anlr)))) (Lsyl mZeroBridge anr)))
		(theorem F fgl_sNthAt ((L N W V X class)) #"seq_of L N W -> ws_nth L V X -> ws_at L V = X"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ mEqTrd
				(Lmpd (Lsyl anll anr) (sylc ws_atVal anl (Lsyl anlr anr))) (Lsyl anr anr)))
		(theorem F fgl_sNthNat ((G D F class))
			#"fg_isSeq G -> ws_nth G D F -> pNat D /\ paLT D (ws_len G) /\ ws_isSet F"
			(mm1-proof
				(let* ((bd '(sylc seq_bound (Lsyl fgl_sSeqLen anl) (Lsyl anlr anr))))
					(refine
						`(Lcom12
							(!! eex i
								(!! eex b (Lcom12 (exp (iand (iand (opsNatI (Lsyl anl (Lsyl anl ,bd)) (Lsyl anll anr)) (mpbid (Lsyl word_ltCongL (Lsyl anll anr)) (Lsyl anr (Lsyl anl ,bd)))) (Lsyl (!! iex b) (Lsyl anr anr))))))))))))
		(theorem F fgl_sOneSeq ((X class)) #"ws_isSet X -> seq_of (bytes_one X) (ms mz) seq_univ"
			'(!! eex x @ mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong Lid)) (La1i (seq_oneSeq seq_univAt))))
		(theorem F fgl_sLenWrite ((A K I X class))
			#"fg_stk A K -> pNat I -> paLT I (ws_len K) -> ws_isSet X -> ws_len (seq_write K I (bytes_one X) (ms mz)) = ws_len K"
			(mm1-proof
				(let* ((pi '(Lsyl anllr anl)) (stk '(Lsyl an3l anl)))
					(refine
						`(exp
							(exp
								(exp (Lmpd anlr (!! opsElim d (exp (Lsyl ws_lenOf (Lmpd (mEqTrd (Taddeqd (Dadd12 ,pi) (La1i mEqId)) (Lsyl anr anr)) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (Lmpd ,pi (sylc seq_writeSeq (mpbird (Lsyl seq_lenCong (Lsyl fg_stkLen ,stk)) (Lsyl fg_stkSeq ,stk)) (Lsyl fgl_sOneSeq (Lsyl anr anl)))))))))))))))))
		(theorem F fgl_sStkCongK ((A K J class)) #"K = J -> (fg_stk A K <-> fg_stk A J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(fg_stk A K) 'K))))
		(theorem F fgl_sLtCancel
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(lt #"G -> paLT (pAdd A B) (pAdd A C)"))
			#"G -> paLT B C"
			(mm1-proof
				(let* ((nd '(Lsyl indNatCv anrl)))
					(refine
						`(!! opsUse d lt
							(word_ltI ,nd
								(Lmpd (mEqTrd (opsSym (Daddass (anwl na) (Lsyl pSuccNat (anwl nb)) ,nd)) (mEqTrd (Lsyl Taddeq1 (DaddS2 (anwl na) (anwl nb))) anrr)) (Lmpd (anwl na) (sylc word_cancel (sylc pAddNat (Lsyl pSuccNat (anwl nb)) ,nd) (anwl nc))))))))))
		(theorem F fgl_sAddZeroL
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B") (e #"G -> pAdd A B = mz"))
			#"G -> A = mz"
			'(Lmpd (Lsyl word_splitNat nb) @ eord
				(exp @ mEqTrd (opsSym (Dadd02 (anwl na))) (mEqTrd (Taddeq2d (opsSym anr)) (anwl e)))
				(!! opsElim k @ exp @ sylc absurd
					(Lsyl pPeano1 (sylc pAddNat (anwl na) (Lsyl indNatCv anrl)))
					(mEqTrd (opsSym (DaddS2 (anwl na) (Lsyl indNatCv anrl)))
						(mEqTrd (Taddeq2d (opsSym anrr)) (anwl e))))))
		# Reading and building layouts
		(theorem F fgl_sSegAt ((w set) (A K Bs I J class))
			#"fg_seg w A K Bs -> pNat I -> pNat J -> pAdd (ms I) J = ws_len K -> fe_cl w fe_hOS (pAdd Bs J) (fg_word (ws_at A I) (ws_at K I))"
			'(exp @ exp @ exp @ !! opsUseNat i anllr @ !! opsUseNat j (anwl anlr) @ Lmpd
				(sylc fgl_sWordEq (sylc ws_atEq (La1i mEqId) (opsSym (Lsyl anr anlr)))
					(sylc ws_atEq (La1i mEqId) (opsSym (Lsyl anr anlr)))) @ sylc fgl_sClEq
				(Lmpd (mEqTrd (Taddeqd (Tsuceqd (Lsyl anr anlr)) (Lsyl anr anr)) (Lsyl anr anll)) @ Lmpd
					(Lsyl anl anr) @ Lmpd (Lsyl anl anlr) @ Lsyl (!! eal j) @ Lsyl (!! eal i) @ Lsyl anr @
					Lsyl an3l anll) (Taddeq2d (opsSym (Lsyl anr anr)))))
		(theorem F fgl_sLocsAt ((w set) (L V Fp I class))
			#"fg_locs w L V Fp -> pNat I -> paLT I (ws_len V) -> fe_cl w fe_hOS (pAdd Fp I) (fg_word (ws_at L I) (ws_at V I))"
			'(exp @ exp @ !! opsUseNat i anlr @ Lmpd
				(sylc fgl_sWordEq (sylc ws_atEq (La1i mEqId) (opsSym (Lsyl anr anr)))
					(sylc ws_atEq (La1i mEqId) (opsSym (Lsyl anr anr)))) @ sylc fgl_sClEq
				(Lmpd (mpbird (Lsyl fer_belowEq (Lsyl anr anr)) (iand anllr anlr)) @ Lsyl (!! eal i) @
					Lsyl anr an3l) (Taddeq2d (opsSym (Lsyl anr anr)))))
		(theorem F fgl_sSegI
			((G wff) (w set) (A K Bs class) (bound i j set) (hs #"G -> fg_stk A K")
				(h
					#"G /\ (finiteNat i /\ finiteNat j /\ pAdd (ms i) j = ws_len K) -> fe_cl w fe_hOS (pAdd Bs j) (fg_word (ws_at A i) (ws_at K i))"))
			#"G -> fg_seg w A K Bs"
			'(iand hs @ !! iald i @ !! iald j @ exp @ exp @ exp @ Lsyl h @ iand an3l @ iand (iand anllr anlr)
				anr))
		(theorem F fgl_sLocsI
			((G wff) (w set) (L V Fp class) (bound i set) (hs #"G -> fg_stk L V")
				(h
					#"G /\ word_below (ws_len V) i -> fe_cl w fe_hOS (pAdd Fp i) (fg_word (ws_at L i) (ws_at V i))"))
			#"G -> fg_locs w L V Fp"
			'(iand hs @ !! iald i @ exp h))
		# Operand segments
		(theorem F fg_segNil ((w set) (Bs class)) #"fg_seg w bytes_empty bytes_empty Bs"
			(mm1-proof
				(let* ((ni '(Lsyl indNatCv (Lsyl anll anr))) (nj '(Lsyl indNatCv (Lsyl anlr anr))))
					(refine
						`(ax_mp tru
							(!! fgl_sSegI aux1 aux2 (La1i fg_stkEmpty)
								(sylc absurd (Lsyl pPeano1 (sylc pAddNat ,ni ,nj)) (mEqTrd (opsSym (DaddS1 ,ni ,nj)) (mEqTrd (Lsyl anr anr) (La1i ws_lenEmpty))))))))))
		(theorem F fg_segLen ((w set) (A K Bs class)) #"fg_seg w A K Bs -> fg_stk A K /\ ws_len K = ws_len A"
			(with-dummies (aux1 aux2 aux3 aux4) '(iand anl (Lsyl fg_stkLen anl))))
		# Cell `j` of a push: the new top at `j = |K|`, an old operand below
		(theorem F fgl_sPushCell
			((G wff) (w e set) (A K Bs T X class) (i j set) (hseg #"G -> fg_seg w A K Bs")
				(hvt #"G -> fg_vt T X") (hbs #"G -> pNat Bs")
				(hup #"G -> fe_up w fe_hOS (pAdd Bs (ws_len K)) (fg_word T X) e") (hi #"G -> finiteNat i")
				(hj #"G -> finiteNat j") (he #"G -> pAdd (ms i) j = ws_len (seq_cons X K)"))
			#"G -> fe_cl e fe_hOS (pAdd Bs j) (fg_word (ws_at (seq_cons T A) i) (ws_at (seq_cons X K) i))"
			(mm1-proof
				(let*
					((stk '(Lsyl anl hseg)) (nj '(Lsyl indNatCv hj)) (xs '(Lsyl fg_vtSet hvt))
						(ts '(Lsyl fgl_sTySet (Lsyl fg_vtTy hvt))))
					(let* ((seqA `(Lsyl fgl_sStkSeqA ,stk)) (seqK `(Lsyl fgl_sStkSeqK ,stk)))
						(let*
							((nK `(Lsyl seq_nat ,seqK))
								(he2 `(mEqTrd he (Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ ,xs) ,seqK)))))
							(let*
								((case0 (let* ((jK `(mpbid (sylc pPeano2 (anwl ,nj) (anwl ,nK)) (mEqTrd (opsSym (Dadd11 (anwl ,nj))) (mEqTrd (Lsyl Taddeq1 (Tsuceqd (opsSym anr))) (anwl ,he2)))))) `(Lmpd (sylc fgl_sWordEq (mEqTrd (sylc ws_atEq (La1i mEqId) anr) (sylc ws_atCons0 (anwl ,ts) (anwl ,seqA))) (mEqTrd (sylc ws_atEq (La1i mEqId) anr) (sylc ws_atCons0 (anwl ,xs) (anwl ,seqK)))) (sylc fgl_sClEq (Lsyl fgl_sUpGet (anwl hup)) (Taddeq2d ,jK))))) (caseS (let* ((nk '(Lsyl indNatCv anrl))) (let* ((eqk `(mpbid (sylc pPeano2 (sylc pAddNat (Lsyl pSuccNat ,nk) (anwl ,nj)) (anwl ,nK)) (mEqTrd (opsSym (DaddS1 (Lsyl pSuccNat ,nk) (anwl ,nj))) (mEqTrd (Lsyl Taddeq1 (Tsuceqd (opsSym anrr))) (anwl ,he2)))))) (let* ((lt `(word_ltI ,nk (mEqTrd (DaddS1 (anwl ,nj) ,nk) (mEqTrd (Tsuceqd (Daddcom (anwl ,nj) ,nk)) (mEqTrd (opsSym (DaddS1 ,nk (anwl ,nj))) ,eqk)))))) `(Lmpd (sylc fgl_sWordEq (mEqTrd (sylc ws_atEq (La1i mEqId) anrr) (sylc ws_atConsS ,nk (anwl ,seqA))) (mEqTrd (sylc ws_atEq (La1i mEqId) anrr) (sylc ws_atConsS ,nk (anwl ,seqK)))) (sylc fgl_sClEq (mpbird (sylc fe_upOther (anwl hup) (fgl_sOffNe (anwl hbs) (anwl ,nj) (anwl ,nK) ,lt)) (Lmpd ,eqk (Lmpd (anwl ,nj) (sylc fgl_sSegAt (anwl hseg) ,nk)))) (La1i mEqId))))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22) `(Lmpd (Lsyl word_splitNat (Lsyl indNatCv hi)) (eord (exp ,case0) (!! opsElim k (exp ,caseS)))))))))))
		(theorem F fg_segPush ((w e set) (A K Bs T X class))
			#"fg_seg w A K Bs -> fg_vt T X -> pNat Bs -> fe_up w fe_hOS (pAdd Bs (ws_len K)) (fg_word T X) e -> fg_seg e (seq_cons T A) (seq_cons X K) Bs"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ exp @ exp @ fgl_sSegI (sylc fg_stkCons anllr (Lsyl anl an3l)) @ fgl_sPushCell
					(Lsyl an3l anl) (Lsyl anllr anl) (Lsyl anlr anl) (Lsyl anr anl) (Lsyl anll anr)
					(Lsyl anlr anr) (Lsyl anr anr))))
		(theorem F fg_segPop ((w set) (T A K Bs class))
			#"fg_seg w (seq_cons T A) K Bs -> ws_isSet T -> fg_isSeq A -> pNat Bs -> K = seq_cons (ws_at K mz) (ws_pop K) /\ fg_vt T (ws_at K mz) /\ ws_len K = ms (ws_len (ws_pop K)) /\ fe_cl w fe_hOS (pAdd Bs (ws_len (ws_pop K))) (fg_word T (ws_at K mz)) /\ fg_seg w A (ws_pop K) Bs"
			(mm1-proof
				(let*
					((un '(Lmpd anlr (Lmpd anllr (Lsyl fg_stkUncons (Lsyl anl an3l)))))
						(seqA '(Lsyl fgl_sSeqLen anlr)))
					(let* ((keq `(Lsyl anll ,un)) (vt `(Lsyl anlr ,un)) (stkp `(Lsyl anr ,un)))
						(let* ((seqP `(Lsyl fgl_sStkSeqK ,stkp)))
							(let*
								((nP `(Lsyl seq_nat ,seqP)) (lenK `(mEqTrd (Lsyl ws_lenEq ,keq) (Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl fg_vtSet ,vt)) ,seqP)))))
								(let* ((cell `(Lmpd (sylc fgl_sWordEq (opsSym (sylc ws_atCons0 anllr ,seqA)) (La1i mEqId)) (sylc fgl_sClEq (Lmpd (mEqTrd (Dadd11 ,nP) (opsSym ,lenK)) (Lmpd ,nP (sylc fgl_sSegAt an3l (La1i pZeroNat)))) (La1i mEqId)))) (rest (let* ((ni '(Lsyl indNatCv (Lsyl anll anr))) (nj '(Lsyl indNatCv (Lsyl anlr anr)))) `(fgl_sSegI ,stkp (Lmpd (sylc fgl_sWordEq (opsSym (sylc ws_atConsS ,ni (anwl ,seqA))) (opsSym (mEqTrd (sylc ws_atEq (anwl ,keq) (La1i mEqId)) (sylc ws_atConsS ,ni (anwl ,seqP))))) (sylc fgl_sClEq (Lmpd (mEqTrd (DaddS1 (Lsyl pSuccNat ,ni) ,nj) (mEqTrd (Tsuceqd (Lsyl anr anr)) (opsSym (anwl ,lenK)))) (Lmpd ,nj (sylc fgl_sSegAt (anwl an3l) (Lsyl pSuccNat ,ni)))) (La1i mEqId))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34) `(exp (exp (exp (iand (iand (iand (iand ,keq ,vt) ,lenK) ,cell) ,rest))))))))))))
		(theorem F fg_segSplit ((w set) (A1 A2 K Bs class))
			#"fg_seg w (ws_app A1 A2) K Bs -> ws_tys A1 -> ws_tys A2 -> pNat Bs -> K = ws_app (seq_take K (ws_len A1)) (seq_drop K (ws_len A1)) /\ fg_seg w A2 (seq_drop K (ws_len A1)) Bs /\ fg_seg w A1 (seq_take K (ws_len A1)) (pAdd Bs (ws_len A2))"
			(mm1-proof
				(let* ((sp '(Lmpd (Lsyl anl an3l) (sylc fg_stkSplit anllr anlr))))
					(let*
						((stkT `(Lsyl anll ,sp)) (stkD `(Lsyl anlr ,sp)) (keq `(Lsyl anr ,sp))
							(is1 '(Lsyl fg_tysIsSeq anllr)) (is2 '(Lsyl fg_tysIsSeq anlr))
							(n1 '(Lsyl seq_nat (Lsyl fg_tysSeq anllr)))
							(n2 '(Lsyl seq_nat (Lsyl fg_tysSeq anlr))) (ni '(Lsyl indNatCv (Lsyl anll anr)))
							(nj '(Lsyl indNatCv (Lsyl anlr anr))) (eq '(Lsyl anr anr)))
						(let*
							((lenT `(Lsyl fg_stkLen ,stkT)) (lenD `(Lsyl fg_stkLen ,stkD))
								(isT `(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stkT)))
								(isD `(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stkD)))
								(lenK `(mEqTrd (Lsyl fg_stkLen (Lsyl anl an3l)) (sylc fg_lenApp ,is1 ,is2))))
							(let*
								((partD `(fgl_sSegI ,stkD (Lmpd (sylc fgl_sWordEq (opsSym (Lmpd ,ni (sylc fgl_sAtAppR (anwl ,is1) (anwl ,is2)))) (opsSym (mEqTrd (sylc ws_atEq (anwl ,keq) (La1i mEqId)) (mEqTrd (sylc ws_atEq (La1i mEqId) (Lsyl Taddeq1 (opsSym (anwl ,lenT)))) (Lmpd ,ni (sylc fgl_sAtAppR (anwl ,isT) (anwl ,isD))))))) (sylc fgl_sClEq (Lmpd (mEqTrd (Lsyl Taddeq1 (opsSym (DaddS2 (anwl ,n1) ,ni))) (mEqTrd (Daddass (anwl ,n1) (Lsyl pSuccNat ,ni) ,nj) (mEqTrd (Taddeq2d ,eq) (mEqTrd (Taddeq2d (anwl ,lenD)) (opsSym (anwl ,lenK)))))) (Lmpd ,nj (sylc fgl_sSegAt (anwl an3l) (sylc pAddNat (anwl ,n1) ,ni)))) (La1i mEqId))))) (partT (let* ((lt `(word_ltI ,nj (mEqTrd ,eq (anwl ,lenT)))) (ltT `(word_ltI ,nj ,eq))) `(fgl_sSegI ,stkT (Lmpd (sylc fgl_sWordEq (opsSym (Lmpd ,lt (sylc fgl_sAtAppL (anwl ,is2) ,ni))) (opsSym (mEqTrd (sylc ws_atEq (anwl ,keq) (La1i mEqId)) (Lmpd ,ltT (sylc fgl_sAtAppL (anwl ,isD) ,ni))))) (sylc fgl_sClEq (Lmpd (mEqTrd (Taddeq2d (Daddcom (anwl ,n2) ,nj)) (mEqTrd (opsSym (Daddass (Lsyl pSuccNat ,ni) ,nj (anwl ,n2))) (mEqTrd (Lsyl Taddeq1 ,eq) (mEqTrd (Lsyl Taddeq1 (anwl ,lenT)) (opsSym (anwl ,lenK)))))) (Lmpd (sylc pAddNat (anwl ,n2) ,nj) (sylc fgl_sSegAt (anwl an3l) ,ni))) (Daddass (Lsyl anr anl) (anwl ,n2) ,nj)))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32) `(exp (exp (exp (iand (iand ,keq ,partD) ,partT)))))))))))
		# Cell of a joined segment: operand `I` of the upper part, then of the lower part
		(theorem F fgl_sJoinLo
			((G wff) (w set) (A1 A2 K1 K2 Bs I J D class) (h1 #"G -> fg_seg w A1 K1 (pAdd Bs (ws_len K2))")
				(h2 #"G -> fg_stk A2 K2") (nb #"G -> pNat Bs") (ni #"G -> pNat I") (nj #"G -> pNat J")
				(nd #"G -> pNat D") (ed #"G -> pAdd (ms I) D = ws_len K1")
				(e #"G -> pAdd (ms I) J = pAdd (ws_len K1) (ws_len K2)"))
			#"G -> fe_cl w fe_hOS (pAdd Bs J) (fg_word (ws_at (ws_app A1 A2) I) (ws_at (ws_app K1 K2) I))"
			(mm1-proof
				(let*
					((stk1 '(Lsyl anl h1)) (isK2 '(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK h2)))
						(isA2 '(Lsyl fg_tysIsSeq (Lsyl fg_stkTys h2)))
						(n2 '(Lsyl seq_nat (Lsyl fgl_sStkSeqK h2))))
					(let*
						((jeq
								`(Lmpd (mEqTrd e (opsSym (mEqTrd (opsSym (Daddass (Lsyl pSuccNat ni) nd ,n2)) (Lsyl Taddeq1 ed)))) (Lmpd (Lsyl pSuccNat ni) (sylc word_cancel nj (sylc pAddNat nd ,n2))))))
						(with-dummies (aux1 aux2)
							`(Lmpd
								(sylc fgl_sWordEq (Lmpd (word_ltI nd (mEqTrd ed (Lsyl fg_stkLen ,stk1))) (sylc fgl_sAtAppL ,isA2 ni)) (Lmpd (word_ltI nd ed) (sylc fgl_sAtAppL ,isK2 ni)))
								(sylc fgl_sClEq (Lmpd ed (Lmpd nd (sylc fgl_sSegAt h1 ni))) (mEqTrd (Taddeq2d ,jeq) (mEqTrd (Taddeq2d (Daddcom nd ,n2)) (opsSym (Daddass nb ,n2 nd)))))))))))
		(theorem F fgl_sJoinHi
			((G wff) (w set) (A1 A2 K1 K2 Bs I J Kk class) (h2 #"G -> fg_seg w A2 K2 Bs")
				(h1 #"G -> fg_stk A1 K1") (nj #"G -> pNat J") (nk #"G -> pNat Kk")
				(ek #"G -> pAdd (ws_len K1) Kk = I") (e #"G -> pAdd (ms I) J = pAdd (ws_len K1) (ws_len K2)"))
			#"G -> fe_cl w fe_hOS (pAdd Bs J) (fg_word (ws_at (ws_app A1 A2) I) (ws_at (ws_app K1 K2) I))"
			(mm1-proof
				(let* ((stk2 '(Lsyl anl h2)))
					(let*
						((isA1 '(Lsyl fg_tysIsSeq (Lsyl fg_stkTys h1)))
							(isA2 `(Lsyl fg_tysIsSeq (Lsyl fg_stkTys ,stk2)))
							(isK1 '(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK h1)))
							(isK2 `(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stk2)))
							(nK1 '(Lsyl seq_nat (Lsyl fgl_sStkSeqK h1)))
							(n2 `(Lsyl seq_nat (Lsyl fgl_sStkSeqK ,stk2))))
						(let*
							((ekj `(Lmpd (mEqTrd (opsSym (Daddass ,nK1 (Lsyl pSuccNat nk) nj)) (mEqTrd (Lsyl Taddeq1 (DaddS2 ,nK1 nk)) (mEqTrd (Lsyl Taddeq1 (Tsuceqd ek)) e))) (Lmpd ,nK1 (sylc word_cancel (sylc pAddNat (Lsyl pSuccNat nk) nj) ,n2)))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
								`(Lmpd (sylc fgl_sWordEq (mEqTrd (sylc ws_atEq (La1i mEqId) (opsSym (mEqTrd (Lsyl Taddeq1 (opsSym (Lsyl fg_stkLen h1))) ek))) (Lmpd nk (sylc fgl_sAtAppR ,isA1 ,isA2))) (mEqTrd (sylc ws_atEq (La1i mEqId) (opsSym ek)) (Lmpd nk (sylc fgl_sAtAppR ,isK1 ,isK2)))) (sylc fgl_sClEq (Lmpd ,ekj (Lmpd nj (sylc fgl_sSegAt h2 nk))) (La1i mEqId)))))))))
		(theorem F fg_segJoin ((w set) (A1 A2 K1 K2 Bs class))
			#"fg_seg w A2 K2 Bs -> fg_seg w A1 K1 (pAdd Bs (ws_len K2)) -> pNat Bs -> fg_seg w (ws_app A1 A2) (ws_app K1 K2) Bs"
			(mm1-proof
				(let*
					((s2 '(Lsyl anll anl)) (s1 '(Lsyl anlr anl)) (nb '(Lsyl anr anl))
						(ni '(Lsyl indNatCv (Lsyl anll anr))) (nj '(Lsyl indNatCv (Lsyl anlr anr))))
					(let* ((stk1 `(Lsyl anl ,s1)) (stk2 `(Lsyl anl ,s2)))
						(let*
							((nK1 `(Lsyl seq_nat (Lsyl fgl_sStkSeqK ,stk1)))
								(e `(mEqTrd (Lsyl anr anr) (sylc fg_lenApp (Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stk1)) (Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stk2))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
								`(exp (exp (fgl_sSegI (sylc fg_stkApp (Lsyl anl anlr) (Lsyl anl anll)) (Lmpd (sylc word_compare ,ni ,nK1) (eord (exp (!! opsUse k anr (fgl_sJoinHi (anwll ,s2) (anwll ,stk1) (anwll ,nj) (Lsyl indNatCv anrl) anrr (anwll ,e)))) (exp (!! opsUse d anr (fgl_sJoinLo (anwll ,s1) (anwll ,stk2) (anwll ,nb) (anwll ,ni) (anwll ,nj) (Lsyl indNatCv anrl) anrr (anwll ,e)))))))))))))))
		(theorem F fgl_sCopyCv ((w e set) (N S T class) (j x m y set))
			#"j =s m -> x =s y -> (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) -> word_below N m -> fe_cl w fe_hOS (pAdd S m) y -> fe_cl e fe_hOS (pAdd T m) y"
			(let* ((jm '(Lsyl (bi2i mSetEq) an4l)) (xy '(Lsyl (bi2i mSetEq) an3lr)))
				`(exp
					(exp
						(exp
							(exp
								(Lmpd (opsSym ,xy) (sylc fgl_sClEq (Lmpd (Lmpd ,xy (sylc fgl_sClEq anr (Taddeq2d ,jm))) (Lmpd (mpbird (Lsyl word_belowCong an4l) anlr) anllr)) (Taddeq2d (opsSym ,jm))))))))))
		(theorem F fgl_sCopyAt ((w e set) (N S T class) (bound j x set) (m y set))
			#"A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) -> word_below N m -> fe_cl w fe_hOS (pAdd S m) y -> fe_cl e fe_hOS (pAdd T m) y"
			'(! get j m _ _ @ Lcom12 @ ! get x y _ _ @ exp @ exp @ Lmpd anlr @ Lmpd anll @ Lsyl fgl_sCopyCv
				anr))
		(theorem F fg_segCopy ((w e set) (A K S T class) (bound j x set))
			#"fg_seg w A K S -> pNat S -> pNat T -> A. j A. x (word_below (ws_len K) j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) -> fg_seg e A K T"
			(mm1-proof
				(let*
					((ni '(Lsyl indNatCv (Lsyl anll anr))) (nj '(Lsyl indNatCv (Lsyl anlr anr)))
						(fj '(Lsyl anlr anr)) (eq '(Lsyl anr anr)))
					(let*
						((cell `(Lmpd ,eq (Lmpd ,nj (sylc fgl_sSegAt (anwl an3l) ,ni))))
							(lt
								`(word_ltI ,ni (mEqTrd (DaddS1 ,nj ,ni) (mEqTrd (Tsuceqd (Daddcom ,nj ,ni)) (mEqTrd (opsSym (DaddS1 ,ni ,nj)) ,eq))))))
						(with-dummies (aux1 aux2)
							`(exp
								(exp (exp (!! fgl_sSegI i m (Lsyl anl an3l) (!! opsUse y (Lsyl ferd_clSet ,cell) (Lmpd (opsSym anr) (sylc fgl_sClEq (Lmpd (Lmpd anr (sylc fgl_sClEq (anwl ,cell) (La1i mEqId))) (Lmpd (iand (anwl ,fj) (anwl ,lt)) (Lsyl fgl_sCopyAt (Lsyl anr anll)))) (La1i mEqId)))))))))))))
		# Locals
		(theorem F fg_locsLen ((w set) (L V Fp class))
			#"fg_locs w L V Fp -> fg_stk L V /\ ws_len V = ws_len L"
			(with-dummies (aux1 aux2) '(iand anl (Lsyl fg_stkLen anl))))
		(theorem F fg_locsRead ((w set) (L V Fp I T class))
			#"fg_locs w L V Fp -> ws_nth L I T -> fg_vt T (ws_at V I) /\ paLT I (ws_len V) /\ fe_cl w fe_hOS (pAdd Fp I) (fg_word T (ws_at V I))"
			(mm1-proof
				(let* ((stk '(Lsyl anl anl)))
					(let* ((nn `(sylc fgl_sNthNat (Lsyl fg_tysIsSeq (Lsyl fg_stkTys ,stk)) anr)))
						(let* ((lt `(mpbird (Lsyl ordLtCongR (Lsyl fg_stkLen ,stk)) (Lsyl anlr ,nn))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								`(exp (iand (iand (sylc fg_stkAt ,stk anr) ,lt) (Lmpd (sylc fgl_sWordEq (opsSym (sylc fgl_sNthAt (Lsyl fgl_sStkSeqA ,stk) anr)) (La1i mEqId)) (sylc fgl_sClEq (Lmpd ,lt (sylc fgl_sLocsAt anl (Lsyl anll ,nn))) (La1i mEqId)))))))))))
		(theorem F fg_locsWrite ((w e set) (L V Fp I T X class))
			#"fg_locs w L V Fp -> ws_nth L I T -> fg_vt T X -> pNat Fp -> fe_up w fe_hOS (pAdd Fp I) (fg_word T X) e -> fg_locs e L (seq_write V I (bytes_one X) (ms mz)) Fp"
			(mm1-proof
				(let* ((stk '(Lsyl anl an4l)) (xs '(Lsyl fg_vtSet anllr)))
					(let* ((nn `(sylc fgl_sNthNat (Lsyl fg_tysIsSeq (Lsyl fg_stkTys ,stk)) an3lr)))
						(let*
							((nI `(Lsyl anll ,nn))
								(ltV `(mpbird (Lsyl ordLtCongR (Lsyl fg_stkLen ,stk)) (Lsyl anlr ,nn)))
								(atL `(sylc fgl_sNthAt (Lsyl fgl_sStkSeqA ,stk) an3lr)))
							(let*
								((lenW `(Lmpd ,xs (Lmpd ,ltV (sylc fgl_sLenWrite ,stk ,nI)))) (ni '(Lsyl indNatCv (Lsyl anl anr))))
								(let* ((lti `(mpbid (Lsyl ordLtCongR (anwl ,lenW)) (Lsyl anr anr)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) `(exp (exp (exp (exp (fgl_sLocsI (Lmpd anllr (sylc fg_stkWrite ,stk an3lr)) (casesda (Lmpd (sylc fgl_sWordEq (mEqTrd (sylc ws_atEq (La1i mEqId) anr) (anwll ,atL)) (mEqTrd (sylc ws_atEq (La1i mEqId) anr) (sylc fg_atWriteSame (anwll ,xs) (anwll ,nI)))) (sylc fgl_sClEq (Lsyl fgl_sUpGet (anwll anr)) (Taddeq2d anr))) (Lmpd (sylc fgl_sWordEq (La1i mEqId) (Lmpd anr (sylc fg_atWriteOther (anwll ,nI) (anwl ,ni)))) (sylc fgl_sClEq (mpbird (sylc fe_upOther (anwll anr) (mtd anr (Lmpd (anwll anlr) (sylc word_cancel (anwl ,ni) (anwll ,nI))))) (Lmpd (anwl ,lti) (sylc fgl_sLocsAt (anwll an4l) (anwl ,ni)))) (La1i mEqId)))))))))))))))))
		# Cells of the callee locals: the argument (index `I = 0` below `|Ka| <= 1`), then the zeros
		(theorem F fgl_sCallLo
			((G wff) (w set) (P Lc Ka Ob I D class) (hs #"G -> ws_sig P") (hseg #"G -> fg_seg w P Ka Ob")
				(htys #"G -> ws_tys Lc") (ni #"G -> pNat I") (nd #"G -> pNat D")
				(ed #"G -> pAdd (ms I) D = ws_len Ka"))
			#"G -> fe_cl w fe_hOS (pAdd Ob I) (fg_word (ws_at (ws_app P Lc) I) (ws_at (ws_app Ka (seq_rep mz (ws_len Lc))) I))"
			(mm1-proof
				(let*
					((stk '(Lsyl anl hseg)) (nid '(sylc pAddNat ni nd)) (isLc '(Lsyl fg_tysIsSeq htys))
						(isRep '(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK (Lsyl fg_stkRep htys))))
						(n1 '(La1i (pSuccNat pZeroNat))))
					(let* ((lenKP `(Lsyl fg_stkLen ,stk)) (s1 '(mEqTrd (opsSym (DaddS1 ni nd)) ed)))
						(let*
							((s0 `(sylc ordLtOne ,nid (mpbid (sylc ordSucc ,nid ,n1) (mpbird (Lsyl word_ltCongL (mEqTrd ,s1 ,lenKP)) (Lsyl fg_sigLen hs))))))
							(let* ((iz `(fgl_sAddZeroL ni nd ,s0)))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) `(Lmpd (sylc fgl_sWordEq (mEqTrd (Lmpd (word_ltI nd (mEqTrd ed ,lenKP)) (sylc fgl_sAtAppL ,isLc ni)) (sylc ws_atEq (La1i mEqId) ,iz)) (mEqTrd (Lmpd (word_ltI nd ed) (sylc fgl_sAtAppL ,isRep ni)) (sylc ws_atEq (La1i mEqId) ,iz))) (sylc fgl_sClEq (Lmpd (mEqTrd (Dadd02 ,n1) (mEqTrd (Tsuceqd (opsSym ,s0)) ,s1)) (Lmpd (La1i pZeroNat) (sylc fgl_sSegAt hseg (La1i pZeroNat)))) (Taddeq2d ,iz))))))))))
		(theorem F fgl_sCallHi
			((G wff) (w set) (P Lc Ka Ob I Kk class) (hk #"G -> fg_stk P Ka") (htys #"G -> ws_tys Lc")
				(nob #"G -> pNat Ob") (nk #"G -> pNat Kk") (ek #"G -> pAdd (ws_len Ka) Kk = I")
				(ltk #"G -> paLT Kk (ws_len Lc)")
				(hz #"G -> fe_cl w fe_hOS (pAdd (pAdd Ob (ws_len P)) Kk) mz"))
			#"G -> fe_cl w fe_hOS (pAdd Ob I) (fg_word (ws_at (ws_app P Lc) I) (ws_at (ws_app Ka (seq_rep mz (ws_len Lc))) I))"
			(let*
				((nP '(Lsyl seq_nat (Lsyl fgl_sStkSeqA hk))) (lenKP '(Lsyl fg_stkLen hk))
					(isKa '(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK hk)))
					(isRep '(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK (Lsyl fg_stkRep htys)))))
				(let*
					((atv
							`(mEqTrd (sylc ws_atEq (La1i mEqId) (opsSym ek))
								(mEqTrd (Lmpd nk (sylc fgl_sAtAppR ,isKa ,isRep)) (Lmpd ltk (Lsyl fgl_sAtRep nk))))))
					`(Lmpd (mEqTrd (Lsyl fgl_sWordX ,atv) (La1i fg_wordZero))
						(sylc fgl_sClEq hz
							(mEqTrd (Taddeq2d (opsSym ek))
								(mEqTrd (Taddeq2d (Lsyl Taddeq1 ,lenKP)) (opsSym (Daddass nob ,nP nk)))))))))
		(theorem F fgl_sZeroAt ((w set) (N B class) (bound j set) (m set))
			#"A. j (word_below N j -> fe_cl w fe_hOS (pAdd B j) mz) -> word_below N m -> fe_cl w fe_hOS (pAdd B m) mz"
			'(! get j m _ _ @ exp @ exp @ Lmpd (La1i mEqId) @ sylc fgl_sClEq
				(Lmpd (mpbird (Lsyl word_belowCong anll) anr) anlr)
				(Taddeq2d (opsSym (Lsyl (bi2i mSetEq) anll)))))
		(theorem F fg_locsCall ((w set) (P Lc Ka Ob class) (bound j set))
			#"ws_sig P -> ws_tys Lc -> fg_seg w P Ka Ob -> pNat Ob -> A. j (word_below (ws_len Lc) j -> fe_cl w fe_hOS (pAdd (pAdd Ob (ws_len P)) j) mz) -> fg_locs w (ws_app P Lc) (ws_app (ws_rev Ka) (seq_rep mz (ws_len Lc))) Ob"
			(mm1-proof
				(let*
					((stkK '(Lsyl anl anllr)) (stkRep '(Lsyl fg_stkRep an3lr))
						(nLc '(Lsyl seq_nat (Lsyl fg_tysSeq an3lr))))
					(let*
						((veq `(sylc ws_appEq (sylc fg_stkRev1 an4l ,stkK) (La1i mEqId)))
							(isKa `(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stkK)))
							(isRep `(Lsyl fgl_sIsSeqI (Lsyl fgl_sStkSeqK ,stkRep)))
							(nKa `(Lsyl seq_nat (Lsyl fgl_sStkSeqK ,stkK))))
						(let*
							((lenV `(mEqTrd (Lsyl ws_lenEq ,veq) (mEqTrd (sylc fg_lenApp ,isKa ,isRep) (Taddeq2d (Lsyl fg_stkLen ,stkRep)))))
								(ni '(Lsyl indNatCv (Lsyl anl anr))))
							(let* ((lt `(mpbid (Lsyl ordLtCongR (anwl ,lenV)) (Lsyl anr anr))))
								(let* ((hi `(fgl_sCallHi (Lsyl ,stkK an3l) (Lsyl an3lr an3l) (Lsyl anlr an3l) (Lsyl indNatCv anrl) anrr (fgl_sLtCancel (Lsyl ,nKa an3l) (Lsyl indNatCv anrl) (Lsyl ,nLc an3l) (mpbird (Lsyl word_ltCongL anrr) (Lsyl ,lt anll))) (Lmpd (iand anrl (fgl_sLtCancel (Lsyl ,nKa an3l) (Lsyl indNatCv anrl) (Lsyl ,nLc an3l) (mpbird (Lsyl word_ltCongL anrr) (Lsyl ,lt anll)))) (Lsyl fgl_sZeroAt (Lsyl anr an3l))))) (lo `(fgl_sCallLo (Lsyl an4l an3l) (Lsyl anllr an3l) (Lsyl an3lr an3l) (Lsyl ,ni anll) (Lsyl indNatCv anrl) anrr))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) `(exp (exp (exp (exp (fgl_sLocsI (mpbird (Lsyl fgl_sStkCongK ,veq) (sylc fg_stkApp ,stkK ,stkRep)) (Lmpd (sylc fgl_sWordEq (La1i mEqId) (sylc ws_atEq (anwl ,veq) (La1i mEqId))) (sylc fgl_sClEq (Lmpd (sylc word_compare ,ni (anwl ,nKa)) (eord (exp (!! opsUse k anr ,hi)) (exp (!! opsUse d anr ,lo)))) (La1i mEqId))))))))))))))))))
