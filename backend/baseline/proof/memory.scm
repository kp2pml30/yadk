# Words in the memory of the compiler: a store as a term, what is apart from it, and the words of blocks
(define-library (backend baseline proof memory)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend baseline proof counted) F) backend/baseline/proof/counted:)
		(prefix (only (backend baseline proof blocks) F) backend/baseline/proof/blocks:)
		(prefix (only (backend collector proof sizes) F) backend/collector/proof/sizes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/memory"))
		(import-unit F backend/baseline/proof/counted:F)
		(import-unit F backend/baseline/proof/blocks:F)
		(import-unit F backend/collector/proof/sizes:F)
		(define str string-append)

		# --The addresses in the ELF: the first cell, and the first octet behind the code. No other file of the proof names them
		(def F blm_cells () class "blc_cells")
		(def F blm_codeEnd () class "blc_cells")

		# --Sets
		# a sum is a set, as in model/wasm/extended/sound/calls.scm
		(theorem F blm_setC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F pub blm_addSet ((A B class)) #"xSet (pAdd A B)"
			'(cases
				(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl blp_foldFin anr) anr)
				(mpbird
					(Lsyl blm_setC @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
						(syl5
							(Lsyl (eximi @ eximi @ eximi anl) (bi1i @ !! mBeta d1 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq))
							absurd)
						(La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
					(La1i (xSetN pZeroNat)))))
		(def F blm_set ((A class)) class "ws_if (xSet A) A mz")
		(theorem F pub blm_setSet ((A class)) "xSet (blm_set A)"
			'(cases (mpbird (Lsyl blm_setC ws_ifT) Lid) (mpbird (Lsyl blm_setC ws_ifF) (La1i (xSetN pZeroNat)))))
		(theorem F pub blm_setIs ((A class)) "xSet A -> blm_set A = A" 'ws_ifT)
		(theorem F pub blm_natIs ((A class)) "pNat A -> blm_set A = A" '(Lsyl ws_ifT (!! eximi a anr)))

		# --A store of 8 octets that can be done, else the memory as it is
		(define can #"(pNat Q /\ mem_raw_readable M Q u8) /\ yb_bits u40 V")
		(def F blm_put ((M Q V class)) class (str "ws_if (" can ") (seq_write M Q (mem_raw_le u8 V) u8) M"))
		(theorem F blm_bits64 ((X class)) #"yb_bits u40 X -> yb_bits (pMul u8 u8) X" `(mpbird ,(congr 'congr_yb_bits `(La1i ,(bkM-mul 8 8)) same) Lid))
		(define ready '(iand (iand (orrd (La1i mEqId)) (Lsyl anr anl)) (Lsyl blm_bits64 anr)))
		(theorem F pub blm_stored ((M Q V class)) (str can " -> mem_raw_storeRel M Q u8 V (blm_put M Q V)")
			`(iand (iand (orrd ,same) (Lsyl anr anl)) (iand (Lsyl blm_bits64 anr) ws_ifT)))
		(theorem F pub blm_putSet ((M Q V class) (hM "xSet M")) "xSet (blm_put M Q V)"
			(named `(cases
				(Lmpd (sylc (!! abp_storeSet m hM) (Lsyl anl anl) ,ready)
					(!! eximd m (exp (mEqTrd (Lsyl anr (Lsyl anr anr)) (opsSym (Lsyl ws_ifT anl))))))
				(mpbird (Lsyl blm_setC ws_ifF) (La1i hM)))))
		(theorem F pub blm_putSame ((M Q V class)) (str can " -> mem_raw_loadRel (blm_put M Q V) Q u8 V") '(sylc mem_raw_storeLoad (Lsyl anl anl) blm_stored))
		(define (kept yes to) `(exp (casesd (exp ,yes) (exp (mpbird ,to anlr)))))
		(define same-memory '(Lsyl ws_ifF anr))
		(theorem F pub blm_putRead ((M Q V B N class)) "mem_raw_readable M B N -> mem_raw_readable (blm_put M Q V) B N"
			`(casesd (exp ,(mps 'abp_readKeep '(Lsyl (Lsyl anl anl) anr) '(Lsyl blm_stored anr) 'anl))
				(exp (mpbird ,(congr 'congr_mem_raw_readable same-memory same same) anl))))
		(def F blm_off ((B Q class)) wff #"~ paLT B (pAdd Q u8) \/ ~ paLT Q (pAdd B u8)")
		(theorem F pub blm_putKeep ((M Q V B X class)) #"(pNat B /\ blm_off B Q) -> mem_raw_loadRel M B u8 X -> mem_raw_loadRel (blm_put M Q V) B u8 X"
			(kept (mps 'abp_loadKeep '(Lsyl (Lsyl anl anl) anr) '(Lsyl anl anll) '(Lsyl anr anll) '(Lsyl blm_stored anr) 'anlr)
				(congr 'congr_mem_raw_loadRel same-memory same same same)))
		(def F blm_beside ((B Q class)) wff #"~ paLT B (pAdd Q u8) \/ ~ paLT Q (pAdd B u1)")
		(theorem F blm_notUp ((B Q J class)) #"((pNat B /\ pNat Q) /\ (pNat J /\ paLT J u8)) /\ ~ paLT B (pAdd Q u8) -> ~ pAdd Q J = B" (proof (by lia :cert (lt ((1 1) (0 1))))))
		(theorem F blm_notDown ((B Q J class)) #"((pNat B /\ pNat Q) /\ (pNat J /\ paLT J u8)) /\ ~ paLT Q (pAdd B u1) -> ~ pAdd Q J = B" (proof (by lia :cert (gt ((1 1))))))
		(theorem F blm_notIn1 ((B Q J class)) #"((pNat B /\ pNat Q) /\ blm_beside B Q) /\ (pNat J /\ paLT J u8) -> ~ pAdd Q J = B"
			'(Lmpd (Lsyl anr anl) (eord (exp (Lsyl blm_notUp (iand (iand (Lsyl anl anll) anlr) anr))) (exp (Lsyl blm_notDown (iand (iand (Lsyl anl anll) anlr) anr))))))
		(theorem F blm_notIn ((Q class) (b set)) #"(pNat b /\ pNat Q) /\ blm_beside b Q -> ~ seq_win Q u8 b"
			(named '(mtd (La1i (ax_mp tru notnot1)) (!! opsElim j (exp (sylc absurd (Lsyl blm_notIn1 (iand anl (iand (word_belowNat (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr))))) (Lsyl anr anr)))))))
		(theorem F pub blm_putOctet ((M Q V class) (b x set)) #"pNat b /\ blm_beside b Q -> bytes_at M b x -> bytes_at (blm_put M Q V) b x"
			(kept '(Lmpd anlr (Lsyl bi2 (sylc abp_atKeep (Lsyl blm_notIn (iand (iand (Lsyl anl anll) (Lsyl (Lsyl anl anl) anr)) (Lsyl anr anll))) (Lsyl blm_stored anr))))
				'(Lsyl bkM_atCongM (Lsyl ws_ifF anr))))

		# --Places in the arena at A
		# the word at Q starts at A + C or behind it, or ends at A + E or before it
		(def F blm_from ((A Q C class)) wff #"pNat Q /\ ~ paLT Q (pAdd A C)")
		(def F blm_below ((A Q E class)) wff #"pNat Q /\ ~ paLT (pAdd A E) (pAdd Q u8)")
		(theorem F blm_upOff ((A B Q D E class))
			#"((pNat A /\ (pNat D /\ pNat E)) /\ ~ paLT D E) /\ ((pNat B /\ ~ paLT B (pAdd A D)) /\ (pNat Q /\ ~ paLT (pAdd A E) (pAdd Q u8))) -> ~ paLT B (pAdd Q u8)"
			(proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(define (order d e) (list (list 'nat-a "pNat A") (list 'nat-d d) (list 'nat-e e)))
		(define ordered #"(pNat A /\ (pNat D /\ pNat E)) /\ ~ paLT D E")
		(theorem F pub blm_offUp ((A B Q D E class)) (str "(" ordered #") /\ (blm_from A B D /\ blm_below A Q E) -> pNat B /\ blm_off B Q")
			'(iand (Lsyl anl (Lsyl anl anr)) (orld blm_upOff)))
		(theorem F pub blm_offDown ((A B Q D E class)) (str "(" ordered #") /\ (blm_from A Q D /\ blm_below A B E) -> pNat B /\ blm_off B Q")
			'(iand (Lsyl anl (Lsyl anr anr)) (orrd blm_upOff)))
		(theorem F pub blm_fieldFrom ((A C class)) #"pNat A /\ pNat C -> blm_from A (pAdd A C) C" '(iand (sylc pAddNat anl anr) (Lsyl ordIrrefl (sylc pAddNat anl anr))))
		(theorem F blm_ends ((A C E class)) #"(pNat A /\ pNat C) /\ pAdd C u8 = E -> ~ paLT (pAdd A E) (pAdd (pAdd A C) u8)" (proof (by lia :cert ((0 1)))))
		(theorem F pub blm_fieldBelow ((A C E class)) #"(pNat A /\ pNat C) /\ pAdd C u8 = E -> blm_below A (pAdd A C) E" '(iand (sylc pAddNat anll anlr) blm_ends))
		(theorem F pub blm_leEq ((D class)) "pNat D -> ~ paLT D D" 'ordIrrefl)
		(theorem F pub blm_leLt ((D E class)) #"(pNat D /\ pNat E) /\ paLT E D -> ~ paLT D E" (proof (by lia :cert ((0 1)))))

		# --Sums that no word is too short for
		# K octets at A, the struct `arena` and the parts behind it
		(def F blm_room ((A K class)) wff #"(pNat A /\ pNat K) /\ (~ paLT u800000000000 (pAdd A K) /\ ~ paLT K blc_size_arena)")
		(theorem F blm_sumLow ((A K C class))
			#"((pNat A /\ pNat K) /\ (~ paLT u800000000000 (pAdd A K) /\ ~ paLT K blc_size_arena)) /\ (pNat C /\ paLT C u800000000000) -> pNat (pAdd A C) /\ paLT (pAdd A C) u1000000000000"
			(proof (by lia :cert (#false ((0 1) (2 1))))))
		(theorem F pub blm_sumField ((A K C class)) #"blm_room A K /\ (pNat C /\ paLT C u800000000000) -> cgr_sum A C (pAdd A C)" `(iand ,same (Lsyl obl_bits48 blm_sumLow)))
		(theorem F blm_sumOf ((A C D E class)) #"(pNat A /\ (pNat C /\ pNat D)) /\ pAdd C D = E -> pAdd (pAdd A C) D = pAdd A E" (proof (by lia :cert ((0 1)))))
		(theorem F pub blm_sumMore ((A K C D E class))
			#"blm_room A K /\ ((pNat C /\ pNat D) /\ (pAdd C D = E /\ (pNat E /\ paLT E u800000000000))) -> cgr_sum (pAdd A C) D (pAdd A E)"
			`(iand (Lsyl blm_sumOf (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl)) ,(pth 'anr 'anr 'anl)))
				(Lsyl obl_bits48 (Lsyl blm_sumLow (iand anl ,(pth 'anr 'anr 'anr))))))

		# --The words of blocks
		# that of the block B in the layout L, if it has 1
		(def F blm_words ((L B class) (dummy z w set)) class #"{z | E. w (pr B w e. L /\ z es. w)}")
		(def F blm_word ((L B class)) class "blm_set (blm_words L B)")
		(theorem F pub blm_wordSet ((L B class)) "xSet (blm_word L B)" 'blm_setSet)
		(theorem F blm_wordsAt ((L B class) (z set) (bound w set)) #"z ec. blm_words L B <-> E. w (pr B w e. L /\ z es. w)"
			'(!! mBeta d1 @ exeqd @ aneq2d elemEq))
		(theorem F blm_wordsAre ((P L class) (bound b w z c set)) #"yb_layout P L /\ pr b w e. L -> blm_words L b = w"
			(let* ((in (λ (e) `(Lsyl (!! eal z) (Lsyl (bi1i (!! df_cleq z)) ,e)))))
				`(Lsyl (bi2i (!! df_cleq z)) (!! iald z @ ibid
					(exp (Lmpd (Lsyl (bi1i (!! blm_wordsAt c)) anr) (!! opsElim c (exp
						(mpbid ,(in (mps '(!! abpD_layoutL b c w) (fst (up 2)) 'anrl (snd (up 2)))) (Lsyl (bi2i mMember) anrr))))))
					(exp (Lsyl (bi2i (!! blm_wordsAt c)) (!! xPut c ,V (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl anlr anl))
						(Lsyl (bi1i mMember) (mpbid ,(in '(opsSym anr)) anlr))))))))))
		(theorem F blm_wordBits ((w set)) "word_below word_mod64 w -> yb_bits u40 w"
			`(iand (La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64)))) (iand (Lsyl indNatCv anl) (Lsyl (bi2i (ordLtCongR abp_pow64)) anr))))
		(define F (congr-lemmas F '((blm_word 2 #f))))
		(theorem F blm_wordAt ((P L class) (bound b v w z c set)) #"yb_layout P L /\ pr b v e. P -> pr b (blm_word L b) e. L /\ yb_bits u40 (blm_word L b)"
			(let ((is `(mEqTrd (Lsyl blm_setIs (mpbird (Lsyl blm_setC ,(at 1 1)) (La1i ,V))) ,(at 1 1))))
				`(Lmpd (sylc (!! abpD_layoutB b v w) anl anr) (!! opsElim w (exp
					(Lmpd (Lsyl (!! blm_wordsAre b w z c) (iand anll anrl)) (exp (iand
						(sylc xElL (Lsyl xEq2 (opsSym ,is)) ,(pth 'anl 'anr 'anl))
						(mpbird ,(congr 'congr_yb_bits same is) (Lsyl blm_wordBits ,(pth 'anl 'anr 'anr)))))))))))
		(theorem F pub blm_blockWord ((P L B K class) (hB "xSet B") (hK "xSet K")) #"yb_layout P L /\ pr B K e. P -> pr B (blm_word L B) e. L /\ yb_bits u40 (blm_word L B)"
			(of-names '((b hB) (v hK)) '(imp (and (yb_layout P L) (wcel (pr b v) P)) (and (wcel (pr b (blm_word L b)) L) (yb_bits (u40) (blm_word L b)))) '(!! blm_wordAt b v w z c)))
		(theorem F blm_funAddr ((a set)) "T. -> abp_ybFunOp (yb_addr a)"
			(named (dis 1 17 (put-names '() `((c ,V)) (λ (lf eq) (lf '(= (yb_addr a) (yb_addr c)) same))))))
		(theorem F pub blm_doesAddr ((P L G M B S K class) (hB "xSet B") (hS "xSet S") (hK "xSet K"))
			#"yb_layout P L /\ pr B (pr S K) e. P -> obl_does P L (yb_addr B) G M (yb_code S) (blm_word L B)"
			(let ((word '(blm_blockWord hB (xSetP hS hK))))
				`(iand (La1i ,(of-names '((a hB)) '(abp_ybFunOp (yb_addr a)) '(ax_mp tru blm_funAddr)))
					(iand (Lsyl ,(of-names '((b hB) (s hS) (k hK) (w blm_wordSet)) '(imp (and (wcel (pr b (pr s k)) P) (wcel (pr b w) L)) (yb_op P L (yb_addr b) G M (pr (yb_code s) w) M (mz))) 'abp_opAddr)
							(iand anr (Lsyl anl ,word)))
						(Lsyl anl (Lsyl anr (Lsyl anr ,word)))))))
		(theorem F pub blm_leads ((P L R B S K M G N class) (b set) (hB "xSet B") (hS "xSet S") (hK "xSet K"))
			#"yb_layout P L /\ pr B (pr S K) e. P -> blp_ok P L R B M G b N -> blp_leads P L R (blm_word L B) M G b N"
			'(exp (Lsyl (!! blp_leadsTo i hB) (iand (Lsyl (Lsyl anl (blm_blockWord hB (xSetP hS hK))) anl) anr))))

		# --What a part of the compiler does to the memory
		# S has pairs of a start and an end; all words apart from those octets are the same in N as in M, and N has the octets of M
		(def F blm_clear ((B S class) (dummy u v set)) wff #"A. u A. v (pr u v e. S -> ~ paLT B v \/ ~ paLT u (pAdd B u8))")
		(def F blm_free ((B S class) (dummy u v set)) wff #"A. u A. v (pr u v e. S -> ~ paLT B v \/ ~ paLT u (pAdd B u1))")
		(def F blm_same ((S M N class) (dummy b x l set)) wff
			(str #"A. b A. x ((pNat b /\ blm_clear b S) -> mem_raw_loadRel M b u8 x -> mem_raw_loadRel N b u8 x) /\ "
				#"(A. b A. l (mem_raw_readable M b l -> mem_raw_readable N b l) /\ A. b A. x ((pNat b /\ blm_free b S) -> bytes_at M b x -> bytes_at N b x))"))
		(def F blm_span ((Q E class) (dummy u v set)) class #"relationClass u v (u = Q /\ v = E)")
		(def F blm_and ((S T class) (dummy z set)) class #"{z | z ec. S \/ z ec. T}")
))
