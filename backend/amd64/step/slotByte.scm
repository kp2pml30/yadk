(define-library (backend amd64 step slotByte)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step stepK) F) backend/amd64/step/stepK:)
		(prefix (only (backend amd64 step stepOp) F) backend/amd64/step/stepOp:)
		(only (model amd64 mem sem) bkM-lt bkM-nat bkM-suc)
		(only (backend amd64 block dcell) sApp sElim sExps sH))
	(export F env-slot)
	(begin
		(define F (unit "backend/amd64/step/slotByte"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/stepK:F)
		(import-unit F backend/amd64/step/stepOp:F)
		# Slots of the byte instructions, helper prefix `p4cB_`. `p4cB_env`: the machine is at slot `k`, phase `q` of node `(M, T)`
		(def F local p4cB_env ((L D class) (c0 tr p r m t k j M T q set)) wff
			#"p4c_ok L D /\ a64_cfg p r m tr t /\ x_state m p r /\ p4c_mem L D m /\ p = bk_addr k /\ k = p4c_idx L j M T q /\ (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q)")
		# `(env-slot th e ins more)`: the slot lemma `th` of `stepK` or `stepOp` at the projections `e` of `p4cB_env`
		(define (env-slot th e ins . more)
			(apply sApp (append (cons th (map e '(1 2 3 5 6 7 8))) (cons ins (cons (e 4) more)))))
		# A slot `E` of `LEN < 10` octets, then NOPs: the machine lands in the padding with the next slot's phase
		(theorem F p4cB_seq
			((L D class) (c0 tr p r m t k j M T q set) (E LEN class) (bound b z d e p2 r2 m2 i set)
				(nx #"pNat p -> bk_slot m p E -> ~ x_exitStep m p r b") (ne #"pNat p -> bk_slot m p E -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e")
				(nm #"pNat p -> bk_slot m p E -> ~ E. p2 E. r2 E. m2 x_mmapStep m p r p2 r2 m2")
				(nl #"pNat LEN") (ll #"paLT LEN bk_ten") (pd #"A. i (pNat i -> ~ paLT i LEN -> paLT i bk_ten -> x_at E i = bk_nopB)"))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q E -> A. p2 A. r2 A. m2 (bk_slot m p E -> p4_ins m p r p2 r2 m2 -> p2 = pAdd p LEN /\ ((x_seq m2 /\ A. i (word_below (ms u10) i -> x_word (x_reg r2 i))) /\ (p4c_mem L D m2 /\ p4c_ph L D c0 (ms k) r2 m2))) -> p4c_next L D c0 tr t"
			(let*
				((e (λ (i) `(Lsyl ,(sH 8 i) ,(sH 2 1)))) (src `(Lsyl anl ,(e 1)))
					(at (list src `(Lsyl anl ,(e 7)) `(Lsyl anr ,(e 7)) `(Lsyl anl ,(e 8)) `(Lsyl anr ,(e 8))))
					(IL (apply sApp (cons 'p4c_idxLt at)))
					(nk `(mpbird (Lsyl bNatCong ,(e 6)) (Lsyl anl ,IL)))
					(lk `(mpbird (Lsyl word_ltCongL ,(e 6)) (Lsyl anr ,IL)))
					(KE `(mEqTrd (Lsyl x_atCong ,(e 6)) ,(apply sApp (append (cons 'p4c_EAt at) (list (sH 2 2))))))
					(SL (sApp 'p4c_slotAt (e 1) (e 4) nk lk))
					(SLOT `(mpbid (bitrd (Lsyl bkK_k_bk_slot_1 (opsSym ,(e 5))) (Lsyl bkK_k_bk_slot_2 ,KE)) (Lsyl anl ,SL)))
					(np `(mpbird (Lsyl bNatCong ,(e 5)) (Lsyl bk_addrNat ,nk)))
					(RW (sApp 'p4cK_ripLt (e 1) nk lk '(La1i nl) '(La1i ll)))
					(G3 (λ (x) `(Lsyl ,x (Lsyl anl (Lsyl anl anl)))))
					(FF `(Lmpd (Lsyl anr anl) (Lmpd ,(G3 SLOT) (Lsyl anr (Lsyl anl anl)))))
					(PE `(mEqTrd (Lsyl anl ,FF) (Lsyl Taddeq1 ,(G3 (e 5)))))
					(INV
						(sApp 'p4cK_invPad 'anr
							`(iand (iand (Lsyl anll (Lsyl anr ,FF)) (mpbird (Lsyl bkK_wordC ,PE) (sylc bkK_31w (Lsyl anl ,(G3 RW)) (Lsyl anr ,(G3 RW)))))
								(Lsyl anlr (Lsyl anr ,FF)))
							`(Lsyl anrl (Lsyl anr ,FF)) (G3 `(iand (Lsyl bkS_Tfin ,nk) ,lk)) '(La1i nl) '(La1i ll) PE (G3 `(Lsyl anr ,SL))
							(G3 `(mpbird (sylc bkK_nopC ,KE (La1i mEqId)) (La1i pd))) `(Lsyl anrr (Lsyl anr ,FF))))
					(TRANS `(!! alimd p2 (!! alimd r2 (!! alimd m2 (exp (exp (!! iald t3 (exp ,INV)))))))))
				(with-dummies ()
					(sExps 2
						`(exp
							,(sApp 'p4cK_next `(anwl ,(e 2)) `(anwl (!! iald b (sylc nx ,np ,SLOT))) `(anwl (sylc ne ,np ,SLOT)) `(anwl (sylc nm ,np ,SLOT))
								`(Lmpd anr (anwl ,TRANS))))))))
		(theorem F p4cB_octW ((V class)) #"pNat V -> paLT V word_mod8 -> x_word V"
			`(exp (iand anl (bkS_Tsyl3 ordTrans anl anr (La1i ,(bkM-lt 256 18446744073709551616))))))
		# No exit, write or `mmap` call at a slot, from the first octet or from the lemmas of an instruction with the escape
		# octet
		(define (no-sys ns)
			(define (at p head . bs)
				(if (memq ns '(p4c_nsZx8 p4c_nsLoad8)) `(La1i (Lsyl ,p (,head ,ns ,@(if (eq? head '!) '(_ _ _) '()) ,@bs)))
					`(exp (Lsyl ,p (bkS_Tsyl3 (,head bk_noSys ,@(if (eq? head '!) '(_ _ _ _) '()) ,@bs) anr anl (La1i ,ns))))))
			(list (at 'anl '!! 'n 's 'u 'z 'd 'e) (at 'anr '! '(mz) '_ '_ '_ '_ '_ '_)
				(case ns
					((p4c_nsZx8) '(La1i p4c_nmZx8))
					((p4c_nsLoad8) '(La1i p4c_nmLoad8))
					(else `(exp (bkS_Tsyl3 p4c_noMmSlot anr anl (La1i ,ns)))))))
		# Register `J` of `S` is the quadword at `A`, the others are those of `R`
		(def F local p4cB_rdTo ((M A R S J class) (dummy x set)) wff #"E. x (a64_rd M A x /\ x_movEffect R S J x)")
		(theorem F p4cB_rdAt ((M A R S J class)) #"p4cB_rdTo M A R S J -> a64_rd M A (x_reg S J)"
			(with-dummies (aux1) '(!! eex x (mpbird (bkM_rdD (La1i mEqId) (La1i mEqId) (Lsyl anl anr)) anl))))
		(theorem F p4cB_stRd ((M N K A R S J class) (bound j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> p4cB_rdTo K A R S J -> x_state M N S"
			(sExps 4
				`(Lmpd ,(sH 4 4)
					,(sElim '(x) (apply sApp `(bkK_stMov ,@(map (λ (k) `(Lsyl ,(sH 4 k) anl)) '(1 2 3)) (Lsyl bkM_rdWord (Lsyl anl anr)) (Lsyl anr anr)))))))
		# `(reg-slot ex ns len pad st word)`: an instruction that writes 1 register, by its execution lemma `ex`. `word`
		# is `#f` where the effect says that the register gets a word
		(define (reg-slot ex ns len pad st word)
			(let*
				((e (λ (i) `(Lsyl ,(sH 8 i) ,(sH 2 1)))) (u (λ (p) `(Lsyl ,p (Lsyl anl (Lsyl anl anl))))) (fx `(sylc ,ex anlr anr))
					(MM `(Lsyl anlr ,fx)) (X (λ (i) (u (e i)))) (EFF (if (eq? ex 'p4c_exLoad8) `(Lsyl anrr ,fx) `(Lsyl anr ,fx))))
				(sExps 2
					`(exp
						,(sApp `(p4cB_seq ,@(no-sys ns) ,(bkM-nat len) ,(bkM-lt len 10) (!! ax_gen i ,pad)) `(anwl ,(sH 2 1)) `(anwl ,(sH 2 2))
							`(Lsyl alcom
								(Lmpd anr
									(anwl
										(!! alimd r2
											(exp
												(!! iald p2
													(!! iald m2
														(exp
															(exp
																(iand (Lsyl anll ,fx)
																	(iand
																		(iand (mpbird (Lsyl bkK_k_x_seq_0 ,MM) (Lsyl anll ,(X 3)))
																			(Lsyl anr ,(apply sApp `(,st (Lsyl anll ,(X 3)) (Lsyl anlr ,(X 3)) (Lsyl anr ,(X 3)) ,@(if word (list (word fx (X 3))) '()) ,EFF))))
																		(iand (mpbird (Lsyl p4cK_mM ,MM) ,(X 4))
																			(mpbird (Lsyl p4cK_phM ,MM) (Lmpd ,EFF (Lsyl anr (Lsyl anl anl)))))))))))))))))))))
		(define (reg-word i)
			(λ (fx st) `(bkU_regW ,st (La1i ,(bkM-nat i)) (La1i (mpbir (ordLtCongR ,(bkM-suc 16)) ,(bkM-lt i 17))))))
		(theorem F p4cB_shl32 ((L D class) (c0 tr p r m t k j M T q set) (bound r2 set))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q p4_eShl32 -> A. r2 (a64_arith r r2 x_rcx (p4_shl32 r) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(reg-slot 'p4c_exShl32 'p4c_nsShl32 4 'bk_padE4 'bkK_stArith
					(λ (fx st) `(Lsyl bkP3_wrapW (sylc pMulNat (Lsyl anl ,((reg-word 1) fx st)) (La1i ,(bkM-nat 4294967296))))))))
		(theorem F p4cB_zx8 ((L D class) (c0 tr p r m t k j M T q set) (bound r2 set))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q p4_eZx8 -> A. r2 (x_movEffect r r2 x_rax (p4_al r) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(reg-slot 'p4c_exZx8 'p4c_nsZx8 3 'bk_padE3 'bkK_stMov
					(λ (fx st) `(Lmpd (Lsyl wrLe_byte (Lsyl anl ,((reg-word 0) fx st))) (La1i (imp p4cB_octW)))))))
		(theorem F p4cB_load8 ((L D class) (c0 tr p r m t k j M T q set) (bound r2 set))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q p4_eLoad8 -> A. r2 (x_movEffect r r2 x_rax (x_codeAt m (p4_idx r) mz) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(reg-slot 'p4c_exLoad8 'p4c_nsLoad8 4 'bk_padE4 'bkK_stMov
					(λ (fx st) `(Lmpd (Lsyl anl (Lsyl anr ,fx)) (La1i (Lsyl (imp p4cB_octW) (iand anlr anr))))))))
		(theorem F p4cB_load64 ((L D class) (c0 tr p r m t k j M T q set) (bound r2 set))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q p4_eLoad64 -> A. r2 (p4cB_rdTo m (p4_idx r) r r2 x_rax -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				(reg-slot 'p4c_exLoad64 'p4c_nsLoad64 4 'bk_padE4 'p4cB_stRd #f)))
		# `(wr-slot ex ns len pad)`: an instruction that writes memory
		(define (wr-slot ex ns len pad)
			(let*
				((e (λ (i) `(Lsyl ,(sH 8 i) ,(sH 2 1)))) (u (λ (p) `(Lsyl ,p (Lsyl anl (Lsyl anl anl))))) (fx `(sylc ,ex anlr anr))
					(R `(Lsyl anlr ,fx)) (W `(Lsyl anr ,fx))
					(C `(Lmpd ,W (Lsyl anr (Lsyl anl anl)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(sExps 2
						`(exp
							,(sApp `(p4cB_seq ,@(no-sys ns) ,(bkM-nat len) ,(bkM-lt len 10) (!! ax_gen i ,pad))
								`(anwl ,(sH 2 1)) `(anwl ,(sH 2 2))
								`(!! iald p2
									(!! iald r2
										(Lmpd anr
											(anwl
												(!! alimd m2
													(exp
														(exp
															(exp
																(iand (Lsyl anll ,fx)
																	(iand (iand (Lsyl anll (Lsyl anl ,W)) (Lsyl anr ,(sApp 'bkK_stSame `(Lsyl anll ,(u (e 3))) `(Lsyl anlr ,(u (e 3))) `(Lsyl anr ,(u (e 3))) R)))
																		(iand (Lsyl anl ,C) (mpbird (Lsyl p4cK_phR ,R) (Lsyl anr ,C)))))))))))))))))))
		(theorem F p4cB_store8 ((L D class) (c0 tr p r m t k j M T q set) (bound m2 set))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q p4_eStore8 -> A. m2 (p4_wr8 m (p4_idx r) (p4_al r) m2 -> p4c_mem L D m2 /\ p4c_ph L D c0 (ms k) r m2) -> p4c_next L D c0 tr t"
			(wr-slot 'p4c_exStore8 'p4c_nsStore8 3 'bk_padE3))
		(theorem F p4cB_store64 ((L D class) (c0 tr p r m t k j M T q set) (bound m2 set))
			#"p4cB_env L D c0 tr p r m t k j M T q -> p4c_ins L D j M T q p4_eStore64 -> A. m2 (a64_wr m (p4_idx r) (x_reg r x_rax) m2 -> p4c_mem L D m2 /\ p4c_ph L D c0 (ms k) r m2) -> p4c_next L D c0 tr t"
			(wr-slot 'p4c_exStore64 'p4c_nsStore64 4 'bk_padE4))))
