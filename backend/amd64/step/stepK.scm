(define-library (backend amd64 step stepK)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step flow) F) backend/amd64/step/flow:)
		(prefix (only (backend amd64 block stepK) F) backend/amd64/block/stepK:)
		(only (model yair irSem) sem-unfold)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat)
		(only (backend amd64 block bkLcong) bkLc-cong bkLc-lemma)
		(prefix (only (backend amd64 step table) bkLc-tab) table:)
		(only (backend amd64 block encM) bkMp)
		(only (backend amd64 block sNode) bkA bkE bkS_nApp)
		(only (backend amd64 block table) bkL-tu)
		(only (backend amd64 step inv) p4c-inj p4c-facts))
	(export F bkLc-tab p4cK-sinj)
	(begin
		(define F (unit "backend/amd64/step/stepK"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/flow:F)
		(import-unit F backend/amd64/block/stepK:F)
		(define bkLc-tab
			(fold (λ (tab e) (apply bkLc-lemma (cons tab e))) table:bkLc-tab
				(list
					'(pMul Tmuleq1 Tmuleq2) '(pAdd Taddeq1 Taddeq2) '(x_at bkK_k_x_at_0 x_atCong) '(x_offset bkK_k_x_offset_0) '(x_len bkK_k_x_len_0) '(x_byte bkK_k_x_byte_0 bkK_k_x_byte_1)
					(list 'a64_rd 'bkK_k_a64_rd_0 mm1-undef mm1-undef) '(x_seq bkK_k_x_seq_0)
					(list 'bk_srcAt mm1-undef mm1-undef 'bkK_k_bk_srcAt_2 'bkK_k_bk_srcAt_3 mm1-undef mm1-undef mm1-undef))))
		(theorem F p4cK_invC ((L D class) (c0 tr a b set))
			#"a =s b -> (p4c_inv L D c0 tr a <-> p4c_inv L D c0 tr b)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd p @ !! exeqd r @ !! exeqd m @ aneq1d bkK_cfgC)))
		(theorem F p4cK_okU ((L D class) (c0 tr p r m p2 r2 m2 t2 set) (bound t3 set))
			#"(p4_ins m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> p4c_inv L D c0 tr t3)) -> a64_cfg p2 r2 m2 tr t2 /\ p4_ins m p r p2 r2 m2 -> p4c_inv L D c0 tr t2"
			'(exp @ Lmpd (Lsyl anl anr) @ Lsyl (!! get t3 @ bi1d @ imeqd bkK_cfgC p4cK_invC) @ Lmpd
				(Lsyl anr anr) anl))
		# An `mmap` call at the configuration of `p r m` is from the image: there is none, or `m` is the image
		(theorem F p4cK_mmNo ((L D class) (tr p r m t set) (bound p3 r3 m3 u p2 r2 m2 set))
			#"a64_cfg p r m tr t -> ~ E. p2 E. r2 E. m2 x_mmapStep m p r p2 r2 m2 -> A. p3 A. r3 A. m3 A. u (a64_cfg p3 r3 m3 u t -> E. p2 E. r2 E. m2 x_mmapStep m3 p3 r3 p2 r2 m2 -> m3 = p4c_image L D)"
			(let ((inj '(sylc bk_cfgInj (anwll anl) anlr)))
				`(exp (!! iald p3 (!! iald r3 (!! iald m3 (!! iald u (exp (exp (sylc absurd (anwll anr)
					(mpbird (Lsyl (!! exeqd p2 (!! exeqd r2 (!! exeqd m2 (p4cX_mmD (Lsyl anrl anr) anl (Lsyl anl anr))))) ,inj) anr)))))))))))
		(theorem F p4cK_mmIm ((L D class) (tr p r m t set) (bound p3 r3 m3 u p2 r2 m2 set))
			#"a64_cfg p r m tr t -> m = p4c_image L D -> A. p3 A. r3 A. m3 A. u (a64_cfg p3 r3 m3 u t -> E. p2 E. r2 E. m2 x_mmapStep m3 p3 r3 p2 r2 m2 -> m3 = p4c_image L D)"
			'(exp (!! iald p3 (!! iald r3 (!! iald m3 (!! iald u (exp (exp (mEqTrd (opsSym (Lsyl anrl (Lsyl anr (sylc bk_cfgInj (anwll anl) anlr)))) (anwll anr))))))))))
		# A configuration whose instruction is silent and keeps the invariant, and which is no `exit`, write or `mmap` call
		(theorem F p4cK_next ((L D class) (c0 tr p r m t set) (bound t3 p2 r2 m2 b z d e set))
			#"a64_cfg p r m tr t -> A. b ~ x_exitStep m p r b -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e -> ~ E. p2 E. r2 E. m2 x_mmapStep m p r p2 r2 m2 -> A. p2 A. r2 A. m2 (p4_ins m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> p4c_inv L D c0 tr t3)) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((cf (bkA 5 1)) (nx (bkA 5 2)) (ne (bkA 5 3)) (nm (bkA 5 4)) (ok (bkA 5 5)))
					(refine
						(bkE 5
							`(iand
								(!! iald t2 (exp (Lmpd (sylc p4c_stepCases (anwl ,cf) anr) (eord (exp (Lmpd anr (Lsyl (Lsyl (!! bkK_al2ex p2) (alimi (Lsyl (!! bkK_al2ex r2) (alimi (Lsyl (!! bkK_al2ex m2) (alimi p4cK_okU)))))) (anwll ,ok)))) (eord (exp (sylc absurd (anwll ,ne) anr)) (exp (sylc absurd (anwll ,nm) (Lsyl p4c_mmEx anr))))))))
								(iand (!! iald p3 (!! iald r3 (!! iald m3 (!! iald u (!! iald bit (exp (exp (sylc absurd (Lsyl (!! get b (bi1d (noteqd bkK_exitB))) (anwll ,nx)) (mpbird (bkS_Tsyl3 bkK_exitC (Lsyl anrl (Lsyl anr (sylc bk_cfgInj (anwll ,cf) anlr))) (Lsyl anl (sylc bk_cfgInj (anwll ,cf) anlr)) (Lsyl anl (Lsyl anr (sylc bk_cfgInj (anwll ,cf) anlr)))) anr))))))))) (sylc p4cK_mmNo ,cf ,nm))))))))
		# After the instruction of slot `k`, rip `p` is in its NOP padding at offset `J` with the next slot's phase
		(theorem F p4cK_phC ((L D class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_ph L D c0 Xc r m <-> p4c_ph L D c0 Yc r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_ph 3))))
		# `t` proves disjunct `j` of `p4c_sph`; the result proves `p4c_sph`
		(define (p4cK-sinj j t) (p4c-inj j (length p4c-facts) t))
		# Congruences of `p4c_sph`, by `d fs` for the slots with facts `fs` and `nul` for those without; of `p4c_pa`,
		# with `fc f` for each fact `f` and `ph` for `p4c_ph`
		(define (p4cK-paDisj d nul)
			(let ((ds (map (λ (fs) (if (null? fs) nul (d fs))) p4c-facts)))
				(fold (λ (acc x) (list 'oreqd acc x)) (car ds) (cdr ds))))
		(define (p4cK-paCong fc ph)
			(list 'oreqd
				(p4cK-paDisj (λ (fs) (list 'aneq2d (fold (λ (acc f) (list 'aneqd acc (fc f))) (fc (car fs)) (cdr fs)))) 'biidd) ph))
		(theorem F p4cK_paC ((L D class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_pa L D c0 Xc r m <-> p4c_pa L D c0 Yc r m)"
			(list 'oreqd (p4cK-paDisj (λ (fs) '(aneq1d Teqeq1)) 'Teqeq1) 'p4cK_phC))
		(theorem F p4cK_invPad ((L D class) (c0 tr t2 k set) (J class) (bound p r m i set))
			#"a64_cfg p r m tr t2 -> x_state m p r -> p4c_mem L D m -> word_below (p4c_total L) k -> pNat J -> paLT J bk_ten -> p = pAdd (bk_addr k) J -> bytes_seq (x_at (p4c_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) -> p4c_ph L D c0 (ms k) r m -> p4c_inv L D c0 tr t2"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 10 n))) (up (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anl anr)))))
						(Pj '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))))
					(let* ((Pk (list 'Lsyl '(bi2i mSetEq) '(Lsyl anll anr))))
						(let*
							((CONG (list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx '(Lsyl anll anr)) (list 'aneqd (list 'Lsyl 'bNatCong Pj) (list 'Lsyl 'word_ltCongL Pj))) (list 'aneqd (list 'Lsyl 'Teqeq2 (list 'Taddeqd (list 'Lsyl 'bkLc_k_bk_addr_0 Pk) Pj)) (list 'aneqd (list 'Lsyl 'bkM_seqCongM (list 'Lsyl 'x_atCong Pk)) (list 'aneqd (list 'sylc 'bkK_nopC (list 'Lsyl 'x_atCong Pk) Pj) (list 'Lsyl 'p4cK_paC (list 'Lsyl 'Tsuceq Pk))))))))
							(let*
								((BODY (list 'mpbird CONG (list 'iand (list 'iand (up (h 4)) (list 'iand (up (h 5)) (up (h 6)))) (list 'iand (up (h 7)) (list 'iand (up (h 8)) (list 'iand (up (h 9)) (list 'Lsyl 'orr (up (h 10))))))))))
								(refine (bkE 10 (list 'Lsyl '(!! iex p) (list 'Lsyl '(!! iex r) (list 'Lsyl '(!! iex m) (list 'iand (h 1) (list 'iand (list 'iand (h 2) (h 3)) (list 'orrd (list '!! 'put 'k1 (list 'exp (list '!! 'opsUseNat 'j2 (list 'Lsyl (h 5) 'anr) (list '!! 'put 'j1 (list 'exp BODY)))))))))))))))))))
		# A slot instruction of `LEN < 10` octets followed by NOPs, which lands in the padding with the next slot's phase
		(theorem F p4cK_seq ((L D class) (c0 tr p r m t k j M T q set) (E LEN class) (bound p2 r2 m2 i set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q E -> p4c_mem L D m -> ~ x_at E mz = x_escape -> pNat LEN -> paLT LEN bk_ten -> A. i (pNat i -> ~ paLT i LEN -> paLT i bk_ten -> x_at E i = bk_nopB) -> A. p2 A. r2 A. m2 (bk_slot m p E -> p4_ins m p r p2 r2 m2 -> (p2 = pAdd p LEN /\ (x_state m2 p2 r2 /\ p4c_mem L D m2)) /\ p4c_ph L D c0 (ms k) r2 m2) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 5)) (R6 (h 6)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 4)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 4)) (bkS_nApp 'p4c_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 7))))))
								(let* ((SL (bkS_nApp 'p4c_slotAt (list (h 1) (h 8) nk lk)))) (let* ((SLOT (list 'mpbid (list 'bitrd (list 'Lsyl 'bkK_k_bk_slot_1 (list 'opsSym (h 3))) (list 'Lsyl 'bkK_k_bk_slot_2 KE)) (list 'Lsyl 'anl SL))) (np (list 'mpbird (list 'Lsyl 'bNatCong (h 3)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((NS (bkS_nApp 'bk_noSys (list SLOT np (h 9))))) (let* ((G3 (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl)))))) (let* ((FF (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (G3 SLOT) '(Lsyl anr (Lsyl anl anl)))))) (let* ((INV (bkS_nApp 'p4cK_invPad (list 'anr (list 'Lsyl 'anrl (list 'Lsyl 'anl FF)) (list 'Lsyl 'anrr (list 'Lsyl 'anl FF)) (G3 (list 'iand (list 'Lsyl 'bkS_Tfin nk) lk)) (G3 (h 10)) (G3 (h 11)) (list 'mEqTrd (list 'Lsyl 'anll FF) (list 'Lsyl 'Taddeq1 (G3 (h 3)))) (G3 (list 'Lsyl 'anr SL)) (G3 (list 'mpbird (list 'sylc 'bkK_nopC KE '(La1i mEqId)) (h 12))) (list 'Lsyl 'anr FF))))) (let* ((TRANS (list '!! 'alimd 'p2 (list '!! 'alimd 'r2 (list '!! 'alimd 'm2 (list 'exp (list 'exp (list '!! 'iald 't3 (list 'exp INV))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkE 12 (list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'anwl TRANS)) (list 'Lmpd (list 'anwl (bkS_nApp 'p4c_noMmSlot (list SLOT np (h 9)))) (list 'Lmpd (list 'anwl (bkS_nApp 'bkK_noEmit (list SLOT np (h 9)))) (list 'Lmpd (list 'anwl (list '!! 'iald 'b (list 'Lsyl 'anl NS))) (list 'Lsyl 'p4cK_next (list 'anwl (h 2)))))))))))))))))))))))
		# The positions of the invariant, and a slot instruction that reaches one of them
		(def F local p4cK_pos ((L D class) (c0 p r m set) (dummy i j k set)) wff
			#"(p = x_entry /\ m = p4c_image L D) \/ p = mz \/ E. k (p = bk_addr k /\ p4c_pa L D c0 k r m) \/ E. k E. j ((word_below (p4c_total L) k /\ (pNat j /\ paLT j bk_ten)) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (p4c_E L D) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) /\ p4c_pa L D c0 (ms k) r m))))")
		(theorem F p4cK_invI ((L D class) (c0 tr t2 set) (bound p r m set))
			#"a64_cfg p r m tr t2 -> x_state m p r -> p4c_mem L D m -> p4cK_pos L D c0 p r m -> p4c_inv L D c0 tr t2"
			(with-dummies (aux1 aux2 aux3)
				(bkE 4
					(list 'Lsyl '(!! iex p)
						(list 'Lsyl '(!! iex r)
							(list 'Lsyl '(!! iex m)
								(list 'iand (bkA 4 1) (list 'iand (list 'iand (bkA 4 2) (bkA 4 3)) (bkA 4 4)))))))))
		(theorem F p4cK_posDead ((L D class) (c0 p r m set)) #"p = mz -> p4cK_pos L D c0 p r m"
			(with-dummies (aux1 aux2 aux3) '(Lsyl orl @ Lsyl orl orr)))
		(theorem F p4cK_posSlotA ((L D class) (c0 p r m k set))
			#"p = bk_addr k -> p4c_pa L D c0 k r m -> p4cK_pos L D c0 p r m"
			(with-dummies (aux1 aux2)
				'(exp @ Lsyl orl @ Lsyl orr @ !! put k2 @ exp @ mpbird
					(aneqd (Lsyl Teqeq2 @ Lsyl bkLc_k_bk_addr_0 @ Lsyl (bi2i mSetEq) anl)
						(Lsyl p4cK_paC @ Lsyl (bi2i mSetEq) anl)) anr)))
		(theorem F p4cK_posSlot ((L D class) (c0 p r m k set))
			#"p = bk_addr k -> p4c_ph L D c0 k r m -> p4cK_pos L D c0 p r m"
			'(exp @ sylc p4cK_posSlotA anl @ Lsyl orr anr))
		(theorem F p4cK_posPadA ((L D class) (c0 p r m k set) (J class) (bound i set))
			#"word_below (p4c_total L) k -> pNat J -> paLT J bk_ten -> p = pAdd (bk_addr k) J -> bytes_seq (x_at (p4c_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) -> p4c_pa L D c0 (ms k) r m -> p4cK_pos L D c0 p r m"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 7 n))) (up (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anl anr)))))
						(Pj '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))))
					(let* ((Pk (list 'Lsyl '(bi2i mSetEq) '(Lsyl anll anr))))
						(let*
							((CONG (list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx '(Lsyl anll anr)) (list 'aneqd (list 'Lsyl 'bNatCong Pj) (list 'Lsyl 'word_ltCongL Pj))) (list 'aneqd (list 'Lsyl 'Teqeq2 (list 'Taddeqd (list 'Lsyl 'bkLc_k_bk_addr_0 Pk) Pj)) (list 'aneqd (list 'Lsyl 'bkM_seqCongM (list 'Lsyl 'x_atCong Pk)) (list 'aneqd (list 'sylc 'bkK_nopC (list 'Lsyl 'x_atCong Pk) Pj) (list 'Lsyl 'p4cK_paC (list 'Lsyl 'Tsuceq Pk))))))))
							(let*
								((BODY (list 'mpbird CONG (list 'iand (list 'iand (up (h 1)) (list 'iand (up (h 2)) (up (h 3)))) (list 'iand (up (h 4)) (list 'iand (up (h 5)) (list 'iand (up (h 6)) (up (h 7)))))))))
								(refine (bkE 7 (list 'orrd (list '!! 'put 'k1 (list 'exp (list '!! 'opsUseNat 'j2 (list 'Lsyl (h 2) 'anr) (list '!! 'put 'j1 (list 'exp BODY))))))))))))))
		(theorem F p4cK_posPad ((L D class) (c0 p r m k set) (J class) (bound i set))
			#"word_below (p4c_total L) k -> pNat J -> paLT J bk_ten -> p = pAdd (bk_addr k) J -> bytes_seq (x_at (p4c_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) -> p4c_ph L D c0 (ms k) r m -> p4cK_pos L D c0 p r m"
			(bkE 7 (bkS_nApp 'p4cK_posPadA (append (map (λ (n) (bkA 7 n)) '(1 2 3 4 5 6)) (list (list 'Lsyl 'orr (bkA 7 7)))))))
		# A slot `k` holding `E`, whose instruction reaches a position of the invariant
		(theorem F p4cK_stepE ((L D class) (c0 tr p r m t k set) (E class) (bound p2 r2 m2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> p = bk_addr k -> pNat k -> paLT k (p4c_total L) -> x_at (p4c_E L D) k = E -> p4c_mem L D m -> ~ x_at E mz = x_escape -> A. p2 A. r2 A. m2 (bk_slot m p E -> p4_ins m p r p2 r2 m2 -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 8 n))) (nk (h 4)) (lk (h 5)) (KE (h 6))
						(SL (bkS_nApp 'p4c_slotAt (list (h 1) (h 7) nk lk)))
						(SLOT (list 'mpbid (list 'bitrd (list 'Lsyl 'bkK_k_bk_slot_1 (list 'opsSym (h 3))) (list 'Lsyl 'bkK_k_bk_slot_2 KE)) (list 'Lsyl 'anl SL)))
						(np (list 'mpbird (list 'Lsyl 'bNatCong (h 3)) (list 'Lsyl 'bk_addrNat nk)))
						(NS (bkS_nApp 'bk_noSys (list SLOT np (h 8))))
						(G3 (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl)))))
						(FF (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (G3 SLOT) '(Lsyl anr (Lsyl anl anl)))))
						(INV (bkS_nApp 'p4cK_invI (list 'anr (list 'Lsyl 'anll FF) (list 'Lsyl 'anlr FF) (list 'Lsyl 'anr FF))))
						(TRANS (list '!! 'alimd 'p2 (list '!! 'alimd 'r2 (list '!! 'alimd 'm2 (list 'exp (list 'exp (list '!! 'iald 't3 (list 'exp INV)))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
						(bkE 8
							(list 'exp
								(list 'Lmpd (list 'Lmpd 'anr (list 'anwl TRANS))
									(list 'Lmpd (list 'anwl (bkS_nApp 'p4c_noMmSlot (list SLOT np (h 8))))
										(list 'Lmpd (list 'anwl (bkS_nApp 'bkK_noEmit (list SLOT np (h 8))))
											(list 'Lmpd (list 'anwl (list '!! 'iald 'b (list 'Lsyl 'anl NS))) (list 'Lsyl 'p4cK_next (list 'anwl (h 2)))))))))))))
		(theorem F p4cK_step ((L D class) (c0 tr p r m t k j M T q set) (E class) (bound p2 r2 m2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q E -> p4c_mem L D m -> ~ x_at E mz = x_escape -> A. p2 A. r2 A. m2 (bk_slot m p E -> p4_ins m p r p2 r2 m2 -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 9 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 5)) (R6 (h 6)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 4)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 4)) (bkS_nApp 'p4c_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 7))))))
								(refine (bkE 9 (bkS_nApp 'p4cK_stepE (list (h 1) (h 2) (h 3) nk lk KE (h 8) (h 9)))))))))))
		# The frame cell of an argument is a natural address below `2^31`
		(theorem F p4cK_caLt ((L D C class))
			#"p4c_ok L D -> pNat C -> paLT C (bk_ncells (p4_old D)) -> pNat (p4c_ca L C) /\ paLT (p4c_ca L C) u80000000"
			(let* ((nca '(sylc p4c_caNat (Lsyl anl anll) anlr)))
				(bkE 3
					`(iand ,nca
						(bkS_Tsyl3 ordTrans ,nca
							(mpbid (Lsyl word_ltCongL (Dadd02 ,nca))
								(bkS_Tsyl3 wrW_ltAddL (La1i pZeroNat) ,nca (La1i ,(bkM-lt 0 8))))
							(bkS_Tsyl3 p4c_caLt (Lsyl p4c_okLayout anll) anlr anr))))))
		(theorem F p4cK_xaLt ((L D J M T Y class) (x set))
			#"p4c_ok L D -> p4c_arg L J M T x Y -> ~ paLT bk_fs (bk_en L J M T) -> pNat (p4c_xa L (bk_en L J M T) x) /\ paLT (p4c_xa L (bk_en L J M T) x) u80000000"
			(mm1-proof
				(let*
					((ok '(Lsyl anll (Lsyl anl anl))) (lfs '(Lsyl anr (Lsyl anl anl)))
						(xe '(Lsyl anl (Lsyl anr anl))) (lt '(Lsyl anrl (Lsyl anr anl)))
						(nd '(Lsyl indNatCv (Lsyl anl anr))) (eq '(Lsyl anr anr)))
					(let* ((nn (list 'Lsyl 'indNatCv (list 'sylc 'bkS_fltFin lt '(La1i bkS_enNat)))))
						(let* ((ndn (list 'sylc 'pAddNat nd nn)))
							(let*
								((ceq (list 'mEqTrd (list 'bkS_nadd1 ndn) (list 'mEqTrd (list 'opsSym (list 'sylc 'pAddS nd nn)) (list 'mEqTrd (list 'Daddcom nd (list 'Lsyl 'pSuccNat nn)) eq)))))
								(let* ((dlt (list 'bkS_Tsyl3 'bkL_leLt nd (list 'sylc 'bkL_addLe nd nn) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'opsSym (list 'bkS_nadd1 ndn)) ceq)) (list 'Lsyl 'ordLtSuccSelf ndn))))) (let* ((dc (list 'bkS_Tsyl3 'wrW_ltAddR nd '(La1i (ax_mp bkL_lenNat bkMe_mulNat)) (bkS_nApp 'bkK_ltNle (list nd dlt lfs '(La1i bkS_enNat) (list 'La1i (bkM-nat 64))))))) (let* ((xa (list 'mEqTrd (list 'Lsyl 'p4cS_fxaCong xe) (list 'bkS_Tsyl3 'p4c_xaCell nn nd ceq)))) (let* ((cl (list 'bkS_Tsyl3 'p4cK_caLt ok nd dc))) (refine (bkE 3 (list 'Lmpd (list 'Lsyl 'p4cS_argTy (bkA 3 2)) (list '!! 'opsElim 'n (list 'exp (list 'Lmpd '(Lsyl anrl anr) (list '!! 'opsElim 'd (list 'exp (list 'iand (list 'mpbird (list 'Lsyl 'bNatCong xa) (list 'Lsyl 'anl cl)) (list 'mpbird (list 'Lsyl 'word_ltCongL xa) (list 'Lsyl 'anr cl)))))))))))))))))))))
		(theorem F p4cK_rdA ((M X Xc Yc class)) #"Xc = Yc -> (a64_rd M Xc X <-> a64_rd M Yc X)" '(bkS_frdD Lid (La1i mEqId)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'a64_rd 'bkK_k_a64_rd_0 'p4cK_rdA mm1-undef))
		(theorem F p4cK_mM ((L D class) (m m2 set)) #"m = m2 -> (p4c_mem L D m <-> p4c_mem L D m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'p4c_mem 2))))
		(theorem F p4cK_frM ((L D J M T class) (g m m2 set))
			#"m = m2 -> (p4c_frame L D J M T g m <-> p4c_frame L D J M T g m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'p4c_frame 6))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_frame mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef 'p4cK_frM))
		(theorem F p4cK_woM ((L D class) (w m m2 set)) #"m = m2 -> (p4c_world L D w m <-> p4c_world L D w m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) (bkLc-cong bkLc-tab 'p4c_world 3))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_world mm1-undef mm1-undef mm1-undef 'p4cK_woM))
		(theorem F p4cK_heM ((L D class) (c0 set) (J M T class) (g w s m m2 set))
			#"m = m2 -> (p4c_here L D c0 J M T g w s m <-> p4c_here L D c0 J M T g w s m2)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_here 9)))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_here mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef mm1-undef 'p4cK_heM))
		(theorem F p4cK_pMem ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phMem L D c0 J M T Q r m <-> p4c_phMem L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'p4c_phMem 8))))
		(theorem F p4cK_pImm ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phImm L D c0 J M T Q r m <-> p4c_phImm L D c0 J M T Q r m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phImm 8))))
		(theorem F p4cK_pBin ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phBin L D c0 J M T Q r m <-> p4c_phBin L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phBin 8))))
		(theorem F p4cK_pExit ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phExit L D c0 J M T Q r m <-> p4c_phExit L D c0 J M T Q r m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'p4c_phExit 8))))
		(theorem F p4cK_pJmp ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phJmp L D c0 J M T Q r m <-> p4c_phJmp L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'p4c_phJmp 8))))
		(theorem F p4cK_pBr ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phBr L D c0 J M T Q r m <-> p4c_phBr L D c0 J M T Q r m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phBr 8))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phImm mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'p4cK_pImm))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phBin mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'p4cK_pBin))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phMem mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'p4cK_pMem))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phExit mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'p4cK_pExit))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phJmp mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'p4cK_pJmp))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phBr mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'p4cK_pBr))
		(theorem F p4cK_pImmR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phImm L D c0 J M T Q r m <-> p4c_phImm L D c0 J M T Q r2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phImm 7))))
		(theorem F p4cK_pBinR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phBin L D c0 J M T Q r m <-> p4c_phBin L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
					(bkLc-cong bkLc-tab 'p4c_phBin 7))))
		(theorem F p4cK_pMemR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phMem L D c0 J M T Q r m <-> p4c_phMem L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'p4c_phMem 7))))
		(theorem F p4cK_pExitR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phExit L D c0 J M T Q r m <-> p4c_phExit L D c0 J M T Q r2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'p4c_phExit 7))))
		(theorem F p4cK_pJmpR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phJmp L D c0 J M T Q r m <-> p4c_phJmp L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'p4c_phJmp 7))))
		(theorem F p4cK_pBrR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phBr L D c0 J M T Q r m <-> p4c_phBr L D c0 J M T Q r2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phBr 7))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phImm mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pImmR 'p4cK_pImm))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phBin mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pBinR 'p4cK_pBin))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phMem mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pMemR 'p4cK_pMem))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phExit mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pExitR 'p4cK_pExit))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phJmp mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pJmpR 'p4cK_pJmp))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phBr mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pBrR 'p4cK_pBr))
		(theorem F p4cK_pByte ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (p4c_phByte L D c0 J M T Q r m <-> p4c_phByte L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkLc-cong bkLc-tab 'p4c_phByte 8))))
		(theorem F p4cK_pByteR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (p4c_phByte L D c0 J M T Q r m <-> p4c_phByte L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30)
					(bkLc-cong bkLc-tab 'p4c_phByte 7))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_phByte mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'p4cK_pByteR 'p4cK_pByte))
		(theorem F p4cK_phR ((L D class) (c0 set) (K class) (r r2 m set))
			#"r = r2 -> (p4c_ph L D c0 K r m <-> p4c_ph L D c0 K r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27)
					(bkLc-cong bkLc-tab 'p4c_ph 4))))
		(theorem F p4cK_phM ((L D class) (c0 set) (K class) (r m m2 set))
			#"m = m2 -> (p4c_ph L D c0 K r m <-> p4c_ph L D c0 K r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(bkLc-cong bkLc-tab 'p4c_ph 5))))
		(theorem F p4cK_grownW ((M N class) (m m2 set) (bound i set)) #"m = m2 -> (x_grown M N m <-> x_grown M N m2)"
			'(aneqd (aneqd bkK_k_x_seq_0 (Lsyl Teqeq1 bkK_k_x_len_0))
				(!! aleqd i @ imeq2d @ aneqd (imeq2d @ Lsyl Teqeq1 bkK_k_x_at_0) (imeq2d @ Lsyl Teqeq1 bkK_k_x_at_0))))
		(theorem F p4cK_paM ((L D class) (c0 set) (K class) (r m m2 set))
			#"m = m2 -> (p4c_pa L D c0 K r m <-> p4c_pa L D c0 K r m2)"
			(p4cK-paCong (λ (f) (case f ((I) 'Teqeq1) ((out jz) '(imeq2d (!! p4cK_grownW i))) (else 'biidd))) 'p4cK_phM))
		(theorem F p4cK_paR ((L D class) (c0 set) (K class) (r r2 m set))
			#"r = r2 -> (p4c_pa L D c0 K r m <-> p4c_pa L D c0 K r2 m)"
			(let ((rg '(Teqeq1d (bkM_regD Lid))))
				(p4cK-paCong (λ (f) (case f ((I) 'biidd) ((out jz) (list 'imeqd rg 'biidd)) (else rg))) 'p4cK_phR)))
		(theorem F p4cK_ripLt ((L D K J class))
			#"p4c_ok L D -> pNat K -> paLT K (p4c_total L) -> pNat J -> paLT J bk_ten -> pNat (pAdd (bk_addr K) J) /\ paLT (pAdd (bk_addr K) J) u80000000"
			(let* ((h (lambda (n) (bkA 5 n))))
				(let* ((na (list 'Lsyl 'bk_addrNat (h 2))))
					(let*
						((ca0
								(list 'bkS_Tsyl3 'p4cK_caLt (h 1) '(La1i pZeroNat) (list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))
							(nx (list 'sylc 'pAddNat na (h 4)))
							(xy (list 'bkS_Tsyl3 'wrW_ltAddL (h 4) na (h 5))))
						(bkE 5
							(list 'iand nx
								(list 'bkS_Tsyl3 'ordTrans nx (list 'Lmpd (bkS_nApp 'p4c_addrLt (list (h 1) (h 2) (h 3))) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'anwl nx) (list 'anwl xy) 'anr)) (list 'exp (list 'mpbid (list 'Lsyl 'ordLtCongR 'anr) (list 'anwl xy))))) (list 'Lsyl 'anr ca0))))))))
		(theorem F p4cK_ld ((L D class) (c0 tr p r m t k j M T q set) (G A class) (bound r2 x set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eLd G A) -> p4c_mem L D m -> a64_low G -> pNat A -> paLT A u80000000 -> A. r2 A. x (a64_rd m A x -> x_movEffect r r2 G x -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i tu8) (list 'La1i (bkM-lt 8 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exLd (list slot (K (h 10)) (K (h 11)) (K (h 12)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_ldSt (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anr EX)))))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (K (h 9))))) (list 'mpbid (list 'Lsyl 'p4cK_phM MM) (list 'sylc 'bkK_al2ex2 Cr (list 'Lsyl 'anr EX)))))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkE 12 (list 'exp (bkS_nApp 'p4cK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsLd) '(La1i tu8) (list 'La1i (bkM-lt 8 10)) '(La1i (!! ax_gen i bk_padAbs)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))
		# The rip after a whole slot
		(theorem F p4cK_ripTen ((L D K class))
			#"p4c_ok L D -> pNat K -> paLT K (p4c_total L) -> pNat (pAdd (bk_addr K) bk_ten) /\ paLT (pAdd (bk_addr K) bk_ten) u80000000"
			(let*
				((nx '(sylc pAddNat (Lsyl bk_addrNat anlr) (La1i bkL_tenNat)))
					(ca0
						(list 'Lsyl 'anr
							(list 'bkS_Tsyl3 'p4cK_caLt 'anll '(La1i pZeroNat)
								(list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))))
				(bkE 3
					(list 'iand nx
						(list 'Lmpd '(bkS_Tsyl3 p4c_addrLt anll anlr anr)
							(list 'eord
								(list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'anwl nx) 'anr (list 'anwl ca0)))
								(list 'exp (list 'mpbird (list 'Lsyl 'word_ltCongL 'anr) (list 'anwl ca0)))))))))
		# An immediate slot `MOV G, X` (all 10 octets) at slot `k`, reaching the next slot's phase
		(theorem F p4cK_movIE ((L D class) (c0 tr p r m t k set) (G X class) (bound r2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> pNat k -> paLT k (p4c_total L) -> x_at (p4c_E L D) k = bk_eMovI G X -> p4c_mem L D m -> pNat G -> paLT G u10 -> x_word X -> A. r2 (x_movEffect r r2 G X -> p4c_pa L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))) (nk (h 5)) (lk (h 6)))
					(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RT (bkS_nApp 'p4cK_ripTen (list (h 1) nk lk)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exMovI (list slot (K (h 9)) (K (h 10)) (K (h 11)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stMov (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RT)) (list 'Lsyl 'anr (K RT)))) (list 'Lsyl 'anr (K (h 3))) (K (h 11)) (list 'Lsyl 'anr EX))))) (PH (list 'mpbid (list 'Lsyl 'p4cK_paM MM) (list 'Lmpd (list 'Lsyl 'anr EX) Cr)))) (let* ((POS (list '!! 'opsUseNat 'k2 (list 'Lsyl 'pSuccNat (K nk)) (bkS_nApp 'p4cK_posSlotA (list (list 'mEqTrd (list 'anwl P2) (list 'mEqTrd (list 'Lsyl 'bk_addrSucc (list 'anwl (K nk))) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr)))) (list 'mpbid (list 'Lsyl 'p4cK_paC '(opsSym anrr)) (list 'anwl PH))))))) (let* ((F% (list 'iand (list 'iand ST (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (K (h 8)))) POS))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2) (bkE 11 (list 'exp (bkS_nApp 'p4cK_stepE (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl nk) (list 'anwl lk) (list 'anwl (h 7)) (list 'anwl (h 8)) '(La1i bk_nsMovI) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))
		(theorem F p4cK_movI ((L D class) (c0 tr p r m t k j M T q set) (G X class) (bound r2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eMovI G X) -> p4c_mem L D m -> pNat G -> paLT G u10 -> x_word X -> A. r2 (x_movEffect r r2 G X -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL)))
									(KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 5)) (bkS_nApp 'p4c_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 8)))))
									(W '(alimi (exp (Lsyl orr (Lmpd anr anl))))))
								(refine
									(bkE 12
										(list 'exp
											(bkS_nApp 'p4cK_movIE
												(append (map (λ (x) (list 'anwl x)) (list (h 1) (h 2) (h 3) (h 4) nk lk KE (h 9) (h 10) (h 11) (h 12)))
													(list (list 'Lsyl W 'anr)))))))))))))
		# `JMP RCX` with rcx 0 reaches address 0
		(theorem F p4cK_jmpDead ((L D class) (c0 tr p r m t k j M T q set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q bk_eJmp -> p4c_mem L D m -> x_reg r x_rcx = mz -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 10 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let* ((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exJmp (list slot (K np) ins)))) (let* ((P0 (list 'mEqTrd (list 'Lsyl 'anr EX) (K (h 10)))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P0) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 18446744073709551616)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anll EX)))))) (let* ((F% (list 'iand (list 'iand ST (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (K (h 9)))) (list 'Lsyl 'p4cK_posDead P0)))) (with-dummies (aux1 aux2) (bkE 10 (bkS_nApp 'p4cK_step (list (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) '(La1i bk_nsJmp) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))))))))))))))))
		(theorem F p4cK_k_frame_2 ((L D M T class) (g m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_frame L D Xc M T g m <-> p4c_frame L D Yc M T g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_frame 2))))
		(theorem F p4cK_k_frame_3 ((L D J T class) (g m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_frame L D J Xc T g m <-> p4c_frame L D J Yc T g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_frame 3))))
		(theorem F p4cK_k_frame_4 ((L D J M class) (g m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_frame L D J M Xc g m <-> p4c_frame L D J M Yc g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_frame 4))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_frame mm1-undef mm1-undef 'p4cK_k_frame_2 'p4cK_k_frame_3 'p4cK_k_frame_4
				mm1-undef 'p4cK_frM))
		(theorem F p4cK_k_here_3 ((L D M T class) (c0 g w s m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_here L D c0 Xc M T g w s m <-> p4c_here L D c0 Yc M T g w s m)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_here 3)))
		(theorem F p4cK_k_here_4 ((L D J T class) (c0 g w s m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_here L D c0 J Xc T g w s m <-> p4c_here L D c0 J Yc T g w s m)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_here 4)))
		(theorem F p4cK_k_here_5 ((L D J M class) (c0 g w s m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_here L D c0 J M Xc g w s m <-> p4c_here L D c0 J M Yc g w s m)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_here 5)))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'p4c_here mm1-undef mm1-undef mm1-undef 'p4cK_k_here_3 'p4cK_k_here_4
				'p4cK_k_here_5 mm1-undef mm1-undef mm1-undef 'p4cK_heM))
		(theorem F p4cK_k_phMem_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phMem L D c0 Xc M T Q r m <-> p4c_phMem L D c0 Yc M T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'p4c_phMem 3))))
		(theorem F p4cK_k_phMem_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phMem L D c0 J Xc T Q r m <-> p4c_phMem L D c0 J Yc T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'p4c_phMem 4))))
		(theorem F p4cK_k_phMem_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phMem L D c0 J M Xc Q r m <-> p4c_phMem L D c0 J M Yc Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'p4c_phMem 5))))
		(theorem F p4cK_k_phMem_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phMem L D c0 J M T Xc r m <-> p4c_phMem L D c0 J M T Yc r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'p4c_phMem 6))))
		(theorem F p4cK_phMemI ((L D class) (c0 r m j M T q set) (K class))
			#"K = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phMem L D c0 j M T q r m -> p4c_ph L D c0 K r m"
			(mm1-proof
				(let*
					((e (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))) (s (lambda (p) p)) (hq 'anl)
						(ht '(Lsyl anl anr)) (hm '(Lsyl anl (Lsyl anr anr)))
						(hj '(Lsyl anl (Lsyl anr (Lsyl anr anr)))) (G '(Lsyl anr (Lsyl anr (Lsyl anr anr)))))
					(let*
						((IDX
								(list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_1 (e hj)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_2 (e hm)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_3 (e ht)) (list 'Lsyl 'p4cLc_k_idx_4 (e hq))))))
							(RNG
								(list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx (s hj)) (list 'bitrd (list 'Lsyl 'xBelowBound (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkLc_k_bk_n_1 (e hj)))) (list 'Lsyl 'xBelowIdx (s hm)))) (list 'aneqd (list 'bitrd (list 'Lsyl 'xBelowBound (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_gl_1 (e hj)) (list 'Lsyl 'bkLc_k_bk_gl_2 (e hm)))) (list 'Lsyl 'xBelowIdx (s ht))) (list 'bitrd (list 'Lsyl 'xBelowBound (list 'mEqTrd (list 'Lsyl 'p4cLc_k_size_1 (e hj)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_size_2 (e hm)) (list 'Lsyl 'p4cLc_k_size_3 (e ht))))) (list 'Lsyl 'xBelowIdx (s hq))))))
							(PM
								(list 'bitrd (list 'Lsyl 'p4cK_k_phMem_3 (e hj)) (list 'bitrd (list 'Lsyl 'p4cK_k_phMem_4 (e hm)) (list 'bitrd (list 'Lsyl 'p4cK_k_phMem_5 (e ht)) (list 'Lsyl 'p4cK_k_phMem_6 (e hq)))))))
						(let*
							((BODY (list 'iand (list 'iand (list 'mEqTrd (list 'Lsyl 'anll G) (list 'opsSym IDX)) (list 'mpbird RNG (list 'Lsyl 'anlr G))) (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl 'orl (list 'mpbird PM (list 'Lsyl 'anr G))))))))
							(refine
								(bkE 3 (list '!! 'put 'j1 (list 'exp (list '!! 'put 'M1 (list 'exp (list '!! 'put 'T1 (list 'exp (list '!! 'put 'q1 (list 'exp BODY)))))))))))))))
		# The bounds check `JRCXZ +28`: to the slot 3 ahead when rcx is 0, else into the padding before the next slot
		(theorem F p4cK_jzZ ((L D class) (c0 p r m k p2 r2 m2 set))
			#"p4c_ok L D -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> pNat k -> paLT (pAdd k (Tb1 u1)) (p4c_total L) -> r2 = r -> m2 = m -> p2 = pAdd (pAdd p u2) (Tb0 (Tb0 (Tb1 (Tb1 u1)))) -> p4c_ph L D c0 (pAdd k (Tb1 u1)) r m -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 10 n))))
					(let*
						((na (list 'Lsyl 'bk_addrNat (h 5)))
							(n3 (list 'sylc 'pAddNat (h 5) (list 'La1i (bkM-nat 3))))
							(MM (list 'opsSym (h 8))))
						(let*
							((R3 (bkS_nApp 'p4cK_ripLt (list (h 1) n3 (h 6) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))
								(P2 (list 'mEqTrd (h 9) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Taddeq1 (h 4))) (list 'mEqTrd (list 'Daddass na '(La1i tu2) (list 'La1i (bkM-nat 28))) (list 'mEqTrd (list 'La1i (list 'ax_mp (list 'Teqtr (bkM-add 2 28) (list 'Teqcom (bkM-mul 10 3))) 'Taddeq2)) (list 'sylc 'bk_addrPlus (h 5) (list 'La1i (bkM-nat 3)))))))))
							(let*
								((W (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'mEqTrd P2 (list 'opsSym (list 'Dadd02 (list 'Lsyl 'bk_addrNat n3))))) (list 'sylc 'bkK_31w (list 'Lsyl 'anl R3) (list 'Lsyl 'anr R3)))))
								(with-dummies (aux1 aux2) (bkE 10 (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (h 2)) W (list 'Lsyl 'anr (h 2)) (h 7)))) (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (h 3))) (list '!! 'opsUseNat 'k2 n3 (bkS_nApp 'p4cK_posSlot (list (list 'mEqTrd (list 'anwl P2) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr))) (list 'mpbid (list 'Lsyl 'p4cK_phC '(opsSym anrr)) (list 'anwl (list 'mpbid (list 'Lsyl 'p4cK_phM MM) (list 'mpbid (list 'Lsyl 'p4cK_phR (list 'opsSym (h 7))) (h 10)))))))))))))))))
		(theorem F p4cK_jzN ((L D class) (c0 p r m k p2 r2 m2 set) (bound i set))
			#"p4c_ok L D -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> word_below (p4c_total L) k -> bytes_seq (x_at (p4c_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i u2 -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) -> r2 = r -> m2 = m -> p2 = pAdd p u2 -> p4c_ph L D c0 (ms k) r m -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((nk (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 5)))) (MM (list 'opsSym (h 9))))
						(let*
							((R2 (bkS_nApp 'p4cK_ripLt (list (h 1) nk (list 'Lsyl 'anr (h 5)) '(La1i tu2) (list 'La1i (bkM-lt 2 10)))))
								(P2 (list 'mEqTrd (h 10) (list 'Lsyl 'Taddeq1 (h 4)))))
							(let*
								((W (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl R2) (list 'Lsyl 'anr R2)))))
								(with-dummies (aux1 aux2) (bkE 11 (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (h 2)) W (list 'Lsyl 'anr (h 2)) (h 8)))) (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (h 3))) (bkS_nApp 'p4cK_posPad (list (h 5) '(La1i tu2) (list 'La1i (bkM-lt 2 10)) P2 (h 6) (h 7) (list 'mpbid (list 'Lsyl 'p4cK_phM MM) (list 'mpbid (list 'Lsyl 'p4cK_phR (list 'opsSym (h 8))) (h 11))))))))))))))
		(theorem F p4cK_jrcxz ((L D class) (c0 tr p r m t k j M T q set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) -> p4c_mem L D m -> paLT (pAdd k (Tb1 u1)) (p4c_total L) -> (x_reg r x_rcx = mz -> p4c_ph L D c0 (pAdd k (Tb1 u1)) r m) -> (~ x_reg r x_rcx = mz -> p4c_ph L D c0 (ms k) r m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 5)) (bkS_nApp 'p4c_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 8))))))
								(let* ((na (list 'Lsyl 'bk_addrNat nk)) (SL (bkS_nApp 'p4c_slotAt (list (h 1) (h 9) nk lk)))) (let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) na)) (RL (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))) (let* ((PL (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'mEqTrd (h 4) (list 'opsSym (list 'Dadd02 na)))) (list 'Lsyl 'anr RL)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exJrcxz (list slot (list 'La1i (bkM-nat 28)) (list 'La1i (bkM-lt 28 128)) (K np) (K PL) ins)))) (let* ((Z (lambda (x) (list 'Lsyl x 'anl))) (SR (list 'Lsyl 'anll EX)) (MM (list 'Lsyl 'anlr EX))) (let* ((CZ (list 'exp (bkS_nApp 'p4cK_jzZ (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 9))) (Z (K (h 4))) (Z (K nk)) (Z (K (h 10))) (Z SR) (Z MM) '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (Z (K (h 11)))))))) (CN (list 'exp (bkS_nApp 'p4cK_jzN (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 9))) (Z (K (h 4))) (Z (K (list 'iand (list 'Lsyl 'bkS_Tfin nk) lk))) (Z (K (list 'Lsyl 'anr SL))) (Z (K (list 'mpbird (list 'sylc 'bkK_nopC KE '(La1i mEqId)) '(La1i (!! ax_gen i bk_padE2))))) (Z SR) (Z MM) '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (Z (K (h 12))))))))) (refine (bkE 12 (bkS_nApp 'p4cK_step (list (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) '(La1i bk_nsJrcxz) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anr EX) (list 'eord CZ CN))))))))))))))))))))))))
		# `MOV RAX, [RDX + 8 RCX]`
		(theorem F p4cK_ldx ((L D class) (c0 tr p r m t k j M T q set) (bound r2 x set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q bk_eLdx -> p4c_mem L D m -> A. r2 A. x (a64_rd m (a64_idx r) x -> x_movEffect r r2 x_rax x -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 9 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i tu4) (list 'La1i (bkM-lt 4 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exLdx (list slot (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_ldSt (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anr EX)))))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (K (h 9))))) (list 'mpbid (list 'Lsyl 'p4cK_phM MM) (list 'sylc 'bkK_al2ex2 Cr (list 'Lsyl 'anr EX)))))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkE 9 (list 'exp (bkS_nApp 'p4cK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsLdx) '(La1i tu4) (list 'La1i (bkM-lt 4 10)) '(La1i (!! ax_gen i bk_padE4)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))
		# Stores `MOV [A], G` and `MOV [RDX + 8 RCX], RAX`: the phase after them holds for every written memory
		(theorem F p4cK_st ((L D class) (c0 tr p r m t k j M T q set) (G A class) (bound m2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eSt G A) -> p4c_mem L D m -> a64_low G -> pNat A -> paLT A u80000000 -> ~ paLT A (p4c_ca L mz) -> A. m2 (a64_wr m A (x_reg r G) m2 -> p4c_ph L D c0 (ms k) r m2) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 13 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i tu8) (list 'La1i (bkM-lt 8 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cm '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exSt (list slot (K (h 10)) (K (h 11)) (K (h 12)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (SR (list 'Lsyl 'anlr EX)) (WR (list 'Lsyl 'anr EX))) (let* ((ST (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anl (list 'Lsyl 'bk_wrSeq WR)) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) SR)))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (bkS_nApp 'p4c_wrMem (list (K (h 9)) WR (K (h 11)) (K (h 13)))))) (list 'mpbid (list 'Lsyl 'p4cK_phR (list 'opsSym SR)) (list 'Lmpd WR Cm))))) (let* ((T1 (list '!! 'alimd 'm2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1) (bkE 13 (list 'exp (bkS_nApp 'p4cK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsSt) '(La1i tu8) (list 'La1i (bkM-lt 8 10)) '(La1i (!! ax_gen i bk_padAbs)) (list 'Lsyl '(alimi alcom) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1))))))))))))))))))))))
		(theorem F p4cK_stx ((L D class) (c0 tr p r m t k j M T q set) (bound m2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q bk_eStx -> p4c_mem L D m -> pNat (a64_idx r) -> ~ paLT (a64_idx r) (p4c_ca L mz) -> A. m2 (a64_wr m (a64_idx r) (x_reg r x_rax) m2 -> p4c_ph L D c0 (ms k) r m2) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i tu4) (list 'La1i (bkM-lt 4 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cm '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exStx (list slot (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (SR (list 'Lsyl 'anlr EX)) (WR (list 'Lsyl 'anr EX))) (let* ((ST (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anl (list 'Lsyl 'bk_wrSeq WR)) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) SR)))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (bkS_nApp 'p4c_wrMem (list (K (h 9)) WR (K (h 10)) (K (h 11)))))) (list 'mpbid (list 'Lsyl 'p4cK_phR (list 'opsSym SR)) (list 'Lmpd WR Cm))))) (let* ((T1 (list '!! 'alimd 'm2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1) (bkE 11 (list 'exp (bkS_nApp 'p4cK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsStx) '(La1i tu4) (list 'La1i (bkM-lt 4 10)) '(La1i (!! ax_gen i bk_padE4)) (list 'Lsyl '(alimi alcom) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1))))))))))))))))))))))
		# A word is stored as itself
		(theorem F p4cK_encW ((L D X class)) #"p4c_enc L D (ir_tWord ir_w64) X = X" '(p4cS_encWord ir_catS2))
		# A word argument's value is read from its frame cell
		(theorem F p4cK_argW ((L D class) (c0 set) (J M T class) (g w s m y v x set))
			#"p4c_here L D c0 J M T g w s m -> p4c_arg L J M T y (ir_tWord ir_w64) -> ir_look g y v -> a64_rd m (p4c_xa L (bk_en L J M T) y) x -> x = v"
			(bkE 4
				(list 'Lmpd (list 'sylc 'p4c_hereArg (bkA 4 1) (bkA 4 2))
					(list '!! 'opsElim 'v2
						(list 'exp
							(list 'mEqTrd (list 'sylc 'bk_rdFun (list 'anwl (bkA 4 4)) '(Lsyl anrr anr)) (list 'mEqTrd '(La1i p4cK_encW) (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'anwl (bkA 4 3)))))))))))
		# A table is stored as its address
		(theorem F p4cK_encT ((L D X class) (b set))
			#"p4c_enc L D (ir_tTable ir_w64 b) X = p4c_ta L D (bk_tix (p4_old D) X)"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (sem-unfold 'ir_tTable '((ir_n2) (cv b)))
								(lambda (%v12) (tac-bind (sem-unfold 'ir_tCode '((cv s))) (lambda (%v13) (bkL-tu %v12 %v13 'Lid)))))
							(lambda (%v14) (tac-return (cdr %v14)))) (lambda (%v15) (tac-return (car %v15))))
					(lambda (c1)
						(let
							((EQ '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anl) (opsSym (Lsyl (bi2i mSetEq) anr))))))
							(refine
								(list 'Teqtr (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 's (list 'La1i (list 'ax_mp c1 'inot)))) 'wr_iteF) (list 'ax_mp (list 'ax_mp 'ir_n2IsSet (list 'exim (list '!! 'ax_gen 'w (list 'mpd '(La1i (!! ax_6 e)) (list 'Lsyl 'exim (list '!! 'iald 'e (list 'exp EQ))))))) 'wr_iteT))))))))
		# A table argument's value is read from its frame cell as the table's address
		(theorem F p4cK_argT ((L D class) (c0 set) (J M T class) (g w s m x e v x2 set))
			#"p4c_here L D c0 J M T g w s m -> p4c_arg L J M T x (ir_tTable ir_w64 e) -> ir_look g x v -> a64_rd m (p4c_xa L (bk_en L J M T) x) x2 -> x2 = p4c_ta L D (bk_tix (p4_old D) v)"
			(bkE 4
				(list 'Lmpd (list 'sylc 'p4c_hereArg (bkA 4 1) (bkA 4 2))
					(list '!! 'opsElim 'v2
						(list 'exp
							(list 'mEqTrd (list 'sylc 'bk_rdFun (list 'anwl (bkA 4 4)) '(Lsyl anrr anr)) (list 'mEqTrd (list 'Lsyl 'p4cS_fencCongX (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'anwl (bkA 4 3))))) '(La1i p4cK_encT))))))))
		(theorem F p4cK_shr ((L D class) (c0 tr p r m t k j M T q set) (K class) (bound r2 q2 t2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eShr K) -> p4c_mem L D m -> pNat K -> paLT K u40 -> A. r2 A. q2 A. t2 (((pNat q2 /\ (pNat t2 /\ paLT t2 (a64_pow2 K))) /\ (x_reg r x_rcx = pAdd (pMul q2 (a64_pow2 K)) t2 /\ a64_arith r r2 x_rcx q2)) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i tu4) (list 'La1i (bkM-lt 4 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exShr (list slot (K (h 10)) (K (h 11)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_shrSt (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anr EX)))))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (K (h 9))))) (list 'mpbid (list 'Lsyl 'p4cK_phM MM) (list 'sylc 'bkK_al2exx Cr (list 'Lsyl 'anr EX)))))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (bkE 11 (list 'exp (bkS_nApp 'p4cK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsShr) '(La1i tu4) (list 'La1i (bkM-lt 4 10)) '(La1i (!! ax_gen i bk_padE4)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))))
