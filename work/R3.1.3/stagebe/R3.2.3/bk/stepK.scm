# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/stepK.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk stepK)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk flow) F) R3.1.3/stagebe/R3.2.3/bk/flow:)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-mul bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-cong bkLc-lemma bkLc-w)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) bkLc-tab) table:)
		(only (R3.1.3 stagebe R3.2.3 bk encM) bkMp)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE bkS_nApp)
		(only (R3.1.3 stagebe R3.2.3 bk table) bkL-tu))
	(export F bkLc-tab)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/stepK"))
		# table's lemma table, and the entries this file adds
		(define bkLc-tab table:bkLc-tab)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/flow:F)
		# Shared step lemmas for `stepMem`, `stepOp`, `stepCtl`, helper prefix `bkK_`
		# Congruences of the fetch and `exit` definitions
		(theorem F bkK_k_x_at_0 ((I Xc Yc class)) #"Xc = Yc -> x_at Xc I = x_at Yc I"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'x_at 0))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_at 'bkK_k_x_at_0 'x_atCong))
		(theorem F bkK_k_x_offset_0 ((Xc Yc class)) #"Xc = Yc -> x_offset Xc = x_offset Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'x_offset 0))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_offset 'bkK_k_x_offset_0))
		(theorem F bkK_k_x_len_0 ((Xc Yc class)) #"Xc = Yc -> x_len Xc = x_len Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'x_len 0))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_len 'bkK_k_x_len_0))
		(theorem F bkK_k_x_byte_0 ((A Xc Yc class)) #"Xc = Yc -> x_byte Xc A = x_byte Yc A"
			(mm1-proof (bkLc-cong bkLc-tab 'x_byte 0)))
		(theorem F bkK_k_x_byte_1 ((M Xc Yc class)) #"Xc = Yc -> x_byte M Xc = x_byte M Yc"
			(mm1-proof (bkLc-cong bkLc-tab 'x_byte 1)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_byte 'bkK_k_x_byte_0 'bkK_k_x_byte_1))
		(theorem F bkK_k_x_rx_0 ((A Xc Yc class)) #"Xc = Yc -> (x_rx Xc A <-> x_rx Yc A)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'x_rx 0))))
		(theorem F bkK_k_x_rx_1 ((M Xc Yc class)) #"Xc = Yc -> (x_rx M Xc <-> x_rx M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'x_rx 1))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_rx 'bkK_k_x_rx_0 'bkK_k_x_rx_1))
		(theorem F bkK_k_x_fetch_0 ((A Xc Yc class)) #"Xc = Yc -> (x_fetch Xc A <-> x_fetch Yc A)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'x_fetch 0))))
		(theorem F bkK_k_x_fetch_1 ((M Xc Yc class)) #"Xc = Yc -> (x_fetch M Xc <-> x_fetch M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'x_fetch 1))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_fetch 'bkK_k_x_fetch_0 'bkK_k_x_fetch_1))
		(theorem F bkK_k_x_sysPrefix_0 ((P Xc Yc class)) #"Xc = Yc -> (x_sysPrefix Xc P <-> x_sysPrefix Yc P)"
			(mm1-proof (bkLc-cong bkLc-tab 'x_sysPrefix 0)))
		(theorem F bkK_k_x_sysPrefix_1 ((M Xc Yc class)) #"Xc = Yc -> (x_sysPrefix M Xc <-> x_sysPrefix M Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'x_sysPrefix 1)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_sysPrefix 'bkK_k_x_sysPrefix_0 'bkK_k_x_sysPrefix_1))
		# `x_exitStep` follows the configuration
		(theorem F bkK_exitC ((M M2 P P2 R R2 B class))
			#"M = M2 -> P = P2 -> R = R2 -> (x_exitStep M P R B <-> x_exitStep M2 P2 R2 B)"
			(mm1-proof
				(let* ((vs '((M (Lsyl anl anl)) (P (Lsyl anr anl)) (R anr))))
					(tac-bind
						(tac-bind
							(tac-bind (sem-unfold 'x_exitStep '(M P R B)) (lambda (%v1) (bkLc-w bkLc-tab %v1 vs)))
							(lambda (%v2) (tac-return (bkE 3 %v2)))) (lambda (%v3) (refine %v3))))))
		(theorem F bkK_exitB ((M P R class) (a b set))
			#"a =s b -> (x_exitStep M P R a <-> x_exitStep M P R b)"
			'(Lsyl (aneq2d @ aneqd Teqeq2 (oreqd Teqeq1 Teqeq1)) (bi2i mSetEq)))
		(theorem F bkK_al2ex ((bound x set) (a (wff x)) (b wff)) #"A. x (a -> b) -> E. x a -> b"
			'(exp @ Lsyl (!! eex x Lid) @ sylc exim anl anr))
		(theorem F bkK_cfgC ((p r m tr a b set)) #"a =s b -> (a64_cfg p r m tr a <-> a64_cfg p r m tr b)"
			'(!! exeqd x @ !! exeqd y @ aneq2d @ aneq2d pairEqOut))
		(theorem F bkK_invC ((L D class) (c0 tr a b set))
			#"a =s b -> (bk_inv L D c0 tr a <-> bk_inv L D c0 tr b)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd p @ !! exeqd r @ !! exeqd m @ aneq1d bkK_cfgC)))
		(theorem F bkK_okU ((L D class) (c0 tr p r m p2 r2 m2 t2 set) (bound t3 set))
			#"(a64_ins m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> bk_inv L D c0 tr t3)) -> a64_cfg p2 r2 m2 tr t2 /\ a64_ins m p r p2 r2 m2 -> bk_inv L D c0 tr t2"
			'(exp @ Lmpd (Lsyl anl anr) @ Lsyl (!! get t3 @ bi1d @ imeqd bkK_cfgC bkK_invC) @ Lmpd
				(Lsyl anr anr) anl))
		# A configuration whose instruction is silent and keeps the invariant, and which is neither an `exit` nor a write
		(theorem F bkK_next ((L D class) (c0 tr p r m t set) (bound t3 p2 r2 m2 b z d e set))
			#"a64_cfg p r m tr t -> A. b ~ x_exitStep m p r b -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e -> A. p2 A. r2 A. m2 (a64_ins m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> bk_inv L D c0 tr t3)) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((cf (bkA 4 1)) (nx (bkA 4 2)) (ne (bkA 4 3)) (ok (bkA 4 4)))
					(refine
						(bkE 4
							`(iand
								(!! iald t2 (exp (Lmpd (sylc bk_stepCases (anwl ,cf) anr) (eord (exp (Lmpd anr (Lsyl (Lsyl (!! bkK_al2ex p2) (alimi (Lsyl (!! bkK_al2ex r2) (alimi (Lsyl (!! bkK_al2ex m2) (alimi bkK_okU)))))) (anwll ,ok)))) (exp (sylc absurd (anwll ,ne) anr))))))
								(!! iald p3 (!! iald r3 (!! iald m3 (!! iald u (!! iald bit (exp (exp (sylc absurd (Lsyl (!! get b (bi1d (noteqd bkK_exitB))) (anwll ,nx)) (mpbird (bkS_Tsyl3 bkK_exitC (Lsyl anrl (Lsyl anr (sylc bk_cfgInj (anwll ,cf) anlr))) (Lsyl anl (sylc bk_cfgInj (anwll ,cf) anlr)) (Lsyl anl (Lsyl anr (sylc bk_cfgInj (anwll ,cf) anlr)))) anr)))))))))))))))
		# `x_state` after an instruction: memory a sequence, rip a word, and every register a word
		(theorem F bkK_wordC ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F bkK_regsAt ((R class) (i set) (bound j set))
			#"A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> word_below (ms u10) i -> x_word (x_reg R i)"
			'(!! get j @ bi1d @ imeqd xBelowIdx @ Lsyl bkK_wordC @ Lsyl x_atCong (bi2i mSetEq)))
		(theorem F bkK_stMov ((M N R S J V class) (bound j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> x_word V -> x_movEffect R S J V -> x_state M N S"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 5 k))))
					(with-dummies (aux1)
						(bkE 5
							`(iand (iand ,(h 1) ,(h 2))
								(!! iald i (exp (casesd (exp (mpbird (Lsyl bkK_wordC (mEqTrd (Lsyl x_atCong anr) (Lsyl anl (anwll ,(h 5))))) (anwll ,(h 4)))) (exp (mpbird (Lsyl bkK_wordC (Lmpd anr (Lsyl (!! eal i) (Lsyl anr (anwll ,(h 5)))))) (sylc bkK_regsAt (anwll ,(h 3)) anlr))))))))))))
		(theorem F bkK_stArith ((M N R S J V class) (bound j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> x_word V -> a64_arith R S J V -> x_state M N S"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 5 k))))
					(with-dummies (aux1 aux2)
						(bkE 5
							`(iand (iand ,(h 1) ,(h 2))
								(!! iald i (exp (casesd (exp (mpbird (Lsyl bkK_wordC (mEqTrd (Lsyl x_atCong anr) (Lsyl anll (anwll ,(h 5))))) (anwll ,(h 4)))) (exp (casesd (exp (mpbird (Lsyl bkK_wordC (Lsyl x_atCong anr)) (Lsyl anlr (anwl (anwll ,(h 5)))))) (exp (mpbird (Lsyl bkK_wordC (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr (anwl (anwll ,(h 5)))))))) (sylc bkK_regsAt (anwl (anwll ,(h 3))) (Lsyl anlr anl)))))))))))))))
		# After the instruction of slot `k`, rip `p` is in its NOP padding at offset `J` with the next slot's phase
		(theorem F bkK_phC ((L D class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_ph L D c0 Xc r m <-> bk_ph L D c0 Yc r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'bk_ph 3))))
		(theorem F bkK_nopC ((E E2 J J2 class) (bound i set))
			#"E = E2 -> J = J2 -> (A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E i = bk_nopB) <-> A. i (pNat i -> ~ paLT i J2 -> paLT i bk_ten -> x_at E2 i = bk_nopB))"
			'(exp @ !! aleqd i @ imeq2d @ imeqd (noteqd (Lsyl ordLtCongR anr)) @ imeq2d @ Lsyl Teqeq1 @
				Lsyl bkK_k_x_at_0 anl))
		(theorem F bkK_invPad ((L D class) (c0 tr t2 k set) (J class) (bound p r m i set))
			#"a64_cfg p r m tr t2 -> x_state m p r -> bk_mem L D m -> word_below (bk_total L) k -> pNat J -> paLT J bk_ten -> p = pAdd (bk_addr k) J -> bytes_seq (x_at (bk_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) -> bk_ph L D c0 (ms k) r m -> bk_inv L D c0 tr t2"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 10 n))) (up (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anl anr)))))
						(Pj '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))))
					(let* ((Pk (list 'Lsyl '(bi2i mSetEq) '(Lsyl anll anr))))
						(let*
							((CONG (list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx '(Lsyl anll anr)) (list 'aneqd (list 'Lsyl 'bNatCong Pj) (list 'Lsyl 'word_ltCongL Pj))) (list 'aneqd (list 'Lsyl 'Teqeq2 (list 'Taddeqd (list 'Lsyl 'bkLc_k_bk_addr_0 Pk) Pj)) (list 'aneqd (list 'Lsyl 'bkM_seqCongM (list 'Lsyl 'x_atCong Pk)) (list 'aneqd (list 'sylc 'bkK_nopC (list 'Lsyl 'x_atCong Pk) Pj) (list 'Lsyl 'bkK_phC (list 'Lsyl 'Tsuceq Pk))))))))
							(let*
								((BODY (list 'mpbird CONG (list 'iand (list 'iand (up (h 4)) (list 'iand (up (h 5)) (up (h 6)))) (list 'iand (up (h 7)) (list 'iand (up (h 8)) (list 'iand (up (h 9)) (up (h 10)))))))))
								(refine (bkE 10 (list 'Lsyl '(!! iex p) (list 'Lsyl '(!! iex r) (list 'Lsyl '(!! iex m) (list 'iand (h 1) (list 'iand (list 'iand (h 2) (h 3)) (list 'orrd (list '!! 'put 'k1 (list 'exp (list '!! 'opsUseNat 'j2 (list 'Lsyl (h 5) 'anr) (list '!! 'put 'j1 (list 'exp BODY)))))))))))))))))))
		(theorem F bkK_noEmit ((m P E r class) (bound n s b z d e set))
			#"bk_slot m P E -> pNat P -> ~ x_at E mz = x_escape -> ~ E. n E. s E. b E. z E. d E. e x_emitStep m P r n s b z d e"
			(bkE 3 '(Lsyl anr (bkS_Tsyl3 (! bk_noSys m P E r (mz) n s b z d e) anll anlr anr))))
		(theorem F bkK_k_bk_slot_1 ((m E Xc Yc class)) #"Xc = Yc -> (bk_slot m Xc E <-> bk_slot m Yc E)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'bk_slot 1))))
		(theorem F bkK_k_bk_slot_2 ((m P Xc Yc class)) #"Xc = Yc -> (bk_slot m P Xc <-> bk_slot m P Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'bk_slot 2))))
		# A slot instruction of `LEN < 10` octets followed by NOPs, which lands in the padding with the next slot's phase
		(theorem F bkK_seq ((L D class) (c0 tr p r m t k j M T q set) (E LEN class) (bound p2 r2 m2 i set))
			#"bk_ok L D -> a64_cfg p r m tr t -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q E -> bk_mem L D m -> ~ x_at E mz = x_escape -> pNat LEN -> paLT LEN bk_ten -> A. i (pNat i -> ~ paLT i LEN -> paLT i bk_ten -> x_at E i = bk_nopB) -> A. p2 A. r2 A. m2 (bk_slot m p E -> a64_ins m p r p2 r2 m2 -> (p2 = pAdd p LEN /\ (x_state m2 p2 r2 /\ bk_mem L D m2)) /\ bk_ph L D c0 (ms k) r2 m2) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 5)) (R6 (h 6)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 4)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 4)) (bkS_nApp 'bk_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 7))))))
								(let* ((SL (bkS_nApp 'bk_slotAt (list (h 1) (h 8) nk lk)))) (let* ((SLOT (list 'mpbid (list 'bitrd (list 'Lsyl 'bkK_k_bk_slot_1 (list 'opsSym (h 3))) (list 'Lsyl 'bkK_k_bk_slot_2 KE)) (list 'Lsyl 'anl SL))) (np (list 'mpbird (list 'Lsyl 'bNatCong (h 3)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((NS (bkS_nApp 'bk_noSys (list SLOT np (h 9))))) (let* ((G3 (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl)))))) (let* ((FF (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (G3 SLOT) '(Lsyl anr (Lsyl anl anl)))))) (let* ((INV (bkS_nApp 'bkK_invPad (list 'anr (list 'Lsyl 'anrl (list 'Lsyl 'anl FF)) (list 'Lsyl 'anrr (list 'Lsyl 'anl FF)) (G3 (list 'iand (list 'Lsyl 'bkS_Tfin nk) lk)) (G3 (h 10)) (G3 (h 11)) (list 'mEqTrd (list 'Lsyl 'anll FF) (list 'Lsyl 'Taddeq1 (G3 (h 3)))) (G3 (list 'Lsyl 'anr SL)) (G3 (list 'mpbird (list 'sylc 'bkK_nopC KE '(La1i mEqId)) (h 12))) (list 'Lsyl 'anr FF))))) (let* ((TRANS (list '!! 'alimd 'p2 (list '!! 'alimd 'r2 (list '!! 'alimd 'm2 (list 'exp (list 'exp (list '!! 'iald 't3 (list 'exp INV))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkE 12 (list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'anwl TRANS)) (list 'Lmpd (list 'anwl (bkS_nApp 'bkK_noEmit (list SLOT np (h 9)))) (list 'Lmpd (list 'anwl (list '!! 'iald 'b (list 'Lsyl 'anl NS))) (list 'Lsyl 'bkK_next (list 'anwl (h 2))))))))))))))))))))))
		# The positions of the invariant, and a slot instruction that reaches one of them
		(def F local bkK_pos ((L D class) (c0 p r m set) (dummy i j k set)) wff
			#"(p = x_entry /\ bk_ph L D c0 mz r m) \/ p = mz \/ E. k (p = bk_addr k /\ bk_ph L D c0 k r m) \/ E. k E. j ((word_below (bk_total L) k /\ (pNat j /\ paLT j bk_ten)) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (bk_E L D) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) /\ bk_ph L D c0 (ms k) r m))))")
		(theorem F bkK_invI ((L D class) (c0 tr t2 set) (bound p r m set))
			#"a64_cfg p r m tr t2 -> x_state m p r -> bk_mem L D m -> bkK_pos L D c0 p r m -> bk_inv L D c0 tr t2"
			(with-dummies (aux1 aux2 aux3)
				(bkE 4
					(list 'Lsyl '(!! iex p)
						(list 'Lsyl '(!! iex r)
							(list 'Lsyl '(!! iex m)
								(list 'iand (bkA 4 1) (list 'iand (list 'iand (bkA 4 2) (bkA 4 3)) (bkA 4 4)))))))))
		(theorem F bkK_posDead ((L D class) (c0 p r m set)) #"p = mz -> bkK_pos L D c0 p r m"
			(with-dummies (aux1 aux2 aux3) '(Lsyl orl @ Lsyl orl orr)))
		(theorem F bkK_posSlot ((L D class) (c0 p r m k set))
			#"p = bk_addr k -> bk_ph L D c0 k r m -> bkK_pos L D c0 p r m"
			(with-dummies (aux1 aux2)
				'(exp @ Lsyl orl @ Lsyl orr @ !! put k2 @ exp @ mpbird
					(aneqd (Lsyl Teqeq2 @ Lsyl bkLc_k_bk_addr_0 @ Lsyl (bi2i mSetEq) anl)
						(Lsyl bkK_phC @ Lsyl (bi2i mSetEq) anl)) anr)))
		(theorem F bkK_posPad ((L D class) (c0 p r m k set) (J class) (bound i set))
			#"word_below (bk_total L) k -> pNat J -> paLT J bk_ten -> p = pAdd (bk_addr k) J -> bytes_seq (x_at (bk_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) -> bk_ph L D c0 (ms k) r m -> bkK_pos L D c0 p r m"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 7 n))) (up (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anl anr)))))
						(Pj '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))))
					(let* ((Pk (list 'Lsyl '(bi2i mSetEq) '(Lsyl anll anr))))
						(let*
							((CONG (list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx '(Lsyl anll anr)) (list 'aneqd (list 'Lsyl 'bNatCong Pj) (list 'Lsyl 'word_ltCongL Pj))) (list 'aneqd (list 'Lsyl 'Teqeq2 (list 'Taddeqd (list 'Lsyl 'bkLc_k_bk_addr_0 Pk) Pj)) (list 'aneqd (list 'Lsyl 'bkM_seqCongM (list 'Lsyl 'x_atCong Pk)) (list 'aneqd (list 'sylc 'bkK_nopC (list 'Lsyl 'x_atCong Pk) Pj) (list 'Lsyl 'bkK_phC (list 'Lsyl 'Tsuceq Pk))))))))
							(let*
								((BODY (list 'mpbird CONG (list 'iand (list 'iand (up (h 1)) (list 'iand (up (h 2)) (up (h 3)))) (list 'iand (up (h 4)) (list 'iand (up (h 5)) (list 'iand (up (h 6)) (up (h 7)))))))))
								(refine (bkE 7 (list 'orrd (list '!! 'put 'k1 (list 'exp (list '!! 'opsUseNat 'j2 (list 'Lsyl (h 2) 'anr) (list '!! 'put 'j1 (list 'exp BODY))))))))))))))
		(theorem F bkK_step ((L D class) (c0 tr p r m t k j M T q set) (E class) (bound p2 r2 m2 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q E -> bk_mem L D m -> ~ x_at E mz = x_escape -> A. p2 A. r2 A. m2 (bk_slot m p E -> a64_ins m p r p2 r2 m2 -> (x_state m2 p2 r2 /\ bk_mem L D m2) /\ bkK_pos L D c0 p2 r2 m2) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 9 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 5)) (R6 (h 6)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 4)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 4)) (bkS_nApp 'bk_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 7))))))
								(let* ((SL (bkS_nApp 'bk_slotAt (list (h 1) (h 8) nk lk)))) (let* ((SLOT (list 'mpbid (list 'bitrd (list 'Lsyl 'bkK_k_bk_slot_1 (list 'opsSym (h 3))) (list 'Lsyl 'bkK_k_bk_slot_2 KE)) (list 'Lsyl 'anl SL))) (np (list 'mpbird (list 'Lsyl 'bNatCong (h 3)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((NS (bkS_nApp 'bk_noSys (list SLOT np (h 9))))) (let* ((G3 (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl)))))) (let* ((FF (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd (G3 SLOT) '(Lsyl anr (Lsyl anl anl)))))) (let* ((INV (bkS_nApp 'bkK_invI (list 'anr (list 'Lsyl 'anll FF) (list 'Lsyl 'anlr FF) (list 'Lsyl 'anr FF))))) (let* ((TRANS (list '!! 'alimd 'p2 (list '!! 'alimd 'r2 (list '!! 'alimd 'm2 (list 'exp (list 'exp (list '!! 'iald 't3 (list 'exp INV))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkE 9 (list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'anwl TRANS)) (list 'Lmpd (list 'anwl (bkS_nApp 'bkK_noEmit (list SLOT np (h 9)))) (list 'Lmpd (list 'anwl (list '!! 'iald 'b (list 'Lsyl 'anl NS))) (list 'Lsyl 'bkK_next (list 'anwl (h 2))))))))))))))))))))))
		# The frame cell of an argument is a natural address below `2^31`
		(theorem F bkK_caLt ((L D C class))
			#"bk_ok L D -> pNat C -> paLT C (bk_ncells D) -> pNat (bk_ca L C) /\ paLT (bk_ca L C) u80000000"
			(let* ((nca '(sylc bk_caNat (Lsyl anl anll) anlr)))
				(bkE 3
					`(iand ,nca
						(bkS_Tsyl3 ordTrans ,nca
							(mpbid (Lsyl word_ltCongL (Dadd02 ,nca))
								(bkS_Tsyl3 wrW_ltAddL (La1i pZeroNat) ,nca (La1i ,(bkM-lt 0 8))))
							(bkS_Tsyl3 bk_caLt (Lsyl bk_okLayout anll) anlr anr))))))
		(theorem F bkK_ltNle ((A B C class))
			#"pNat A -> paLT A B -> ~ paLT C B -> pNat B -> pNat C -> paLT A C"
			(bkE 5
				`(Lmpd (sylc bkS_Ttri anr anlr)
					(eord
						(eord (exp (mpbird (Lsyl ordLtCongR (Lsyl Teqcom anr)) (anwl ,(bkA 5 2))))
							(exp (bkS_Tsyl3 ordTrans (anwl ,(bkA 5 1)) (anwl ,(bkA 5 2)) anr)))
						(exp (sylc absurd (anwl ,(bkA 5 3)) anr))))))
		(theorem F bkK_asym ((A B class)) #"pNat A -> paLT A B -> ~ paLT B A"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ bkS_Tsyl3 ordTrans anll anlr anr)))
		(theorem F bkK_xaLt ((L D J M T Y class) (x set))
			#"bk_ok L D -> bk_arg L J M T x Y -> ~ paLT bk_fs (bk_en L J M T) -> pNat (bk_xa L (bk_en L J M T) x) /\ paLT (bk_xa L (bk_en L J M T) x) u80000000"
			(mm1-proof
				(let*
					((ok '(Lsyl anll (Lsyl anl anl))) (lfs '(Lsyl anr (Lsyl anl anl)))
						(xe '(Lsyl anl (Lsyl anr anl))) (lt '(Lsyl anrl (Lsyl anr anl)))
						(nd '(Lsyl indNatCv (Lsyl anl anr))) (eq '(Lsyl anr anr)))
					(let* ((nn (list 'Lsyl 'indNatCv (list 'sylc 'bkS_fltFin lt '(La1i bkS_enNat)))))
						(let* ((ndn (list 'sylc 'pAddNat nd nn)))
							(let*
								((ceq (list 'mEqTrd (list 'bkS_nadd1 ndn) (list 'mEqTrd (list 'opsSym (list 'sylc 'pAddS nd nn)) (list 'mEqTrd (list 'Daddcom nd (list 'Lsyl 'pSuccNat nn)) eq)))))
								(let* ((dlt (list 'bkS_Tsyl3 'bkL_leLt nd (list 'sylc 'bkL_addLe nd nn) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'opsSym (list 'bkS_nadd1 ndn)) ceq)) (list 'Lsyl 'ordLtSuccSelf ndn))))) (let* ((dc (list 'bkS_Tsyl3 'wrW_ltAddR nd '(La1i (ax_mp bkL_lenNat bkMe_mulNat)) (bkS_nApp 'bkK_ltNle (list nd dlt lfs '(La1i bkS_enNat) (list 'La1i (bkM-nat 64))))))) (let* ((xa (list 'mEqTrd (list 'Lsyl 'bkS_fxaCong xe) (list 'bkS_Tsyl3 'bk_xaCell nn nd ceq)))) (let* ((cl (list 'bkS_Tsyl3 'bkK_caLt ok nd dc))) (refine (bkE 3 (list 'Lmpd (bkA 3 2) (list '!! 'opsElim 'n (list 'exp (list 'Lmpd '(Lsyl anrl anr) (list '!! 'opsElim 'd (list 'exp (list 'iand (list 'mpbird (list 'Lsyl 'bNatCong xa) (list 'Lsyl 'anl cl)) (list 'mpbird (list 'Lsyl 'word_ltCongL xa) (list 'Lsyl 'anr cl)))))))))))))))))))))
		# The invariant parts follow the memory `m` (a set variable)
		(theorem F bkK_k_a64_rd_0 ((A X Xc Yc class)) #"Xc = Yc -> (a64_rd Xc A X <-> a64_rd Yc A X)"
			(mm1-proof (bkLc-cong bkLc-tab 'a64_rd 0)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'a64_rd 'bkK_k_a64_rd_0 mm1-undef mm1-undef))
		(theorem F bkK_k_x_seq_0 ((Xc Yc class)) #"Xc = Yc -> (x_seq Xc <-> x_seq Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'x_seq 0))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'x_seq 'bkK_k_x_seq_0))
		(theorem F bkK_mM ((L D class) (m m2 set)) #"m = m2 -> (bk_mem L D m <-> bk_mem L D m2)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'bk_mem 2))))
		(theorem F bkK_frM ((L D J M T class) (g m m2 set))
			#"m = m2 -> (bk_frame L D J M T g m <-> bk_frame L D J M T g m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkLc-cong bkLc-tab 'bk_frame 6))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_frame mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef 'bkK_frM))
		(theorem F bkK_woM ((L D class) (w m m2 set)) #"m = m2 -> (bk_world L D w m <-> bk_world L D w m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_world 3))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'bk_world mm1-undef mm1-undef mm1-undef 'bkK_woM))
		(theorem F bkK_heM ((L D class) (c0 set) (J M T class) (g w s m m2 set))
			#"m = m2 -> (bk_here L D c0 J M T g w s m <-> bk_here L D c0 J M T g w s m2)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_here 9)))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_here mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef mm1-undef 'bkK_heM))
		(theorem F bkK_pMem ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (bk_phMem L D c0 J M T Q r m <-> bk_phMem L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'bk_phMem 8))))
		(theorem F bkK_pImm ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (bk_phImm L D c0 J M T Q r m <-> bk_phImm L D c0 J M T Q r m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phImm 8))))
		(theorem F bkK_pBin ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (bk_phBin L D c0 J M T Q r m <-> bk_phBin L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'bk_phBin 8))))
		(theorem F bkK_pExit ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (bk_phExit L D c0 J M T Q r m <-> bk_phExit L D c0 J M T Q r m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_phExit 8))))
		(theorem F bkK_pJmp ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (bk_phJmp L D c0 J M T Q r m <-> bk_phJmp L D c0 J M T Q r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bk_phJmp 8))))
		(theorem F bkK_pBr ((L D class) (c0 set) (J M T Q class) (r m m2 set))
			#"m = m2 -> (bk_phBr L D c0 J M T Q r m <-> bk_phBr L D c0 J M T Q r m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phBr 8))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phImm mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'bkK_pImm))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phBin mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'bkK_pBin))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phMem mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'bkK_pMem))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phExit mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'bkK_pExit))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phJmp mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'bkK_pJmp))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phBr mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				mm1-undef 'bkK_pBr))
		(theorem F bkK_pImmR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (bk_phImm L D c0 J M T Q r m <-> bk_phImm L D c0 J M T Q r2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phImm 7))))
		(theorem F bkK_pBinR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (bk_phBin L D c0 J M T Q r m <-> bk_phBin L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24)
					(bkLc-cong bkLc-tab 'bk_phBin 7))))
		(theorem F bkK_pMemR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (bk_phMem L D c0 J M T Q r m <-> bk_phMem L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'bk_phMem 7))))
		(theorem F bkK_pExitR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (bk_phExit L D c0 J M T Q r m <-> bk_phExit L D c0 J M T Q r2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_phExit 7))))
		(theorem F bkK_pJmpR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (bk_phJmp L D c0 J M T Q r m <-> bk_phJmp L D c0 J M T Q r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bk_phJmp 7))))
		(theorem F bkK_pBrR ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"r = r2 -> (bk_phBr L D c0 J M T Q r m <-> bk_phBr L D c0 J M T Q r2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phBr 7))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phImm mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'bkK_pImmR 'bkK_pImm))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phBin mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'bkK_pBinR 'bkK_pBin))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phMem mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'bkK_pMemR 'bkK_pMem))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phExit mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'bkK_pExitR 'bkK_pExit))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phJmp mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'bkK_pJmpR 'bkK_pJmp))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_phBr mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef
				'bkK_pBrR 'bkK_pBr))
		(theorem F bkK_phR ((L D class) (c0 set) (K class) (r r2 m set))
			#"r = r2 -> (bk_ph L D c0 K r m <-> bk_ph L D c0 K r2 m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(bkLc-cong bkLc-tab 'bk_ph 4))))
		(theorem F bkK_phM ((L D class) (c0 set) (K class) (r m m2 set))
			#"m = m2 -> (bk_ph L D c0 K r m <-> bk_ph L D c0 K r m2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkLc-cong bkLc-tab 'bk_ph 5))))
		# A rip inside the code is a word below `2^31`
		(theorem F bkK_31w ((X class)) #"pNat X -> paLT X u80000000 -> x_word X"
			`(exp @ iand anl @ bkS_Tsyl3 ordTrans anl anr (La1i ,(bkM-lt 2147483648 18446744073709551616))))
		(theorem F bkK_ripLt ((L D K J class))
			#"bk_ok L D -> pNat K -> paLT K (bk_total L) -> pNat J -> paLT J bk_ten -> pNat (pAdd (bk_addr K) J) /\ paLT (pAdd (bk_addr K) J) u80000000"
			(let* ((h (lambda (n) (bkA 5 n))))
				(let* ((na (list 'Lsyl 'bk_addrNat (h 2))))
					(let*
						((ca0
								(list 'bkS_Tsyl3 'bkK_caLt (h 1) '(La1i pZeroNat) (list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))
							(nx (list 'sylc 'pAddNat na (h 4)))
							(xy (list 'bkS_Tsyl3 'wrW_ltAddL (h 4) na (h 5))))
						(bkE 5
							(list 'iand nx
								(list 'bkS_Tsyl3 'ordTrans nx (list 'Lmpd (bkS_nApp 'bk_addrLt (list (h 1) (h 2) (h 3))) (list 'eord (list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'anwl nx) (list 'anwl xy) 'anr)) (list 'exp (list 'mpbid (list 'Lsyl 'ordLtCongR 'anr) (list 'anwl xy))))) (list 'Lsyl 'anr ca0))))))))
		# A load slot `MOV G, [A]`: the phase after it holds for every loaded value
		(theorem F bkK_k_x_state_0 ((P R Xc Yc class)) #"Xc = Yc -> (x_state Xc P R <-> x_state Yc P R)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'x_state 0))))
		(theorem F bkK_impc ((a b c wff)) #"(a -> b -> c) -> a /\ b -> c"
			'(exp @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anl anr) anl))
		(theorem F bkK_al2ex2 ((bound x set) (a b (wff x)) (c wff))
			#"A. x (a -> b -> c) -> E. x (a /\ b) -> c"
			'(Lsyl (!! bkK_al2ex x) (alimi bkK_impc)))
		(theorem F bkK_ldSt ((M N R S G A class) (bound x j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> E. x (a64_rd M A x /\ x_movEffect R S G x) -> x_state M N S"
			(bkE 3
				(list '!! 'opsElim 'x
					(list 'exp
						(bkS_nApp 'bkK_stMov
							(list (list 'anwl (bkA 3 1)) (list 'anwl (bkA 3 2)) (list 'anwl (bkA 3 3)) '(Lsyl bk_rdWord (Lsyl anl anr)) '(Lsyl anr anr)))))))
		(theorem F bkK_ld ((L D class) (c0 tr p r m t k j M T q set) (G A class) (bound r2 x set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q (bk_eLd G A) -> bk_mem L D m -> a64_low G -> pNat A -> paLT A u80000000 -> A. r2 A. x (a64_rd m A x -> x_movEffect r r2 G x -> bk_ph L D c0 (ms k) r2 m) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'bkK_ripLt (list (h 1) nk lk '(La1i tu8) (list 'La1i (bkM-lt 8 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exLd (list slot (K (h 10)) (K (h 11)) (K (h 12)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_ldSt (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anr EX)))))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (K (h 9))))) (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'sylc 'bkK_al2ex2 Cr (list 'Lsyl 'anr EX)))))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkE 12 (list 'exp (bkS_nApp 'bkK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsLd) '(La1i tu8) (list 'La1i (bkM-lt 8 10)) '(La1i (!! ax_gen i bk_padAbs)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))
		# The rip after a whole slot
		(theorem F bkK_ripTen ((L D K class))
			#"bk_ok L D -> pNat K -> paLT K (bk_total L) -> pNat (pAdd (bk_addr K) bk_ten) /\ paLT (pAdd (bk_addr K) bk_ten) u80000000"
			(let*
				((nx '(sylc pAddNat (Lsyl bk_addrNat anlr) (La1i bkL_tenNat)))
					(ca0
						(list 'Lsyl 'anr
							(list 'bkS_Tsyl3 'bkK_caLt 'anll '(La1i pZeroNat)
								(list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))))
				(bkE 3
					(list 'iand nx
						(list 'Lmpd '(bkS_Tsyl3 bk_addrLt anll anlr anr)
							(list 'eord
								(list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'anwl nx) 'anr (list 'anwl ca0)))
								(list 'exp (list 'mpbird (list 'Lsyl 'word_ltCongL 'anr) (list 'anwl ca0)))))))))
		# An immediate slot `MOV G, X` (all 10 octets) reaching the next slot's phase
		(theorem F bkK_movI ((L D class) (c0 tr p r m t k j M T q set) (G X class) (bound r2 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q (bk_eMovI G X) -> bk_mem L D m -> pNat G -> paLT G u10 -> x_word X -> A. r2 (x_movEffect r r2 G X -> bk_ph L D c0 (ms k) r2 m) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RT (bkS_nApp 'bkK_ripTen (list (h 1) nk lk)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exMovI (list slot (K (h 10)) (K (h 11)) (K (h 12)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stMov (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RT)) (list 'Lsyl 'anr (K RT)))) (list 'Lsyl 'anr (K (h 3))) (K (h 12)) (list 'Lsyl 'anr EX))))) (PH (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'Lmpd (list 'Lsyl 'anr EX) Cr)))) (let* ((POS (list '!! 'opsUseNat 'k2 (list 'Lsyl 'pSuccNat (K nk)) (bkS_nApp 'bkK_posSlot (list (list 'mEqTrd (list 'anwl P2) (list 'mEqTrd (list 'Lsyl 'bk_addrSucc (list 'anwl (K nk))) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr)))) (list 'mpbid (list 'Lsyl 'bkK_phC '(opsSym anrr)) (list 'anwl PH))))))) (let* ((F% (list 'iand (list 'iand ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (K (h 9)))) POS))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2) (bkE 12 (list 'exp (bkS_nApp 'bkK_step (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsMovI) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1))))))))))))))))))))))
		(theorem F bkK_stSame ((M N R S class) (bound j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> S = R -> x_state M N S"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 4 k))))
					(refine
						(bkE 4
							`(iand (iand ,(h 1) ,(h 2))
								(!! iald i (exp (mpbird (Lsyl bkK_wordC (Lsyl bkK_k_x_at_0 (anwl ,(h 4)))) (sylc bkK_regsAt (anwl ,(h 3)) anr))))))))))
		# `JMP RCX` with rcx 0 reaches address 0
		(theorem F bkK_jmpDead ((L D class) (c0 tr p r m t k j M T q set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q bk_eJmp -> bk_mem L D m -> x_reg r x_rcx = mz -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 10 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let* ((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exJmp (list slot (K np) ins)))) (let* ((P0 (list 'mEqTrd (list 'Lsyl 'anr EX) (K (h 10)))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P0) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 18446744073709551616)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anll EX)))))) (let* ((F% (list 'iand (list 'iand ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (K (h 9)))) (list 'Lsyl 'bkK_posDead P0)))) (with-dummies (aux1 aux2) (bkE 10 (bkS_nApp 'bkK_step (list (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) '(La1i bk_nsJmp) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))))))))))))))))
		# `bk_phMem` follows its node position
		(theorem F bkK_k_bk_srcAt_2 ((L T class) (c0 g w s set) (Xc Yc class))
			#"Xc = Yc -> (bk_srcAt L c0 Xc T g w s <-> bk_srcAt L c0 Yc T g w s)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkLc-cong bkLc-tab 'bk_srcAt 2))))
		(theorem F bkK_k_bk_srcAt_3 ((L J class) (c0 g w s set) (Xc Yc class))
			#"Xc = Yc -> (bk_srcAt L c0 J Xc g w s <-> bk_srcAt L c0 J Yc g w s)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkLc-cong bkLc-tab 'bk_srcAt 3))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_srcAt mm1-undef mm1-undef 'bkK_k_bk_srcAt_2 'bkK_k_bk_srcAt_3 mm1-undef mm1-undef
				mm1-undef))
		(theorem F bkK_k_bk_frame_2 ((L D M T class) (g m set) (Xc Yc class))
			#"Xc = Yc -> (bk_frame L D Xc M T g m <-> bk_frame L D Yc M T g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'bk_frame 2))))
		(theorem F bkK_k_bk_frame_3 ((L D J T class) (g m set) (Xc Yc class))
			#"Xc = Yc -> (bk_frame L D J Xc T g m <-> bk_frame L D J Yc T g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'bk_frame 3))))
		(theorem F bkK_k_bk_frame_4 ((L D J M class) (g m set) (Xc Yc class))
			#"Xc = Yc -> (bk_frame L D J M Xc g m <-> bk_frame L D J M Yc g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'bk_frame 4))))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_frame mm1-undef mm1-undef 'bkK_k_bk_frame_2 'bkK_k_bk_frame_3 'bkK_k_bk_frame_4
				mm1-undef 'bkK_frM))
		(theorem F bkK_k_bk_here_3 ((L D M T class) (c0 g w s m set) (Xc Yc class))
			#"Xc = Yc -> (bk_here L D c0 Xc M T g w s m <-> bk_here L D c0 Yc M T g w s m)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_here 3)))
		(theorem F bkK_k_bk_here_4 ((L D J T class) (c0 g w s m set) (Xc Yc class))
			#"Xc = Yc -> (bk_here L D c0 J Xc T g w s m <-> bk_here L D c0 J Yc T g w s m)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_here 4)))
		(theorem F bkK_k_bk_here_5 ((L D J M class) (c0 g w s m set) (Xc Yc class))
			#"Xc = Yc -> (bk_here L D c0 J M Xc g w s m <-> bk_here L D c0 J M Yc g w s m)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_here 5)))
		(define bkLc-tab
			(bkLc-lemma bkLc-tab 'bk_here mm1-undef mm1-undef mm1-undef 'bkK_k_bk_here_3 'bkK_k_bk_here_4
				'bkK_k_bk_here_5 mm1-undef mm1-undef mm1-undef 'bkK_heM))
		(theorem F bkK_k_bk_phMem_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phMem L D c0 Xc M T Q r m <-> bk_phMem L D c0 Yc M T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'bk_phMem 3))))
		(theorem F bkK_k_bk_phMem_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phMem L D c0 J Xc T Q r m <-> bk_phMem L D c0 J Yc T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'bk_phMem 4))))
		(theorem F bkK_k_bk_phMem_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phMem L D c0 J M Xc Q r m <-> bk_phMem L D c0 J M Yc Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'bk_phMem 5))))
		(theorem F bkK_k_bk_phMem_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phMem L D c0 J M T Xc r m <-> bk_phMem L D c0 J M T Yc r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(bkLc-cong bkLc-tab 'bk_phMem 6))))
		(theorem F bkK_phMemI ((L D class) (c0 r m j M T q set) (K class))
			#"K = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phMem L D c0 j M T q r m -> bk_ph L D c0 K r m"
			(mm1-proof
				(let*
					((e (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))) (s (lambda (p) p)) (hq 'anl)
						(ht '(Lsyl anl anr)) (hm '(Lsyl anl (Lsyl anr anr)))
						(hj '(Lsyl anl (Lsyl anr (Lsyl anr anr)))) (G '(Lsyl anr (Lsyl anr (Lsyl anr anr)))))
					(let*
						((IDX
								(list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_1 (e hj)) (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_2 (e hm)) (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_3 (e ht)) (list 'Lsyl 'bkLc_k_bk_idx_4 (e hq))))))
							(RNG
								(list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx (s hj)) (list 'bitrd (list 'Lsyl 'xBelowBound (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkLc_k_bk_n_1 (e hj)))) (list 'Lsyl 'xBelowIdx (s hm)))) (list 'aneqd (list 'bitrd (list 'Lsyl 'xBelowBound (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_gl_1 (e hj)) (list 'Lsyl 'bkLc_k_bk_gl_2 (e hm)))) (list 'Lsyl 'xBelowIdx (s ht))) (list 'bitrd (list 'Lsyl 'xBelowBound (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_size_1 (e hj)) (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_size_2 (e hm)) (list 'Lsyl 'bkLc_k_bk_size_3 (e ht))))) (list 'Lsyl 'xBelowIdx (s hq))))))
							(PM
								(list 'bitrd (list 'Lsyl 'bkK_k_bk_phMem_3 (e hj)) (list 'bitrd (list 'Lsyl 'bkK_k_bk_phMem_4 (e hm)) (list 'bitrd (list 'Lsyl 'bkK_k_bk_phMem_5 (e ht)) (list 'Lsyl 'bkK_k_bk_phMem_6 (e hq)))))))
						(let*
							((BODY (list 'iand (list 'iand (list 'mEqTrd (list 'Lsyl 'anll G) (list 'opsSym IDX)) (list 'mpbird RNG (list 'Lsyl 'anlr G))) (list 'Lsyl 'orr (list 'Lsyl 'orl (list 'mpbird PM (list 'Lsyl 'anr G)))))))
							(refine
								(bkE 3 (list '!! 'put 'j1 (list 'exp (list '!! 'put 'M1 (list 'exp (list '!! 'put 'T1 (list 'exp (list '!! 'put 'q1 (list 'exp BODY)))))))))))))))
		# The bounds check `JRCXZ +28`: to the slot 3 ahead when rcx is 0, else into the padding before the next slot
		(theorem F bkK_jzZ ((L D class) (c0 p r m k p2 r2 m2 set))
			#"bk_ok L D -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> pNat k -> paLT (pAdd k (Tb1 u1)) (bk_total L) -> r2 = r -> m2 = m -> p2 = pAdd (pAdd p u2) (Tb0 (Tb0 (Tb1 (Tb1 u1)))) -> bk_ph L D c0 (pAdd k (Tb1 u1)) r m -> (x_state m2 p2 r2 /\ bk_mem L D m2) /\ bkK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 10 n))))
					(let*
						((na (list 'Lsyl 'bk_addrNat (h 5)))
							(n3 (list 'sylc 'pAddNat (h 5) (list 'La1i (bkM-nat 3))))
							(MM (list 'opsSym (h 8))))
						(let*
							((R3 (bkS_nApp 'bkK_ripLt (list (h 1) n3 (h 6) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))
								(P2 (list 'mEqTrd (h 9) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Taddeq1 (h 4))) (list 'mEqTrd (list 'Daddass na '(La1i tu2) (list 'La1i (bkM-nat 28))) (list 'mEqTrd (list 'La1i (list 'ax_mp (list 'Teqtr (bkM-add 2 28) (list 'Teqcom (bkM-mul 10 3))) 'Taddeq2)) (list 'sylc 'bk_addrPlus (h 5) (list 'La1i (bkM-nat 3)))))))))
							(let*
								((W (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'mEqTrd P2 (list 'opsSym (list 'Dadd02 (list 'Lsyl 'bk_addrNat n3))))) (list 'sylc 'bkK_31w (list 'Lsyl 'anl R3) (list 'Lsyl 'anr R3)))))
								(with-dummies (aux1 aux2) (bkE 10 (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (h 2)) W (list 'Lsyl 'anr (h 2)) (h 7)))) (list 'mpbid (list 'Lsyl 'bkK_mM MM) (h 3))) (list '!! 'opsUseNat 'k2 n3 (bkS_nApp 'bkK_posSlot (list (list 'mEqTrd (list 'anwl P2) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr))) (list 'mpbid (list 'Lsyl 'bkK_phC '(opsSym anrr)) (list 'anwl (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym (h 7))) (h 10)))))))))))))))))
		(theorem F bkK_jzN ((L D class) (c0 p r m k p2 r2 m2 set) (bound i set))
			#"bk_ok L D -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> word_below (bk_total L) k -> bytes_seq (x_at (bk_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i u2 -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) -> r2 = r -> m2 = m -> p2 = pAdd p u2 -> bk_ph L D c0 (ms k) r m -> (x_state m2 p2 r2 /\ bk_mem L D m2) /\ bkK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((nk (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 5)))) (MM (list 'opsSym (h 9))))
						(let*
							((R2 (bkS_nApp 'bkK_ripLt (list (h 1) nk (list 'Lsyl 'anr (h 5)) '(La1i tu2) (list 'La1i (bkM-lt 2 10)))))
								(P2 (list 'mEqTrd (h 10) (list 'Lsyl 'Taddeq1 (h 4)))))
							(let*
								((W (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl R2) (list 'Lsyl 'anr R2)))))
								(with-dummies (aux1 aux2) (bkE 11 (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (h 2)) W (list 'Lsyl 'anr (h 2)) (h 8)))) (list 'mpbid (list 'Lsyl 'bkK_mM MM) (h 3))) (bkS_nApp 'bkK_posPad (list (h 5) '(La1i tu2) (list 'La1i (bkM-lt 2 10)) P2 (h 6) (h 7) (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym (h 8))) (h 11))))))))))))))
		(theorem F bkK_jrcxz ((L D class) (c0 tr p r m t k j M T q set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q (bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) -> bk_mem L D m -> paLT (pAdd k (Tb1 u1)) (bk_total L) -> (x_reg r x_rcx = mz -> bk_ph L D c0 (pAdd k (Tb1 u1)) r m) -> (~ x_reg r x_rcx = mz -> bk_ph L D c0 (ms k) r m) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 5)) (bkS_nApp 'bk_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 8))))))
								(let* ((na (list 'Lsyl 'bk_addrNat nk)) (SL (bkS_nApp 'bk_slotAt (list (h 1) (h 9) nk lk)))) (let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) na)) (RL (bkS_nApp 'bkK_ripLt (list (h 1) nk lk '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))) (let* ((PL (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'mEqTrd (h 4) (list 'opsSym (list 'Dadd02 na)))) (list 'Lsyl 'anr RL)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exJrcxz (list slot (list 'La1i (bkM-nat 28)) (list 'La1i (bkM-lt 28 128)) (K np) (K PL) ins)))) (let* ((Z (lambda (x) (list 'Lsyl x 'anl))) (SR (list 'Lsyl 'anll EX)) (MM (list 'Lsyl 'anlr EX))) (let* ((CZ (list 'exp (bkS_nApp 'bkK_jzZ (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 9))) (Z (K (h 4))) (Z (K nk)) (Z (K (h 10))) (Z SR) (Z MM) '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (Z (K (h 11)))))))) (CN (list 'exp (bkS_nApp 'bkK_jzN (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 9))) (Z (K (h 4))) (Z (K (list 'iand (list 'Lsyl 'bkS_Tfin nk) lk))) (Z (K (list 'Lsyl 'anr SL))) (Z (K (list 'mpbird (list 'sylc 'bkK_nopC KE '(La1i mEqId)) '(La1i (!! ax_gen i bk_padE2))))) (Z SR) (Z MM) '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (Z (K (h 12))))))))) (refine (bkE 12 (bkS_nApp 'bkK_step (list (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) '(La1i bk_nsJrcxz) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anr EX) (list 'eord CZ CN))))))))))))))))))))))))
		# `SHR RCX, K`: the quotient is a word
		(theorem F bkK_qLe ((Q N V class))
			#"pNat Q -> pNat N -> paLT mz N -> pNat V -> paLT Q (pAdd (pMul Q N) V) \/ Q = pAdd (pMul Q N) V"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 4 n) 'anl))) (nd '(Lsyl indNatCv (Lsyl anl anr))))
					(let*
						((NE
								(list 'mEqTrd (list 'Tmuleq2d (list 'opsSym '(Lsyl anr anr))) (list 'mEqTrd (list 'Dmuladd (h 1) '(La1i (pSuccNat pZeroNat)) nd) (list 'Taddeqd (list 'Dmul12 (h 1)) '(La1i mEqId))))))
						(refine
							(bkE 4
								(list 'Lmpd (bkA 4 3) (list '!! 'opsElim 'd (list 'exp (list 'mpbird (list 'oreqd (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Lsyl 'Taddeq1 NE) (list 'Daddass (h 1) (list 'sylc 'pMulNat (h 1) nd) (h 4)))) (list 'Lsyl 'Teqeq2 (list 'mEqTrd (list 'Lsyl 'Taddeq1 NE) (list 'Daddass (h 1) (list 'sylc 'pMulNat (h 1) nd) (h 4))))) (list 'sylc 'bkL_addLe (h 1) (list 'sylc 'pAddNat (list 'sylc 'pMulNat (h 1) nd) (h 4)))))))))))))
		(theorem F bkK_wLe ((V X class)) #"x_word X -> pNat V -> paLT V X \/ V = X -> x_word V"
			(bkE 3 '(iand anlr (bkS_Tsyl3 bkL_leLt anlr anr (Lsyl anr anll)))))
		(theorem F bkK_shrSt ((M N R S K class) (bound q t j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 K))) /\ (x_reg R x_rcx = pAdd (pMul q (a64_pow2 K)) t /\ a64_arith R S x_rcx q)) -> x_state M N S"
			(mm1-proof
				(let*
					((h (lambda (n) (list 'Lsyl (bkA 3 n) 'anl))) (nq '(Lsyl anll anr))
						(nt '(Lsyl anrl (Lsyl anl anr))) (lt '(Lsyl anrr (Lsyl anl anr)))
						(eq '(Lsyl anrl anr)) (ar '(Lsyl anrr anr)))
					(let*
						((WR
								(list '!! 'opsUseNat 'i '(La1i tu1) (list 'mpbid (list 'Lsyl 'bkK_wordC (list 'Lsyl 'x_atCong 'anrr)) (list 'sylc 'bkK_regsAt (list 'anwl (h 3)) (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL 'anrr) (list 'La1i (bkM-lt 1 17)))))))))
						(let*
							((pos (list 'bkS_Tsyl3 'bkL_leLt '(La1i pZeroNat) (list 'Lsyl '(eori orr orl) (list 'Lsyl 'bkS_TzeroLe nt)) lt)))
							(with-dummies (aux1 aux2 aux3)
								(bkE 3 (list '!! 'opsElim 'q (list '!! 'opsElim 't (list 'exp (bkS_nApp 'bkK_stArith (list (h 1) (h 2) (h 3) (list 'bkS_Tsyl3 'bkK_wLe WR nq (list 'mpbird (list 'oreqd (list 'Lsyl 'ordLtCongR eq) (list 'Lsyl 'Teqeq2 eq)) (bkS_nApp 'bkK_qLe (list nq '(La1i pTheNat) pos nt)))) ar))))))))))))
		# `MOV RAX, [RDX + 8 RCX]`
		(theorem F bkK_ldx ((L D class) (c0 tr p r m t k j M T q set) (bound r2 x set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q bk_eLdx -> bk_mem L D m -> A. r2 A. x (a64_rd m (a64_idx r) x -> x_movEffect r r2 x_rax x -> bk_ph L D c0 (ms k) r2 m) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 9 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'bkK_ripLt (list (h 1) nk lk '(La1i tu4) (list 'La1i (bkM-lt 4 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exLdx (list slot (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_ldSt (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anr EX)))))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (K (h 9))))) (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'sylc 'bkK_al2ex2 Cr (list 'Lsyl 'anr EX)))))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkE 9 (list 'exp (bkS_nApp 'bkK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsLdx) '(La1i tu4) (list 'La1i (bkM-lt 4 10)) '(La1i (!! ax_gen i bk_padE4)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))
		# Stores `MOV [A], G` and `MOV [RDX + 8 RCX], RAX`: the phase after them holds for every written memory
		(theorem F bkK_st ((L D class) (c0 tr p r m t k j M T q set) (G A class) (bound m2 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q (bk_eSt G A) -> bk_mem L D m -> a64_low G -> pNat A -> paLT A u80000000 -> ~ paLT A (bk_ca L mz) -> A. m2 (a64_wr m A (x_reg r G) m2 -> bk_ph L D c0 (ms k) r m2) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 13 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'bkK_ripLt (list (h 1) nk lk '(La1i tu8) (list 'La1i (bkM-lt 8 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cm '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exSt (list slot (K (h 10)) (K (h 11)) (K (h 12)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (SR (list 'Lsyl 'anlr EX)) (WR (list 'Lsyl 'anr EX))) (let* ((ST (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anl (list 'Lsyl 'bk_wrSeq WR)) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) SR)))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (bkS_nApp 'bk_wrMem (list (K (h 9)) WR (K (h 11)) (K (h 13)))))) (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym SR)) (list 'Lmpd WR Cm))))) (let* ((T1 (list '!! 'alimd 'm2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1) (bkE 13 (list 'exp (bkS_nApp 'bkK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsSt) '(La1i tu8) (list 'La1i (bkM-lt 8 10)) '(La1i (!! ax_gen i bk_padAbs)) (list 'Lsyl '(alimi alcom) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1))))))))))))))))))))))
		(theorem F bkK_stx ((L D class) (c0 tr p r m t k j M T q set) (bound m2 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q bk_eStx -> bk_mem L D m -> pNat (a64_idx r) -> ~ paLT (a64_idx r) (bk_ca L mz) -> A. m2 (a64_wr m (a64_idx r) (x_reg r x_rax) m2 -> bk_ph L D c0 (ms k) r m2) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'bkK_ripLt (list (h 1) nk lk '(La1i tu4) (list 'La1i (bkM-lt 4 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cm '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exStx (list slot (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (SR (list 'Lsyl 'anlr EX)) (WR (list 'Lsyl 'anr EX))) (let* ((ST (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anl (list 'Lsyl 'bk_wrSeq WR)) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) SR)))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (bkS_nApp 'bk_wrMem (list (K (h 9)) WR (K (h 10)) (K (h 11)))))) (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym SR)) (list 'Lmpd WR Cm))))) (let* ((T1 (list '!! 'alimd 'm2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1) (bkE 11 (list 'exp (bkS_nApp 'bkK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsStx) '(La1i tu4) (list 'La1i (bkM-lt 4 10)) '(La1i (!! ax_gen i bk_padE4)) (list 'Lsyl '(alimi alcom) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1))))))))))))))))))))))
		# A word is stored as itself
		(theorem F bkK_encW ((L D X class)) #"bk_enc L D (ir_tWord ir_w64) X = X"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (sem-unfold 'ir_tWord '((ir_n2)))
								(lambda (%v4) (tac-bind (sem-unfold 'ir_tCode '((cv s))) (lambda (%v5) (bkL-tu %v4 %v5 'Lid)))))
							(lambda (%v6) (tac-return (cdr %v6)))) (lambda (%v7) (tac-return (car %v7))))
					(lambda (c1)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (sem-unfold 'ir_tWord '((ir_n2))) (lambda (%v8) (tac-bind (sem-unfold 'ir_tTable '((cv w) (cv e))) (lambda (%v9) (bkL-tu %v8 %v9 'Lid))))) (lambda (%v10) (tac-return (cdr %v10))))
								(lambda (%v11) (tac-return (car %v11))))
							(lambda (c2)
								(refine (list 'Teqtr (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 's (list 'La1i (list 'ax_mp c1 'inot)))) 'wr_iteF) (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 'w (list '!! 'nexd 'e (list 'La1i (list 'ax_mp c2 'inot))))) 'wr_iteF)))))))))
		# A word argument's value is read from its frame cell
		(theorem F bkK_argW ((L D class) (c0 set) (J M T class) (g w s m y v x set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T y (ir_tWord ir_w64) -> ir_look g y v -> a64_rd m (bk_xa L (bk_en L J M T) y) x -> x = v"
			(bkE 4
				(list 'Lmpd (list 'sylc 'bk_hereArg (bkA 4 1) (bkA 4 2))
					(list '!! 'opsElim 'v2
						(list 'exp
							(list 'mEqTrd (list 'sylc 'bk_rdFun (list 'anwl (bkA 4 4)) '(Lsyl anrr anr)) (list 'mEqTrd '(La1i bkK_encW) (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'anwl (bkA 4 3)))))))))))
		# A table is stored as its address
		(theorem F bkK_encT ((L D X class) (b set))
			#"bk_enc L D (ir_tTable ir_w64 b) X = bk_ta L D (bk_tix D X)"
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
		(theorem F bkK_argT ((L D class) (c0 set) (J M T class) (g w s m x e v x2 set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T x (ir_tTable ir_w64 e) -> ir_look g x v -> a64_rd m (bk_xa L (bk_en L J M T) x) x2 -> x2 = bk_ta L D (bk_tix D v)"
			(bkE 4
				(list 'Lmpd (list 'sylc 'bk_hereArg (bkA 4 1) (bkA 4 2))
					(list '!! 'opsElim 'v2
						(list 'exp
							(list 'mEqTrd (list 'sylc 'bk_rdFun (list 'anwl (bkA 4 4)) '(Lsyl anrr anr)) (list 'mEqTrd (list 'Lsyl 'bkS_fencCongX (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'anwl (bkA 4 3))))) '(La1i bkK_encT))))))))
		# A move keeps the other registers
		(theorem F bkK_movO ((R S J V K class))
			#"pNat K -> x_movEffect R S J V -> ~ K = J -> x_reg S K = x_reg R K"
			(mm1-proof
				(let* ((KE '(Lsyl anrr anl)))
					(refine
						(bkE 3
							(list '!! 'opsUseNat 'k (bkA 3 1)
								(list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atCong 'anrr)) (list 'mEqTrd (list 'mpd (list 'mtd (list 'Lsyl (bkA 3 3) 'anl) (list 'exp (list 'mEqTrd (list 'opsSym KE) 'anr))) (list 'Lsyl '(!! eal k) (list 'Lsyl 'anr (list 'Lsyl (bkA 3 2) 'anl)))) (list 'Lsyl 'x_atCong 'anrr)))))))))
		(theorem F bkK_al2exx ((bound x y set) (a (wff x y)) (c wff))
			#"A. x A. y (a -> c) -> E. x E. y a -> c"
			'(Lsyl (!! bkK_al2ex x) (alimi (!! bkK_al2ex y))))
		(theorem F bkK_shr ((L D class) (c0 tr p r m t k j M T q set) (K class) (bound r2 q2 t2 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q (bk_eShr K) -> bk_mem L D m -> pNat K -> paLT K u40 -> A. r2 A. q2 A. t2 (((pNat q2 /\ (pNat t2 /\ paLT t2 (a64_pow2 K))) /\ (x_reg r x_rcx = pAdd (pMul q2 (a64_pow2 K)) t2 /\ a64_arith r r2 x_rcx q2)) -> bk_ph L D c0 (ms k) r2 m) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'bkK_ripLt (list (h 1) nk lk '(La1i tu4) (list 'La1i (bkM-lt 4 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exShr (list slot (K (h 10)) (K (h 11)) (K np) ins)))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_shrSt (list (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) (list 'Lsyl 'anr EX)))))) (let* ((F% (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (K (h 9))))) (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'sylc 'bkK_al2exx Cr (list 'Lsyl 'anr EX)))))) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (bkE 11 (list 'exp (bkS_nApp 'bkK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) '(La1i bk_nsShr) '(La1i tu4) (list 'La1i (bkM-lt 4 10)) '(La1i (!! ax_gen i bk_padE4)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))))
