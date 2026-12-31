# A memory that grows: the pages of the module and the octets that the bottom maps
(define-library (backend wasm proof pages)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) mp* sym)
		(prefix (only (backend wasm proof octets) F) backend/wasm/proof/octets:)
		(prefix (only (backend wasm proof effects) F) backend/wasm/proof/effects:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/pages"))
		(import-unit F backend/wasm/proof/octets:F)
		(import-unit F backend/wasm/proof/effects:F)
		(define (old p) `(Lsyl ,p anl))
		(define (s . xs) (string-concatenate xs))
		(define grown "(w32_cat B (seq_rep mz N))")
		(define mapped "(seq_write M (w32_len B) (seq_rep mz C) C)")

		# -- The octets

		(define octets-of '(Lsyl bwd_octetsVec bwd_memOctets))
		(theorem F bwd_zeroOct ((N class)) "pNat N -> bytes_seq (seq_rep mz N) N" (named 'obl_repOct))
		(theorem F bwd_grownSeq ((B N class)) (s #"bytes_seq B (w32_len B) /\ pNat N -> bytes_seq " grown " (pAdd (w32_len B) N)")
			'(Lsyl (bi2i seq_bytes) (sylc seq_catSeq (Lsyl (bi1i seq_bytes) anl) (Lsyl (bi1i seq_bytes) (Lsyl bwd_zeroOct anr)))))
		(theorem F bwd_belowMore ((J N C class)) #"((pNat J /\ (pNat N /\ pNat C)) /\ ~ paLT N C) /\ paLT J C -> paLT J N" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwd_sumHigh ((L J I class)) #"((pNat L /\ pNat J) /\ pAdd L J = I) /\ ~ paLT L u100000 -> ~ paLT I u100000" (proof (by lia :cert ((1 1) (0 1)))))
		(define sizes #"((bwd_mem B M /\ (pNat N /\ pNat C)) /\ ~ paLT N C)")
		(theorem F bwd_memLow ((B M class)) "bwd_mem B M -> ~ paLT (w32_len B) u100000" (named `(Lsyl anl ,(pth 'anl 'anr))))
		# an octet in the window is a new one, and any other was there
		(theorem F bwd_newAt ((B M N C class) (i j o set)) (s sizes #" /\ ((word_below C j /\ pAdd (w32_len B) j = i) /\ bytes_at " mapped " i o) -> bytes_at " grown #" i o /\ ~ paLT i u100000")
			(lets ((mem (pth 'anl 'anl 'anl)) (seq `(Lsyl ,octets-of ,mem)) (nL `(Lsyl seq_nat ,seq)) (below (pth 'anr 'anl 'anl)) (nJ `(Lsyl indNatCv (Lsyl anl ,below))) (is (pth 'anr 'anl 'anr))
					(zero `(mpbid (Lmpd ,is (Lmpd ,below (Lsyl seq_writeIn ,nL))) ,(pth 'anr 'anr))))
				`(iand
					(mpbird (Lmpd ,is (Lmpd (Lsyl anl ,below) (sylc seq_catRightAt ,seq (Lsyl bwd_octetsVec (Lsyl bwd_zeroOct ,(pth 'anl 'anl 'anr 'anl))))))
						(Lsyl (bi2i seq_repAt) (iand (iand (Lsyl anl ,below) (Lsyl bwd_belowMore (iand (iand (iand ,nJ ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr)) (Lsyl anr ,below))))
							(Lsyl anr (Lsyl (bi1i seq_repAt) ,zero)))))
					(Lsyl bwd_sumHigh (iand (iand (iand ,nL ,nJ) ,is) (Lsyl bwd_memLow ,mem))))))
		(theorem F bwd_oldAt ((B M N C class) (bound i o set)) (s sizes #" /\ (~ seq_win (w32_len B) C i /\ bytes_at " mapped " i o) -> bytes_at " grown #" i o /\ ~ paLT i u100000")
			(lets ((mem (pth 'anl 'anl 'anl)) (seq `(Lsyl ,octets-of ,mem)))
				`(Lmpd (Lmpd (mpbid (Lsyl seq_writeOut ,(pth 'anr 'anl)) ,(pth 'anr 'anr)) (Lsyl (!! bwd_memOf i o) ,mem)) (exp (iand
					(mpbird (Lmpd (Lsyl anl (Lmpd (Lsyl anl anr) (Lsyl seq_bound ,(old seq)))) (Lsyl seq_catLeftAt ,(old `(Lsyl bwd_octetsVec (Lsyl bwd_zeroOct ,(pth 'anl 'anl 'anr 'anl)))))) (Lsyl anl anr))
					(Lsyl anr anr))))))
		(theorem F bwd_growAt ((B M N C class) (bound i o j set)) (s sizes #" /\ bytes_at " mapped " i o -> bytes_at " grown #" i o /\ ~ paLT i u100000")
			`(casesda
				(Lmpd anr ,(old `(Lcom12 (!! eex j (Lcom12 (exp (Lsyl bwd_newAt (iand ,(old 'anl) (iand anr ,(old 'anr))))))))))
				(Lsyl bwd_oldAt (iand ,(old 'anl) (iand anr ,(old 'anr))))))
		(theorem F bwd_pagesN ((B class) (p q set)) "q = p -> (w32_memPages B q <-> w32_memPages B p)" (proof (by congr)))
		(theorem F bwd_somePages ((B class) (bound p q set)) "E. p w32_memPages B p -> E. q w32_memPages B q" '(!! eex p (!! xPut q xSetS (mpbird (Lsyl bwd_pagesN anr) anl))))
		(theorem F bwd_moreHigh ((L K class)) #"(pNat L /\ pNat K) /\ ~ paLT L u100000 -> ~ paLT (pAdd L K) u100000" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_lenBounds ((L K class)) #"(((pNat L /\ pNat K) /\ ~ paLT L u100000) /\ ~ paLT u100000000 (pAdd L K)) -> ~ paLT (pAdd L K) u100000 /\ ~ paLT u100000000 (pAdd L K)"
			'(iand (Lsyl bwd_moreHigh anl) anr))
		(theorem F pub bwd_memGrow ((B M N C class) (bound p set))
			(s #"((bwd_mem B M /\ (pNat N /\ pNat C)) /\ (~ paLT N C /\ ~ paLT u100000000 (pAdd (w32_len B) N))) /\ E. p w32_memPages " grown " p -> bwd_mem " grown " " mapped)
			(lets ((mem (pth 'anl 'anl 'anl)) (octets `(Lsyl bwd_memOctets ,mem)) (nN (pth 'anl 'anl 'anr 'anl)) (seq `(Lsyl bwd_grownSeq (iand ,octets ,nN))) (len `(Lsyl ws_lenOf (Lsyl bwd_octetsVec ,seq))))
				(named `(iand
					(iand (mpbird (Lsyl bwd_octetsAre ,len) ,seq) (mpbird (Lsyl bwd_lenLow ,len)
						(Lsyl bwd_lenBounds (iand (iand (iand (Lsyl seq_nat (Lsyl bwd_octetsVec ,octets)) ,nN) (Lsyl bwd_memLow ,mem)) ,(pth 'anl 'anr 'anr)))))
					(iand (Lsyl (!! bwd_somePages p q) anr) (!! iald i (!! iald o (exp (Lsyl (!! bwd_growAt i o j) (iand ,(old `(iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl))) anr))))))))))

		# -- What Linux says

		(theorem F bwd_notWithin ((L J I class)) #"((pNat L /\ pNat J) /\ pAdd L J = I) -> ~ paLT I L" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_winHigh ((L C class) (i set) (bound j set)) #"pNat L -> seq_win L C i -> ~ paLT i L"
			'(Lcom12 (!! eex j (Lcom12 (exp (Lsyl bwd_notWithin (iand (iand anl (Lsyl indNatCv (Lsyl anl (Lsyl anl anr)))) (Lsyl anr anr))))))))
		(theorem F bwd_winNot ((L C class) (i set) (bound j set)) #"pNat L /\ paLT i L -> ~ seq_win L C i"
			`(Lsyl inot (exp (sylc absurd (Lmpd anr ,(old '(Lsyl (!! bwd_winHigh j) anl))) ,(old 'anr)))))
		(theorem F bwd_mmapFresh ((B M C class) (bound i b j set)) #"bwd_mem B M /\ bytes_at M i b -> ~ seq_win (w32_len B) C i"
			(let ((seq `(Lsyl ,octets-of anl)))
				`(Lsyl (!! bwd_winNot j) (iand (Lsyl seq_nat ,seq) (Lsyl anr (Lsyl anl (Lmpd (Lsyl anl (Lmpd anr (Lsyl (!! bwd_memOf i b) anl))) (Lsyl seq_bound ,seq))))))))
		# A page of the module is 16 pages of Linux
		(theorem F bwd_pageScale ((P class)) "pNat P -> pMul P u10000 = pMul u1000 (pMul u10 P)" (proof (by lia)))
		(theorem F bwd_pageOf ((B P class) (bound j set)) "w32_memPages B P -> linux_amd64_page (w32_len B)"
			(let ((nP '(Lsyl anrl anl)))
				`(!! opsUseNat j (sylc pMulNat (La1i ,(lia-nat 16)) ,nP)
					(Lsyl (!! iex j) (iand (Lsyl indNatCv anrl)
						(mEqTrd anlr (mEqTrd (Lsyl bwd_pageScale ,(old nP)) (Lsyl Tmuleq2 (opsSym anrr)))))))))
		(theorem F pub bwd_mmapHere ((B M C class))
			(s #"(bwd_mem B M /\ pNat C) /\ ~ paLT u800000000000 (pAdd (w32_len B) C) -> linux_amd64_mmapRel M C (w32_len B) " mapped)
			(lets ((mem (pth 'anl 'anl)) (nL `(Lsyl seq_nat (Lsyl ,octets-of ,mem)))
					(aligned `(Lsyl (!! eex p (!! bwd_pageOf j1)) (Lsyl anrl ,mem))))
				(named `(orrd (iand (iand (iand ,nL ,aligned) anr) (iand (!! iald i (!! iald b (exp (Lsyl (!! bwd_mmapFresh i b j) (iand ,(old mem) anr))))) ,same))))))
		(theorem F bwd_twelveLow () "paLT (Tb0 (Tb0 (Tb1 u1))) u1000" (proof (by lia :cert ())))
		(theorem F pub bwd_mmapNone ((M C E class)) #"pNat E /\ pAdd E (Tb0 (Tb0 (Tb1 u1))) = word_mod64 -> linux_amd64_mmapRel M C E M"
			(let ((is '(mEqTrd anr (Lsyl anr anlr))))
				(named `(orld (iand (iand anl (!! opsUseNat n (La1i ,(lia-nat 12)) (!! xPut e xSetS (iand (iand
					(iand (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) (Lsyl anl anlr)) (mpbird (Lsyl word_ltCongL ,is) (La1i bwd_twelveLow)))
					(mpbird (Lsyl ordLtCongR ,is) (La1i ,(hi-lt 0 12)))) (mEqTrd (Lsyl Taddeq2 ,is) ,(old (old 'anr))))))) ,same)))))
	))
