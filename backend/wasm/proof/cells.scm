# Octets that the module or its host write: words below the bottom's memory, and those that a call reads into it
(define-library (backend wasm proof cells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) mp*)
		(prefix (only (backend wasm proof memops) F) backend/wasm/proof/memops:)
		(prefix (only (model wasm wasm32 wasi_iovec) F) model/wasm/wasm32/wasi_iovec:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/cells"))
		(import-unit F backend/wasm/proof/memops:F)
		(import-unit F model/wasm/wasm32/wasi_iovec:F)
		(define (old p) `(Lsyl ,p anl))
		(define (s . xs) (string-concatenate xs))
		(define (sum-nat p) `(sylc pAddNat (Lsyl anl ,p) (Lsyl anr ,p)))
		(define four`(La1i ,(lia-nat 4)))

		# -- Octets in the bounds of the memory

		(define poured "(seq_write B A T K)")
		(define fitting #"(bytes_seq B (w32_len B) /\ w32_fits B A K) /\ bytes_seq T K")
		(theorem F pub bwd_pourSeq ((B A T K class)) (s fitting " -> bytes_seq " poured " (w32_len B)")
			(lets ((nats (pth 'anl 'anr 'anr 'anl)) (octets (λ (p) `(Lsyl (bi1i seq_bytes) ,p))))
				(named `(!! opsUse d (Lsyl (!! bwd_gap d) (iand (iand ,(sum-nat nats) (Lsyl seq_nat ,(pth 'anl 'anr 'anl))) ,(pth 'anl 'anr 'anr 'anr)))
					(Lsyl (bi2i seq_bytes) ,(mp* 'seq_writeSeq (old (octets (pth 'anl 'anl))) (old (octets 'anr)) (old (pth nats 'anl)) '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr)))))))
		(define poured-len '(Lsyl w32ex_lenOf (Lsyl bwd_octetsVec bwd_pourSeq)))
		(theorem F pub bwd_pourFits ((B A T K P N class)) (s "(" fitting #") /\ w32_fits B P N -> w32_fits " poured " P N")
			`(iand (Lsyl w32ex_vecOf (Lsyl bwd_octetsVec (Lsyl bwd_pourSeq anl))) (iand ,(pth 'anr 'anr 'anl)
				(mpbird (noteqd (Lsyl word_ltCongL ,(old poured-len))) ,(pth 'anr 'anr 'anr)))))
		(theorem F pub bwd_pourWord ((B A T K P X class))
			(s "((" fitting #") /\ (~ paLT P (pAdd A K) \/ ~ paLT A (pAdd P u4))) /\ wp1_word B P X -> wp1_word " poured " P X")
			(let ((fits (pth 'anr 'anl 'anl)))
				`(iand (iand (Lsyl bwd_pourFits (iand ,(pth 'anl 'anl) ,fits)) ,(pth 'anr 'anl 'anr))
					(mEqTrd (Lmpd ,(pth 'anl 'anr) ,(mp* 'abp_sliceKeep (pth 'anl 'anl 'anl 'anr 'anr 'anl 'anl) (pth fits 'anr 'anl 'anl))) ,(pth 'anr 'anr)))))

		# -- Words below 2^20

		(def F bwd_cell ((A class)) wff #"pNat A /\ ~ paLT u100000 (pAdd A u4)")
		(define cell #"(pNat A /\ ~ paLT u100000 (pAdd A u4))")
		(theorem F bwd_cellLow ((A class)) (s cell " -> paLT A u100000000") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_cellIn ((A L class)) (s cell #" /\ (pNat L /\ ~ paLT L u100000) -> ~ paLT L (pAdd A u4)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwd_cellBelow ((A J I class)) (s "(" cell #" /\ (pNat J /\ paLT J u4)) /\ pAdd A J = I -> paLT I u100000") (proof (by lia :cert ((0 -1) (2 1) (1 1)))))
		(define mem-size '(Lsyl seq_nat (Lsyl bwd_octetsVec (Lsyl bwd_memOctets anl))))
		(theorem F pub bwd_cellFits ((B M A class)) #"bwd_mem B M /\ bwd_cell A -> yb_bits u20 A /\ w32_fits B A u4"
			(named `(iand (iand (La1i (iani (iani ,(lia-nat 32) ,(hi-lt 0 32)) bwd_not32))
					(iand (Lsyl anl anr) (mpbird (Lsyl ordLtCongR (La1i w32ex_pow32)) (Lsyl bwd_cellLow anr))))
				(iand (Lsyl bwd_octetsVec (Lsyl bwd_memOctets anl)) (iand (iand (Lsyl anl anr) ,four)
					(Lsyl bwd_cellIn (iand anr (iand ,mem-size ,(pth 'anl 'anl 'anr 'anl)))))))))
		(theorem F bwd_cellWin ((A class) (i set) (bound j set)) #"bwd_cell A /\ seq_win A u4 i -> paLT i u100000"
			`(Lmpd anr (!! opsElim j (exp (Lsyl bwd_cellBelow (iand (iand ,(old 'anl) (iand (word_belowNat (Lsyl anl anr)) ,(pth 'anr 'anl 'anr))) (Lsyl anr anr)))))))
		(define own "(seq_write B A (mem_raw_le u4 Y) u4)")
		(theorem F pub bwd_cellPut ((B M A Y class)) (s #"(bwd_mem B M /\ bwd_cell A) /\ yb_bits u20 Y -> bwd_mem " own #" M /\ wp1_word " own " A Y")
			(lets ((fits '(Lsyl anr (Lsyl bwd_cellFits anl))) (octets '(Lsyl bwd_memOctets (Lsyl anl anl))) (text `(Lsyl bwd_leSeq (iand ,four ,(pth 'anr 'anr 'anl))))
					(pour `(iand (iand ,octets ,fits) ,text)) (seq (λ (p) `(Lsyl (bi1i seq_bytes) ,p)))
					(was `(Lmpd anr ,(old '(Lsyl (!! bwd_memOf i o) (Lsyl anl anl))))) (nats (pth fits 'anr 'anl)))
				(named `(iand
					(Lsyl (!! bwd_memI i o p) (iand (iand (Lsyl anl anl) (Lsyl bwd_pourSeq ,pour)) (!! iald i (!! iald o (exp (iand
						(mpbird (Lsyl seq_writeOut (mtd (Lsyl anr ,was) (exp (Lsyl (!! bwd_cellWin j) (iand ,(old (old '(Lsyl anr anl))) anr))))) (Lsyl anl ,was))
						(Lsyl anr ,was)))))))
					(iand (iand (Lsyl bwd_pourFits (iand ,pour ,fits)) anr)
						(!! opsUse d (Lsyl (!! bwd_gap d) (iand (iand ,(sum-nat nats) (Lsyl seq_nat ,(pth fits 'anl))) ,(pth fits 'anr 'anr)))
							,(mp* 'seq_writeSlice (old (seq octets)) (old (seq text)) (old (pth nats 'anl)) '(Lsyl indNatCv (Lsyl anl anr)) '(Lsyl anr anr))))))))

		# -- Octets for the bottom

		(theorem F bwd_belowC ((K N class) (i set)) "K = N -> (word_below K i <-> word_below N i)" (proof (by congr)))
		(theorem F bwd_winNone ((A K class) (Q wff) (i set) (bound j set)) #"K = mz /\ seq_win A K i -> Q"
			`(Lmpd anr (!! opsElim j (exp (Lsyl (absurd bytes_noZeroIndex) (mpbid (Lsyl bwd_belowC ,(old 'anl)) (Lsyl anl anr)))))))
		(theorem F bwd_noWin ((A K class) (i set) (bound j set)) "K = mz -> ~ seq_win A K i" '(Lsyl inot (exp (!! bwd_winNone j))))
		(theorem F bwd_writeNone ((B H W N K class)) #"N = mz /\ bytes_seq B K -> seq_write B H W N = B"
			(named '(opsSym (ws_extR (Lsyl bwd_octetsVec anr) (La1i bytes_cleanRel) (!! iald i (!! iald b (Lsyl bicom (Lsyl seq_writeOut (Lsyl (!! bwd_noWin j) anl)))))))))
		(theorem F bwd_nonZero ((N class)) #"pNat N /\ paLT mz N -> ~ paLT N u1" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_lastOf ((N J class)) #"pNat J /\ pAdd u1 J = N -> N = ms J" (proof (by lia :cert ((0 -1)))))
		(theorem F bwd_someFits ((B M A N class) (bound d i j b c set))
			#"(bwd_mem B M /\ (pNat A /\ mem_raw_readable M A N)) /\ (pNat N /\ ~ N = mz) -> w32_fits B A N"
			(lets ((mem '(Lsyl anl anl)) (nA (pth 'anl 'anr 'anl)) (nN '(Lsyl anl anr)) (octets `(Lsyl bwd_memOctets ,mem)) (last '(Lsyl indNatCv (Lsyl anl anr))))
				`(!! opsUse d (Lsyl (!! bwd_gap d) (iand (iand ,`(La1i ,(lia-nat 1)) ,nN) (Lsyl bwd_nonZero (iand ,nN ,(mp* 'ordNonzero nN '(Lsyl anr anr))))))
					(iand ,(old `(Lsyl bwd_octetsVec ,octets)) (iand ,(old `(iand ,nA ,nN)) (Lsyl (!! bwd_readFits i j b) (iand
						,(old `(iand (iand ,octets ,nA) (Lmpd ,(pth 'anl 'anr 'anr) (Lsyl obl_readable (iand (Lsyl (!! bwd_memSplit i b c) ,mem) ,nA)))))
						(iand (Lsyl bwd_lastOf (iand ,last (Lsyl anr anr))) ,last))))))))
		(theorem F bwd_pourThere ((B M A W N class) (bound i j o p set))
			#"((bwd_mem B M /\ (pNat A /\ mem_raw_readable M A N)) /\ bytes_seq W N) /\ w32_fits B A N -> bwd_mem (seq_write B A W N) (seq_write M A W N)"
			(lets ((mem (pth 'anl 'anl 'anl)) (cases `(mpbid (La1i (!! seq_writeAt j)) anr)) (was `(Lmpd (Lsyl anr anr) ,(old (old `(Lsyl (!! bwd_memOf i o) ,mem))))))
				`(Lsyl (!! bwd_memI i o p) (iand (iand ,mem (Lsyl bwd_pourSeq (iand (iand (Lsyl bwd_memOctets ,mem) anr) ,(pth 'anl 'anr))))
					(!! iald i (!! iald o (exp (iand
						(mpbird (La1i (!! seq_writeAt j)) (Lmpd ,cases (orimd idd (exp (iand (Lsyl anl anr) (Lsyl anl ,was))))))
						(Lmpd ,cases (eord
							(!! opsElim j (exp (Lmpd (Lsyl (!! obl_has j i o) (iand ,(old (old (pth 'anl 'anl 'anr))) (Lsyl anl anr))) (Lsyl (!! bwd_notLow i o) ,(old (old mem))))))
							(exp (Lsyl anr ,was))))))))))))
		(theorem F bwd_memAs ((B C M class)) "B = C -> (bwd_mem B M <-> bwd_mem C M)" (proof (by congr)))
		(theorem F bwd_bufferAt ((B A H N class)) "H = A -> (wp1_buffer B H N <-> wp1_buffer B A N)" (proof (by congr)))
		(define pour-stmt (s #"(bwd_mem B M /\ (pNat A /\ mem_raw_readable M A N)) /\ (bytes_seq W N /\ (N = mz \/ H = A)) -> "
			#"wp1_buffer B H N /\ bwd_mem (seq_write B H W N) (seq_write M A W N)"))
		(theorem F pub bwd_memPour ((B M A H W N class)) pour-stmt
			(lets ((mem '(Lsyl anl anl)) (none `(Lsyl bwd_writeNone (iand anr ,(old `(Lsyl bwd_memOctets ,mem)))))
					(nN '(Lsyl seq_nat (Lsyl (bi1i seq_bytes) (Lsyl anl anr)))) (is `(Lmpd ,(old (pth 'anr 'anr)) (eord (exp (sylc absurd (Lsyl anr anl) anr)) (exp anr))))
					(fits `(Lsyl bwd_someFits (iand ,(old 'anl) (iand ,(old nN) anr)))))
				(named `(casesda
					(iand (Lsyl orl anr) (mpbird (Lsyl bwd_memAs ,none) (Lsyl (!! bwd_memLess i o) (iand ,(old mem) (!! iald i (!! iald o
						(Lsyl bi1 (Lsyl seq_writeOut (Lsyl (!! bwd_noWin j) anr)))))))))
					(iand (mpbird (Lsyl bwd_bufferAt ,is) (Lsyl orr ,fits))
						(mpbird (Lsyl bwd_memAs (Lsyl bwd_writeAt ,is)) (Lsyl (!! bwd_pourThere i j o p) (iand (iand ,(old 'anl) ,(old '(Lsyl anl anr))) ,fits))))))))
	))
