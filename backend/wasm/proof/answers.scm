# What the host answers to an fd_read or fd_write of the module, as the bottom sees it
(define-library (backend wasm proof answers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(prefix (only (backend wasm proof asks) F) backend/wasm/proof/asks:)
		(prefix (only (backend wasm proof one-buffer) F) backend/wasm/proof/one-buffer:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/answers"))
		(import-unit F backend/wasm/proof/asks:F)
		(import-unit F backend/wasm/proof/one-buffer:F)
		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))

		# -- The bottom

		(def F bwd_ioRel ((J M U P C R N E class)) wff #"J = mz /\ wasip1_readRel M U P C R N E \/ J = u1 /\ (wasip1_writeRel M U P C R E /\ N = M)")
		(def F bwd_ioAsked ((M U P C class)) wff #"(yb_bits u20 U /\ yb_bits u20 C) /\ mem_raw_readable M P C")
		(def F bwd_ioMoved ((J M U P C S N E class) (dummy w set)) wff (s #"J = mz /\ E. w ((bytes_seq w C /\ N = seq_write M P w C) /\ wp1_event mz U w C S E) \/ "
			#"J = u1 /\ (wp1_event u1 U (bytes_slice M P C) C S E /\ N = M)"))
		(theorem F pub bwd_ioAsks ((J M U P C R N E class)) "bwd_ioRel J M U P C R N E -> bwd_ioAsked M U P C" (named `(eor (Lsyl anl anr) ,(pth 'anr 'anl 'anl))))
		(theorem F pub bwd_ioRefused ((J M U P C R class)) #"((J = mz \/ J = u1) /\ bwd_ioAsked M U P C) /\ wasip1_error R -> bwd_ioRel J M U P C R M mz"
			(lets ((asked (old '(Lsyl anr anl))) (failed (old 'anr)))
				(named `(Lmpd ,(pth 'anl 'anl) (orimd
					(exp (iand anr (iand ,asked (orld (iand ,failed (iand ,same ,same))))))
					(exp (iand anr (iand (iand ,asked (orld (iand ,failed ,same))) ,same))))))))
		(define told (s #"(bwd_ioAsked M U P C /\ bwd_ioMoved J M U P C s N E) /\ wasip1_reply C s R"))
		(theorem F bwd_readTold ((M U P C R N E class) (bound s w set))
			#"(bwd_ioAsked M U P C /\ wasip1_reply C s R) /\ ((bytes_seq w C /\ N = seq_write M P w C) /\ wp1_event mz U w C s E) -> wasip1_readRel M U P C R N E"
			(named `(iand ,(pth 'anl 'anl) (orrd (Lsyl (!! iex w) (Lsyl (!! iex s) (iand ,(pth 'anr 'anl) (iand ,(pth 'anr 'anr) ,(pth 'anl 'anr)))))))))
		(theorem F pub bwd_ioTold ((J M U P C R N E class) (bound s set)) (s told " -> bwd_ioRel J M U P C R N E")
			(named `(Lmpd ,(pth 'anl 'anr) (orimd
				(exp (iand (Lsyl anl anr) (sylc (!! opsElim w (exp (!! bwd_readTold s w))) ,(old `(iand ,(pth 'anl 'anl) anr)) (Lsyl anr anr))))
				(exp (iand (Lsyl anl anr) (iand (iand ,(old (pth 'anl 'anl)) (orrd (Lsyl (!! iex s) (iand ,(pth 'anr 'anr 'anl) ,(old 'anr))))) ,(pth 'anr 'anr 'anr))))))))

		# -- The octets of the call

		(define at-bottom #"(bwd_mem B M /\ (pNat A /\ mem_raw_readable M A N))")
		(define zero? #"(N = mz \/ H = A)")
		(theorem F bwd_nearIn ((A N L class)) #"((pNat A /\ pNat N) /\ (pNat L /\ ~ paLT L (pAdd A N))) /\ (~ paLT u100000000 L /\ paLT mz N) -> paLT A u100000000"
			(proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F bwd_lowOne ((B M A N H class)) (s at-bottom #" /\ (paRem A u100000000 H /\ (pNat H /\ pNat N)) -> " zero?)
			(lets ((nN (old (pth 'anr 'anr 'anr))) (nA (old (pth 'anl 'anr 'anl))) (mem (old (pth 'anl 'anl)))
					(fits `(Lsyl (!! bwd_someFits d i j b c)(iand ,(old 'anl) (iand ,nN anr))))
					(near `(Lsyl bwd_nearIn (iand (iand (iand ,nA ,nN) (iand (Lsyl seq_nat (Lsyl anl ,fits)) (Lsyl anr (Lsyl anr ,fits)))) (iand (Lsyl bwd_memHigh ,mem) ,(mp* 'ordNonzero nN 'anr)))))
					(big `(La1i (mpbi (bNatCong w32ex_pow32) word_powNat))))
				`(casesda (orld anr) (orrd ,(mp* 'word_remUnique big (old (pth 'anr 'anr 'anl)) nA (old (pth 'anr 'anl)) (mp* 'word_remSmall big nA near))))))
		(theorem F bwd_noSlices ((B M A H class)) "bytes_slice B H mz = bytes_slice M A mz"
			(named '(ax_mp tru (!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (bitrd (La1i (bicom (!! bytes_sliceAt j))) (bitrd
				(seq_guardIff (La1i (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (La1i (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (exp (sylc absurd (La1i bytes_noZeroIndex) anr))) (La1i (!! bytes_sliceAt j)))))))))))
		(theorem F bwd_slicesC ((B M A H N K class)) "N = K -> (bytes_slice B H N = bytes_slice M A N <-> bytes_slice B H K = bytes_slice M A K)" (proof (by congr)))
		(theorem F bwd_sliceFrom ((B H A N class)) "H = A -> bytes_slice B H N = bytes_slice B A N" (proof (by congr)))
		(theorem F bwd_callSlice ((B M A N H class)) (s at-bottom #" /\ " zero? " -> bytes_slice B H N = bytes_slice M A N")
			(named `(Lmpd anr (eord
				(exp (mpbird (Lsyl bwd_slicesC anr) (La1i bwd_noSlices)))
				(exp ,(tr '(Lsyl bwd_sliceFrom anr) (old (old (mp* 'obl_sliceIn '(iand (Lsyl (!! bwd_memSplit i b c) anl) (Lsyl anl anr)) '(Lsyl anr anr))))))))))
		(theorem F bwd_wordTo ((B P Q X class)) "P = Q -> (wp1_word B P X <-> wp1_word B Q X)" (proof (by congr)))
		(theorem F bwd_eightLow () "~ paLT u100000 (pAdd u8 u4)" (proof (by lia)))
		(theorem F bwd_cellEight () "bwd_cell u8" `(iani ,(lia-nat 8) bwd_eightLow))
		(theorem F bwd_noFours () "pAdd (pMul mz u4) mz = mz" (proof (by lia)))
		(theorem F bwd_twoFours () "pAdd (pMul u2 u4) mz = u8" (proof (by lia)))
		(theorem F bwd_zeroEven () "paRem mz u4 mz" `(gWrap mEqId bwd_noFours ,(hi-lt 0 4) ,(lia-nat 0)))
		(theorem F bwd_eightEven () "paRem u8 u4 mz" `(gWrap mEqId bwd_twoFours ,(hi-lt 0 4) ,(lia-nat 2)))
		(theorem F bwd_callBuffer ((B M A N H class)) (s "(" at-bottom #" /\ " zero? #") /\ (wp1_word B mz H /\ wp1_word B u4 N) -> wo_buffer B mz H N u8")
			`(iand (iand (iand (Lsyl anl anr) (mpbird (La1i (ax_mp (Tadd01 ,(lia-nat 4)) bwd_wordTo)) (Lsyl anr anr)))
					(Lsyl anl (Lsyl bwd_memPour (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anl 'anr))))))
				(iand (La1i (iani bwd_zeroEven bwd_eightEven)) (Lsyl anr (Lsyl bwd_cellFits (iand ,(pth 'anl 'anl 'anl) (La1i bwd_cellEight)))))))

		# -- The answer

		(theorem F bwd_ioAt ((J I F B P K Q O T E X class)) "J = I -> (wp1_io J F B P K Q O T E X <-> wp1_io I F B P K Q O T E X)" (proof (by congr)))
		(define ctx (s #"((((bwd_mem k m /\ pNat p) /\ bwd_ioAsked m z p c) /\ ((paRem p u100000000 h /\ wp1_word k mz h) /\ wp1_word k u4 c)) /\ (j = mz \/ j = u1))"))
		(define mem `(iand ,(pth 'anl 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anl 'anl 'anr 'anr))))
		(define words (pth 'anl 'anr))
		(define bits20 (λ (p) (pth p 'anl 'anr 'anr 'anl)))
		(define near `(Lsyl bwd_lowOne (iand ,mem (iand ,(pth words 'anl 'anl) (iand ,(bits20 (pth words 'anl 'anr)) ,(bits20 (pth words 'anr)))))))
		(theorem F bwd_callFacts ((j k m z p c h set)) (s ctx #" -> ((bwd_mem k m /\ (pNat p /\ mem_raw_readable m p c)) /\ (c = mz \/ h = p)) /\ wo_buffer k mz h c u8")
			`(iand (iand ,mem ,near) (Lsyl bwd_callBuffer (iand (iand ,mem ,near) (iand ,(pth words 'anl 'anr) ,(pth words 'anr))))))
		(theorem F bwd_pourSet ((A W N class) (m set)) #"pNat A /\ bytes_seq W N -> ws_isSet (seq_write m A W N)"
			(named `(sylc (!! abp_writeSet j b xSetS) anl (Lsyl (!! abp_fgFin j b w) anr))))
		(theorem F bwd_heardC ((B D C S Q X T Y class)) #"B = D -> (wp1_success B Q C S T X \/ T = B /\ wo_noCount Y X <-> wp1_success D Q C S T X \/ T = D /\ wo_noCount Y X)" (proof (by congr)))
		(theorem F bwd_movedC ((J M U P C S N K E class)) "N = K -> (bwd_ioMoved J M U P C S N E <-> bwd_ioMoved J M U P C S K E)" (proof (by congr)))
		(theorem F bwd_memBoth ((B D M N class)) #"B = D /\ M = N -> (bwd_mem B M <-> bwd_mem D N)" (proof (by congr)))
		(define (heard b) (s "(wp1_success " b #" u8 c s d x \/ d = " b #" /\ wo_noCount (w32_hostContinue u2) x)"))
		(define ends #"((d = k /\ e = mz) /\ wo_noCount w32_hostAbort x")
		(define at-s (s #"E. b E. n ((bwd_mem b n /\ bwd_ioMoved j m z p c s n e) /\ " (heard "b") ")"))
		(define goes (s "E. s " at-s))
		# from the memories B and N at S
		(theorem F bwd_heardI ((B N class) (j m z p c d e x s set) (bound b n set))
			(s #"((ws_isSet B /\ ws_isSet N) /\ (bwd_mem B N /\ bwd_ioMoved j m z p c s N e)) /\ " (heard "B") " -> " at-s)
			`(!! bwd_putD b ,(pth 'anl 'anl 'anl) (!! bwd_putD n ,(old (pth 'anl 'anl 'anr))
				(iand (iand (mpbird (Lsyl bwd_memBoth (iand ,(at 2 1) ,(at 2 2))) (Lsyl ,(pth 'anl 'anr 'anl) ,(up 2)))
						(mpbird (Lsyl bwd_movedC anr) (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2))))
					(mpbird (Lsyl bwd_heardC ,(at 2 1)) (Lsyl anr ,(up 2)))))))
		(theorem F bwd_pouredC ((M P C U S E V W class)) (s #"V = W -> ((bytes_seq V C /\ seq_write M P W C = seq_write M P V C) /\ wp1_event mz U V C S E <-> "
			#"(bytes_seq W C /\ seq_write M P W C = seq_write M P W C) /\ wp1_event mz U W C S E)") (proof (by congr)))
		(theorem F bwd_movedRead ((J M U P C S E class) (w set)) #"J = mz /\ (bytes_seq w C /\ wp1_event mz U w C S E) -> bwd_ioMoved J M U P C S (seq_write M P w C) E"
			(named `(orld (iand anl (!! xPut v xSetS (mpbird (Lsyl bwd_pouredC anr) ,(old `(iand (iand ,(pth 'anr 'anl) ,same) ,(pth 'anr 'anr)))))))))
		(define ask (s ctx #" /\ wp1_io j z k mz u1 u8 mz d e x"))
		(theorem F bwd_readHeard ((j k m z p c h d e x set) (bound s b n w set)) (s "(" ask #") /\ j = mz -> " ends #") \/ " goes)
			(lets ((facts `(Lsyl bwd_callFacts ,(pth 'anl 'anl))) (f (λ path `(Lsyl ,(apply pth (cons facts path)) ,(up 1))))
					(pour `(Lsyl bwd_memPour (iand ,(f 'anl 'anl) (iand ,(pth 'anr 'anl 'anl) ,(f 'anl 'anr))))))
				`(Lmpd (Lsyl (!! wo_read w s) (iand ,(pth facts 'anr) (mpbid (Lsyl bwd_ioAt anr) ,(pth 'anl 'anr)))) (orimd (exp anr) (!! opsElim w (!! eximd s (exp
					(Lsyl (!! bwd_heardI b n) (iand (iand
						(iand (Lsyl ws_seqSet (Lsyl bwd_octetsVec (Lsyl bwd_memOctets (Lsyl anr ,pour)))) (Lsyl bwd_pourSet (iand ,(f 'anl 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl))))
						(iand (Lsyl anr ,pour) (Lsyl bwd_movedRead (iand (Lsyl anr ,(up 1)) ,(pth 'anr 'anl)))))
						,(pth 'anr 'anr))))))))))
		(theorem F bwd_eventTo ((D F W V N R E class)) "W = V -> (wp1_event D F W N R E <-> wp1_event D F V N R E)" (proof (by congr)))
		(theorem F bwd_writeHeard ((j k m z p c h d e x set) (bound s b n set)) (s "(" ask #") /\ j = u1 -> " ends #") \/ " goes)
			(lets ((facts `(Lsyl bwd_callFacts ,(pth 'anl 'anl))) (f (λ path `(Lsyl ,(apply pth (cons facts path)) ,(up 1)))))
				(named `(Lmpd (Lsyl (!! wo_write s) (iand ,(pth facts 'anr) (mpbid (Lsyl bwd_ioAt anr) ,(pth 'anl 'anr)))) (orimd (exp anr) (!! eximd s (exp
					(Lsyl (!! bwd_heardI b n) (iand (iand (La1i (iani xSetS xSetS)) (iand ,(f 'anl 'anl 'anl) (orrd (iand (Lsyl anr ,(up 1))
						(iand (mpbid (Lsyl bwd_eventTo (Lsyl bwd_callSlice ,(f 'anl))) ,(pth 'anr 'anl)) ,same)))))
						,(pth 'anr 'anr))))))))))
		(theorem F pub bwd_ioHeard ((j k m z p c h d e x set) (bound s b n set)) (s ask " -> " ends #") \/ " goes)
			(named `(Lmpd ,(pth 'anl 'anr) (eord (exp (!! bwd_readHeard s b n w)) (exp (!! bwd_writeHeard s b n))))))
	))
