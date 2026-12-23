# The octets of an object as a window of the arena
(define-library (backend object proof octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof body) F) backend/object/proof/body:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/octets"))
		(import-unit F backend/object/proof/body:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		# --Addresses
		(theorem F obl_addAssoc ((U P I J class)) #"(pNat U /\ pNat P) /\ (pNat I /\ pAdd P I = J) -> pAdd (pAdd U P) I = pAdd U J" (proof (by lia :cert ((0 1)))))
		(theorem F obl_addDown ((U P I J T class)) #"(pNat U /\ pNat P) /\ (pNat I /\ pNat J) -> pAdd U I = T -> pAdd (pAdd U P) J = T -> pAdd P J = I"
			(proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F obl_belowUp ((B P K I J class)) #"(pNat P /\ (pNat K /\ pNat B)) /\ ~ paLT B (pAdd P K) -> pNat I /\ paLT I K -> pNat J /\ pAdd P I = J -> paLT J B"
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F obl_lastBelow ((B P K N J class)) #"((pNat P /\ pNat B) /\ (pNat N /\ K = ms N)) /\ (pAdd P N = J /\ paLT J B) -> ~ paLT B (pAdd P K)"
			(proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F obl_lastLt ((A N K class)) #"(pNat N /\ K = ms N) /\ A = N -> paLT A K" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F obl_size1 ((K class)) #"K = u1 -> pNat mz /\ K = ms mz" (proof (by lia :cert (#false ((0 1))))))
		(theorem F obl_size8 ((K class)) #"K = u8 -> pNat (Tb1 (Tb1 u1)) /\ K = ms (Tb1 (Tb1 u1))" (proof (by lia :cert (#false ((0 1))))))
		(theorem F obl_natIs ((P J I class)) #"pNat P /\ (pNat J /\ pAdd P J = I) -> pNat I" (proof (by lia)))

		# --Slices
		(define (sum-nat a i) `(sylc pAddNat ,a (word_belowNat ,i)))
		(define guard '(La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))))
		(define (seq-eq p right)
			`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt q))) @ bitrd ,p (La1i ,right)))
		# from HERE, a proof of ((U /\ P) /\ (K /\ B)) /\ the bound: index J = P + I of the slice is below B
		(define (below-of here below j-nat eq)
			(mps 'obl_belowUp `(Lsyl (iand (iand (Lsyl anr anll) anlr) anr) ,here) `(iand (word_belowNat ,below) (Lsyl anr ,below)) `(iand ,j-nat ,eq)))
		(theorem F pub obl_sliceSlice ((W U P K B class))
			#"((pNat U /\ pNat P) /\ (pNat K /\ pNat B)) /\ ~ paLT B (pAdd P K) -> bytes_slice (bytes_slice W U B) P K = bytes_slice W (pAdd U P) K"
			(let ((nats '(Lsyl anll anll)) (i-below '(Lsyl anr anll)) (j-is '(opsSym (Lsyl anrr anl))))
				(seq-eq
					`(seq_guardIff ,guard ,guard (exp
						(!! opsUseNat j ,(sum-nat '(Lsyl anr (Lsyl anll anl)) 'anr)
							(!! opsUseNat l (sylc pAddNat (Lsyl anl ,nats) (Lsyl indNatCv anrl))
								(bitrd (abp_ix ,i-below ,j-is)
									(bitrd
										(abp_ix (iand (Lsyl anrl anl) ,(below-of '(Lsyl anl anll) i-below '(Lsyl indNatCv (Lsyl anrl anl)) j-is)) (opsSym anrr))
										(Lsyl bicom (abp_ix ,i-below
											(mEqTrd (Lsyl obl_addAssoc (iand (Lsyl anll (Lsyl anl anll)) (iand (word_belowNat ,i-below) ,j-is))) (opsSym anrr))))))))))
					'(!! bytes_sliceAt q))))
		(theorem F obl_sliceBound1 ((W U P K B N class) (bound n b q l set))
			#"(pNat P /\ pNat B) /\ (pNat N /\ K = ms N) -> bytes_seq (bytes_slice (bytes_slice W U B) P K) K -> ~ paLT B (pAdd P K)"
			'(exp (!! opsUseNat n (Lsyl anl anlr) (Lmpd
				(sylc (!! bytes_total n b) anlr (iand anrl (Lsyl obl_lastLt (iand (Lsyl anr anll) anrr))))
				(!! opsElim b (exp (Lmpd (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt q)) anr)) (!! opsElim q (exp
					(Lsyl obl_lastBelow (iand (Lsyl anll anll) (iand
						(mEqTrd (Lsyl Taddeq2 (opsSym (Lsyl anrr anll))) anrl)
						(Lsyl anr (Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt l)) anrr)))))))))))))))
		(theorem F pub obl_sliceBound ((W U P K B class))
			#"pNat P /\ pNat B -> mem_raw_size K -> bytes_seq (bytes_slice (bytes_slice W U B) P K) K -> ~ paLT B (pAdd P K)"
			'(eord
				(exp (Lsyl (!! obl_sliceBound1 n b q l) (iand anl (Lsyl obl_size1 anr))))
				(exp (Lsyl (!! obl_sliceBound1 n b q l) (iand anl (Lsyl obl_size8 anr))))))

		(theorem F obl_winDown ((U P K class) (i t set) (bound k set))
			#"((pNat U /\ pNat P) /\ pNat i) /\ pAdd U i = t -> seq_win (pAdd U P) K t -> seq_win P K i"
			`(!! opsElim k (exp ,(ex '(k) `(iand anrl
				,(mps 'obl_addDown '(iand (Lsyl anl anll) (iand (Lsyl anr anll) (word_belowNat anrl))) 'anlr 'anrr))))))
		(theorem F pub obl_writeSlice ((W U P K B Y class))
			#"((pNat U /\ pNat P) /\ (pNat K /\ pNat B)) /\ ~ paLT B (pAdd P K) -> bytes_slice (seq_write W (pAdd U P) Y K) U B = seq_write (bytes_slice W U B) P Y K"
			(let ((nats '(Lsyl anll (Lsyl anll anl))) (i-below '(Lsyl anr anll)) (t-is '(opsSym (Lsyl anrr anl))))
				(seq-eq
					`(seq_guardIff ,guard
						(exp (Lmpd (Lsyl (bi1i (!! seq_writeAt j)) anr) (eord
							(!! opsElim j (exp
								,(let ((i-nat '(Lsyl obl_natIs (iand (Lsyl anr (Lsyl anll (Lsyl anl anl))) (iand (word_belowNat (Lsyl anl anrl)) (Lsyl anr anrl))))))
									`(iand (Lsyl powFin ,i-nat) ,(below-of '(Lsyl anl anl) '(Lsyl anl anrl) i-nat '(Lsyl anr anrl))))))
							(La1i (Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt q)) anr))))))
						(exp (!! opsUseNat t ,(sum-nat '(Lsyl anl (Lsyl anll anl)) 'anr)
							(bitrd (abp_ix anlr (opsSym anrr)) (casesd
								(!! opsElim k (exp (bitrd
									,(mps 'seq_writeIn `(Lsyl (imp pAddNat) ,nats) 'anrl
										`(mEqTrd (Lsyl obl_addAssoc (iand ,nats (iand (word_belowNat anrl) anrr))) ,t-is))
									(Lsyl bicom ,(mps 'seq_writeIn `(Lsyl anr ,nats) 'anrl 'anrr)))))
								(exp (bitrd
									(Lsyl seq_writeOut (mtd anr (Lsyl (!! obl_winDown k)(iand (iand ,nats (word_belowNat ,i-below)) ,t-is))))
									(bitrd (Lsyl bicom (abp_ix ,i-below ,t-is)) (Lsyl bicom (Lsyl seq_writeOut anr))))))))))
					'(!! seq_writeAt j))))

		# --The octets of an object. In the context of BODY, a proof of an `obl_body`, and SIZE and READ, those of a window of D
		(theorem F obl_bodyNat ((W L A V R B S D class)) #"obl_body W L A V R B S D -> pNat V /\ pNat B"
			'(Lmpd anl (!! opsElim u (!! opsElim n (exp (Lsyl (iand (Lsyl anl anll) (Lsyl anl anlr)) anrl))))))
		(theorem F obl_nat1 ((K class)) #"K = u1 -> pNat K" (proof (by lia)))
		(theorem F obl_nat8 ((K class)) #"K = u8 -> pNat K" (proof (by lia)))
		(theorem F obl_sizeNat ((K class)) #"mem_raw_size K -> pNat K" '(eor obl_nat1 obl_nat8))
		(theorem F obl_octetsIn1 ((W L A V R B S D P K class))
			#"(obl_body W L A V R B S D /\ pNat P) /\ (mem_raw_size K /\ mem_raw_readable D P K) -> ((pNat V /\ pNat P) /\ (pNat K /\ pNat B)) /\ ~ paLT B (pAdd P K)"
			(let ((nats '(Lsyl obl_bodyNat anll)) (d-is '(Lsyl anr (Lsyl anr anll))))
				`(iand (iand (iand (Lsyl anl ,nats) anlr) (iand (Lsyl obl_sizeNat anrl) (Lsyl anr ,nats)))
					,(mps 'obl_sliceBound `(iand anlr (Lsyl anr ,nats)) 'anrl
						`(mpbird (Lsyl congr_mem_raw_readable (iand ,d-is (iand ,same ,same))) anrr)))))
		(theorem F obl_window ((W L A V R B S D P K class))
			#"(obl_body W L A V R B S D /\ pNat P) /\ (mem_raw_size K /\ mem_raw_readable D P K) -> bytes_slice D P K = bytes_slice W (pAdd V P) K"
			`(mEqTrd (Lsyl congr_bytes_slice (iand (opsSym (Lsyl anr (Lsyl anr anll))) (iand ,same ,same))) (Lsyl obl_sliceSlice obl_octetsIn1)))
		(theorem F obl_windowReadable ((W L A V R B S D P K class))
			#"(obl_body W L A V R B S D /\ pNat P) /\ (mem_raw_size K /\ mem_raw_readable D P K) -> mem_raw_readable W (pAdd V P) K"
			`(mpbid (Lsyl congr_bytes_seq (iand obl_window ,same)) anrr))
		(define win '(iand anl (Lsyl anl anr)))
		(theorem F pub obl_octetsLoad ((W L A V R B S D P K X class))
			#"obl_body W L A V R B S D /\ pNat P -> mem_raw_loadRel D P K X -> mem_raw_loadRel W (pAdd V P) K X"
			`(exp (iand (iand (Lsyl anl anrl) (Lsyl obl_windowReadable ,win)) (iand (Lsyl anl anrr) (mEqTrd (opsSym (Lsyl obl_window ,win)) (Lsyl anr anrr))))))
		(theorem F obl_heldKeep ((W V R B Q K X W2 class)) #"obl_held W V R B -> pNat Q /\ mem_raw_storeRel W Q K X W2 -> obl_held W2 V R B"
			`(exp (Lmpd anl (!! opsElim u (!! opsElim n (exp
				,(put-names '() `((u1 ,V) (n1 ,V)) (λ (lf eq) (lf '(and (obl_region V R B u1 n1) (mem_raw_readable W2 u1 n1))
					`(iand anrl ,(mps 'abp_readKeep '(Lsyl anl anlr) '(Lsyl anr anlr) 'anrr)))))))))))
		(theorem F obl_slotsOctets ((W L A V R S P K X W2 class))
			#"obl_slots W L A V R S -> ((pNat P /\ pNat K) /\ pNat (pAdd V P)) /\ mem_raw_storeRel W (pAdd V P) K X W2 -> obl_slots W2 L A V R S"
			`(exp (!! iald i @ !! iald x @ !! iald q @ exp @ exp @ exp @ Lmpd
				,(mps '(!! obl_slotsAt i x q y) (up 4) (at 3 1) (at 3 2) 'anr)
				(!! eximd y @ anim2d @ exp @ Lmpd anr
					,(let ((h (λ (p) `(Lsyl ,p (Lsyl anr ,(up 4))))))
						(mps 'abp_loadKeep (h '(Lsyl anr anl)) '(Lsyl (Lsyl anr anl) anlr)
							`(Lsyl obl_clearSym ,(mps 'obl_slotOctets 'anlr (h '(Lsyl anl anl)))) (h 'anr)))))))
		(theorem F pub obl_octetsStore ((W L A V R B S D P K X D2 class))
			#"obl_body W L A V R B S D /\ pNat P -> mem_raw_storeRel D P K X D2 -> mem_raw_storeRel W (pAdd V P) K X (seq_write W (pAdd V P) (mem_raw_le K X) K) /\ obl_body (seq_write W (pAdd V P) (mem_raw_le K X) K) L A V R B S D2"
			(let* ((in `(Lsyl obl_octetsIn1 ,win)) (nats `(Lsyl anl ,in)) (sum `(Lsyl (imp pAddNat) (Lsyl anl ,nats))))
				`(exp (Lmpd (iand (iand (Lsyl anl anrl) (Lsyl obl_windowReadable ,win)) (iand (Lsyl anl anrr) (La1i mEqId)))
					(exp (iand anr (iand
						,(mps 'obl_heldKeep '(Lsyl anl (Lsyl anl anll)) `(iand (Lsyl ,sum anl) anr))
						(iand
							,(mps 'obl_slotsOctets '(Lsyl anl (Lsyl anr (Lsyl anl anll)))
								`(iand (iand (iand (Lsyl anlr anl) (Lsyl (Lsyl anl (Lsyl anr ,nats)) anl)) (Lsyl ,sum anl)) anr))
							(Lsyl (mEqTrd (Lsyl obl_writeSlice ,in)
								(mEqTrd (Lsyl congr_seq_write (iand (Lsyl anr (Lsyl anr anll)) (iand ,same (iand ,same ,same)))) (opsSym (Lsyl anr anrr)))) anl)))))))))))
