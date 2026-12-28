# The octets of a new object, 8 at a time from the first on
(define-library (frontend lisp lower proof laid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof stored) F) frontend/lisp/lower/proof/stored:)
		(prefix (only (frontend lisp lower proof firsts) F) frontend/lisp/lower/proof/firsts:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/laid"))
		(import-unit F frontend/lisp/lower/proof/stored:F)
		(import-unit F frontend/lisp/lower/proof/firsts:F)
		(define V 'xSetS)
		(def F lz_storeWord ((I W J class)) class
			(flat #"yb_let (Tb1 u1) (yb_const u40 I) (yb_let u4 (yb_const u40 W) (yb_do (yo_writeOctets u8 u1 (Tb1 u1) u4) J))"))
		(def F lz_laid ((D N E I class)) wff #"(skm_buf D mz N E /\ x_len E = I) /\ bytes_seq D N")
		(define nat8 (bkM-nat 8))

		# -- The octets alone

		(theorem F lzvSizeEight () #"mem_raw_size u8" '(ax_mp mEqId orr))
		(theorem F lzvBitsC ((M N X class)) #"M = N -> (yb_bits M X <-> yb_bits N X)" (proof (by congr)))
		(theorem F lzvBits ((X class)) #"yb_bits u40 X -> yb_bits (pMul u8 u8) X" '(mpbird (La1i (ax_mp lzEight8 lzvBitsC)) Lid))
		(theorem F lzvPlus ((N class)) #"pNat N -> pAdd mz N = N" (proof (by lia)))
		(theorem F lzvStays ((D N V W E class) (bound d set))
			#"(bytes_seq D N /\ (pNat V /\ ~ paLT N (pAdd V u8))) /\ mem_raw_storeRel D V u8 W E -> bytes_seq E N"
			(let ((n-nat '(Lsyl bytes_nat (Lsyl anl anl))) (v-nat (pth 'anl 'anr 'anl)))
				(uses '(d) `(Lsyl (!! skmGap d) (iand (iand (sylc pAddNat ,v-nat (La1i ,nat8)) ,n-nat) ,(pth 'anl 'anr 'anr)))
					`(mpbird (Lsyl xSeqC ,(pth (up 1) 'anr 'anr 'anr)) (Lsyl (bi2i seq_bytes)
						(Lmpd ,(snd 'anr) (Lmpd (Lsyl indNatCv ,(fst 'anr)) (Lmpd (Lsyl ,v-nat anl)
							(Lmpd (Lsyl (bi1i seq_bytes) (Lsyl lzWordIs ,(pth (up 1) 'anr 'anr 'anl))) (Lsyl seq_writeSeq (Lsyl (bi1i seq_bytes) ,(pth (up 1) 'anl 'anl))))))))))))
		(theorem F lzvKept ((D N V W E class)) #"(bytes_seq D N /\ (pNat V /\ ~ paLT N (pAdd V u8))) /\ mem_raw_storeRel D V u8 W E -> bytes_seq E N" (named '(!! lzvStays d)))
		(theorem F lzvStore ((D N E V W class) (bound d set))
			(str #"xSet D /\ (lz_laid D N E V /\ ((yb_bits u40 V /\ yb_bits u40 W) /\ ~ paLT N (pAdd V u8))) -> "
				#"E. d (mem_raw_storeRel D V u8 W d /\ lz_laid d N (io_cat E (mem_raw_le u8 W)) (pAdd V u8))")
			(let ((v-nat (pth 'anr 'anr 'anl 'anl 'anr 'anl)) (laid (λ path (apply pth (append '(anr anl) path)))))
				(map-ex '(d)
					`(Lsyl (!! lz_bufStore d) (iand
						(iand (iand anl ,(laid 'anl 'anl)) (iand ,(laid 'anl 'anr) (opsSym (Lsyl lzvPlus ,v-nat))))
						(iand (iand (La1i lzvSizeEight) (Lsyl lzvBits ,(pth 'anr 'anr 'anl 'anr))) ,(pth 'anr 'anr 'anr))))
					`(iand ,(fst 'anr) (iand ,(snd 'anr)
						(Lsyl lzvKept (iand (iand (Lsyl ,(laid 'anr) anl) (iand (Lsyl ,v-nat anl) (Lsyl ,(pth 'anr 'anr 'anr) anl))) ,(fst 'anr))))))))
		(theorem F lzvZero () #"x_len mz = mz" '(ax_mp bytes_emptySeq x_seqLength))
		(theorem F lzvLeast ((N class)) #"pNat N -> ~ paLT N mz" (proof (by lia)))
		(theorem F lzvNoneLess ((N class)) #"pNat N -> ~ paLT N (x_len mz)" '(mtbird (La1i (ax_mp lzvZero ordLtCongR)) lzvLeast))
		(theorem F lzvSliceC ((D K J class)) #"K = J -> bytes_slice D mz K = bytes_slice D mz J" (proof (by congr)))
		(theorem F lzvReadAll ((D N class)) #"bytes_seq D N -> mem_raw_readable D mz N"
			'(mpbird (Lsyl xSeqC (Lsyl ws_takeAll (Lsyl (bi1i seq_bytes) Lid))) Lid))
		(theorem F lzvZeros ((N class)) #"pNat N -> bytes_seq (seq_rep mz N) N" (named '(Lsyl (bi2i seq_bytes) skmRepSeq)))
		(theorem F pub lz_laidNone ((N class)) #"pNat N -> lz_laid (seq_rep mz N) N mz mz"
			`(iand (iand
					(iand (iand (iand (La1i ,(bkM-nat 0)) Lid) (iand (La1i (ax_mp bytes_emptySeq x_seqView)) lzvNoneLess))
						(iand (Lsyl lzvReadAll lzvZeros) (La1i (Teqtr (ax_mp lzvZero lzvSliceC) ws_takeZero))))
					(La1i lzvZero))
				lzvZeros))
		(define word "(mem_raw_le u8 W)")
		(theorem F lzvWordAt ((D N W class) (bound i b t j k q set)) (str "skm_buf D mz N " word " /\\ yb_bits u40 W -> mem_raw_loadRel D mz u8 W")
			(let ((len '(Lsyl x_seqLength (Lsyl lzWordIs (Lsyl lzvBits anr)))) (buf (λ path (apply pth (cons 'anl path)))))
				`(iand
					(iand (La1i lzvSizeEight) (Lsyl (!! skmReadHead i b t j k q) (iand
						(iand (La1i ,(bkM-nat 0)) (iand (iand (La1i ,nat8) ,(buf 'anl 'anl 'anr)) (mpbid (noteqd (Lsyl ordLtCongR ,len)) ,(buf 'anl 'anr 'anr)))) ,(buf 'anr 'anl))))
					(iand (Lsyl lzvBits anr) (mEqTrd (opsSym (Lsyl lzvSliceC ,len)) ,(buf 'anr 'anr))))))
		(theorem F lzvWord ((D N W class)) (str "skm_buf D mz N " word " /\\ yb_bits u40 W -> mem_raw_loadRel D mz u8 W") (named '(!! lzvWordAt i b t j k q)))
		(theorem F pub lz_laidWord ((D N E W I class)) (str "lz_laid D N (io_cat " word " E) I /\\ (yb_bits u40 W /\\ x_seq E) -> mem_raw_loadRel D mz u8 W")
			`(Lsyl lzvWord (iand
				(Lsyl lz_bufStart (iand ,(pth 'anl 'anl 'anl) (iand (Lsyl x_seqView (Lsyl lzWordIs (Lsyl lzvBits ,(pth 'anr 'anl)))) ,(pth 'anr 'anr)))) ,(pth 'anr 'anl))))
		(theorem F lzvLaidC ((D N E G I J class)) #"E = G /\ I = J -> (lz_laid D N E I <-> lz_laid D N G J)" (proof (by congr)))
		(theorem F pub lz_laidFirst ((D N W class)) (str "lz_laid D N (io_cat mz " word ") (pAdd mz u8) /\\ yb_bits u40 W -> lz_laid D N " word " u8 /\\ mem_raw_loadRel D mz u8 W")
			(note `(mpbid (Lsyl lzvLaidC (iand (Lsyl ioCatNilL (Lsyl lzWordIs (Lsyl lzvBits anr))) (La1i (ax_mp ,nat8 lzvPlus)))) anl)
				`(iand anr (Lsyl lzvWord (iand ,(pth 'anr 'anl 'anl) ,(snd 'anl))))))

		# -- The step

		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (word-of v) (pS BV64 v))
		(define OBJ (pS ANY (pS (num 1) V)))
		(define (const-of p) `(iand (Lsyl (skv_opConst ,(num 64)) (iand anr ,p)) (La1i (xPairNe ,BV64))))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,(num n) ,v)) skvSetSet))
		(define (here n v) `(La1i (ax_mp (iani ,(num n) ,v) skv_here)))
		(define (past n k p) `(Lsyl skv_there (iand (La1i ,(ne n k)) ,p)))
		(theorem F pub lz_storeRun ((Q wff) (I T P X K H M G R N S D V W J B class) (o set) (bound h d f set) (hG #"xSet G") (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J")
				(is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_makingOf K H R N S D o) /\ ((yb_bits u40 V /\ yb_bits u40 W) /\ E. d mem_raw_storeRel D V u8 W d)")
				(go #"Q /\ ((lz_makingOf K h R N S d o /\ mem_raw_storeRel D V u8 W d) /\ lz_carries G f mz) -> skr_run I T P X h M f J B"))
			#"Q -> skr_run I T P X H M G (lz_storeWord V W J) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (store (pS (num 10) (num 9) (num 8) (num 1) (num 3) (num 4))) (v (word-of 'hV)) (w (word-of 'hW))
					(env (set-of (set-of 'hG 3 v) 4 w)))
				`(skr_sets
					(skr_let ,(num 3) ,(number 'hV) ,(pS (num 5) (num 4) (number 'hW) (pS (num 6) store 'hJ)) ,(const-of (base 1 'anr 'anl 'anl))
						(skr_let ,(num 4) ,(number 'hW) ,(pS (num 6) store 'hJ) ,(const-of (base 1 'anr 'anl 'anr))
							,(uses '(d) (base 1 'anr 'anr)
								`(skr_do ,store hJ
									(Lsyl (skv_opWriteOctets ,(num 1) ,(num 3) ,(num 4) ,(num 8) ,(num 64) lzEight8)
										(iand ,(at 2 1) (iand
											(iand
												(iand ,(past 1 4 (past 1 3 (base 2 'anl 'anl))) ,(base 2 'anl 'anr 'anr))
												(iand (iand ,(past 3 4 (here 3 v)) ,(here 4 w)) anr))
											(La1i (iani (iani hV hW) ,V)))))
									(!! opsUse h (Lsyl skvSetSet (iand ,(fst (at 2 1)) (La1i (iani ,V (ax_mp ,V lzObjectSet)))))
										(!! opsUse f (La1i ,env)
											(mpbird (Lsyl lzRunSame (iand (opsSym ,(at 2 1)) (opsSym anr)))
												(Lsyl go (iand ,(up 4) (iand
													(iand (mpbird (Lsyl lzyMakingC ,(at 2 1))
															(Lsyl lzyMakingSet (iand ,(base 4 'anl 'anr) (iand ,(base 4 'anl 'anr 'anr 'anl 'anr 'anr 'anl) (La1i ,V)))))
														,(at 3 1))
													(mpbird (Lsyl lzCarriesC anr) (La1i lzyBoth)))))))))))))))
		(theorem F lzvLaidD ((D A N E I class)) #"D = A -> (lz_laid D N E I <-> lz_laid A N E I)" (proof (by congr)))
		(theorem F lzvStored ((D N E V W A class) (bound d set))
			(str #"(xSet D /\ (lz_laid D N E V /\ ((yb_bits u40 V /\ yb_bits u40 W) /\ ~ paLT N (pAdd V u8)))) /\ mem_raw_storeRel D V u8 W A -> "
				"lz_laid A N (io_cat E (mem_raw_le u8 W)) (pAdd V u8)")
			(uses '(d) '(Lsyl (!! lzvStore d) anl)
				`(mpbird (Lsyl lzvLaidD (mEqTrd ,(pth 'anl 'anr 'anr 'anr) (opsSym ,(pth 'anr 'anl 'anr 'anr)))) ,(snd 'anr))))
		(theorem F lzvStoredAt ((D N E V W A class))
			(str #"(xSet D /\ (lz_laid D N E V /\ ((yb_bits u40 V /\ yb_bits u40 W) /\ ~ paLT N (pAdd V u8)))) /\ mem_raw_storeRel D V u8 W A -> "
				"lz_laid A N (io_cat E (mem_raw_le u8 W)) (pAdd V u8)") (named '(!! lzvStored d)))
		(theorem F pub lz_storeWordRun ((Q wff) (I T P X K H M G R N S D E V W J B class) (o set) (bound h d f set) (hG #"xSet G") (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J")
				(is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_makingOf K H R N S D o) /\ (lz_laid D N E V /\ ((yb_bits u40 V /\ yb_bits u40 W) /\ ~ paLT N (pAdd V u8)))")
				(go #"Q /\ ((lz_makingOf K h R N S d o /\ lz_laid d N (io_cat E (mem_raw_le u8 W)) (pAdd V u8)) /\ lz_carries G f mz) -> skr_run I T P X h M f J B"))
			#"Q -> skr_run I T P X H M G (lz_storeWord V W J) B"
			(let ((stored `(iand ,(pth 'is 'anl 'anr 'anr 'anl 'anr 'anr 'anr) (Lsyl anr is))))
				`(!! lz_storeRun h d f hG hV hW hJ
					(iand (Lsyl anl is) (iand ,(pth 'is 'anr 'anr 'anl),(map-ex '(d) `(Lsyl (!! lzvStore d) ,stored) '(Lsyl anl anr))))
					(Lsyl go (iand anl (iand
						(iand ,(pth 'anr 'anl 'anl) (Lsyl lzvStoredAt (iand (Lsyl ,stored anl) ,(pth 'anr 'anl 'anr))))
						,(snd 'anr)))))))
		))
