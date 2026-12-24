# The block that makes a constant of octets: a word for each 8 of them
(define-library (frontend lisp lower proof pours)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof layers) F) frontend/lisp/lower/proof/layers:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/pours"))
		(import-unit F frontend/lisp/lower/proof/layers:F)
		(define V 'xSetS)
		(define OBJ (pS (num 1) V))
		(define ANYOBJ (pS ANY OBJ))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))

		(define poured
			(flat #"((lz_makingOf K h mz N (lz_empty mz) d o /\ lz_laid d N E V) /\ (skv_is f u1 (pr yo_any (yo_ofObj o)) /\ skv_is f u2 (pr yo_any (yo_ofObj z))) ->
				skr_run I T P X h M f J B)"))
		(def F lz_poured ((I T P X M B N K E V J class) (o z set) (dummy h d f set)) wff (str #"A. h A. d A. f " poured))
		(theorem F lzjPouredE ((I T P X M B N K E V J class) (o z set) (bound h d f set)) (str "lz_poured I T P X M B N K E V J o z -> " poured) (all-of '(h d f) 'Lid))
		(theorem F lzjPouredI ((I T P X M B N K E V J class) (o z set) (bound h d f set)) (str "A. h A. d A. f " poured " -> lz_poured I T P X M B N K E V J o z") 'Lid)
		(theorem F lzjPouredC ((I T P X M B N K E G V W J class) (o z set)) #"E = G /\ V = W -> (lz_poured I T P X M B N K E V J o z <-> lz_poured I T P X M B N K G W J o z)" (proof (by congr)))

		(define after #"(x_seq x -> lz_poured I T P X M B N K (io_cat E x) v J o z)")
		(def F local lzjAfter ((I T P X M B N K E J class) (o z set) (dummy x v set)) wff (str #"A. x A. v " after))
		(theorem F lzjAfterE ((I T P X M B N K E J class) (o z set) (bound x v set)) (str "lzjAfter I T P X M B N K E J o z -> " after) (all-of '(x v) 'Lid))
		(theorem F lzjAfterI ((I T P X M B N K E J class) (o z set) (bound x v set)) (str "A. x A. v " after " -> lzjAfter I T P X M B N K E J o z") 'Lid)
		(theorem F lzjAfterC ((I T P X M B N K E G J class) (o z set)) #"E = G -> (lzjAfter I T P X M B N K E J o z <-> lzjAfter I T P X M B N K G J o z)" (proof (by congr)))
		(theorem F lzjAfterIn ((I T P X M B N K E W V J class) (o z x v set))
			(str #"x = W /\ v = V -> (" after #" <-> (x_seq W -> lz_poured I T P X M B N K (io_cat E W) V J o z))") (proof (by congr)))
		(theorem F lzjAfterFor ((I T P X M B N K E W V J class) (o z set) (bound x v set))
			#"lzjAfter I T P X M B N K E J o z /\ (x_seq W /\ pNat V) -> lz_poured I T P X M B N K (io_cat E W) V J o z"
			`(!! opsUse x (Lsyl lzSet ,(fst 'anr)) (!! opsUseNat v ,(pth (up 1) 'anr 'anr)
				(Lmpd ,(pth (up 2) 'anr 'anl) (mpbid (Lsyl lzjAfterIn (iand ,(at 2 1) ,(snd 'anr))) (Lsyl (!! lzjAfterE x v) ,(fst (up 2))))))))
		(theorem F lzjAfterAt ((I T P X M B N K E W V J class) (o z set))
			#"lzjAfter I T P X M B N K E J o z /\ (x_seq W /\ pNat V) -> lz_poured I T P X M B N K (io_cat E W) V J o z" (named '(!! lzjAfterFor x v)))

		(define pour #"(lzjAfter I T P X M B N k (io_cat E Q) J o z -> lz_poured I T P X M B N k E V F o z)")
		(def F lz_pour ((I T P X M B N E V Q J F class) (dummy k o z x v set)) wff
			(flat #"A. k A. o A. z (A. x A. v (x_seq x -> lz_poured I T P X M B N k (io_cat (io_cat E Q) x) v J o z) -> lz_poured I T P X M B N k E V F o z)"))
		(theorem F lzjPourE ((I T P X M B N E V Q J F class) (bound k o z set)) (str "lz_pour I T P X M B N E V Q J F -> " pour) (all-of '(k o z) 'Lid))
		(theorem F lzjPourI ((I T P X M B N E V Q J F class) (bound k o z set)) (str "A. k A. o A. z " pour " -> lz_pour I T P X M B N E V Q J F") 'Lid)

		# -- 1 word

		(define store #"((yb_bits u40 V /\ yb_bits u40 W) /\ ~ paLT N (pAdd V u8))")
		(define (carried rule p) `(Lsyl (,rule ,ANYOBJ) (iand ,(snd 'anr) ,p)))
		(theorem F lzjStepAt ((I T P X M B N K E V W J class) (o z set) (bound h d f h1 d1 f1 set) (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J"))
			(str store #" /\ lz_poured I T P X M B N K (io_cat E (mem_raw_le u8 W)) (pAdd V u8) J o z -> lz_poured I T P X M B N K E V (lz_storeWord V W J) o z")
			`(Lsyl (!! lzjPouredI h d f) ,(all-in '(h d f)
				`(!! lz_storeWordRun h1 d1 f1 ,V hV hW hJ
					(iand (iand ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anl 'anl)) (iand ,(pth 'anr 'anl 'anr) (Lsyl anl anl)))
					(Lmpd (iand ,(fst 'anr) (iand ,(carried 'lzCarriesOne (pth (at 2 1) 'anr 'anl)) ,(carried 'lzCarriesTwo (pth (at 2 1) 'anr 'anr))))
						(Lsyl (!! lzjPouredE h1 d1 f1) ,(snd (up 2))))))))
		(theorem F lzjStep ((I T P X M B N K E V W J class) (o z set) (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J"))
			(str store #" /\ lz_poured I T P X M B N K (io_cat E (mem_raw_le u8 W)) (pAdd V u8) J o z -> lz_poured I T P X M B N K E V (lz_storeWord V W J) o z")
			(named '(!! lzjStepAt h d f h1 d1 f1 hV hW hJ)))
		(define (word-seq bits) `(Lsyl lzxLeSeq (iand (La1i ,(bkM-nat 8)) ,(pth bits 'anr 'anl))))

		(define full (str #"((x_seq E /\ " store #") /\ bytes_seq Q G) /\ lz_pour I T P X M B N (io_cat E (mem_raw_le u8 W)) (pAdd V u8) Q J F -> lz_pour I T P X M B N E V (io_cat (mem_raw_le u8 W) Q) J (lz_storeWord V W F)"))
		(theorem F lzjFull ((I T P X M B N E V W Q G J F class) (bound k o z set) (hV #"xSet V") (hW #"xSet W") (hF #"xSet F")) full
			`(Lsyl (!! lzjPourI k o z) ,(all-in '(k o z)
				`(Lsyl (lzjStep hV hW hF) (iand ,(pth 'anl 'anl 'anl 'anr)
					(Lmpd
						(mpbid (Lsyl lzjAfterC (opsSym (Lsyl lz_catAssoc (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(word-seq (pth 'anl 'anl 'anl 'anr 'anl 'anr))) ,(pth 'anl 'anl 'anr))))) anr)
						(Lsyl (!! lzjPourE k o z) (Lsyl anr anl))))))))
		(theorem F pub lz_pourFull ((I T P X M B N E V W Q G J F class) (hV #"xSet V") (hW #"xSet W") (hF #"xSet F")) full (named '(!! lzjFull k o z hV hW hF)))

		(define end (str #"(x_seq E /\ " store #") /\ (pNat K /\ ~ paLT u8 K) -> lz_pour I T P X M B N E V (mem_raw_le K W) J (lz_storeWord V W J)"))
		(theorem F lzjEnd ((I T P X M B N E V W K J class) (bound k o z set) (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J")) end
			(let* ((bits (λ (side) (pth 'anl 'anl 'anr 'anl side))) (starts `(Lsyl lz_leStarts (iand (Lsyl anr anl) ,(bits 'anr)))))
				`(Lsyl (!! lzjPourI k o z) ,(all-in '(k o z)
					`(Lsyl (lzjStep hV hW hJ) (iand ,(pth 'anl 'anl 'anr)
						(mpbird
							(Lsyl lzjPouredC (iand
								(mEqTrd (Lsyl ioCatC (iand ,refl ,(snd starts)))
									(opsSym (Lsyl lz_catAssoc (iand (iand ,(pth 'anl 'anl 'anl) (Lsyl lzxLeSeq (iand ,(pth 'anl 'anr 'anl) ,(pth (bits 'anr) 'anr 'anl)))) ,(fst starts)))))
								,refl))
							(Lsyl lzjAfterAt (iand anr (iand ,(fst starts) (sylc pAddNat ,(pth (bits 'anl) 'anr 'anl) (La1i ,(bkM-nat 8)))))))))))))
		(theorem F pub lz_pourEnd ((I T P X M B N E V W K J class) (hV #"xSet V") (hW #"xSet W") (hJ #"xSet J")) end (named '(!! lzjEnd k o z hV hW hJ)))

		# -- What lies in the middle

		(theorem F lzjMidFits ((K N M class)) #"(pNat K /\ pNat N) /\ pNat M -> ~ paLT (pAdd K (pAdd N M)) (pAdd K N)" (proof (by lia)))
		(theorem F lzjCatT ((A N S T class)) #"S = T -> bytes_cat A N S = bytes_cat A N T" (proof (by congr)))
		(define parts #"((bytes_seq A K /\ bytes_seq Q G) /\ bytes_seq W M)")
		(define whole "(bytes_cat A K (bytes_cat Q G W))")
		(define seq-rest `(sylc bytes_catSeq ,(snd 'anl) anr))
		(define seq-whole `(sylc bytes_catSeq ,(fst 'anl) ,seq-rest))
		(define nat-k `(Lsyl bytes_nat ,(fst 'anl)))
		(define nat-g `(Lsyl bytes_nat ,(snd 'anl)))
		(define mid-fits `(iand (iand ,nat-k ,nat-g) (iand (Lsyl bytes_nat ,seq-whole) (Lsyl lzjMidFits (iand (iand ,nat-k ,nat-g) (Lsyl bytes_nat anr))))))
		(theorem F lzjMidAt ((A K Q G W M class) (bound i b j q set)) (str parts " -> bytes_slice " whole " K G = Q")
			`(Lmpd
				(!! iald i (!! iald b (seq_guardIff (La1i (Lsyl anl (bi1i (!! bytes_sliceAt q)))) (exp ,(fst '(sylc bytes_bound (Lsyl (Lsyl anr anl) anl) anr)))
					(exp (!! opsUseNat j (sylc pAddNat (Lsyl ,nat-k anl) (word_belowNat anr))
						(bitrd (abp_ix ,(at 2 1) (opsSym ,(snd 'anr)))
							(bitrd (Lmpd (opsSym ,(snd 'anr)) (Lmpd ,(fst (at 2 1)) (sylc bytes_catRightAt (Lsyl ,(fst 'anl) ,(up 2)) (Lsyl ,seq-rest ,(up 2)))))
								(sylc bytes_catLeftAt (Lsyl anr ,(up 2)) ,(at 2 1)))))))))
				(sylc (!! bytes_ext i b)
					(Lmpd (Lsyl skmNotOver ,mid-fits) (Lmpd ,nat-g (Lmpd ,nat-k (Lsyl bytes_sliceSeq ,seq-whole))))
					,(snd 'anl))))
		(theorem F lzjMid ((A K Q G W M class)) (str parts " -> bytes_slice " whole " K G = Q") (named '(!! lzjMidAt i b j q)))
		(theorem F lzjWhole ((A K Q G W M class)) (str parts " -> io_cat A (io_cat Q W) = " whole)
			`(mEqTrd (Lsyl lzCatLenC (Lsyl x_seqLength ,(fst 'anl))) (Lsyl lzjCatT (Lsyl lzCatLenC (Lsyl x_seqLength ,(snd 'anl))))))
		(theorem F lzjLenC ((K G N L class)) #"L = N -> ((pNat K /\ pNat G) /\ (pNat L /\ ~ paLT L (pAdd K G)) <-> (pNat K /\ pNat G) /\ (pNat N /\ ~ paLT N (pAdd K G)))" (proof (by congr)))
		(theorem F lzjSliceAt ((D N A K Q G W M V class) (bound i b t j k q set)) (str "lz_laid D N (io_cat A (io_cat Q W)) V /\\ " parts " -> bytes_slice D K G = Q")
			(let* ((of (λ (p) `(Lsyl ,p anr))) (len `(mEqTrd (Lsyl ioLenC,(of 'lzjWhole)) (Lsyl x_seqLength ,(of seq-whole)))))
				`(mEqTrd (opsSym (Lsyl skmSliceAtC (Lsyl lzvPlus ,(of nat-k))))
					(mEqTrd (opsSym (Lsyl (!! skmSliceSlice i b t j k q) (iand (La1i ,(bkM-nat 0)) (mpbird (Lsyl lzjLenC ,len) ,(of mid-fits)))))
						(mEqTrd (Lsyl xSliceC (mEqTrd ,(pth 'anl 'anl 'anl 'anr 'anr) ,(of 'lzjWhole))) ,(of 'lzjMid))))))
		(theorem F lzjSlice ((D N A K Q G W M V class)) (str "lz_laid D N (io_cat A (io_cat Q W)) V /\\ " parts " -> bytes_slice D K G = Q") (named '(!! lzjSliceAt i b t j k q)))

		# -- The constant

		(theorem F lzjRep ((Y C J K H N D V Q G W Z class) (o set) (hQ #"xSet Q") (hG #"xSet G"))
			(str #"(lz_makingOf J K mz N (lz_empty mz) D o /\ lz_laid D N (io_cat (io_cat (mem_raw_le u8 W) Q) Z) V) /\ (((paLT G u8000000 /\ (W = lz_isBytes G /\ yb_bits u40 W)) /\ bytes_seq Q G) /\ x_seq Z)"
				#" -> lz_rep Y C (yb_set H o (yo_object yo_refKind mz N (lz_empty mz) D)) (yo_ofObj o) (lp_bytes Q)")
			(let* ((seq-q (pth 'anr 'anl 'anr)) (bits (pth 'anr 'anl 'anl 'anr 'anr)) (seq-w (snd 'anr)) (self `(Lsyl lzwSelf ,(fst 'anl)))
					(laid `(mpbid (Lsyl lzvLaidC (iand (Lsyl lz_catAssoc (iand (iand (Lsyl x_seqView ,(word-seq bits)) ,seq-q) ,seq-w)) ,refl)) ,(snd 'anl))))
				`(Lsyl (lz_bytesIs ,OBJ hQ hG) (iand
					(iand ,(pth 'anr 'anl 'anl 'anl)
						(mpbid (Lsyl lzwWordC ,(pth 'anr 'anl 'anl 'anr 'anl))
							(Lsyl lz_objectWord (iand ,self (Lsyl lz_laidWord (iand ,laid (iand ,bits (Lsyl ioCatSeq (iand (Lsyl x_seqView ,seq-q) ,seq-w)))))))))
					(Lsyl lz_objectOctets (iand ,self (iand ,seq-q (Lsyl lzjSlice (iand ,laid (iand (iand ,(word-seq bits) ,seq-q) ,seq-w))))))))))
		(theorem F lzjFits0 ((O class)) #"pNat O /\ ~ paLT O u8 -> ~ paLT O (pAdd mz u8)" (proof (by lia :cert ((0 1)))))
		(define made (flat #"(lz_starting I T P X U Y C L M N (ms V) J B /\ ((pNat V /\ yb_bits u40 V) /\ (paLT V N /\ lz_onlyAt L V (lp_bytes Q)))) /\
				((((paLT G u8000000 /\ (W = lz_isBytes G /\ yb_bits u40 W)) /\ bytes_seq Q G) /\ (pNat O /\ ~ paLT O u8)) /\
					lz_pour I T P X M B O (mem_raw_le u8 W) u8 Q (lz_place u2 V u1 J) F) ->
				lz_madeFor I T P X U Y C L M N V mz O (lz_storeWord mz W F) B"))
		(theorem F lzjMade ((I T P X U Y C L M N V J B O Q G W F class) (bound k h i s d z o g h1 d1 f1 x v h2 d2 f2 h3 f3 set)
				(hV #"xSet V") (hJ #"xSet J") (hF #"xSet F") (hQ #"xSet Q") (hG #"xSet G") (hW #"xSet W")) made
			(let* ((given (λ (d . path) (apply pth (cons (up d) (cons 'anr path))))) (start (λ (d . path) (apply pth (cons (at d 1) path))))
					(bits (λ (d) (given d 'anl 'anl 'anl 'anr 'anr)))
					(both (λ (d) `(iand ,(carried 'lzCarriesOne (start d 'anr 'anl)) ,(carried 'lzCarriesTwo (start d 'anr 'anr))))))
				`(Lsyl (!! lzwMadeI k h i s d z o g) ,(all-in '(k h i s d z o g)
					`(!! lz_storeWordRun h1 d1 f1 ,V ,(num 0) hW hF
						(iand (iand ,(start 1 'anr 'anl) ,(start 1 'anl 'anr))
							(iand (Lsyl lz_laidNone ,(given 1 'anl 'anr 'anl)) (iand (iand (La1i (ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))) skxBits)) ,(bits 1)) (Lsyl lzjFits0 ,(given 1 'anl 'anr)))))
						(Lmpd (iand (iand ,(pth 'anr 'anl 'anl) (Lsyl anl (Lsyl lz_laidFirst (iand ,(pth 'anr 'anl 'anr) ,(bits 2))))) ,(both 2))
							(Lsyl (!! lzjPouredE h1 d1 f1) (Lmpd
								(Lsyl (!! lzjAfterI x v) ,(all-in '(x v)
									`(Lsyl (!! lzjPouredI h2 d2 f2) ,(all-in '(h2 d2 f2)
										`(!! lz_fillNext h3 f3 ,V ,V hV hJ
											,(fst (up 4))
											(iand ,(start 4 'anl 'anl) (iand ,(pth 'anr 'anl 'anl) (Lsyl lzZeroSlots ,(pth 'anr 'anl 'anr 'anr))))
											,(snd 'anr)
											(Lsyl (lzjRep hQ hG) (iand ,(fst 'anr) (iand ,(given 4 'anl 'anl) ,(at 4 3)))))))))
								(Lsyl (!! lzjPourE h o z) ,(given 2 'anr))))))))))
		(theorem F pub lz_madeBytes ((I T P X U Y C L M N V J B O Q G W F class) (hV #"xSet V") (hJ #"xSet J") (hF #"xSet F") (hQ #"xSet Q") (hG #"xSet G") (hW #"xSet W")) made
			'(!! lzjMade k h i s d z o g h1 d1 f1 x v h2 d2 f2 h3 f3 hV hJ hF hQ hG hW))))
