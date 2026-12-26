# The octets of a string's datum are those of the text, in the same order
(define-library (frontend lisp reader proof texts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp source rows) F) frontend/lisp/source/rows:)
		(prefix (only (frontend lisp lower proof octet-list) F) frontend/lisp/lower/proof/octet-list:)
		(prefix (only (frontend lisp reader proof leaves) F) frontend/lisp/reader/proof/leaves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/texts"))
		(import-unit F frontend/lisp/source/rows:F)
		(import-unit F frontend/lisp/lower/proof/octet-list:F)
		(import-unit F frontend/lisp/reader/proof/leaves:F)

		(def F lrc_copied ((T Q N S class) (dummy i c set)) wff #"A. i (paLT i N -> E. c (lrn_textAt T Q i c /\ bytes_at S i c))")
		(theorem F lrcSeqC ((A B C D class)) #"A = C /\ B = D -> (bytes_seq A B <-> bytes_seq C D)" (proof (by congr)))
		(theorem F lrcByteC ((S class) (i j b c set)) #"i = j /\ b = c -> (bytes_at S i b <-> bytes_at S j c)"
			`(bitrd (La1i xEdge) (bitrd (Lsyl lnInC (iand (sylc xPairEq anl anr) ,refl)) (La1i (ax_mp xEdge bicom)))))
		(def F local lrcCopiedTo((T Q S class) (i set) (dummy c set)) wff #"E. c (lrn_textAt T Q i c /\ bytes_at S i c)")
		(def F local lrcCopiedOne ((T Q N S class) (i set)) wff "paLT i N -> lrcCopiedTo T Q S i")
		(theorem F lrcCopiedOneC ((T Q N S class) (i j set)) "i = j -> (lrcCopiedOne T Q N S i <-> lrcCopiedOne T Q N S j)"
			`(imeqd word_ltCongL (!! exeqd c1 (aneqd (Lsyl lrnTextAtC (iand Lid ,refl)) (Lsyl lrcByteC (iand Lid ,refl))))))
		(theorem F lrcCopiedUse ((T Q N S class) (i set)) "lrc_copied T Q N S -> lrcCopiedOne T Q N S i" (use-all '(i1) '(i) 'lrcCopiedOneC))
		(theorem F pub lrc_copiedAt ((T Q N S class) (i set) (bound c set)) #"lrc_copied T Q N S /\ paLT i N -> E. c (lrn_textAt T Q i c /\ bytes_at S i c)"
			'(Lmpd anr (Lsyl lrcCopiedUse anl)))

		# -- What the list L turned round and D behind it give, for D with the octets U
		(def F local lrcPastAt ((N U S class) (j i c set)) wff #"i = pAdd N j /\ bytes_at U j c -> bytes_at S i c")
		(def F local lrcPast ((N U S class) (dummy j i c set)) wff "A. j A. i A. c lrcPastAt N U S j i c")
		(def F local lrcText ((T Q N L D B U S M class)) wff
			#"((lrn_onto L D B /\ (lp_octets D U /\ bytes_seq U M)) /\ lp_octets B S) -> ((bytes_seq S (pAdd N M) /\ lrc_copied T Q N S) /\ lrcPast N U S)")
		(def F local lrcTexts ((T Q N L class) (dummy d b u s m set)) wff "A. d A. b A. u A. s A. m lrcText T Q N L d b u s m")
		(theorem F lrcIsSumC ((N J K I L class)) #"J = K /\ I = L -> (I = pAdd N J <-> L = pAdd N K)" (proof (by congr)))
		(theorem F lrcPastAtC((N U S class) (j i c k l d set)) #"j = k /\ (i = l /\ c = d) -> (lrcPastAt N U S j i c <-> lrcPastAt N U S k l d)"
			'(imeqd (aneqd (Lsyl lrcIsSumC (iand anl (Lsyl anl anr))) (Lsyl lrcByteC (iand anl (Lsyl anr anr)))) (Lsyl lrcByteC anr)))
		(theorem F lrcPastUse ((N U S class) (j i c set)) "lrcPast N U S -> lrcPastAt N U S j i c" (use-all '(j1 i1 c1) '(j i c) 'lrcPastAtC))
		(theorem F lrcTextC ((T Q N L D B U S M E C V R O class)) #"D = E /\ (B = C /\ (U = V /\ (S = R /\ M = O))) -> (lrcText T Q N L D B U S M <-> lrcText T Q N L E C V R O)" (proof (by congr)))
		(theorem F lrcTextUse ((T Q N L class) (d b u s m set)) "lrcTexts T Q N L -> lrcText T Q N L d b u s m" (use-all '(d1 b1 u1 s1 m1) '(d b u s m) 'lrcTextC))
		(define (all p) `(!! iald d (!! iald b (!! iald u (!! iald s (!! iald m (exp ,p)))))))
		(define (byte-at s i p) `(mpbid (Lsyl rwByteC (iand ,s (iand ,i ,refl))) ,p))
		(define (nat-of p) `(Lsyl indNatCv (Lsyl anl (Lsyl anl ,p))))
		(theorem F lrcFromMz ((M class)) "pNat M -> pAdd mz M = M" (proof (by lia)))
		(theorem F lrcCopiedPut ((T Q N S class) (bound i set)) "A. i lrcCopiedOne T Q N S i -> lrc_copied T Q N S" 'Lid)
		(theorem F lrcCopiedNone ((T Q S class)) "lrc_copied T Q mz S"
			`(ax_mp (!! ax_gen i1 (sylc absurd (Lsyl ordZeroLeast (Lsyl lzUnderNat (iand (La1i ,(nat 0)) lzUnderNext))) Lid)) lrcCopiedPut))
		(theorem F lrcTextNone((T Q class)) "lrcTexts T Q mz lm_nil"
			(let* ((h 'anr) (b-d `(Lsyl lrnOntoNilIs ,(fst (fst h)))) (s-u `(Lsyl luOctetsTwo (iand ,b-d (iand ,(snd h) ,(fst (snd (fst h)))))))
					(m `(Lsyl bytes_nat ,(snd (snd (fst h))))))
				`(ax_mp tru ,(all `(iand (iand (mpbird (Lsyl lrcSeqC (iand ,s-u (Lsyl lrcFromMz ,m))) ,(snd (snd (fst 'anr))))
					(La1i lrcCopiedNone))
					(!! iald j2 (!! iald i2 (!! iald c2 (exp ,(byte-at (sym (down s-u))
						(sym (tr (fst 'anr) `(Lsyl lrcFromMz ,(nat-of `(sylc (!! bytes_bound j2 c2) ,(snd (snd (fst (snd (up 1))))) ,(snd 'anr))))))
						(snd 'anr)))))))))))
		(theorem F lrcFirstOctet ((X S class) (n b set)) #"n = mz /\ b = X -> bytes_at (seq_cons X S) n b" '(Lsyl bytes_catL (bi2i bytes_oneAt)))
		(theorem F lrcConsSeq ((M class) (c u set)) #"word_below word_mod8 c /\ bytes_seq u M -> bytes_seq (seq_cons c u) (pAdd (ms mz) M)"
			`(sylc bytes_catSeq (sylc bytes_oneSeq anl ,refl) anr))
		(theorem F lrcSums ((n m k set)) #"((pNat n /\ pNat m) /\ k = ms n) -> pAdd n (pAdd (ms mz) m) = pAdd k m" (proof (by lia :cert ((0 -1)))))
		(theorem F lrcNextSum ((n j k i set)) #"((pNat n /\ pNat j) /\ k = ms n) /\ i = pAdd k j -> i = pAdd n (pAdd (ms mz) j)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrcAtEnd ((n i set)) #"pNat n /\ i = n -> i = pAdd n mz" (proof (by lia :cert ((0 1)))))
		(theorem F lrcUnderC ((I K M class)) "K = M -> (paLT I K <-> paLT I M)" (proof (by congr)))
		(theorem F lrcHeldC ((P Q wff) (S N M O class)) #"M = O -> ((bytes_seq S (pAdd N M) /\ P) /\ Q <-> (bytes_seq S (pAdd N O) /\ P) /\ Q)" (proof (by congr)))
		(theorem F lrcListedC ((L K S T class)) #"L = K /\ S = T -> (lp_octets L S <-> lp_octets K T)" (proof (by congr)))
		(theorem F lrcOctetsConsC ((B C L K S T class)) #"B = C /\ (L = K /\ S = T) -> (lp_octets (lm_pair (lp_nat B) L) (seq_cons B S) <-> lp_octets (lm_pair (lp_nat C) K) (seq_cons C T))"
			(proof (by congr)))
		(theorem F lrcOctetsCons ((c l s set)) #"(pNat c /\ paLT c word_mod8) /\ lp_octets l s -> lp_octets (lm_pair (lp_nat c) l) (seq_cons c s)"
			(let ((given (up 3)))
				`(!! opsUse b1 (La1i xSetS) (!! opsUse l1 (La1i xSetS) (!! opsUse s1 (La1i xSetS)
					(mpbid (Lsyl lrcOctetsConsC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl (!! lz_octetsCons b1 l1 s1) (iand
						(iand (Lsyl lit_fin (mpbird (Lsyl lgNatC ,(at 3 1)) ,(fst (fst given)))) (mpbird (Lsyl word_ltCongL ,(at 3 1)) ,(snd (fst given))))
						(mpbird (Lsyl lrcListedC (iand ,(at 3 2) ,(at 3 3))) ,(snd given))))))))))
		(theorem F lrcTextMore ((T Q class) (n k c l set))
			#"((pNat n /\ k = ms n) /\ lrn_textAt T Q n c) /\ lrcTexts T Q n l -> lrcTexts T Q k (lm_pair (lp_nat c) l)"
			(let* ((nat-n (λ (i) (fst (fst (fst (up i)))))) (k-is (λ (i) (snd (fst (fst (up i)))))) (text (λ (i) (snd (fst (up i)))))
					(low (λ (i) `(iand (Lsyl lit_fin ,(fst (snd (text i)))) (Lsyl lhbBelow ,(snd (text i))))))
					(given (λ (i) (fst (snd (up i))))) (seq-u (λ (i) (snd (snd (given i))))) (nat-m (λ (i) `(Lsyl bytes_nat ,(seq-u i)))))
				(all (open `(Lsyl (!! bytes_materialize w) (Lsyl lrcConsSeq (iand ,(low 1) ,(seq-u 0)))) (list '(w)
					(note
						`(!! opsUse e (La1i ,(tset '(2 (8 . c) . d))) (!! opsUse o (La1i lqaAddSet) (mpbid (Lsyl lrcHeldC anr)
							(Lmpd (iand (iand (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,(at 2 1) ,refl))) (Lsyl lrnNatMoreIs ,(fst (given 3))))
									(iand (mpbird (Lsyl lrcListedC (iand ,(at 2 1) ,(snd (up 2)))) (Lsyl lrcOctetsCons (iand (iand ,(fst (snd (text 4))) (Lsyl lhbBelow ,(snd (text 4)))) ,(fst (snd (given 3))))))
										(mpbird (Lsyl lrcSeqC (iand ,(snd (up 2)) anr)) (Lsyl lrcConsSeq (iand ,(low 4) ,(seq-u 3))))))
								,(snd (snd (up 3))))
								(Lsyl lrcTextUse ,(snd (up 4)))))))
						`(iand (iand (mpbid (Lsyl lrcSeqC (iand ,refl (Lsyl lrcSums (iand (iand ,(nat-n 3) ,(nat-m 2)) ,(k-is 3))))) ,(fst (fst 'anr)))
							(!! iald i2 (exp ,(cases* '(La1i em)
								# the last octet, of which L tells nothing
								`(!! xPut c2 xSetS (iand (mpbird (Lsyl lrnTextAtC (iand ,(snd (up 1)) anr)) ,(text 6))
									(!! opsUse j2 (La1i ,(num-set 0)) (Lmpd (iand (mpbird (Lsyl lrcIsSumC (iand anr ,refl)) (Lsyl lrcAtEnd (iand ,(nat-n 7) ,(snd (up 2)))))
											(mpbird (Lsyl seq_edgeCong ,(snd (up 5))) (Lsyl lrcFirstOctet (iand anr ,(snd (up 1))))))
										(Lsyl lrcPastUse ,(snd (snd (up 4))))))))
								(let ((below `(mpbid (Lsyl lrcUnderC ,(k-is 5)) ,(snd (up 1)))))
									`(Lmpd (Lsyl lzLastOr (iand (iand ,(nat-n 5) (Lsyl lzUnderNat (iand ,(nat-n 5) ,below))) (iand ,below anr)))
										(Lsyl lrcCopiedUse ,(snd (fst (snd (up 2)))))))))))
							(!! iald j2 (!! iald i2 (!! iald c2 (exp
								(!! opsUse q2 (La1i lqaAddSet) (Lmpd (iand
										(mpbird (Lsyl lrcIsSumC (iand anr ,refl)) (Lsyl lrcNextSum (iand (iand (iand ,(nat-n 5) ,(nat-of `(sylc (!! bytes_bound j2 c2) ,(seq-u 4) ,(snd (snd (up 1)))))) ,(k-is 5)) ,(fst (snd (up 1))))))
										(mpbird (Lsyl seq_edgeCong ,(snd (up 3))) (Lsyl (bi2i (!! bytes_catAt j3)) (orrd (!! xPut j3 xSetS (iand
											(mpbird (Lsyl lrcByteC (iand anr ,refl)) ,(snd (snd (up 2)))) ,(tr '(Lsyl Taddeq2 anr) (sym (snd (up 1))))))))))
									(Lsyl lrcPastUse ,(snd (snd (up 2)))))))))))))))))
		(define tuple (λ (vs) (str "pr " (car vs) " " (cadr vs))))
		(define texts (λ (vs) (str "lrcTold T Q " (car vs) " " (cadr vs))))
		(def F local lrcTold ((T Q N L class)) wff #"pNat N /\ lrcTexts T Q N L")
		(theorem F lrcToldC ((T Q N L M K class)) #"N = M /\ L = K -> (lrcTold T Q N L <-> lrcTold T Q M K)" (proof (by congr)))
		(theorem F lrcTextsC ((T Q N L M class)) "N = M -> (lrcTexts T Q N L <-> lrcTexts T Q M L)" (proof (by congr)))
		(theorem F lrcToldNone((T Q class)) "lrcTold T Q mz lm_nil" `(iani ,(nat 0) lrcTextNone))
		(theorem F lrcToldMore ((T Q class) (n c l set)) #"(pNat n /\ lrn_textAt T Q n c) /\ lrcTold T Q n l -> lrcTold T Q (ms n) (lm_pair (lp_nat c) l)"
			`(iand (Lsyl pSuccNat ,(fst 'anl)) (!! opsUse k (La1i smMsSet) (mpbid (Lsyl lrcTextsC anr)
				(Lsyl lrcTextMore (iand (iand (iand ,(fst (fst (up 1))) anr) ,(snd (fst (up 1)))) ,(snd (snd (up 1)))))))))
		(define F (with-class F "lrcTelling" '((T Q class)) '(n l) tuple '(n . l) texts))
		(theorem F lrcTellingStep ((T Q class) (i y n l set) (bound z set)) #"(A. z (z es. i -> z ec. lrcTellingAll T Q) /\ lrn_runEdge T Q i y) /\ y = pr n l -> lrcTold T Q n l"
			'(:steps (by decide lrn_textAt lrcTold lrcTellingAll (through lrcTellingUse lrcToldMore) (back lrcToldNone) (same lrcToldC lrnTextAtC))))
		(define F (in-class F "lrcTelling" '((T Q class)) '(n l) tuple texts "lrn_runRule T Q" 'lrnRunAt))
		(theorem F lrcAddNone ((N class)) "pNat N -> pAdd N mz = N" (proof (by lia)))
		(theorem F pub lrc_textOf ((T Q class) (n l b s set)) #"(lrn_stretch T Q n l /\ lrn_onto l lm_nil b) /\ lp_octets b s -> bytes_seq s n /\ lrc_copied T Q n s"
			`(!! opsUse d (La1i ,(tset '(0 . 0))) (!! opsUse u (La1i ,(num-set 0)) (!! opsUse m (La1i ,(num-set 0))
				,(note `(Lsyl lrcTellingEach ,(fst (fst (up 3))))
					(note `(Lmpd (iand (iand (mpbird (Lsyl lrnOntoC (iand ,refl (iand ,(snd (up 3)) ,refl))) ,(snd (fst (up 4))))
							(iand (mpbird (Lsyl lrcListedC (iand ,(snd (up 3)) ,(snd (up 2)))) (La1i lz_octetsNil)) (mpbird (Lsyl lrcSeqC (iand ,(snd (up 2)) ,(snd (up 1)))) (La1i bytes_emptySeq)))) ,(snd (up 4)))
							(Lsyl lrcTextUse ,(snd 'anr)))
						`(iand (mpbid (Lsyl lrcSeqC (iand ,refl ,(tr `(Lsyl Taddeq2 ,(snd (up 2))) `(Lsyl lrcAddNone ,(fst (snd (up 1))))))) ,(fst (fst 'anr))) ,(snd (fst 'anr)))))))))
		(def F local lrcStringTo ((T Q D V class) (dummy s set)) wff #"E. s (D = lp_utf8 s /\ (bytes_seq s V /\ lrc_copied T (ms Q) V s))")
		(theorem F lrcStringIs ((T Q D class) (v set)) "lrn_string T v Q D -> lrcStringTo T Q D v"
			(open 'Lid (list '(l b s) (ex '(s) `(iand ,(snd 'anr) (Lsyl lrc_textOf ,(fst 'anr)))))))
		(theorem F pub lrc_stringOf ((T Q D class) (v set) (bound s set)) #"lrn_string T v Q D -> E. s (D = lp_utf8 s /\ (bytes_seq s v /\ lrc_copied T (ms Q) v s))" 'lrcStringIs)
))
