# What the word of an object says of the value in it
(define-library (frontend lisp lower proof word)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) meet at-of tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend sx baseline proof objects) F) frontend/sx/baseline/proof/objects:)
		(prefix (only (frontend lisp lower proof open) F) frontend/lisp/lower/proof/open:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/word"))
		(import-unit F frontend/sx/baseline/proof/objects:F)
		(import-unit F frontend/lisp/lower/proof/open:F)

		(def F lz_storeOnce ((H class) (dummy o v w set)) wff #"A. o A. v A. w (pr o v e. H /\ pr o w e. H -> v = w)")
		(theorem F lzStoreAt ((H class) (bound o v w set)) #"lz_storeOnce H -> pr o v e. H /\ pr o w e. H -> v = w" (all-of '(o v w) 'Lid))
		(theorem F lzPlaceEq ((A B V W H class)) #"A = B /\ V = W -> (pr A V e. H <-> pr B W e. H)" (proof (by congr)))
		(define object '(7 r b s . d))
		(theorem F lzHasOnce ((H class) (o r b s d p q c t e set))
			#"lz_storeOnce H /\ (o = p /\ (yo_has H o yo_refKind r b s d /\ yo_has H p yo_refKind q c t e)) -> d = e"
			(wits `((o1 xSetS) (v1 ,(tset object)) (w1 ,(tset '(7 q c t . e))))
				(cdr (assq 'd (meet object '(7 q c t . e)
					(to
						`(mEqTrd (opsSym ,(at 3 2))
							(Lmpd (iand
									(mpbird (Lsyl lzPlaceEq (iand ,(at 3 1) ,(at 3 2))) ,(fst (snd (snd (up 3)))))
									(mpbird (Lsyl lzPlaceEq (iand (mEqTrd ,(at 3 1) ,(fst (snd (up 3)))) ,(at 3 3))) ,(snd (snd (snd (up 3))))))
								(Lsyl (!! lzStoreAt o1 v1 w1) ,(fst (up 3)))))
						`(opsSym ,(at 3 3))))))))
		(theorem F lzLoadC ((M N A K X class)) #"M = N -> (mem_raw_loadRel M A K X <-> mem_raw_loadRel N A K X)" (proof (by congr)))
		(theorem F pub lz_wordOnce ((H X W V class)) #"lz_storeOnce H /\ (lz_word H X W /\ lz_word H X V) -> W = V"
			(uses '(o r b s d) (fst 'anr)
				(uses '(p q c t e) (snd (snd 'anl))
					(let ((l (snd 'anl)) (m 'anr))
						`(Lsyl skvLoadOnly (iand ,(snd m)
							(mpbid (Lsyl lzLoadC (Lsyl lzHasOnce (iand ,(fst (up 2)) (iand
									,(cdr (assq 'o (meet '(1 . o) '(1 . p) (to `(opsSym ,(fst (fst l))) `(opsSym ,(fst (fst m)))))))
									(iand ,(snd (fst l)) ,(snd (fst m)))))))
								,(snd l))))))))

		(def F lz_aPair ((V class) (dummy a c set)) wff #"E. a E. c V = lm_pair a c")
		(def F lz_aTyped ((V class) (dummy a c set)) wff #"E. a E. c V = lp_typed a c")
		(def F lz_kind ((Y H X V W class) (dummy s n b r g set)) wff
			(flat #"lz_small Y V W \/ (lz_aPair V /\ W = lz_isPair) \/ (lz_aTyped V /\ W = lz_isTyped) \/
				E. s E. n ((V = lp_bytes s /\ (paLT n u8000000 /\ lz_octets H X s n)) /\ W = lz_isBytes n) \/
				E. n E. b E. r E. g (V = lm_clo n b r g /\ lz_ofCount n W) \/ lz_wide H X V W"))
		(theorem F lzSmallC ((Y Z V U W T class)) #"Y = Z /\ (V = U /\ W = T) -> (lz_small Y V W <-> lz_small Z U T)" (proof (by congr)))
		# the word found in the row, with what it says
		(def F local lzSaidSmall ((Y H X V class) (dummy w set)) wff #"E. w (lz_word H X w /\ lz_small Y V w)")
		(def F local lzSaidBytes ((H X V class) (dummy s n set)) wff
			#"E. s E. n ((V = lp_bytes s /\ (paLT n u8000000 /\ lz_octets H X s n)) /\ lz_word H X (lz_isBytes n))")
		(def F local lzSaidClosure ((H X V class) (dummy n b r g set)) wff #"E. n E. b E. r E. g (V = lm_clo n b r g /\ lz_takes H X n)")
		(def F local lzSaidWide ((H X V class) (dummy w set)) wff "E. w lz_wide H X V w")
		(define (in-object d) (str "(X = yo_ofObj o /\\ yo_has H o yo_refKind r b s " d ")"))
		(theorem F lzObjectC ((H X W class) (o r b s d e set)) (str "d = e -> (" (in-object "d") #" /\ mem_raw_loadRel d mz u8 W <-> " (in-object "e") #" /\ mem_raw_loadRel e mz u8 W)") (proof (by congr)))
		(theorem F lzOctetsWord1 ((H X W class) (d set) (bound o r b s e set))
			(str "mem_raw_loadRel d mz u8 W -> (E. o E. r E. b E. s " (in-object "d") ") -> E. o E. r E. b E. s E. e (" (in-object "e") #" /\ mem_raw_loadRel e mz u8 W)")
			(im-ex '(o r b s) (put-as 'e 'xSetS `(mpbird (Lsyl lzObjectC anr) (iand anlr ,(up 2))))))
		(theorem F lzOctetsWord ((H X W class) (d set)) #"lz_hasOctets H X d /\ mem_raw_loadRel d mz u8 W -> lz_word H X W" (named '(Lmpd anl (Lsyl (!! lzOctetsWord1 q1 q2 q3 q4 q5) anr))))
		(theorem F lzWideWord ((H X V W class)) #"lz_wide H X V W -> lz_word H X W"
			(foldr (λ (x p) `(!! eex ,x ,p)) '(Lsyl lzOctetsWord (Lsyl anl anl)) '(n m b p d)))
		(theorem F lzWideAt ((H X V W U class)) #"W = U -> (lz_wide H X V W <-> lz_wide H X V U)" (proof (by congr)))
		(def F local lzSaid ((Y H X V class)) wff
			(flat #"lzSaidSmall Y H X V \/ (lz_aPair V /\ lz_word H X lz_isPair) \/ (lz_aTyped V /\ lz_word H X lz_isTyped) \/
				lzSaidBytes H X V \/ lzSaidClosure H X V \/ lzSaidWide H X V"))
		(theorem F lzSaidRow ((Y C H I class) (x v set)) #"lz_valueRow Y C H I (lz_mValue x v) -> lzSaid Y H x v"
			'(:steps (by decide lz_word lz_takes lz_slot lz_octets lz_small lz_wide lz_code ll_within (same lzWordC lzOctetsC lzSmallC lzWideC lzTakesC lzBytesC))))
		(theorem F lzSmallAt ((Y V W U class)) #"W = U -> (lz_small Y V W <-> lz_small Y V U)" (proof (by congr)))
		(theorem F lzCountC ((Q W U class)) #"W = U -> (lz_ofCount Q W <-> lz_ofCount Q U)" (proof (by congr)))
		(theorem F lzSaidKind ((Y H X V W class)) #"(lz_storeOnce H /\ lz_word H X W) /\ lzSaid Y H X V -> lz_kind Y H X V W"
			(let* ((is (λ (other) `(Lsyl lz_wordOnce (iand (Lsyl anl anl) (iand (Lsyl anr anl) ,other)))))
					(same `(anim2d (exp ,(is 'anr))))
					(E (λ (names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))))
				`(imp (orimd (orimd (orimd (orimd (orimd
					(Lcom12 (!! eex w (Lcom12 (exp (mpbird (Lsyl lzSmallAt ,(is (fst 'anr))) ,(snd 'anr))))))
					,same) ,same) ,(E '(s n) same)) ,(E '(n b r g) `(anim2d (Lcom12 (!! eex w (Lcom12 (exp (mpbird (Lsyl lzCountC ,(is (fst 'anr))) ,(snd 'anr)))))))))
					(Lcom12 (!! eex w (Lcom12 (exp (mpbird (Lsyl lzWideAt ,(is '(Lsyl lzWideWord anr))) anr)))))))))
		(theorem F pub lz_repKind ((Y C H W class) (x v set)) #"lz_storeOnce H /\ (lz_rep Y C H x v /\ lz_word H x W) -> lz_kind Y H x v W"
			`(Lsyl lzSaidKind (iand (iand anl ,(snd 'anr)) (Lsyl lzSaidRow (Lsyl lz_repOpen ,(fst 'anr))))))
		(theorem F lzWordAt ((H X W V class)) #"W = V -> (lz_word H X W <-> lz_word H X V)" (proof (by congr)))
		(theorem F pub lz_wordNat ((H X W class)) #"lz_word H X W -> pNat W"
			(foldr (λ (x p) `(!! eex ,x ,p)) (fst (snd (fst (snd 'anr)))) '(o r b s d)))
		(theorem F lzWordSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(theorem F lzWordEx ((H X W class) (bound w set)) #"lz_word H X W -> E. w lz_word H X w"
			`(!! opsUse q (Lsyl lzWordSet lz_wordNat) ,(put-as 'w 'xSetS '(mpbird (Lsyl lzWordAt (mEqTrd anr anlr)) (Lsyl anl anl)))))
		(theorem F pub lz_hasWord ((Y C H class) (x v set) (bound w set)) #"lz_rep Y C H x v -> E. w lz_word H x w"
			(let ((ex-word (λ (p) `(Lsyl (!! lzWordEx w) ,p))) (E (λ (names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names))))
				`(Lsyl (eori (eori (eori (eori (eori (!! eximi w anl) ,(ex-word 'anr)) ,(ex-word 'anr)) ,(E '(s n) (ex-word 'anr))) ,(E '(n b r g) '(Lsyl (!! eximi w anl) anr))) (!! eximi w lzWideWord))
					(Lsyl lzSaidRow lz_repOpen))))
		))
