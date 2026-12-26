# The runtime's reads and writes of digits
(define-library (frontend lisp lower proof digitops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 run-let)
		(only (frontend lisp lower proof lets) after lit put-val seen shl sum)
		(prefix (only (frontend lisp lower proof ops) F) frontend/lisp/lower/proof/ops:)
		(prefix (only (frontend lisp lower proof cuts) F) frontend/lisp/lower/proof/cuts:)
		(prefix (only (frontend lisp lower proof digitsof) F) frontend/lisp/lower/proof/digitsof:))
	(export F to-place next-digit read-digit write-digit)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitops"))
		(import-unit F frontend/lisp/lower/proof/digitsof:F)
		(import-unit F frontend/lisp/lower/proof/cuts:F)
		(import-unit F frontend/lisp/lower/proof/ops:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define nat0 (nat 0))
		(define object-set `(La1i (ax_mp ,V lzObjectSet)))

		# -- Reads

		(define has-text "E. o E. r E. b E. s (X = yo_ofObj o /\\ yo_has H o yo_refKind r b s D)")
		(def F lz_hasOctets ((H X D class) (dummy o r b s set)) wff has-text)
		(theorem F lzHasOctetsE ((H X D class) (bound o r b s set)) (str "lz_hasOctets H X D -> " has-text) 'Lid)
		(theorem F lzHasOctetsI ((H X D class) (bound o r b s set)) (str has-text " -> lz_hasOctets H X D") 'Lid)
		(theorem F lzHasOctetsKeep ((H G X class) (d set) (bound o r b s v set)) #"lz_hasOctets H X d /\ lz_grows H G -> lz_hasOctets G X d"
			`(Lsyl (!! lzHasOctetsI o r b s) ,(map-ex '(o r b s) '(Lsyl (!! lzHasOctetsE o r b s) anl)
				`(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (Lsyl (!! lzHasKeep o v) ,(pth (up 1) 'anr)))))))
		(theorem F pub lz_hasOctetsKeep ((H G X class) (d set)) #"lz_hasOctets H X d /\ lz_grows H G -> lz_hasOctets G X d" (named '(!! lzHasOctetsKeep q1 q2 q3 q4 q5)))
		(define read-text
			(str #"((xSet H /\ xSet M) /\ lz_storeOnce H) /\ ((skv_is G A (pr yo_any X) /\ skv_is G B (pr (yb_bv u40) (lz_digitPlace I))) /\ (lz_hasOctets H X d /\ lz_digitAt d I V)) -> "
				"skv_op P (yo_readOctets u8 A B) H M G (pr (yb_bv u40) V) H M"))
		(theorem F lzOpDigit ((P H M G A B X I V class) (d set) (bound o r b s set) (hA #"xSet A") (hB #"xSet B")) read-text
			(uses '(o r b s) `(Lsyl (!! lzHasOctetsE o r b s) ,(pth 'anr 'anr 'anl))
				(let ((digit (pth (up 1) 'anr 'anr 'anr)))
					`(Lsyl (skv_opReadOctets hA hB ,(num 8) ,(num 64) lzEightWide)
						(iand ,(pth (up 1) 'anl 'anl)
							(iand
								(iand
									(iand (mpbid (Lsyl lzAtObject ,(fst 'anr)) ,(pth (up 1) 'anr 'anl 'anl)) (Lsyl lzObjectOf (iand ,(pth (up 1) 'anl 'anr) ,(snd 'anr))))
									(iand ,(pth (up 1) 'anr 'anl 'anr) (Lsyl anr ,digit)))
								(iand (Lsyl abpD_natSet (Lsyl lz_digitPlaceNat (Lsyl ,(pth 'anl 'anl) ,digit))) (Lsyl abpD_natSet (Lsyl ,(pth 'anl 'anr 'anl) ,digit)))))))))
		(theorem F pub lz_opDigit ((P H M G A B X I V class) (d set) (hA #"xSet A") (hB #"xSet B")) read-text (named '(!! lzOpDigit q1 q2 q3 q4 hA hB)))

		# -- The object that is made

		(define none "(seq_rep (yo_ofObj mz) mz)")
		(define none-set `(ax_mp (iani ,(bkM-nat 0) (xSetP ,(num 1) ,(num 0))) skv_repSet))
		(define sized (str "E. q (skv_obj G o mz q " none #" D /\ bytes_seq D q)"))
		(def F lz_onlyOctets ((G D class) (o set) (dummy q set)) wff sized)
		(theorem F lzOnlyE ((G D class) (o set) (bound q set)) (str "lz_onlyOctets G D o -> " sized) 'Lid)
		(theorem F lzOnlyI ((G D class) (o set) (bound q set)) (str sized " -> lz_onlyOctets G D o") 'Lid)
		(define store #"((lz_storeOnce H /\ lz_storeOk H) /\ (lz_newIn H G o /\ pNat o))")
		(def F lz_counting ((H G N D class) (o set)) wff (str store #" /\ (lz_onlyOctets G D o /\ lz_roomFor D N)"))
		(theorem F lzCountingC ((H G I N D class) (o set)) #"G = I -> (lz_counting H G N D o <-> lz_counting H I N D o)" (proof (by congr)))

		(theorem F lzOnlyC ((J D Q class) (o q set)) (str "q = Q -> ((skv_obj J o mz q " none #" D /\ bytes_seq D q) <-> (skv_obj J o mz Q " none #" D /\ bytes_seq D Q))") (proof (by congr)))
		(theorem F lzOnlyAt ((J D Q class) (o set) (bound q set)) (str "pNat Q /\\ (skv_obj J o mz Q " none #" D /\ bytes_seq D Q) -> lz_onlyOctets J D o")
			`(!! opsUseNat q anl (Lsyl (!! lzOnlyI q) ,(ex '(q) `(mpbird (Lsyl lzOnlyC anrr) (Lsyl anr anl))))))
		(define made-text #"((lz_storeOnce H /\ lz_storeOk H) /\ yo_makes H mz Q o J) /\ ((pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N)) -> lz_counting H J N (seq_rep mz Q) o")
		(theorem F pub lz_countingMade ((H J N Q class) (o set)) made-text
			(let ((nat-q (pth 'anr 'anl 'anl)) (makes (pth 'anl 'anr)) (some '(mtd (Lsyl lz_roomSome anr) (exp (Lsyl anr anr)))))
				(named `(iand (iand ,(pth 'anl 'anl) (Lsyl lz_newMade (iand ,makes ,some)))
					(iand
						(Lsyl (!! lzOnlyAt q) (iand ,nat-q (iand (Lsyl skv_made (iand ,makes (iand ,some (iand ,nat0 ,nat-q)))) (Lsyl lzRepOctets ,nat-q))))
						(Lsyl lz_digitsNew anr))))))
		(theorem F lzCountingStore ((H G N D class) (o set) (bound q set)) #"lz_counting H G N D o -> (lz_storeOnce G /\ lz_storeOk G) /\ lz_grows H G"
			(uses '(q) `(Lsyl (!! lzOnlyE q) ,(pth 'anr 'anl))
				`(iand (Lsyl lz_newStore (iand (Lsyl anl anl) (iand ,(fst 'anr) (Lsyl lzZeroSlots ,(snd 'anr))))) (Lsyl lzGrowsNew ,(pth (up 1) 'anl 'anr 'anl)))))
		(theorem F pub lz_countingStore ((H G N D class) (o set)) #"lz_counting H G N D o -> (lz_storeOnce G /\ lz_storeOk G) /\ lz_grows H G" (named '(!! lzCountingStore q)))
		(theorem F pub lz_countingLess ((H G N M D class) (o set)) #"lz_counting H G N D o /\ (pNat M /\ ~ paLT N M) -> lz_counting H G M D o"
			(named `(iand ,(fst 'anl) (iand ,(pth 'anl 'anr 'anl) (Lsyl lz_roomLess (iand ,(pth 'anl 'anr 'anr) anr))))))
		(theorem F lzHasOctetsC ((G D R Q S class) (o p r b s set)) (str #"(p = o /\ r = R) /\ (b = Q /\ s = S) -> "
				#"((yo_ofObj o = yo_ofObj p /\ yo_has G p yo_refKind r b s D) <-> (yo_ofObj o = yo_ofObj o /\ yo_has G o yo_refKind R Q S D))") (proof (by congr)))
		(theorem F lzOwnOctets ((G D class) (o q set) (bound p r b s set)) (str "yo_has G o yo_refKind mz q " none " D -> lz_hasOctets G (yo_ofObj o) D")
			`(Lsyl (!! lzHasOctetsI p r b s) ,(put-as 'p V (put-as 'r (num 0) (put-as 'b V (put-as 's none-set
				`(mpbird (Lsyl lzHasOctetsC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (iand ,refl ,(up 4)))))))))
		(theorem F lzCountingOctets ((H G N D class) (o set) (bound q p r b s set)) "lz_counting H G N D o -> lz_hasOctets G (yo_ofObj o) D"
			(uses '(q) `(Lsyl (!! lzOnlyE q) ,(pth 'anr 'anl)) `(Lsyl (!! lzOwnOctets p r b s) (Lsyl skv_val (Lsyl anr ,(fst 'anr))))))
		(theorem F pub lz_countingOctets ((H G N D class) (o set)) "lz_counting H G N D o -> lz_hasOctets G (yo_ofObj o) D" (named '(!! lzCountingOctets q1 q2 q3 q4 q5)))

		# -- Its stores

		(define made (str "(yb_set J o (yo_object yo_refKind mz q " none " e))"))
		(theorem F lzCountOpC ((P O J M G H I class)) #"H = I -> (skv_op P O J M G mz H M <-> skv_op P O J M G mz I M)" (proof (by congr)))
		(theorem F lzCountStore ((P O J M G H N class) (o e q set) (bound i p set))
			(str #"((((lz_storeOnce H /\ lz_storeOk H) /\ (lz_newIn H J o /\ pNat o)) /\ xSet J) /\ (skv_op P O J M G mz " made #" M /\ (bytes_seq e q /\ lz_roomFor e N))) -> "
				#"E. i (skv_op P O J M G mz i M /\ lz_counting H i N e o)")
			(map-ex '(i) `(Lsyl skvSetSet (iand ,(snd 'anl) (iand (La1i ,V) ,object-set)))
				`(iand (mpbird (Lsyl lzCountOpC anr) ,(pth (up 1) 'anr 'anl))
					(mpbird (Lsyl lzCountingC anr) (iand
						(iand ,(pth (up 1) 'anl 'anl 'anl) (iand (Lsyl lz_newSet ,(pth (up 1) 'anl 'anl 'anr 'anl)) ,(pth (up 1) 'anl 'anl 'anr 'anr)))
						(iand
							(Lsyl (!! lzOnlyAt p) (iand (Lsyl bytes_nat ,(pth (up 1) 'anr 'anr 'anl)) (iand
								(iand (iand (La1i ,V) (iand (La1i (iani ,(num 0) ,V)) (La1i (iani ,none-set ,V)))) (Lsyl skv_here (iand (La1i ,V) ,object-set)))
								,(pth (up 1) 'anr 'anr 'anl))))
							,(pth (up 1) 'anr 'anr 'anr)))))))

		(define names #"((skv_is G A (pr yo_any (yo_ofObj o)) /\ skv_is G B (pr (yb_bv u40) ")
		(define (goes facts) (str #") -> E. e E. i (skv_op P (yo_writeOctets u8 A B C) J M G mz i M /\ (lz_counting H i N e o /\ " facts "))"))
		(define sets #"((lz_counting H J N d o /\ (xSet J /\ xSet M)) /\ ")
		(define counting (pth 'anl 'anl 'anl))
		(define room (pth counting 'anr 'anr))
		# the write to the place with the set AT-SET of the word with the set W-SET: it FITS, then PUT says of the octets that there is room and
		# more, and SEQ that they are as many
		(define (write at-set w-set fits put seq)
			(uses '(q) `(Lsyl (!! lzOnlyE q) ,(pth counting 'anr 'anl))
				(map-ex '(e) `(Lsyl ,fits anl)
					(note `(Lsyl ,put (iand ,(up 2) anr))
						(map-ex '(i)
							`(Lsyl (!! lzCountStore i p) (iand
								(iand (Lsyl ,(pth counting 'anl) ,(up 3)) (Lsyl ,(pth 'anl 'anl 'anr 'anl) ,(up 3)))
								(iand
									(Lsyl (skv_opWriteOctets hA hB hC ,(num 8) ,(num 64) lzEight8)
										(iand (Lsyl ,(pth 'anl 'anl 'anr) ,(up 3)) (iand
											(iand (iand (Lsyl ,(pth 'anr 'anl 'anl) ,(up 3)) ,(fst (at 3 1))) (iand (iand (Lsyl ,(pth 'anr 'anl 'anr) ,(up 3)) (Lsyl ,(snd 'anr) ,(up 3))) ,(at 3 2)))
											(iand (iand (Lsyl ,at-set ,(up 3)) (Lsyl abpD_natSet (Lsyl ,w-set ,(up 3)))) (La1i ,V)))))
									(iand (Lsyl ,seq (iand (iand ,(up 3) ,(at 3 2)) ,(snd (at 3 1)))) ,(fst 'anr)))))
							`(iand ,(fst 'anr) (iand ,(snd 'anr) ,(snd (at 2 1)))))))))

		(define digit-text
			(str sets #"((pNat I /\ paLT I N) /\ (pNat X /\ paLT X lz_base))) /\ (" names #"(lz_digitPlace I))) /\ skv_is G C (pr (yb_bv u40) X))"
				(goes #"(lz_digitAt e I X /\ lz_digitsBut d e I)")))
		(theorem F lzCountingDigit ((P H J M G A B C N I X class) (d o set) (bound e i q p set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) digit-text
			(let ((given `(iand (iand ,room ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr))))
				(write `(Lsyl abpD_natSet (Lsyl lz_digitPlaceNat ,(pth 'anl 'anr 'anl 'anl))) (pth 'anl 'anr 'anr 'anl)
					`(Lsyl (!! lz_digitFits e ,V) ,given)
					`(Lsyl lz_digitPut (iand (Lsyl ,given anl) anr))
					`(Lsyl lz_digitSeq (iand (iand (Lsyl ,(fst given) ,(fst 'anl)) ,(snd 'anl)) anr)))))
		(theorem F pub lz_countingDigit ((P H J M G A B C N I X class) (d o set) (bound e i set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) digit-text
			(named '(!! lzCountingDigit e i q p hA hB hC)))

		(theorem F lzHeadSame ((D W E N class) (bound j d set)) "mem_raw_storeRel D mz u8 W E -> lz_digitsSame D E N"
			'(Lsyl (!! lzSameI j d) (!! iald j (!! iald d (exp (Lsyl lz_headDigit (iand anl (Lsyl anr anr))))))))
		(theorem F lzHeadDone ((D N W E class) (bound j d set))
			#"lz_roomFor D N /\ mem_raw_storeRel D mz u8 W E -> lz_roomFor E N /\ (mem_raw_loadRel E mz u8 W /\ lz_digitsSame D E N)"
			`(iand (Lsyl anl lz_headPut) (iand (Lsyl anr lz_headPut) (Lsyl (!! lzHeadSame j d) anr))))
		(define word-text
			(str sets #"(pNat W /\ paLT W word_mod64)) /\ (" names #"mz)) /\ skv_is G C (pr (yb_bv u40) W))" (goes #"(mem_raw_loadRel e mz u8 W /\ lz_digitsSame d e N)")))
		(theorem F lzCountingWord ((P H J M G A B C N W class) (d o set) (bound e i q p j k set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) word-text
			(write `(La1i ,(num 0)) (pth 'anl 'anr 'anl)
				`(Lsyl (!! lz_headFits e ,V) (iand ,room ,(pth 'anl 'anr)))
				`(Lsyl (!! lzHeadDone j k) (iand (Lsyl ,room anl) anr))
				`(Lsyl lz_headSeq (iand (iand (Lsyl ,room ,(fst 'anl)) ,(snd 'anl)) anr))))
		(theorem F pub lz_countingWord ((P H J M G A B C N W class) (d o set) (bound e i set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) word-text
			(named '(!! lzCountingWord e i q p j k hA hB hC)))

		# -- Steps with digits, as those of `lets.scm`: facts are procedures from the depth of the context. NAT and LOW say that the number
		# of the digit is one, below 2^27

		(theorem F lzPlaceNumber ((I class)) "pNat I -> pAdd I u1 = ms I" (proof (by lia)))
		(theorem F lzPlaceTimes ((I class)) "pNat I -> pMul (ms I) u8 = lz_digitPlace I" (named `(Dmulcom pSuccNat ,(nat 8))))
		(theorem F lzPlaceLow1 ((I class)) #"pNat I /\ paLT I u8000000 -> paLT (pMul u8 (ms I)) word_mod64" (proof (by lia :cert ((0 8)))))
		(theorem F lzPlaceLowDigit ((I class)) #"pNat I /\ paLT I u8000000 -> paLT (lz_digitPlace I) word_mod64" (named 'lzPlaceLow1))
		(theorem F lzPlaceLowNext ((I class)) #"pNat I /\ paLT I u8000000 -> paLT (ms I) word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzPlaceNext2 ((I J class)) #"pNat I /\ J = ms I -> pNat J /\ pAdd I u1 = J"
			`(iand (mpbird (Lsyl bNatCong anr) (Lsyl pSuccNat anl)) (mEqTrd (Lsyl lzPlaceNumber anl) (opsSym anr))))
		(theorem F lzPlaceLowNext2 ((I J class)) #"(pNat I /\ paLT I u8000000) /\ J = ms I -> paLT J word_mod64" `(mpbird (Lsyl word_ltCongL anr) (Lsyl lzPlaceLowNext anl)))
		# the sum with 1 is J, by IS
		(define (next-digit nat low is)
			(let ((next (λ (d) `(Lsyl lzPlaceNext2 (iand ,(nat d) ,(is d))))) (below (λ (d) `(Lsyl lzPlaceLowNext2 (iand (iand ,(nat d) ,(low d)) ,(is d))))))
				(sum 64 nat (lit 1) (λ (d) (fst (next d))) below
					(λ (d) `(mpbird (Lsyl skxRemC ,(snd (next d))) (Lsyl skxRemSelf (iand ,(fst (next d)) ,(below d))))))))
		# the 2 lets of the place of digit I
		(define (to-place nat low)
			(λ (k d env go)
				((next-digit nat low (λ (d) refl)) k d env
					(λ (env)
						((shl (λ (d) `(Lsyl pSuccNat ,(nat d))) (λ (d) `(Lsyl lz_digitPlaceNat ,(nat d))) (λ (d) `(Lsyl lzPlaceLowDigit (iand ,(nat d) ,(low d))))
								(λ (d) `(Lsyl lzPlaceTimes ,(nat d))))
							(after 1 k) d env go)))))
		# the read of the digit that IS says, in the octets that HAS says; ONCE is of the store
		(define (read-digit once has is)
			(λ (k d env go)
				(let ((o (caddr k)))
					(run-let k BV64
						`(Lsyl (lz_opDigit ,(num (caddr o)) ,(num (cadddr o)))
							(iand (iand ,(at d 1) ,(once d)) (iand (iand ,((seen env (caddr o)) d) ,((seen env (cadddr o)) d)) (iand ,(has d) ,(is d)))))
						(go (put-val (cadr k) 64 (λ (d) `(Lsyl ,(pth 'anl 'anr 'anl) ,(is d))) env))))))
		# what the write K gives by COUNTING, that the digit is one of the object by IN, and that the word is one by WORD, as in lz_countingDigit
		(define (write-digit e i k d env counting in word)
			(let ((o (cdr (cadr k))))
				`(Lsyl (!! lz_countingDigit ,e ,i ,(num (cadr o)) ,(num (caddr o)) ,(num (cadddr o)))
					(iand (iand (iand ,(counting d) ,(at d 1)) (iand ,(in d) ,(word d)))
						(iand (iand ,((seen env (cadr o)) d) ,((seen env (caddr o)) d)) ,((seen env (cadddr o)) d))))))
))
