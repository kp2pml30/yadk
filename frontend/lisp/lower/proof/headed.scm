# An object that is made has the head 0, which a loop may read as the digit under place 0
(define-library (frontend lisp lower proof headed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 run-let)
		(only (frontend lisp lower proof lets) put-val seen)
		(prefix (only (frontend lisp lower proof digitnew) F) frontend/lisp/lower/proof/digitnew:))
	(export F read-under write-headed)
	(begin
		(define F (unit "frontend/lisp/lower/proof/headed"))
		(import-unit F frontend/lisp/lower/proof/digitnew:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (load d w) (str "mem_raw_loadRel " d " mz u8 " w))

		# -- The digit under a place

		(define under-text #"N = mz /\ C = mz \/ E. k (N = ms k /\ lz_digitAt D k C)")
		(def F lz_under ((D N C class) (dummy k set)) wff under-text)
		(theorem F lhdUnderE ((D N C class) (bound k set)) (str "lz_under D N C -> " under-text) 'Lid)
		(theorem F lhdUnderI ((D N C class) (bound k set)) (str under-text " -> lz_under D N C") 'Lid)
		(theorem F lhdPlace1 ((N K class)) "N = ms K -> pMul u8 N = pMul u8 (ms K)" 'Tmuleq2)
		(theorem F lhdPlace ((N K class)) "N = ms K -> pMul u8 N = lz_digitPlace K" 'lhdPlace1)
		(theorem F lhdLoadC ((D P Q X Z class)) #"P = Q /\ X = Z -> (mem_raw_loadRel D P u8 X <-> mem_raw_loadRel D Q u8 Z)" (proof (by congr)))
		(theorem F lhdDigit ((D N C class) (bound k set)) #"lz_under D N C -> pNat C /\ paLT C lz_base"
			(split-ex '(!! lhdUnderE k)
				`(iand (mpbird (Lsyl bNatCong ,(snd 'anr)) ,(nat 0)) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) (La1i ,(bkM-lt 0 (expt 2 32)))))
				'(k) (pth 'anr 'anr 'anl 'anr)))
		(theorem F pub lz_underDigit ((D N C class)) #"lz_under D N C -> pNat C /\ paLT C lz_base" (named '(!! lhdDigit q1)))
		(theorem F lhdLoad ((D N C class) (bound k set)) (str "lz_under D N C /\\ " (load "D" "mz") " -> mem_raw_loadRel D (pMul u8 N) u8 C")
			(split-ex '(Lsyl (!! lhdUnderE k) anl)
				`(mpbird (Lsyl lhdLoadC (iand (mEqTrd (Lsyl Tmuleq2 ,(fst 'anr)) (Dmul02 ,(nat 8))) ,(snd 'anr))) ,(snd (up 1)))
				'(k) `(mpbird (Lsyl lhdLoadC (iand (Lsyl lhdPlace ,(fst 'anr)) ,refl)) (Lsyl anr ,(snd 'anr)))))
		(theorem F lhdOneNot ((N class)) #"pNat N /\ ~ N = mz -> ~ paLT N (ms mz)" '(mtd anr (exp (sylc ordLtOne (Lsyl anl anl) anr))))
		(theorem F lhdOneLe ((N class)) #"pNat N /\ ~ paLT N (ms mz) -> word_le (ms mz) N" (proof (by lia :cert ((0 1)))))
		(theorem F lhdOne ((N class)) #"pNat N /\ ~ N = mz -> word_le (ms mz) N" '(Lsyl lhdOneLe (iand anl lhdOneNot)))
		(theorem F lhdNext ((K N class)) #"pNat K /\ pAdd (ms mz) K = N -> N = ms K" (proof (by lia :cert ((0 -1)))))
		(theorem F lhdIn ((K N M class)) #"((pNat K /\ pNat M) /\ N = ms K) /\ ~ paLT M N -> paLT K M" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lhdUnderC ((D N C B class)) "C = B -> (lz_under D N C <-> lz_under D N B)" (proof (by congr)))
		(theorem F lhdSome ((D M R N class) (bound c e k j set)) #"lz_digits D M R /\ (pNat N /\ ~ paLT M N) -> E. c lz_under D N c"
			`(casesd
				(exp ,(put-as 'c (num 0) `(Lsyl (!! lhdUnderI k) (orld (iand ,(snd (up 1)) anr)))))
				(exp ,(uses '(k) `(Lsyl (!! lzLeE k) (Lsyl lhdOne (iand ,(pth 'anl 'anr 'anl) anr)))
					(let*
						((nat-k `(Lsyl indNatCv ,(fst 'anr))) (is `(Lsyl lhdNext (iand ,nat-k ,(snd 'anr)))) (given (λ path (apply pth (cons (up 2) path)))))
						(uses '(e) `(Lsyl (!! lz_digitsRead e) (iand ,(given 'anl) (iand ,nat-k
								(Lsyl lhdIn (iand (iand (iand ,nat-k (Lsyl anl (Lsyl lz_digitsNat ,(given 'anl)))) ,is) ,(given 'anr 'anr))))))
							(put-as 'c V `(mpbird (Lsyl lhdUnderC anr) (Lsyl (Lsyl (!! lhdUnderI k) (orrd (Lsyl (!! iex k) (iand (Lsyl ,is anl) anr)))) anl)))))))))
		(theorem F pub lz_underSome ((D M R N class) (bound c set)) #"lz_digits D M R /\ (pNat N /\ ~ paLT M N) -> E. c lz_under D N c" (named '(!! lhdSome c q1 q2 q3)))

		(define read-text
			(str #"((xSet H /\ xSet M) /\ lz_storeOnce H) /\ ((skv_is G A (pr yo_any X) /\ skv_is G B (pr (yb_bv u40) (pMul u8 N))) /\ (lz_hasOctets H X d /\ ("
				(load "d" "mz") #" /\ lz_under d N C))) -> skv_op P (yo_readOctets u8 A B) H M G (pr (yb_bv u40) C) H M"))
		(theorem F lhdPlaceSet ((D N C class) (bound k set)) "lz_under D N C -> xSet (pMul u8 N)"
			`(Lsyl abpD_natSet (sylc pMulNat ,(nat 8) ,(split-ex '(!! lhdUnderE k) `(mpbird (Lsyl bNatCong ,(fst 'anr)) ,(nat 0))
				'(k) `(mpbird (Lsyl bNatCong ,(fst 'anr)) (Lsyl pSuccNat ,(pth 'anr 'anr 'anl 'anl)))))))
		(theorem F lhdRead ((P H M G A B X N C class) (d set) (bound o r b s k set) (hA #"xSet A") (hB #"xSet B")) read-text
			(uses '(o r b s) `(Lsyl (!! lzHasOctetsE o r b s) ,(pth 'anr 'anr 'anl))
				(let ((under (pth (up 1) 'anr 'anr 'anr)))
					`(Lsyl (skv_opReadOctets hA hB ,(num 8) ,(num 64) lzEightWide)
						(iand ,(pth (up 1) 'anl 'anl) (iand
							(iand
								(iand (mpbid (Lsyl lzAtObject ,(fst 'anr)) ,(pth (up 1) 'anr 'anl 'anl)) (Lsyl lzObjectOf (iand ,(pth (up 1) 'anl 'anr) ,(snd 'anr))))
								(iand ,(pth (up 1) 'anr 'anl 'anr) (Lsyl (!! lhdLoad k) (iand ,(snd under) ,(fst under)))))
							(iand (Lsyl (!! lhdPlaceSet k) ,(snd under)) (Lsyl abpD_natSet (Lsyl anl (Lsyl lz_underDigit ,(snd under)))))))))))
		(theorem F pub lz_opUnder ((P H M G A B X N C class) (d set) (hA #"xSet A") (hB #"xSet B")) read-text (named '(!! lhdRead q1 q2 q3 q4 q5 hA hB)))

		# -- A new object

		(define new-text (str #"E. d ((lz_madeAt H G N d X /\ lz_digits d N mz) /\ " (load "d" "mz") ")"))
		(def F lz_newHeaded ((H G N X class) (dummy d set)) wff new-text)
		(theorem F lhdNewE ((H G N X class) (bound d set)) (str "lz_newHeaded H G N X -> " new-text) 'Lid)
		(theorem F lhdNewI ((H G N X class) (bound d set)) (str new-text " -> lz_newHeaded H G N X") 'Lid)
		(theorem F lhdNewC ((H G N X D class) (d set))
			(str #"d = D -> ((lz_madeAt H G N d X /\ lz_digits d N mz) /\ " (load "d" "mz") #" <-> (lz_madeAt H G N D X /\ lz_digits D N mz) /\ " (load "D" "mz") ")") (proof (by congr)))
		(theorem F lhdRoom1 ((Q N class)) #"(pNat Q /\ pNat N) /\ ~ paLT Q (pMul u8 (ms N)) -> ~ paLT Q (pAdd mz u8)" (proof (by lia :cert ((0 1)))))
		(theorem F lhdRoom ((Q N class)) #"(pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N) -> ~ paLT Q (pAdd mz u8)" 'lhdRoom1)
		(theorem F lhdNew ((H G N W class) (o set) (bound d p set)) #"((lz_storeOnce H /\ lz_storeOk H) /\ yo_makes H mz W o G) /\ (pNat N /\ W = lz_room N) -> lz_newHeaded H G N (yo_ofObj o)"
			(let*
				((nat-n (pth 'anr 'anl)) (is (pth 'anr 'anr)) (nat-w `(mpbird (Lsyl bNatCong ,is) (Lsyl lnwRoomNat ,nat-n)))
					(sized `(iand (iand ,nat-w ,nat-n) (mpbird (noteqd (Lsyl word_ltCongL ,is)) (Lsyl ordIrrefl (Lsyl lnwRoomNat ,nat-n))))))
				`(!! opsUse d (Lsyl skv_repSet (iand ,nat-w (La1i ,(num 0))))
					(Lsyl (!! lhdNewI d) (Lsyl (!! iex d) (mpbird (Lsyl lhdNewC anr)
						(Lsyl (iand (iand (Lsyl (!! lnwObj p) (Lsyl lz_countingMade (iand anl ,sized))) (Lsyl lz_digitsZeros ,sized))
							(Lsyl lzZerosLoad (iand (iand ,(nat 0) ,nat-w) (Lsyl lhdRoom ,sized)))) anl)))))))
		(theorem F pub lz_newHeadedMade ((H G N W class) (o set))
			#"((lz_storeOnce H /\ lz_storeOk H) /\ yo_makes H mz W o G) /\ (pNat N /\ W = lz_room N) -> lz_newHeaded H G N (yo_ofObj o)" (named '(!! lhdNew q1 q2)))

		# -- The store of a digit

		(define write-text
			(str #"((lz_counting H J N d o /\ (xSet J /\ xSet M)) /\ (((pNat I /\ paLT I N) /\ (pNat X /\ paLT X lz_base)) /\ " (load "d" "W")
				#")) /\ ((skv_is G A (pr yo_any (yo_ofObj o)) /\ skv_is G B (pr (yb_bv u40) (lz_digitPlace I))) /\ skv_is G C (pr (yb_bv u40) X)) -> "
				#"E. e E. i (skv_op P (yo_writeOctets u8 A B C) J M G mz i M /\ (lz_counting H i N e o /\ ((lz_digitAt e I X /\ lz_digitsBut d e I) /\ " (load "e" "W") ")))"))
		(theorem F lhdWrite ((P H J M G A B C N I X W class) (d o set) (bound e i q p set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) write-text
			(let*
				((counting (pth 'anl 'anl 'anl)) (digit (pth 'anl 'anr 'anl)) (room (pth counting 'anr 'anr)) (of (λ (p d) `(Lsyl ,p ,(up d)))) (first (λ (p) (of p 3)))
					(fit (λ (d) `(iand (iand ,(of room d) ,(of (fst digit) d)) ,(of (snd digit) d)))))
				(uses '(q) `(Lsyl (!! lzOnlyOctetsE q) ,(pth counting 'anr 'anl))
					(map-ex '(e) `(Lsyl (!! lz_digitFits e ,V) ,(fit 1))
						(note `(Lsyl lz_digitPut (iand ,(fit 2) anr))
							(map-ex '(i)
								`(Lsyl (!! lzCountStore i p) (iand
									(iand ,(first (pth counting 'anl)) ,(first (pth 'anl 'anl 'anr 'anl)))
									(iand
										(Lsyl (skv_opWriteOctets hA hB hC ,(num 8) ,(num 64) lzEight8)
											(iand ,(first (pth 'anl 'anl 'anr)) (iand
												(iand (iand ,(first (pth 'anr 'anl 'anl)) ,(fst (at 3 1))) (iand (iand ,(first (pth 'anr 'anl 'anr)) ,(first (snd 'anr))) ,(at 3 2)))
												(iand (iand ,(first `(Lsyl abpD_natSet (Lsyl lz_digitPlaceNat ,(pth digit 'anl 'anl)))) (Lsyl abpD_natSet ,(first (pth digit 'anr 'anl)))) (La1i ,V)))))
										(iand (Lsyl lz_digitSeq (iand (iand (iand ,(first room) ,(first (fst digit))) ,(at 3 2)) ,(snd (at 3 1)))) ,(fst 'anr)))))
								`(iand ,(fst 'anr) (iand ,(snd 'anr) (iand ,(snd (at 2 1))
									(Lsyl lz_digitHead (iand (iand ,(of (pth digit 'anl 'anl) 4) ,(at 4 2)) ,(of (pth 'anl 'anr 'anr) 4))))))))))))
		(theorem F pub lz_headedDigit ((P H J M G A B C N I X W class) (d o set) (bound e i set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) write-text
			(named '(!! lhdWrite e i q p hA hB hC)))

		# -- Steps, as in `digitops`

		# the read under the place that IS says, with the HEAD
		(define (read-under once has head is)
			(λ (k d env go)
				(let ((o (caddr k)))
					(run-let k BV64
						`(Lsyl (lz_opUnder ,(num (caddr o)) ,(num (cadddr o)))
							(iand (iand ,(at d 1) ,(once d)) (iand (iand ,((seen env (caddr o)) d) ,((seen env (cadddr o)) d)) (iand ,(has d) (iand ,(head d) ,(is d))))))
						(go (put-val (cadr k) 64 (λ (d) `(Lsyl anl (Lsyl lz_underDigit ,(is d)))) env))))))
		(define (write-headed e i k d env counting in word head)
			(let ((o (cdr (cadr k))))
				`(Lsyl (!! lz_headedDigit ,e ,i ,(num (cadr o)) ,(num (caddr o)) ,(num (cadddr o)))
					(iand (iand (iand ,(counting d) ,(at d 1)) (iand (iand ,(in d) ,(word d)) ,(head d)))
						(iand (iand ,((seen env (cadr o)) d) ,((seen env (caddr o)) d)) ,((seen env (cadddr o)) d))))))
))
