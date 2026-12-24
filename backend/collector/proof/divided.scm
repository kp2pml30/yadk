# A memory of the collector between collections, divided into the arena of the program and the rest
(define-library (backend collector proof divided)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof tallied) F) backend/collector/proof/tallied:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/divided"))
		(import-unit F backend/collector/proof/tallied:F)
		(define str string-append)
		(define (n k) `(La1i ,(bkM-nat k)))
		(define kept #"((cgc_olds Y L A I cgc_none /\ cgc_apart I T G) /\ (pNat T /\ pNat G))")
		(define base #"((cgc_rest Y L C A I T G /\ obl_space Y G N) /\ (cgd_void I /\ pNat T))")
		(define held "(cgd_held I G N)")
		(define part (str "(cgd_part Y (cgd_rest " held "))"))

		# --Each held place has an octet
		(theorem F cgd_hasTo ((W class) (p i set) (bound b set)) #"p = i -> E. b bytes_at W p b -> E. b bytes_at W i b"
			'(!! eximd b (exp (Lsyl (bi2i xEdge) (sylc xElL (Lsyl xEq1 anl) (Lsyl (bi1i xEdge) anr))))))
		(theorem F cgd_readHas ((W Q K class) (i set) (bound p b set)) #"((pNat Q /\ pNat K) /\ mem_raw_readable W Q K) /\ (pNat i /\ (~ paLT i Q /\ paLT i (pAdd Q K))) -> E. b bytes_at W i b"
			(let ((q (pth 'anl 'anl 'anl)) (i '(Lsyl anl anr)))
				`(!! opsUse p (La1i ,V) ,(mps '(!! cgd_hasTo b) 'anr (mps '(!! obl_first p b) `(iand (orld ,same) (Lsyl ,(mps 'abp_winRead q i (n 1) '(Lsyl anl (Lsyl anr anr))
					`(Lsyl cge_step_ (iand (iand ,i (sylc pAddNat ,q ,(pth 'anl 'anl 'anr))) (Lsyl anr (Lsyl anr anr)))) '(Lsyl anr anl)) anl)) `(iand (Lsyl ,i anl) anr))))))
		(theorem F cgd_readC ((W A B K class)) #"A = B -> (mem_raw_readable W A K <-> mem_raw_readable W B K)" (proof (by congr)))
		(theorem F cgd_objHas ((Y L A V R B S D U N class) (x set) (bound p m b set))
			#"obl_body Y L A V R B S D /\ (obl_region V R B U N /\ (cgd_at U (pMul u8 R) x \/ cgd_at V B x)) -> E. b bytes_at Y x b"
			(let ((in (λ (nats read) `(Lsyl (!! cgd_readHas z b) (iand (iand (Lsyl ,nats (Lsyl anl (Lsyl anr ,(up 2)))) ,read) (Lsyl cgd_atE anr))))) (reads (λ path (apply pth (cons (at 2 1) path)))))
				(named `(Lmpd (Lsyl anl anl) ,(elim '(p m) `(Lmpd (Lsyl anr (Lsyl anr anl)) (eord
					(exp ,(in 'cga_slotsNat `(mpbird (Lsyl cgd_readC (Lsyl anl ,(mps 'cgc_regionOne '(Lsyl anl (Lsyl anr (Lsyl anl anl))) (reads 'anl)))) ,(reads 'anr 'anl))))
					(exp ,(in 'cga_octetsNat (reads 'anr 'anr))))))))))
		(theorem F cgd_overI ((K W class) (bound i b set)) #"A. i (i e. K -> E. b bytes_at W i b) -> cgd_over K W" 'Lid)
		(theorem F cgd_overOf ((Y L C A I T G N class)) (str base " -> cgd_over " held " Y")
			(named `(Lsyl (!! cgd_overI i y) ,(all '(i) `(exp (Lmpd (Lsyl (bi1i cgd_heldAt) anr) (eord
				(exp (Lmpd (Lsyl (!! cgd_ofObjE v r b s d u n) anr) ,(elim '(v r b s d u n)
					`(Lsyl (!! cgd_objHas p m y) (iand (Lsyl anl ,(mps '(!! cgi_oldAt v r b s d h j) '(Lsyl anl (Lsyl anl (Lsyl cgd_keptOf (Lsyl anl (Lsyl anl anl))))) '(Lsyl anl (Lsyl anl anr))))
						(iand (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr)))))))
				(exp (Lsyl (!! cgd_readHas z y) (iand (Lsyl (iand anl (Lsyl anl anr)) (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (Lsyl cgd_atE anr)))))))))))

		# --Windows below the objects and behind the free part
		(theorem F cgd_lowTo_ ((T G Q K class)) #"((pNat T /\ pNat G) /\ (pNat Q /\ pNat K)) /\ (~ paLT G T /\ ~ paLT T (pAdd Q K)) -> ~ paLT G (pAdd Q K)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgd_highTo_ ((G N Q class)) #"((pNat G /\ pNat N) /\ pNat Q) /\ ~ paLT Q (pAdd G N) -> ~ paLT Q G" (proof (by lia :cert ((0 1)))))
		(define (window side) (str kept #" /\ (((pNat Q /\ pNat K) /\ pNat N) /\ " side ") -> cgd_within Q K (cgd_rest " held ")"))
		(theorem F cgd_lowWin ((Y L A I T G N Q K class)) (window #"(~ paLT G T /\ ~ paLT T (pAdd Q K))")
			(named `(Lsyl (!! cgd_besideWin x v r b s d u n q m h j) (iand anl (iand (Lsyl anl anr) (iand (orrd (Lsyl anr (Lsyl anr anr)))
				(orld (Lsyl cgd_lowTo_ (iand (iand (Lsyl anr anl) (Lsyl anl (Lsyl anl anr))) (Lsyl anr anr))))))))))
		(theorem F cgd_highWin ((Y L A I T G N Q K class)) (window "~ paLT Q (pAdd G N)")
			(named `(Lsyl (!! cgd_besideWin x v r b s d u n q m h j) (iand anl (iand (Lsyl anl anr) (iand
				(orld (Lsyl cgd_highTo_ (iand (iand (iand (Lsyl anr (Lsyl anr anl)) (Lsyl anr (Lsyl anl anr))) ,(pth 'anr 'anl 'anl 'anl)) (Lsyl anr anr)))) (orrd (Lsyl anr anr))))))))

		# --The places of the halves
		(define nums (str #"((((pNat B /\ pNat S) /\ (pNat O /\ pNat T)) /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S)))) /\ "
			#"((((pNat G /\ pNat N) /\ pNat D) /\ pAdd G N = D) /\ (~ paLT G T /\ ~ paLT (pAdd T S) (pAdd D u8))))"))
		(define first #"(T = pAdd B u10000 /\ O = pAdd T S)")
		(define second #"(O = pAdd B u10000 /\ T = pAdd O S)")
		(define sides (str "(" first #" \/ " second ")"))
		(define both-cases (λ (one two) `(Lmpd anr (eord (exp (Lsyl ,one (iand anll anr))) (exp (Lsyl ,two (iand anll anr)))))))
		(theorem F cgd_page1_ ((B S O T G N D class)) (str nums #" /\ " first " -> ~ paLT T (pAdd B u10000)") (proof (by lia :cert ((1 -1)))))
		(theorem F cgd_page2_ ((B S O T G N D class)) (str nums #" /\ " second " -> ~ paLT T (pAdd B u10000)") (proof (by lia :cert ((1 -1) (2 -1)))))
		(theorem F cgd_pageLow ((B S O T G N D class)) (str nums #" /\ " sides " -> ~ paLT T (pAdd B u10000)") (both-cases 'cgd_page1_ 'cgd_page2_))
		(theorem F cgd_wordLow_ ((B T class)) #"(pNat B /\ pNat T) /\ ~ paLT T (pAdd B u10000) -> ~ paLT T (pAdd B u8)" (proof (by lia :cert ((0 1)))))
		(theorem F cgd_otherHigh_ ((B S O T G N D class)) (str nums #" /\ " first " -> ~ paLT O (pAdd G N)") (proof (by lia :cert ((2 -1) (5 1) (0 1)))))
		(theorem F cgd_otherLow_ ((B S O T G N D class)) (str nums #" /\ " second " -> ~ paLT T (pAdd O S)") (proof (by lia :cert ((2 -1)))))
		(theorem F cgd_endHigh_ ((B S O T G N D class)) (str nums " -> ~ paLT D (pAdd G N) /\\ ~ paLT (pAdd D u8) (pAdd G N)") (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F cgd_limit1_ ((B S O T G N D class)) (str nums #" /\ " first " -> ~ paLT u800000000000 D") (proof (by lia :cert ((3 1) (5 1) (1 1)))))
		(theorem F cgd_limit2_ ((B S O T G N D class)) (str nums #" /\ " second " -> ~ paLT u800000000000 D") (proof (by lia :cert ((3 1) (5 1) (1 1) (2 1)))))
		(theorem F cgd_limit ((B S O T G N D class)) (str nums #" /\ " sides " -> ~ paLT u800000000000 D") (both-cases 'cgd_limit1_ 'cgd_limit2_))

		(define (keeps q k) (str "cgd_within " q " " k " (cgd_rest " held ")"))
		(theorem F cgd_otherWin ((Y L A I B S O T G N D class)) (str "(" kept #" /\ " nums #") /\ " sides " -> " (keeps "O" "S"))
			(let* ((numbers '(Lsyl anr anll)) (nats `(iand (iand ,(pth numbers 'anl 'anl 'anr 'anl) ,(pth numbers 'anl 'anl 'anl 'anr)) ,(pth numbers 'anr 'anl 'anl 'anl 'anr))))
				`(Lmpd anr (eord
					(exp (Lsyl cgd_highWin (iand (Lsyl anl anll) (iand ,nats (Lsyl cgd_otherHigh_ (iand ,numbers anr))))))
					(exp (Lsyl cgd_lowWin (iand (Lsyl anl anll) (iand ,nats (iand ,(pth numbers 'anr 'anr 'anl) (Lsyl cgd_otherLow_ (iand ,numbers anr)))))))))))
		(theorem F cgd_pageOf ((Y L A I B S O T G N D class) (bound k set))
			(str "(" kept #" /\ " nums #") /\ " sides " -> cgm_page Y S B T D O -> cgm_page " part " S B T D O")
			(let* ((g (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (num (λ (d . path) (apply g (append (list d 'anl 'anr) path)))) (n-nat (λ (d) (num d 'anr 'anl 'anl 'anl 'anr)))
					(b-nat (num 0 'anl 'anl 'anl 'anl)) (d-nat (λ (d) (num d 'anr 'anl 'anl 'anr))) (place `(iand ,(num 0) ,(g 0 'anr)))
					(low (λ (k is) `(Lsyl cgd_partSlice (Lsyl cgd_lowWin (iand ,(g 0 'anl 'anl) (iand (iand (iand ,b-nat ,k) ,(n-nat 0)) (iand ,(num 0 'anr 'anr 'anl) ,is)))))))
					(high (λ (d q k is) `(Lsyl cgd_partSlice (Lsyl cgd_highWin (iand ,(g d 'anl 'anl) (iand (iand (iand ,q ,k) ,(n-nat d)) ,is))))))
					(page (λ path (apply pth (cons '(Lsyl (!! cge_pageE k) anr) path)))))
				`(exp (Lsyl (!! cge_pageI k) (iand
					(iand ,(mps 'cga_sameRead (low (n #x10000) `(Lsyl cgd_pageLow ,place)) (page 'anl 'anl)) (iand
						,(mps 'cga_sameWord (low (n 8) `(Lsyl cgd_wordLow_ (iand (iand ,b-nat ,(num 0 'anl 'anl 'anr 'anr)) (Lsyl cgd_pageLow ,place)))) (page 'anl 'anr 'anl))
						,(mps 'cga_sameWord (high 0 (d-nat 0) (n 8) `(Lsyl anl (Lsyl cgd_endHigh_ ,(num 0)))) (page 'anl 'anr 'anr))))
					(iand
						(Lmpd ,(page 'anr 'anl) (!! eximd k (exp (iand
							,(mps 'cga_sameSpace (high 1 `(sylc pAddNat ,(d-nat 1) ,(n 8)) '(Lsyl anr (Lsyl cge_spaceNat anrl)) `(Lsyl anr (Lsyl cgd_endHigh_ ,(num 1)))) 'anrl) anrr))))
						,(mps 'cga_sameSpace `(Lsyl cgd_partSlice (Lsyl cgd_otherWin ,(g 0))) (page 'anr 'anr))))))))

		# --The 2 parts
		(define extra (λ (b o t) (str "(cgm_halves C S " b " " o " P Q " t #" /\ cgm_page E S " b " " o " Q " t #") /\ (cgm_counts E I " o #" P /\ cgc_apart I " o " P)")))
		(theorem F cgd_extraC ((E C S I P Q B O T class) (b o t set)) (str #"b = B /\ (o = O /\ t = T) -> (" (extra "b" "o" "t") " <-> " (extra "B" "O" "T") ")") (proof (by congr)))
		(theorem F cgd_extraOf ((E L C S A I P Q B O T class) (bound b o t set))
			(str #"((cgc_low L I C /\ (cgc_addrs I A /\ cgc_sound I)) /\ obl_under E) /\ ((pNat B /\ (pNat O /\ pNat T)) /\ (" (extra "B" "O" "T") ")) -> cgm_extra E L C S A I P Q")
			(let ((nats (λ (d . path) (apply pth (append (list (up d) 'anr 'anl) path)))) (is (λ (i) (snd (at 3 i)))))
				`(!! opsUseNat b ,(nats 0 'anl) (!! opsUseNat o ,(nats 1 'anr 'anl) (!! opsUseNat t ,(nats 2 'anr 'anr)
					(Lsyl (!! cge_extraI b o t) (iand (Lsyl anl ,(up 3)) (orrd ,(ex '(b o t) `(mpbird (Lsyl cgd_extraC (iand ,(is 1) (iand ,(is 2) ,(is 3)))) ,(pth (up 3) 'anr 'anr)))))))))))
		(define store (λ (w k) (str "(obl_split J M " w #" /\ obl_under " w #") /\ (obl_heap " w " L A H P " k #" /\ (pAdd P " k #" = Q /\ ~ paLT u800000000000 Q))")))
		(theorem F cgd_storeC ((J M W H L A P Q K class) (w k set)) (str #"w = W /\ k = K -> (" (store "w" "k") " <-> " (store "W" "K") ")") (proof (by congr)))
		(theorem F cgd_storeE ((J M H L A P Q class) (bound w k set)) (str "E. w E. k (" (store "w" "k") ") -> obl_store J M H L A P Q") 'Lid)
		(theorem F cgd_storeOf ((J M W H L A P Q K class) (bound w k set) (hW #"xSet W") (hK #"xSet K")) (str (store "W" "K") " -> obl_store J M H L A P Q")
			'(Lsyl (!! cgd_storeE w k) (!! xPut w hW (!! xPut k hK (mpbird (Lsyl cgd_storeC (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))
		(define parts (λ (m e) (str "obl_store J " m #" I L A G D /\ (obl_split " m " M " e #" /\ cgm_extra " e " L C S A I G D)")))
		(theorem F cgd_partsC ((J M I L A G D C S U E class) (m e set)) (str #"m = U /\ e = E -> (" (parts "m" "e") " <-> " (parts "U" "E") ")") (proof (by congr)))
		(theorem F cgd_partsOf ((J M I L A G D C S U E class) (bound m e set) (hU #"xSet U") (hE #"xSet E")) (str (parts "U" "E") " -> E. m E. e (" (parts "m" "e") ")")
			'(!! xPut m hU (!! xPut e hE (mpbird (Lsyl cgd_partsC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(define given (str #"((cgc_rest Y L C A I T G /\ cgu_held T G Y) /\ (cgd_void I /\ obl_split J M Y)) /\ (cgm_halves C S B T G D O /\ cgm_page Y S B T D O)"))
		(theorem F cgd_from_ ((T J G class)) #"pNat T /\ (pNat J /\ pAdd T (pMul u8 J) = G) -> ~ paLT G T" (proof (by lia :cert ((0 1)))))
		(theorem F cgd_from ((T G class) (bound j set)) #"pNat T /\ E. j (pNat j /\ pAdd T (pMul u8 j) = G) -> ~ paLT G T" '(imp (Lcom12 (!! eex j (Lcom12 (exp cgd_from_))))))
		(define with-free (str "(" given #") /\ (obl_space Y G k /\ pAdd G k = D)"))
		(theorem F cgd_numsOf ((Y L C A I B S O T G D J M class) (k set) (bound j set)) (str with-free " -> " (let ((k "k")) (str
				#"(((((pNat B /\ pNat S) /\ (pNat O /\ pNat T)) /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S)))) /\ "
				#"((((pNat G /\ pNat k) /\ pNat D) /\ pAdd G k = D) /\ (~ paLT G T /\ ~ paLT (pAdd T S) (pAdd D u8)))) /\ " sides ")")))
			(let* ((halves (λ path (apply pth (cons '(Lsyl (!! cge_halvesE j) (Lsyl anl (Lsyl anr anl))) path)))) (nats '(Lsyl cge_nats (Lsyl anl (Lsyl (!! cge_halvesE j) (Lsyl anl (Lsyl anr anl))))))
					(free '(Lsyl cge_spaceNat anrl)))
				`(iand (iand
					(iand (iand ,(halves 'anl 'anl 'anl) (iand (Lsyl anr ,nats) (Lsyl anl ,nats))) ,(halves 'anl 'anl 'anr 'anr))
					(iand (iand (iand ,free (mpbid (Lsyl obl_natC anrr) (sylc pAddNat (Lsyl anl ,free) (Lsyl anr ,free)))) anrr)
						(iand (Lsyl (!! cgd_from j) (iand (Lsyl anl ,nats) ,(halves 'anr 'anl))) ,(halves 'anr 'anr))))
					,(halves 'anl 'anr))))
		(theorem F cgd_cut ((Y L C A I B S O T G D J M class) (bound k m e set) (hY #"xSet Y") (hJ #"xSet J")) (str with-free " -> E. m E. e (" (parts "m" "e") ")")
			(let* ((g (λ path (apply pth (append (list 'anl) path)))) (numbers '(!! cgd_numsOf j)) (t-nat (pth numbers 'anl 'anl 'anl 'anr 'anr)) (rest (g 'anl 'anl 'anl)) (facts `(Lsyl anl ,rest))
					(base `(iand (iand ,rest anrl) (iand ,(g 'anl 'anr 'anl) ,t-nat))) (split `(iand ,(g 'anl 'anr 'anr) (Lsyl cgd_overOf ,base))) (under `(Lsyl cgi_under ,facts)))
				(named `(Lsyl (!! cgd_partsOf m e (cgd_partSet hJ) (cgd_partSet hY)) (iand
					(Lsyl (!! cgd_storeOf w i (cgd_partSet hY) ,V) (iand (iand (Lsyl cgd_splitPart ,split) (Lsyl cgd_partUnder ,under))
						(iand (Lsyl cgd_heapOf ,base) (iand anrr (Lsyl cgd_limit ,numbers)))))
					(iand (Lsyl cgd_splitRest ,split) (Lsyl (!! cgd_extraOf b o t) (iand
						(iand (Lsyl anl ,facts) (Lsyl cgd_partUnder ,under))
						(iand (iand ,(pth numbers 'anl 'anl 'anl 'anl 'anl) (iand ,t-nat ,(pth numbers 'anl 'anl 'anl 'anr 'anl))) (iand
							(iand ,(g 'anr 'anl) ,(mps '(!! cgd_pageOf p) `(iand (iand (Lsyl cgd_keptOf ,base) (Lsyl anl ,numbers)) (Lsyl anr ,numbers)) (g 'anr 'anr)))
							(iand (Lsyl cgd_countsOf (iand ,base ,(g 'anl 'anl 'anr))) (Lsyl cgi_apart ,facts))))))))))))
		(theorem F pub cgd_divided ((Y L C A I B S O T G D J M class) (bound k m e set) (hY #"xSet Y") (hJ #"xSet J"))
			(str "(" given #") /\ E. k (obl_space Y G k /\ pAdd G k = D) -> E. m E. e (" (parts "m" "e") ")")
			'(imp (Lcom12 (!! eex k (Lcom12 (exp (!! cgd_cut k m e hY hJ)))))))
	))
