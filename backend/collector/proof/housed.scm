# The places of the slots, the octets and the free part are an arena, and all else has the counts
(define-library (backend collector proof housed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof parted) F) backend/collector/proof/parted:)
		(prefix (only (backend collector proof spare) F) backend/collector/proof/spare:)
		(prefix (only (backend collector proof done) F) backend/collector/proof/done:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/housed"))
		(import-unit F backend/collector/proof/parted:F)
		(import-unit F backend/collector/proof/spare:F)
		(import-unit F backend/collector/proof/done:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define none '(La1i (notnot1 tru)))
		# P with N names hidden
		(define (hide n p) `(with-dummies ,(map (λ (i) (string->symbol (str "q" (number->string i)))) (iota 1 1 (+ n 1))) ,p))

		# --Places by numbers
		(def F cgd_at ((A K X class)) wff #"pNat X /\ (~ paLT X A /\ paLT X (pAdd A K))")
		(theorem F cgd_apart_ ((A B X class)) #"(pNat A /\ (pNat B /\ pNat X)) /\ (~ paLT A B /\ (~ paLT X A /\ paLT X B)) -> paLT X X" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F cgd_same_ ((X class)) #"pNat X -> ~ paLT X X" (proof (by lia)))
		(theorem F cgd_never ((A B X class) (Q wff)) #"(pNat A /\ (pNat B /\ pNat X)) /\ (~ paLT A B /\ (~ paLT X A /\ paLT X B)) -> Q"
			'(sylc absurd (Lsyl cgd_same_ (Lsyl anr anlr)) cgd_apart_))
		(theorem F cgd_sub_ ((Q K P N X class)) #"obl_within Q K P N /\ ((pNat P /\ pNat N) /\ cgd_at Q K X) -> ~ paLT X P /\ paLT X (pAdd P N)"
			(proof (by lia :cert (((0 1) (2 1)) ((1 1) (3 1))))))
		(theorem F cgd_withinI ((Q N K class) (bound i set)) #"A. i (seq_win Q N i -> i e. K) -> cgd_within Q N K" 'Lid)
		(theorem F cgd_withinIn ((Q K2 P N K class) (bound i set)) #"cgd_within P N K /\ (obl_within Q K2 P N /\ (pNat P /\ pNat N)) -> cgd_within Q K2 K"
			(let ((x `(Lsyl cgr_winNat (iand ,(pth 'anl 'anr 'anl 'anl 'anl) anr))))
				`(Lsyl (!! cgd_withinI i) ,(all '(i) `(exp ,(mps '(!! cgd_withinAt i) 'anll `(Lsyl cgr_winI (iand
					(iand (Lsyl anl ,(pth 'anl 'anr 'anr)) (iand (Lsyl anl ,x) (Lsyl anr ,(pth 'anl 'anr 'anr))))
					(Lsyl cgd_sub_ (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anr 'anr) ,x)))))))))))

		# --The object `v` has its region in its tile, and that is from `T` to `G`
		(define kept #"((cgc_olds Y L A I M /\ cgc_apart I T G) /\ (pNat T /\ pNat G))")
		(define one #"(cgc_obj I v r b s d /\ obl_region v r b u n)")
		(define two #"(cgc_obj I w c f t e /\ obl_region w c f p l)")
		(theorem F cgd_tileOver_ ((V R B U N C Q M class)) #"obl_region V R B U N /\ (~ paLT C B /\ obl_region V R C Q M) -> (pNat U /\ pNat N) /\ (~ paLT U Q /\ ~ paLT (pAdd Q M) (pAdd U N))"
			(proof (by lia :cert (#false (((2 1) (0 -1)) ((1 1) (3 -1) (4 1)))))))
		(theorem F cgd_tileOver ((V R B U N Q M class)) #"obl_region V R B U N /\ cgc_tile V R B Q M -> obl_within U N Q M"
			(named `(Lmpd anr ,(elim '(c) '(Lsyl cgd_tileOver_ (iand anll (iand (Lsyl anl (Lsyl anr anrl)) anrr)))))))
		(theorem F cgd_inside_ ((U N Q M T G class)) #"((pNat T /\ pNat G) /\ (pNat Q /\ pNat M)) /\ (obl_within U N Q M /\ (~ paLT Q T /\ ~ paLT G (pAdd Q M))) -> ~ paLT U T /\ ~ paLT G (pAdd U N)"
			(proof (by lia :cert (((0 1) (2 1)) ((1 1) (3 1))))))
		(define (tile-of olds obj) (snd (mps '(!! cgi_objTile v r b s d q m h j) olds obj)))
		(theorem F cgd_objIn ((Y L A M I T G class) (bound v r b s d u n q m h j set)) (str kept #" /\ " one #" -> ~ paLT u T /\ ~ paLT G (pAdd u n)")
			`(Lmpd ,(tile-of (pth 'anl 'anl 'anl) 'anrl) ,(elim '(q m) `(Lsyl cgd_inside_ (iand
				(iand ,(pth 'anl 'anl 'anr) (Lsyl anr (Lsyl cgi_tileNat anr)))
				(iand (Lsyl cgd_tileOver (iand (Lsyl anr anlr) anr)) ,(mps '(!! cgi_apartIn v r b s d q m) (pth 'anl 'anl 'anl 'anr) '(iand (Lsyl anl anlr) anr))))))))
		(theorem F cgd_objsClear ((Y L A M I T G class) (bound v r b s d u n w c f t e p l q m i k h j set))
			(str "((" kept #" /\ " one #") /\ " two #") /\ ~ v = w -> obl_clear u n p l")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (o1 (λ (d . path) (apply g (append (list d 'anl 'anl 'anr) path)))) (o2 (λ (d . path) (apply g (append (list d 'anl 'anr) path))))
					(k (λ (d . path) (apply g (append (list d 'anl 'anl 'anl) path)))))
				`(Lmpd ,(tile-of (k 0 'anl 'anl) (o1 0 'anl)) ,(elim '(q m) `(Lmpd ,(snd (mps '(!! cgi_objTile w c f t e i k h j) (k 1 'anl 'anl) (o2 1 'anl))) ,(elim '(i k)
					(mps 'obl_clearIn '(iand (Lsyl anr (Lsyl cgi_tileNat anlr)) (Lsyl anr (Lsyl cgi_tileNat anr)))
						`(Lsyl cgd_tileOver (iand ,(o1 2 'anr) anlr)) `(Lsyl cgd_tileOver (iand ,(o2 2 'anr) anr))
						(mps '(!! cgi_apartClear v r b s d q m w c f t e i k) (k 2 'anl 'anr) `(iand ,(o1 2 'anl) anlr) `(iand ,(o2 2 'anl) anr) (g 2 'anr)))))))))

		# --What is held: the slots and the octets of the objects, and the free part, the `N` octets from `G` on
		(define parts #"((cgc_obj I v r b s d /\ obl_region v r b u n) /\ (cgd_at u (pMul u8 r) X \/ cgd_at v b X))")
		(define of-names7 '(v r b s d u n))
		(def F cgd_ofObj ((I X class) (dummy v r b s d u n set)) wff (str "E. v E. r E. b E. s E. d E. u E. n " parts))
		(def F cgd_held ((I G N class) (dummy x set)) class #"{x | cgd_ofObj I x \/ cgd_at G N x}")
		(define F (congr-lemmas F '((cgd_at 3 #t) (cgd_ofObj 2 #t) (cgd_held 3 #f))))
		(theorem F cgd_ofObjE ((I X class) (bound v r b s d u n set)) (str "cgd_ofObj I X -> E. v E. r E. b E. s E. d E. u E. n " parts) 'Lid)
		(theorem F cgd_ofObjI ((I X class) (bound v r b s d u n set)) (str parts " -> cgd_ofObj I X") (ex of-names7 'Lid))
		(theorem F cgd_heldC ((I G N class) (a b set)) #"a = b -> (cgd_ofObj I a \/ cgd_at G N a <-> cgd_ofObj I b \/ cgd_at G N b)" (proof (by congr)))
		(theorem F pub cgd_heldAt ((I G N class) (i set)) #"i e. cgd_held I G N <-> cgd_ofObj I i \/ cgd_at G N i"
			(named `(ibii (!! sx_abE q1 q2 cgd_heldC) (sylc (!! sx_abI q1 q2 cgd_heldC) (La1i ,V) Lid))))
		(theorem F cgd_slotsHeld ((I G N class) (bound v r b s d u n i set)) (str one " -> cgd_within u (pMul u8 r) (cgd_held I G N)")
			`(Lsyl (!! cgd_withinI i) ,(all '(i) `(exp (Lsyl (bi2i cgd_heldAt) (orld (Lsyl (!! cgd_ofObjI ,@of-names7) (iand anl (orld (Lsyl cgr_winNat (iand (Lsyl anl (Lsyl cga_slotsNat anlr)) anr)))))))))))
		(theorem F cgd_octetsHeld ((I G N class) (bound v r b s d u n i set)) (str one " -> cgd_within v b (cgd_held I G N)")
			`(Lsyl (!! cgd_withinI i) ,(all '(i) `(exp (Lsyl (bi2i cgd_heldAt) (orld (Lsyl (!! cgd_ofObjI ,@of-names7) (iand anl (orrd (Lsyl cgr_winNat (iand (Lsyl anl (Lsyl cga_octetsNat anlr)) anr)))))))))))
		(theorem F cgd_freeHeld ((I G N class) (bound i set)) "pNat G -> cgd_within G N (cgd_held I G N)"
			`(Lsyl (!! cgd_withinI i) ,(all '(i) `(exp (Lsyl (bi2i cgd_heldAt) (orrd cgr_winNat))))))
		(theorem F cgd_inSlots_ ((V R B U N X class)) #"obl_region V R B U N /\ cgd_at U (pMul u8 R) X -> ~ paLT X U /\ paLT X (pAdd U N)" (proof (by lia :cert (((2 1)) ((3 1) (1 -1) (0 1))))))
		(theorem F cgd_inOctets_ ((V R B U N X class)) #"obl_region V R B U N /\ cgd_at V B X -> ~ paLT X U /\ paLT X (pAdd U N)" (proof (by lia :cert (((2 1) (0 1)) ((3 1) (1 -1))))))
		(theorem F cgd_inRegion ((V R B U N X class)) #"obl_region V R B U N /\ (cgd_at U (pMul u8 R) X \/ cgd_at V B X) -> cgd_at U N X"
			'(iand (Lsyl (eori anl anl) anr) (Lmpd anr (eord (exp (Lsyl cgd_inSlots_ (iand anll anr))) (exp (Lsyl cgd_inOctets_ (iand anll anr)))))))
		(theorem F cgd_in_ ((T G U N X class)) #"((pNat T /\ pNat G) /\ (pNat U /\ pNat N)) /\ ((~ paLT U T /\ ~ paLT G (pAdd U N)) /\ cgd_at U N X) -> ~ paLT X T /\ paLT X G"
			(proof (by lia :cert (((0 1) (2 1)) ((1 1) (3 1))))))
		(theorem F cgd_heldIn ((Y L A M I T G N class) (x set) (bound v r b s d u n q m h j set)) (str kept #" /\ x e. cgd_held I G N -> (~ paLT x T /\ paLT x G) \/ cgd_at G N x")
			`(Lmpd (Lsyl (bi1i cgd_heldAt) anr) (eord
				(exp (orld (Lmpd (Lsyl (!! cgd_ofObjE ,@of-names7) anr) ,(elim of-names7 `(Lsyl cgd_in_ (iand
					(iand ,(pth (up 3) 'anr) (Lsyl obl_regionNat (Lsyl anr anrl)))
					(iand (Lsyl (!! cgd_objIn ,@of-names7 q m h j) (iand ,(up 3) anrl)) (Lsyl cgd_inRegion (iand (Lsyl anr anrl) anrr)))))))))
				(exp (orrd anr)))))

		# --All else: windows beside, and the word below the octets of an object
		(define (beside-goal q k) (str " -> cgd_within " q " " k " (cgd_rest (cgd_held I G N))"))
		(define (never-held win) `(Lsyl (!! cgd_withinI x) ,(all '(x) `(exp (Lsyl (bi2i cgd_restAt) (mtd ,none (exp ,win)))))))
		(theorem F cgd_besideWin ((Y L A M I T G N Q K class) (bound x v r b s d u n q m h j set))
			(str kept #" /\ (((pNat Q /\ pNat K) /\ pNat N) /\ (cgc_off Q K T G /\ obl_clear Q K G N))" (beside-goal "Q" "K"))
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (nat-t (λ (d) (g d 'anl 'anr 'anl))) (nat-g (λ (d) (g d 'anl 'anr 'anr))) (nat-q (λ (d) (g d 'anr 'anl 'anl 'anl)))
					(nat-qk (λ (d) `(sylc pAddNat ,(nat-q d) ,(g d 'anr 'anl 'anl 'anr)))) (nat-gn (λ (d) `(sylc pAddNat ,(nat-g d) ,(g d 'anr 'anl 'anr))))
					(x (λ (d) `(Lsyl cgr_winNat (iand ,(nat-q d) ,(at (+ d 1) 2))))) (never (λ (d a b off lo hi) `(Lsyl cgd_never (iand (iand ,a (iand ,b (Lsyl anl ,(x d)))) (iand ,off (iand ,lo ,hi)))))))
				(never-held `(Lmpd (Lsyl (!! cgd_heldIn ,@of-names7 q m h j) (iand ,(g 2 'anl) anr)) (eord
					(exp (Lmpd ,(g 3 'anr 'anr 'anl) (eord
						(exp ,(never 4 (nat-q 4) (nat-g 4) 'anr (pth (x 4) 'anr 'anl) '(Lsyl anr anlr)))
						(exp ,(never 4 (nat-t 4) (nat-qk 4) 'anr '(Lsyl anl anlr) (pth (x 4) 'anr 'anr))))))
					(exp (Lmpd ,(g 3 'anr 'anr 'anr) (eord
						(exp ,(never 4 (nat-g 4) (nat-qk 4) 'anr '(Lsyl anl (Lsyl anr anlr)) (pth (x 4) 'anr 'anr)))
						(exp ,(never 4 (nat-q 4) (nat-gn 4) 'anr (pth (x 4) 'anr 'anl) '(Lsyl anr (Lsyl anr anlr))))))))))))
		(theorem F cgd_ownSlots_ ((V W C F1 P L Q X class)) #"(obl_region W C F1 P L /\ (pAdd Q u8 = V /\ V = W)) /\ ((pNat X /\ pNat Q) /\ (cgd_at Q u8 X /\ cgd_at P (pMul u8 C) X)) -> paLT X X"
			(proof (by lia :cert ((0 1) (3 -1) (2 -1) (4 1) (7 1)))))
		(theorem F cgd_ownOctets_ ((V W C F1 P L Q X class)) #"(obl_region W C F1 P L /\ (pAdd Q u8 = V /\ V = W)) /\ ((pNat X /\ pNat Q) /\ (cgd_at Q u8 X /\ cgd_at W F1 X)) -> paLT X X"
			(proof (by lia :cert ((2 1) (3 1) (6 1) (5 1)))))
		(theorem F cgd_wordIn_ ((V R B U N Q X class)) #"obl_region V R B U N /\ ((pNat Q /\ pAdd Q u8 = V) /\ cgd_at Q u8 X) -> ~ paLT X U /\ paLT X (pAdd U N)"
			(proof (by lia :cert (((0 1) (2 -1) (3 1)) ((4 1) (1 -1) (2 1))))))
		(theorem F cgd_wordHead ((Y L A M I T G N class) (bound x v r b s d u n w c f t e p l z q m i k h j set))
			(str "((" kept #" /\ " one #") /\ (pNat N /\ (pNat z /\ pAdd z u8 = v)))" (beside-goal "z" "u8"))
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (k (λ (d . path) (apply g (append (list d 'anl 'anl) path)))) (o (λ (d . path) (apply g (append (list d 'anl 'anr) path)))) (zv (λ (d) (g d 'anr 'anr)))
					(x (λ (d) `(Lsyl cgr_winNat (iand (Lsyl anl ,(zv d)) ,(at (+ d 1) 2))))) (own (λ (d) `(iand (Lsyl anl ,(x d)) (Lsyl cgd_wordIn_ (iand ,(o d 'anr) (iand ,(zv d) ,(x d)))))))
					(nat-u (λ (d) `(Lsyl obl_regionNat ,(o d 'anr)))) (end (λ (nats) `(sylc pAddNat (Lsyl anl ,nats) (Lsyl anr ,nats))))
					(never (λ (a b x off lo hi) `(Lsyl cgd_never (iand (iand ,a (iand ,b ,x)) (iand ,off (iand ,lo ,hi)))))))
				(never-held `(Lmpd (Lsyl (bi1i cgd_heldAt) anr) (eord
					(exp (Lmpd (Lsyl (!! cgd_ofObjE w c f t e p l) anr) ,(elim '(w c f t e p l) `(casesd
						(exp (sylc absurd (Lsyl cgd_same_ (Lsyl anl ,(x 5)))
							(Lmpd (Lsyl anr anlr) (eord
								(exp (Lsyl cgd_ownSlots_ (iand (iand (Lsyl anr (Lsyl anl ,(at 7 5))) (iand (Lsyl anr ,(zv 6)) anlr)) (iand (iand (Lsyl anl ,(x 6)) (Lsyl anl ,(zv 6))) (iand ,(x 6) anr)))))
								(exp (Lsyl cgd_ownOctets_ (iand (iand (Lsyl anr (Lsyl anl ,(at 7 5))) (iand (Lsyl anr ,(zv 6)) anlr)) (iand (iand (Lsyl anl ,(x 6)) (Lsyl anl ,(zv 6))) (iand ,(x 6) anr)))))))))
						(exp ,(let* ((other '(Lsyl anl anlr)) (there `(Lsyl cgd_inRegion (iand (Lsyl anr ,other) (Lsyl anr anlr)))) (up1 (λ (p) `(Lsyl ,p anl))) (nat-p `(Lsyl obl_regionNat (Lsyl anr ,other))))
							`(Lmpd (Lsyl (!! cgd_objsClear v r b s d u n w c f t e p l q m i k h j) (iand (iand ,(g 5 'anl) ,other) anr)) (eord
								(exp ,(never (up1 `(Lsyl anl ,nat-p)) (end (nat-u 6)) `(Lsyl anl ,(x 6)) 'anr (up1 (pth there 'anr 'anl)) (pth (own 6) 'anr 'anr)))
								(exp ,(never `(Lsyl anl ,(nat-u 6)) (up1 (end nat-p)) `(Lsyl anl ,(x 6)) 'anr (pth (own 6) 'anr 'anl) (up1 (pth there 'anr 'anr))))))))))))
					(exp ,(let ((in `(Lsyl (!! cgd_objIn v r b s d u n q m h j) ,(g 3 'anl))))
						(never (k 3 'anr 'anr) (end (nat-u 3)) `(Lsyl anl ,(x 3)) (snd in) '(Lsyl anl (Lsyl anr anr)) (pth (own 3) 'anr 'anr)))))))))
	))
