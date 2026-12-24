# The store with a new object behind the others
(define-library (backend collector proof added)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(prefix (only (backend collector proof spare) F) backend/collector/proof/spare:)
		(prefix (only (backend collector proof fresh) F) backend/collector/proof/fresh:)
		(prefix (only (backend collector proof made) F) backend/collector/proof/made:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/added"))
		(import-unit F backend/collector/proof/spare:F)
		(import-unit F backend/collector/proof/fresh:F)
		(import-unit F backend/collector/proof/made:F)
		(define str string-append)
		(define obj (pS V V V V V))
		(define tile #"cgc_tile v x y P J /\ (pNat y /\ ~ (x = mz /\ y = mz))")
		(define is "H = yb_set I v (yo_object k x y s d)")
		(define added "cgb_added I P J H v x y k s d")
		(define args '((v x y k s d set)))
		(def F cgb_added ((I P J H class) (v x y k s d set) (dummy e set)) wff (str "(" tile #") /\ ((~ E. e pr v e e. I /\ obl_empty x y s d) /\ " is ")"))
		(theorem F cgb_parts ((I P J H class) (v x y k s d set) (bound e set)) (str added " -> (" tile #") /\ ((~ E. e pr v e e. I /\ obl_empty x y s d) /\ " is ")") 'Lid)

		# -- What it has
		(theorem F cgb_at ((I H class) (v x y k s d o e set)) (str is #" -> (pr o e e. H <-> o = v /\ e = yo_object k x y s d \/ ~ o = v /\ pr o e e. I)")
			`(bitrd (Lsyl congr_wcel (iand ,same Lid)) (La1i (obl_setAt ,V ,V))))
		(theorem F cgb_atObj ((I H class) (v x y k s d o k2 r2 b2 s2 d2 set))
			(str is #" -> pr o (yo_object k2 r2 b2 s2 d2) e. H -> (o = v /\ ((r2 = x /\ b2 = y) /\ (s2 = s /\ d2 = d))) \/ (~ o = v /\ pr o (yo_object k2 r2 b2 s2 d2) e. I)")
			`(exp (!! opsUse e (La1i ,obj) (Lmpd (mpbid (Lsyl cgb_at anll) (sylc xElL (Lsyl xEq2 (opsSym anr)) anlr)) (eord
				(exp (orld (iand anrl (Lsyl obl_objInj (mEqTrd (opsSym anlr) anrr)))))
				(exp (orrd (iand anrl (sylc xElL (Lsyl xEq2 anlr) anrr)))))))))
		(theorem F cgb_objE ((I H class) (v x y k s d o r b t c set))
			(str is #" -> cgc_obj H o r b t c -> (o = v /\ ((r = x /\ b = y) /\ (t = s /\ c = d))) \/ (~ o = v /\ cgc_obj I o r b t c)")
			`(exp (Lmpd (Lsyl anr (Lsyl (!! cgi_objHas k2) anr)) ,(elim '(k2) `(Lmpd ,(mps 'cgb_atObj 'anll 'anr) (eord
				(exp (orld anr)) (exp (orrd (iand anrl (Lsyl cgs_objI (iand (Lsyl anl (Lsyl (!! cgi_objHas k2) (Lsyl anr anll))) anrr)))))))))))
		(theorem F cgb_objNew ((I H class) (v x y k s d set)) (str #"~ v = mz /\ " is " -> cgc_obj H v x y s d")
			`(Lsyl (! cgs_objI _ _ k _ _ _ _) (iand anl (mpbird (Lsyl congr_wcel (iand ,same anr)) (La1i (ax_mp (orl (iani mEqId mEqId)) (bi2i (obl_setAt ,V ,obj))))))))
		(theorem F cgb_objOld ((I H class) (v x y k s d o r b t c set) (bound e set)) (str #"~ E. e pr v e e. I /\ " is " -> cgc_obj I o r b t c -> cgc_obj H o r b t c")
			`(exp (Lmpd (Lsyl anr (Lsyl (!! cgi_objHas k2) anr)) ,(elim '(k2) `(Lsyl cgs_objI (iand (Lsyl anl (Lsyl (!! cgi_objHas k2) anlr))
				(mpbird (Lsyl congr_wcel (iand ,same (Lsyl anr anll))) (mpbird (La1i (obl_setAt ,V ,obj)) (orrd (iand
					(mtd (Lsyl anl anll) (exp ,(mps '(!! cgf_domIs e) 'anr '(Lsyl (!! cgn_objEx e) (Lsyl anr anll))))) anr))))))))))

		# -- What the collector says of a store
		(define given (str added #" /\ ((pNat O /\ pNat C) /\ (~ paLT O C /\ ~ paLT P O))"))
		(define (part . path) (λ (d) (apply pth (cons `(Lsyl (!! cgb_parts e) (Lsyl anl ,(up d))) path))))
		(define tile-of (part 'anl 'anl))
		(define nat-y (part 'anl 'anr 'anl))
		(define some-of (part 'anl 'anr 'anr))
		(define none-of (part 'anr 'anl 'anl))
		(define empty-of (part 'anr 'anl 'anr))
		(define is-of (part 'anr 'anr))
		(define at-of (λ (d) `(mpbid (Lsyl cgb_at ,(is-of (+ d 1))) anr)))
		(theorem F cgb_tileNz ((V R B Q N class)) "cgc_tile V R B Q N -> ~ V = mz" (named '(!! eex c (Lsyl obl_regionNz anr))))
		(theorem F cgb_high_ ((O C P V R B N class)) #"((pNat O /\ pNat C) /\ (~ paLT O C /\ ~ paLT P O)) /\ obl_region V R B P N -> ~ paLT V C" (proof (by lia :cert ((2 1) (3 1) (0 1)))))
		(theorem F cgb_high ((O C P V R B N class)) #"((pNat O /\ pNat C) /\ (~ paLT O C /\ ~ paLT P O)) -> cgc_tile V R B P N -> ~ paLT V C"
			(named `(exp (Lmpd anr ,(elim '(c) '(Lsyl cgb_high_ (iand anll (Lsyl anr anr))))))))
		(theorem F cgb_repE ((S X N class) (i a set) (bound j z set)) "S = seq_rep X N -> pr i a e. S -> word_below N i /\\ a = X"
			`(exp (Lsyl (!! obl_repEl j z) (mpbid ,(congr 'congr_wcel same 'anl) anr))))
		(theorem F cgb_repPut ((S X N class) (i set) (bound a set) (hX "xSet X")) "S = seq_rep X N -> word_below N i -> E. a pr i a e. S"
			`(exp (!! xPut a hX (mpbird ,(congr 'congr_wcel same '(Lsyl anl anl)) (Lsyl (Lsyl (bi1i xEdge) (bi2i seq_repAt)) (iand anlr anr))))))
		(theorem F cgb_fillsRep ((S X N class) (hX "xSet X")) "S = seq_rep X N -> cgc_fills S N"
			(let ((is (λ (g p) (snd (mps '(!! cgb_repE j z) g p)))))
				(named `(iand
					,(all '(i a b) `(exp (exp (mEqTrd ,(is 'anll 'anlr) (opsSym ,(is 'anll 'anr))))))
					(!! iald i (ibid (!! opsElim a (exp ,(fst (mps '(!! cgb_repE j z) 'anl 'anr)))) (!! cgb_repPut a hX)))))))
		(theorem F cgb_lowMore ((I L C H class) (v x y k s d set)) (str #"(cgc_low L I C /\ ~ paLT v C) /\ " is " -> cgc_low L H C")
			(named `(iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anl) ,(all '(o w) `(exp (Lmpd (mpbid (Lsyl cgb_at anlr) anr) (eord
				(exp (orrd (mpbird (noteqd (Lsyl congr_paLT (iand anrl ,same))) ,(pth (up 2) 'anl 'anr))))
				(exp ,(mps (inst '(o w)) (pth (up 2) 'anl 'anl 'anr 'anr) 'anrr))))))))))
		(define fresh-is (str #"~ E. f pr v f e. I /\ " is))
		(theorem F cgb_oneEx ((I O class) (v e set) (bound f set)) "O = v -> pr O e e. I -> E. f pr v f e. I"
			`(exp (!! xPut f ,V (sylc xElL (sylc xPairEq anll (opsSym anr)) anlr))))
		(theorem F cgb_domOne ((I H O class) (v x y k s d e set) (bound f set) (hO "xSet O")) (str fresh-is " -> pr O e e. I -> pr O e e. H")
			`(exp (mpbird (Lsyl congr_wcel (iand ,same (Lsyl anr anl))) (mpbird (La1i (obl_setAt hO ,V)) (orrd (iand
				(mtd (Lsyl anl anl) (exp ,(mps '(!! cgb_oneEx f) 'anr 'anlr))) anr))))))
		(theorem F cgb_domOld ((I H O class) (v x y k s d set) (bound e f set) (hO "xSet O")) (str fresh-is " -> E. e pr O e e. I -> E. e pr O e e. H")
			`(!! eximd e (!! cgb_domOne f hO)))
		(define (sound-is i) (str #"A. o A. x A. y (pr o x e. " i #" -> pr o y e. " i #" -> x = y) /\ A. o A. x (pr o x e. " i #" -> E. k E. r E. b E. s E. d (x = yo_object k r b s d /\ (cgc_fills s r /\ (o = mz <-> (r = mz /\ b = mz)))))"))
		(define addrs-is #"E. e pr mz e e. I /\ A. o A. w (pr o w e. A <-> o = w /\ E. e pr o e e. I)")
		(theorem F cgb_addrsE ((I A class) (bound o w e set)) (str "cgc_addrs I A -> " addrs-is) 'Lid)
		(theorem F cgb_addrsI ((I A class) (bound o w e set)) (str addrs-is " -> cgc_addrs I A") 'Lid)
		(theorem F cgb_domBack ((I H class) (v x y k s d o set) (bound e set)) (str is #" /\ ~ o = v -> E. e pr o e e. H -> E. e pr o e e. I")
			'(!! eximd e (exp (Lmpd (mpbid (Lsyl cgb_at anll) anr) (eord (exp (sylc absurd (Lsyl anr anll) anrl)) (exp anrr))))))
		(theorem F cgb_addrsMore ((I A H class) (v x y k s d set) (bound o w e f set)) (str "(cgc_addrs I A /\\ (" fresh-is ")) -> cgc_addrs H (yb_set A v v)")
			(let* ((all-old '(Lsyl (!! cgb_addrsE o w e) anl)) (old (λ (d) (mps (inst '(o w)) `(Lsyl anr (Lsyl ,all-old ,(up d)))))) (set-at `(La1i (obl_setAt ,V ,V))))
				`(Lsyl (!! cgb_addrsI o w e) (iand ,(mps `(!! cgb_domOld e f ,(num 0)) 'anr (fst all-old))
					,(all '(o w) `(ibid
						(exp (Lmpd (mpbid ,set-at anr) (eord
							(exp (iand (mEqTrd anrl (opsSym anrr)) (!! xPut e ,obj (mpbird (Lsyl cgb_at (Lsyl anr (Lsyl anr ,(up 3)))) (orld (iand (Lsyl anl anlr) anr))))))
							(exp (iand (Lsyl anl (mpbid ,(old 2) anrr)) ,(mps `(!! cgb_domOld e f ,V) '(Lsyl anr anll) `(Lsyl anr (mpbid ,(old 2) anrr))))))))
						(exp (mpbird ,set-at (casesd
							(exp (orld (iand anr (mEqTrd (opsSym (Lsyl anl anlr)) anr))))
							(exp (orrd (iand anr (mpbird ,(old 2) (iand (Lsyl anl anlr)
								,(mps '(!! cgb_domBack e) '(iand (Lsyl anr (Lsyl anr anll)) anr) '(Lsyl anr anlr))))))))))))))))
		(define (sound-is i) (str #"A. o A. x A. y (pr o x e. " i #" -> pr o y e. " i #" -> x = y) /\ A. o A. x (pr o x e. " i
			#" -> E. k E. r E. b E. s E. d (x = yo_object k r b s d /\ (cgc_fills s r /\ (o = mz <-> (r = mz /\ b = mz)))))"))
		(theorem F cgb_soundE ((I class) (bound o x y k r b s d set)) (str "cgc_sound I -> " (sound-is "I")) 'Lid)
		(theorem F cgb_soundI ((I class) (bound o x y k r b s d set)) (str (sound-is "I") " -> cgc_sound I") 'Lid)
		(theorem F cgb_soundMore ((I H class) (v x0 y0 k0 s0 d0 set) (bound o x y k r b s d set))
			#"((cgc_sound I /\ H = yb_set I v (yo_object k0 x0 y0 s0 d0)) /\ (~ v = mz /\ ~ (x0 = mz /\ y0 = mz))) /\ cgc_fills s0 x0 -> cgc_sound H"
			(let* ((all-old '(Lsyl (!! cgb_soundE o x y k r b s d) (Lsyl anl anll))) (is (λ (d) `(Lsyl anr (Lsyl anll ,(up d))))) (at (λ (d p) `(mpbid (Lsyl cgb_at ,(is d)) ,p))))
				`(Lsyl (!! cgb_soundI o x y k r b s d) (iand
					,(all '(o x y) `(exp (exp (Lmpd ,(at 2 'anlr) (eord
						(exp (Lmpd ,(at 3 'anlr) (eord (exp (mEqTrd (Lsyl anr anlr) (opsSym anrr))) (exp (sylc absurd anrl (Lsyl anl anlr))))))
						(exp (Lmpd ,(at 3 'anlr) (eord (exp (sylc absurd (Lsyl anl anlr) anrl)) (exp ,(mps (inst '(o x y)) `(Lsyl anl (Lsyl ,all-old ,(up 4))) '(Lsyl anr anlr) 'anrr))))))))))
					,(all '(o x) `(exp (Lmpd ,(at 1 'anr) (eord
						(exp ,(put-names '() `((k ,V) (r ,V) (b ,V) (s ,V) (d ,V)) (λ (lf eq)
							(lf '(and (= x (yo_object k r b s d)) (and (cgc_fills s r) (iff (= o (mz)) (and (= r (mz)) (= b (mz))))))
								`(iand anrr (iand (Lsyl anr anll) (ibid
									(exp (sylc absurd (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anl anll)))) (mEqTrd (opsSym (Lsyl anl anlr)) anr)))
									(exp (sylc absurd (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anl anll)))) anr))))))))
						)
						(exp ,(mps (inst '(o x)) `(Lsyl anr (Lsyl ,all-old ,(up 2))) 'anrr))))))))))
		(define place #"(cgc_tile v x y P J /\ pNat y)")
		(theorem F cgb_where ((I P J H class) (v x y k s d o r b t c q n set))
			(str place " /\\ " is #" -> cgc_obj H o r b t c /\ cgc_tile o r b q n -> (o = v /\ (q = P /\ n = J)) \/ (~ o = v /\ (cgc_obj I o r b t c /\ cgc_tile o r b q n))")
			`(exp (Lmpd ,(mps 'cgb_objE 'anlr 'anrl) (eord
				(exp (orld (iand anrl ,(mps 'cgi_tileSame '(Lsyl anr (Lsyl anl anll)) `(iand
					(mpbid ,(congr 'congr_cgc_tile 'anrl (pth 'anr 'anr 'anl 'anl) (pth 'anr 'anr 'anl 'anr) same same) (Lsyl anr anlr)) (Lsyl anl (Lsyl anl anll)))))))
				(exp (orrd (iand anrl (iand anrr (Lsyl anr anlr)))))))))
		(define apart-is (λ (i p) (str #"A. v A. r A. b A. s A. d A. q A. n (cgc_obj " i #" v r b s d /\ cgc_tile v r b q n -> (~ paLT q O /\ ~ paLT " p
			#" (pAdd q n)) /\ A. w A. c A. f A. t A. e A. u A. m (cgc_obj " i #" w c f t e /\ cgc_tile w c f u m -> ~ v = w -> obl_clear q n u m))")))
		(theorem F cgb_apartI ((I O P class) (bound v r b s d q n w c f t e u m set)) (str (apart-is "I" "P") " -> cgc_apart I O P") 'Lid)
		(theorem F cgb_inside_ ((O P J class) (q n set)) #"(pNat O /\ (pNat P /\ pNat J)) /\ ((pNat q /\ pNat n) /\ (~ paLT q O /\ ~ paLT P (pAdd q n))) -> ~ paLT q O /\ ~ paLT (pAdd P J) (pAdd q n)"
			(proof (by lia :cert (((0 1)) ((1 1))))))
		(theorem F cgb_self_ ((O P J class) (q n set)) #"(pNat O /\ (pNat P /\ pNat J)) /\ ~ paLT P O -> q = P /\ n = J -> ~ paLT q O /\ ~ paLT (pAdd P J) (pAdd q n)" (proof (by lia :cert (((2 1) (0 -1)) ((0 1) (1 1))))))
		(theorem F cgb_past_ ((P class) (q n u m set)) #"q = P /\ ~ paLT P (pAdd u m) -> obl_clear q n u m"
			`(orrd (mpbird (noteqd (Lsyl congr_paLT (iand anl ,same))) anr)))
		(theorem F cgb_apartMore ((I O P J H class) (v0 x0 y0 k0 s0 d0 set) (bound v r b s d q n w c f t e u m set))
			#"((cgc_tile v0 x0 y0 P J /\ pNat y0) /\ H = yb_set I v0 (yo_object k0 x0 y0 s0 d0)) /\ ((pNat O /\ ~ paLT P O) /\ cgc_apart I O P) -> cgc_apart H O (pAdd P J)"
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (where (λ (d p) (mps 'cgb_where (g d 'anl) p))) (apart (λ (d) (g d 'anr 'anr)))
					(nats (λ (d) `(iand ,(g d 'anr 'anl 'anl) (Lsyl anr (Lsyl cgi_tileNat ,(g d 'anl 'anl 'anl))))))
					(in (λ (vars d p) (mps `(!! cgi_apartIn ,@vars) (apart d) p))))
				`(Lsyl (!! cgb_apartI v r b s d q n w c f t e u m) ,(all '(v r b s d q n) `(exp (Lmpd ,(where 1 'anr) (eord
					(exp (iand ,(mps 'cgb_self_ `(iand ,(nats 2) ,(g 2 'anr 'anl 'anr)) 'anrr)
						,(all '(w c f t e u m) `(exp (exp (Lmpd ,(where 4 'anlr) (eord
							(exp (sylc absurd anlr (mEqTrd (Lsyl anl (Lsyl anr (Lsyl anl anll))) (opsSym anrl))))
							(exp (Lsyl cgb_past_ (iand (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anll)))) (Lsyl anr ,(in '(w c f t e u m) 5 'anrr))))))))))))
					(exp (iand (Lsyl cgb_inside_ (iand ,(nats 2) (iand (Lsyl anr (Lsyl cgi_tileNat (Lsyl anr anrr))) ,(in '(v r b s d q n) 2 'anrr))))
						,(all '(w c f t e u m) `(exp (exp (Lmpd ,(where 4 'anlr) (eord
							(exp (Lsyl obl_clearSym (Lsyl cgb_past_ (iand (Lsyl anl anrr) (Lsyl anr ,(in '(v r b s d q n) 5 '(Lsyl anr (Lsyl anr (Lsyl anl anll)))))))))
							(exp ,(mps '(!! cgi_apartClear v r b s d q n w c f t e u m) (apart 5) '(Lsyl anr (Lsyl anr (Lsyl anl anll))) 'anrr 'anlr))))))))))))))))

		# -- All of it
		(theorem F pub cgb_addedStore ((I A L C O P J H class) (v x y k s d set))
			(str given " -> (cgc_low L I C /\\ (cgc_addrs I A /\\ cgc_sound I)) /\\ cgc_apart I O P -> (cgc_low L H C /\\ (cgc_addrs H (yb_set A v v) /\\ cgc_sound H)) /\\ cgc_apart H O (pAdd P J)")
			(let ((new `(iand ,(none-of 1) ,(is-of 1))) (nz `(Lsyl cgb_tileNz ,(tile-of 1))))
				`(exp (iand
					(iand
						(Lsyl cgb_lowMore (iand (iand (Lsyl anl anrl) ,(mps 'cgb_high (snd (up 1)) (tile-of 1))) ,(is-of 1)))
						(iand (Lsyl (!! cgb_addrsMore o w f e) (iand ,(pth 'anr 'anl 'anr 'anl) ,new))
							(Lsyl (!! cgb_soundMore o w e f a1 a2 a3 a4) (iand (iand (iand ,(pth 'anr 'anl 'anr 'anr) ,(is-of 1)) (iand ,nz ,(some-of 1)))
								(Lsyl (cgb_fillsRep ,(pS (num 1) (num 0))) (Lsyl anl ,(empty-of 1)))))))
					(Lsyl (!! cgb_apartMore o w e f a1 a2 a3 a4 a5 a6 b1 b2 b3 b4) (iand (iand (iand ,(tile-of 1) ,(nat-y 1)) ,(is-of 1)) (iand (iand ,(pth (up 1) 'anr 'anl 'anl) ,(pth (up 1) 'anr 'anr 'anr)) anrr)))))))
		(theorem F cgb_behind_ ((V R B U N Z P class)) #"obl_region V R B U N /\ ((pNat Z /\ pNat P) /\ (~ paLT P (pAdd U N) /\ ~ paLT Z P)) -> ~ paLT Z (pAdd U (pMul u8 R)) /\ ~ paLT Z (pAdd V B)"
			(proof (by lia :cert (((0 1) (1 -1) (2 1) (3 1)) ((1 -1) (2 1) (3 1))))))
		(theorem F cgb_within_ ((U N Q M P class)) #"((pNat U /\ pNat N) /\ ((pNat Q /\ pNat M) /\ pNat P)) /\ ((~ paLT U Q /\ ~ paLT (pAdd Q M) (pAdd U N)) /\ ~ paLT P (pAdd Q M)) -> ~ paLT P (pAdd U N)" (proof (by lia :cert ((1 1) (2 1)))))
		(theorem F cgb_partIn_ ((V R B C U M Q N class)) #"(~ paLT C B /\ obl_region V R C Q N) /\ obl_region V R B U M -> ~ paLT U Q /\ ~ paLT (pAdd Q N) (pAdd U M)" (proof (by lia :cert (((0 1) (2 -1)) ((3 1) (1 -1) (4 1))))))
		(theorem F cgb_partIn ((V R B U M Q N class)) #"cgc_tile V R B Q N /\ obl_region V R B U M -> ~ paLT U Q /\ ~ paLT (pAdd Q N) (pAdd U M)"
			(named `(Lmpd anl ,(elim '(c) '(Lsyl cgb_partIn_ (iand (iand (Lsyl anl (Lsyl anr anrl)) anrr) (Lsyl anr anl)))))))
		(theorem F cgb_oldBelow ((I O P class) (bound v r b s d u n q m set))
			#"cgc_apart I O P /\ pNat P -> cgc_obj I v r b s d /\ obl_region v r b u n -> ~ paLT P (pAdd u n)"
			`(exp (Lmpd (Lsyl (!! cgi_tileOf q m) (Lsyl anr anr)) ,(elim '(q m) `(Lsyl cgb_within_ (iand
				(iand (Lsyl obl_regionNat (Lsyl anr anlr)) (iand (Lsyl anr (Lsyl cgi_tileNat anr)) (Lsyl anr anll)))
				(iand (Lsyl cgb_partIn (iand anr (Lsyl anr anlr))) (Lsyl anr ,(mps '(!! cgi_apartIn v r b s d q m) '(Lsyl anl anll) '(iand (Lsyl anl anlr) anr))))))))))
		(def F cgb_apartOf ((V R B Z K class) (dummy u n set)) wff
			#"A. u A. n (obl_region V R B u n -> obl_clear Z K u (pMul u8 R) /\ obl_clear Z K V B)")
		(theorem F cgb_partsAt ((V R B Z K class) (bound u n set)) #"cgb_apartOf V R B Z K -> obl_region V R B u n -> obl_clear Z K u (pMul u8 R) /\ obl_clear Z K V B"
			(named (inst '(u n))))
		(theorem F cgb_spareI ((I Z K class) (bound v r b s d u n set))
			#"A. v A. r A. b A. s A. d A. u A. n (cgc_obj I v r b s d /\ obl_region v r b u n -> obl_clear Z K u (pMul u8 r) /\ obl_clear Z K v b) -> cga_spare I Z K" 'Lid)
		(theorem F pub cgb_addedSpare ((I O P J H Z K class) (v x y k s d set))
			(str "(" added #" /\ cgc_apart I O P) /\ ((pNat Z /\ pNat K) /\ ~ paLT Z P) -> cgb_apartOf v x y Z K -> cga_spare H Z K")
			(let* ((g (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (p-nat (λ (d) `(Lsyl anl (Lsyl anr (Lsyl cgi_tileNat (Lsyl ,(tile-of 0) ,(g d 'anl)))))))
					(rb (λ (s) (pth 'anr 'anr 'anl s))))
				(named `(exp (Lsyl (!! cgb_spareI o r b t c i j) ,(all '(o r b t c i j) `(exp (Lmpd ,(mps 'cgb_objE `(Lsyl ,(is-of 0) ,(g 1 'anl)) 'anrl) (eord
					(exp (mpbird (aneqd ,(congr 'congr_obl_clear same same same `(Lsyl Tmuleq2 ,(rb 'anl))) ,(congr 'congr_obl_clear same same 'anrl (rb 'anr)))
						,(mps '(!! cgb_partsAt i j) (snd (up 2)) `(mpbid ,(congr 'congr_obl_region 'anrl (rb 'anl) (rb 'anr) same same) (Lsyl anr anlr)))))
					(exp (Lsyl (anim orr orr) (Lsyl cgb_behind_ (iand (Lsyl anr anlr) (iand (iand ,(g 2 'anr 'anl 'anl) ,(p-nat 2))
						(iand ,(mps '(!! cgb_oldBelow o r b t c i j q2 q3) `(iand ,(g 2 'anl 'anr) ,(p-nat 2)) '(iand anrr (Lsyl anr anlr))) ,(g 2 'anr 'anr))))))))))))))))
		))
