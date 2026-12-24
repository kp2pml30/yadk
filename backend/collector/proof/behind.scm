# The words of the others, which the page keeps in a collection
(define-library (backend collector proof behind)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) mps congr elim)
		(prefix (only (backend collector proof launched) F) backend/collector/proof/launched:)
		(prefix (only (backend collector proof others) F) backend/collector/proof/others:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/behind"))
		(import-unit F backend/collector/proof/launched:F)
		(import-unit F backend/collector/proof/others:F)
		(define str string-append)
		(define (const k) `(La1i ,(bkM-nat k)))
		(define (view lemma p) (λ path (apply pth (cons `(Lsyl ,lemma ,p) path))))
		(define start "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(define end "(Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))))")

		# --The halves
		(define (half first apart)
			(str #"((pNat B /\ pNat S) /\ (pNat J /\ pNat Q)) /\ (" first #" /\ ((pAdd O (pMul u8 J) = P /\ ~ paLT Q P) /\ "
				#"(~ paLT (pAdd O S) (pAdd Q u8) /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S)))))) -> "
				#"((pNat O /\ pNat P) /\ (pNat T /\ pNat (pAdd T S))) /\ (" apart #" /\ "
				#"((~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000)) /\ (~ paLT u800000000000 P /\ ~ paLT u800000000000 (pAdd T S))))"))
		(theorem F cgrf_half1 ((B S J O P Q T class)) (half #"(O = pAdd B u10000 /\ T = pAdd O S)" "~ paLT T P")
			(proof (by lia :cert (#false (((3 1) (4 1) (1 -1)) ((((0 -1)) ((0 -1) (1 -1))) (((3 1) (4 1) (5 1) (0 1)) ((1 1) (5 1) (0 1)))))))))
		(theorem F cgrf_half2 ((B S J O P Q T class)) (half #"(T = pAdd B u10000 /\ O = pAdd T S)" "~ paLT O (pAdd T S)")
			(proof (by lia :cert (#false (((1 -1)) ((((0 -1) (1 -1)) ((0 -1))) (((3 1) (4 1) (5 1) (1 1) (0 1)) ((0 1) (5 1)))))))))
		(theorem F cgrf_sides ((C S B O P Q T class) (bound j set)) #"cgm_halves C S B O P Q T /\ (pNat Q /\ ~ paLT Q P) -> cgm_sides B O P T (pAdd T S)"
			(let* ((body (λ (d . path) (apply (view '(!! cgu_halvesOf j) `(Lsyl anl ,(up d))) path)))
					(given `(iand (iand ,(body 2 'anl 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anl 'anr 'anl)))
						(iand anr (iand (iand ,(pth 'anl 'anr 'anr) ,(pth 'anl 'anl 'anr 'anr)) (iand ,(body 2 'anr 'anr) ,(body 2 'anl 'anl 'anr 'anr))))))
					(by (λ (half side) (let ((p (view half given)))
						`(exp (iand (iand (iand ,(body 2 'anl 'anl 'anl 'anl) ,(p 'anl 'anl)) ,(p 'anl 'anr))
							(iand (iand (,side ,(p 'anr 'anl)) ,(p 'anr 'anr 'anl)) ,(p 'anr 'anr 'anr))))))))
				`(Lmpd ,(body 0 'anr 'anl) ,(elim '(j) `(Lmpd ,(body 1 'anl 'anr) (eord ,(by 'cgrf_half1 'orrd) ,(by 'cgrf_half2 'orld)))))))

		# --The window of the words
		(define place (str "(pAdd " start " (pMul u8 N))"))
		(theorem F cgrf_offRoots ((B R N class)) (str #"(pNat B /\ (pNat R /\ pNat N)) /\ ~ paLT N (ms R) -> ~ paLT " place " (pAdd " start " (pAdd (pMul u8 R) u8))") (proof (by lia :cert ((0 8)))))
		(theorem F cgrf_offFirst ((B N class)) (str #"pNat B /\ pNat N -> ~ paLT " place " (pAdd B u8)") (proof (by lia)))
		(theorem F cgrf_upTo ((Q Y E class)) #"((pNat Q /\ pNat Y) /\ pNat E) /\ (~ paLT Q E /\ ~ paLT E Y) -> ~ paLT Q Y" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgrf_same ((X Y class)) #"pNat X /\ pNat Y -> obl_within X Y X Y"
			`(iand Lid (iand (Lsyl cgg_self_ anl) (Lsyl cgg_self_ (sylc pAddNat anl anr)))))
		(define (place-nat b n) `(sylc pAddNat (sylc pAddNat ,b ,(const 88)) (sylc pMulNat ,(const 8) ,n)))
		(define (octets n) `(sylc pMulNat ,(const 8) ,n))
		(define (page-end b) `(sylc pAddNat ,b ,(const 65536)))
		(define behind (str
			"((cgm_ready w L C S A I B O P Q T " start #" R Z /\ (mem_raw_storeRel w Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U)) /\ "
			"cgm_both M U O P T (pAdd T S) " start #" (pAdd (pMul u8 R) u8) v x) /\ "
			#"((cgv_target P0 L0 K H F G /\ (pNat N /\ ~ paLT N (ms R))) /\ paLT (pAdd N (cgv_numOther K)) " end ") -> "
			"cgr_filed w " place " cgr_notAny (yod_ty K) G H -> cgr_filed x " place " cgr_notAny (yod_ty K) G H"))
		(theorem F cgrf_behindIn ((M W2 U L C S A I B O P Q T R Z P0 L0 K H F G N w class) (v x set) (bound n j set)) behind
			(let* ((g (λ path (apply pth (cons 'anl path)))) (ready (view '(!! cgg_readyE n) (g 'anl 'anl 'anl)))
					(halves (ready 'anl 'anl 'anl)) (q-is (ready 'anl 'anl 'anr 'anl)) (b (fst `(Lsyl cgg_page ,halves))) (r (ready 'anr 'anr 'anl 'anl))
					(target (g 'anr 'anl 'anl)) (n (g 'anr 'anl 'anr 'anl)) (v `(Lsyl anr (Lsyl cgv_ranksRank ,(pth target 'anr 'anr))))
					(at (place-nat b n)) (size (octets v)) (window `(iand ,at ,size)) (inside `(iand (Lsyl cgv_targetInside (iand ,target (iand (Lsyl cgrf_same ,window) ,window))) ,window))
					(in-page `(Lsyl cgpk_nextRow_ (iand (iand ,b (iand ,n ,v)) ,(g 'anr 'anr))))
					(off-q `(orld (Lsyl cgrf_upTo (iand (iand (iand ,(fst q-is) (sylc pAddNat ,at ,size)) ,(page-end b))
						(iand ,(pth `(Lsyl cgpk_halvesBehind (iand ,halves ,q-is)) 'anr 'anl) ,(pth in-page 'anr 'anr))))))
					(stored (λ (nat off store p) (mps 'cgr_othersStore `(iand ,inside (iand (iand ,nat ,off) ,store)) p))))
				`(exp ,(mps 'cgr_othersKept
					`(iand (iand (iand ,(g 'anl 'anr) (Lsyl (!! cgrf_sides j) (iand ,halves ,q-is))) (iand (sylc pAddNat ,b ,(const 88)) (sylc pAddNat ,(octets r) ,(const 8))))
						(iand ,inside (iand ,in-page (orrd (Lsyl cgrf_offRoots (iand (iand ,b (iand ,r ,n)) ,(g 'anr 'anl 'anr 'anr)))))))
					(stored b `(orrd (Lsyl cgrf_offFirst (iand ,b ,n))) (g 'anl 'anl 'anr 'anr) (stored (fst q-is) off-q (g 'anl 'anl 'anr 'anl) 'anr))))))
		(theorem F pub cgrf_behind ((M W2 U L C S A I B O P Q T R Z P0 L0 K H F G N w class) (v x set)) behind (named '(!! cgrf_behindIn n j)))

		# --Both targets
		(define any-first "(sx_Cons sx_oAny VS)")
		(define any1 (str "(cgv_numAny " any-first ")"))
		(define roots (str "(pAdd " any1 " (cgv_numAny S2))"))
		(define others1 (str "(ms " roots ")"))
		(define others2 (str "(ms (pAdd " roots " (cgv_numOther " any-first ")))"))
		(define (at-word n) (str "(pAdd " start " (pMul u8 " n "))"))
		(theorem F cgrf_afterRoots ((R V class)) #"pNat R /\ pNat V -> ~ paLT (ms (pAdd R V)) (ms R)" (proof (by lia)))
		(theorem F cgrf_fromNone ((N E class)) #"(pNat N /\ pNat E) /\ paLT N E -> paLT (pAdd mz N) E" (proof (by lia :cert ((0 1)))))
		(theorem F cgrf_collectedE ((M W L C S A I B O P Q T K1 K2 W1 W2 C1 C2 S1 H1 F1 G1 E1 S2 H2 F2 G2 E2 u w z n v g class) (bound k set)) (str
			#"cgg_collected M W L C S A I B O P Q T K1 K2 W1 W2 C1 C2 S1 H1 F1 G1 E1 S2 H2 F2 G2 E2 u w z n v g -> "
			#"(((cgv_paged M W B u w /\ cgv_saved w B K1 K2 W1 W2 C1 C2 S1 H1 F1 G1 S2 H2 F2 G2) /\ (cgr_rooted z mz F1 E1 /\ cgr_rooted z (cgv_numAny S1) F2 E2)) /\ "
			"((cgm_ready w L C S A I B O P Q T " start #" (pAdd (cgv_numAny S1) (cgv_numAny S2)) z /\ mem_raw_storeRel w Q u8 mz n) /\ "
				"cgm_collected M n L C S A I B O P T " start #" (pAdd (cgv_numAny S1) (cgv_numAny S2)) z v g)) /\ E. k (obl_space w P k /\ pAdd P k = Q)") 'Lid)
		(define sizes #"((sx_isList sxt_OTy VS /\ sx_isList sxt_OTy S2) /\ paLT (pAdd (natv (list_len VS)) (natv (list_len S2))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))))")
		(define target1 (str "cgv_target P0 L0 " any-first " H1 F1 G1"))
		(define target2 "cgv_target P0 L0 S2 H2 F2 G2")
		(define (from-page targets) (str "(" sizes #" /\ " targets #") /\ "
			"((cgg_collected M W L C S A I B O P Q T K1 K2 W1 W2 C1 C2 " any-first #" H1 F1 G1 E1 S2 H2 F2 G2 E2 u w z n v g /\ mem_raw_storeRel n B u8 T U) /\ "
			"cgm_both M U O P T (pAdd T S) " start " (pAdd (pMul u8 " roots ") u8) r x) -> "))
		(define filed1 (str "cgr_filed x " (at-word others1) " cgr_notAny (yod_ty " any-first ") G1 H1"))
		(define filed2 (str "cgr_filed x " (at-word others2) " cgr_notAny (yod_ty S2) G2 H2"))
		(define spots1 (str "(cgr_spots " (at-word "mz") #" F1 /\ cgr_spots " (at-word others1) " G1)"))
		(define spots2 (str "(cgr_spots " (at-word any1) #" F2 /\ cgr_spots " (at-word others2) " G2)"))
		# the proof for 1 target, by its SIDE
		(define (outlasts side)
			(let* ((given (view '(!! cgrf_collectedE k) '(Lsyl anl (Lsyl anl anr)))) (ready-is (given 'anl 'anr 'anl 'anl)) (ready (view '(!! cgg_readyE i) ready-is))
					(filed (view 'cgg_savedE (given 'anl 'anl 'anl 'anr))) (page `(Lsyl cgg_page ,(ready 'anl 'anl 'anl))) (b (fst page))
					(sums (view 'cgpk_sizes '(Lsyl anl anl))) (rows (view 'cgpk_rows_ (sums)))
					(n1 (sums 'anl 'anl 'anl)) (v1 (sums 'anl 'anl 'anr)) (n2 (sums 'anl 'anr 'anl)) (v2 (sums 'anl 'anr 'anr)) (r `(sylc pAddNat ,n1 ,n2)) (r1 `(sylc pAddNat ,r ,v1))
					(target '(Lsyl anr anl))
					(kept (λ (n past)
						(mps 'cgrf_behind `(iand (iand (iand ,ready-is (iand ,(given 'anl 'anr 'anl 'anr) ,(pth 'anr 'anl 'anr))) ,(pth 'anr 'anr))
								(iand (iand ,target (iand (Lsyl pSuccNat ,n) ,past)) ,(rows 'anr side)))
							(filed 'anr 'anr 'anr side))))
					# C words from the number A on end at an address
					(high (λ (a c lt) `(iand ,(place-nat b a) (Lsyl cgrf_upTo (iand (iand (iand ,(const (expt 2 47)) (sylc pAddNat ,(place-nat b a) ,(octets c))) ,(page-end b))
						(iand ,(snd page) ,(pth `(Lsyl cgpk_nextRow_ (iand (iand ,b (iand ,a ,c)) ,lt)) 'anr 'anr)))))))
					(spots (λ (roots n other) `(Lsyl cgv_targetSpots (iand ,target (iand ,roots ,(high `(Lsyl pSuccNat ,n) other (rows 'anr side))))))))
				(named (if (eq? side 'anl)
					`(iand ,(kept r `(Lsyl cgg_self_ (Lsyl pSuccNat ,r))) ,(spots (high (const 0) n1 `(Lsyl cgrf_fromNone (iand (iand ,n1 ,(const 8181)) ,(rows 'anl 'anl)))) r v1))
					`(iand ,(kept r1 `(Lsyl cgrf_afterRoots (iand ,r ,v1))) ,(spots (high n1 n2 (rows 'anl 'anr)) r1 v2))))))
		(theorem F cgrf_outlasts1 ((M W L C S A I B O P Q T K1 K2 W1 W2 C1 C2 VS H1 F1 G1 E1 S2 H2 F2 G2 E2 U P0 L0 u w z n v g class) (r x set))
			(str (from-page target1) filed1 #" /\ " spots1) (outlasts 'anl))
		(theorem F cgrf_outlasts2 ((M W L C S A I B O P Q T K1 K2 W1 W2 C1 C2 VS H1 F1 G1 E1 S2 H2 F2 G2 E2 U P0 L0 u w z n v g class) (r x set))
			(str (from-page target2) filed2 #" /\ " spots2) (outlasts 'anr))
		(theorem F pub cgrf_lasting ((M W L C S A I B O P Q T K1 K2 W1 W2 C1 C2 VS H1 F1 G1 E1 S2 H2 F2 G2 E2 U P0 L0 u w z n v g class) (r x set))
			(str (from-page (str "(" target1 #" /\ " target2 ")")) "(" filed1 #" /\ " filed2 #") /\ (" spots1 #" /\ " spots2 ")")
			(let ((one '(Lsyl cgrf_outlasts1 (iand (iand anll (Lsyl anl anlr)) anr))) (two '(Lsyl cgrf_outlasts2 (iand (iand anll (Lsyl anr anlr)) anr))))
				`(iand (iand ,(fst one) ,(fst two)) (iand ,(snd one) ,(snd two)))))
		))
