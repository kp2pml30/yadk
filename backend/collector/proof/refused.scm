# An object without room: from the end of the collection to the program in its 2nd target
(define-library (backend collector proof refused)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all halves)
		(only (backend collector proof walktac) bv64)
		(prefix (only (backend collector proof carried) F) backend/collector/proof/carried:)
		(prefix (only (backend collector proof behind) F) backend/collector/proof/behind:)
		(prefix (only (backend collector proof settled) F) backend/collector/proof/settled:)
		(prefix (only (backend collector proof ghosts) F) backend/collector/proof/ghosts:)
		(prefix (only (backend collector proof ahead) F) backend/collector/proof/ahead:)
		(prefix (only (backend collector proof rejoined) F) backend/collector/proof/rejoined:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/refused"))
		(import-unit F backend/collector/proof/carried:F)
		(import-unit F backend/collector/proof/behind:F)
		(import-unit F backend/collector/proof/settled:F)
		(import-unit F backend/collector/proof/ghosts:F)
		(import-unit F backend/collector/proof/ahead:F)
		(import-unit F backend/collector/proof/rejoined:F)
		(define str string-append)
		(define (const k) `(La1i ,(bkM-nat k)))
		(define word (pS bv64 V))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define (from1 s) `(ax_mp ,s sxd_from1Set))

		# --The state of the ghost after a collection
		(theorem F cgrf_envUp ((A G T class)) "cgf_env A G T -> cgf_env A (sxd_from1 G) (sxd_from1 T)"
			(let ((way (λ (lemma other)
					`(Lmpd (Lsyl (bi1i (!! sxd_from1At l)) anr) ,(elim '(l) `(Lmpd ,(mps lemma (up 2) 'anrr) (!! eximd ,other (exp
						(iand anrl (mpbird (Lsyl obl_fromUp ,(fst (at 2 1))) anrr))))))))))
				(named (halves 'i 'v 'w (way '(!! cgf_envT l v w) 'w) (way '(!! cgf_envF l v w) 'v)))))
		(theorem F cgrf_nearMoved ((A W V E Y class) (h m y i n f j q set) (hE "xSet E") (hY "xSet Y"))
			#"(cgf_near A W h m y i n (sxd_from1 E) /\ (cgf_heap f i j /\ cgf_env f (sxd_from1 E) (sxd_from1 Y))) /\ obl_split q m V -> cgf_near (cgf_after A f) V h m y j q (sxd_from1 Y)"
			(of-names `((t ,(from1 'hE)) (s ,(from1 'hY)))
				'(imp (and (and (cgf_near A W h m y i n t) (and (cgf_heap f i j) (cgf_env f t s))) (obl_split q m V)) (cgf_near (cgf_after A f) V h m y j q s))
				'cgh_nearMoved))
		(theorem F cgrf_statesC ((A B V class) (r s set)) "A = B -> (cgf_states A V r s <-> cgf_states B V r s)" (proof (by congr)))
		(theorem F cgrf_state ((A W V E Y class) (h m y i n f j q k o r s set) (hE "xSet E") (hY "xSet Y"))
			(str #"((cgf_near A W h m y i n (sxd_from1 E) /\ obl_split q m V) /\ (cgf_heap f i j /\ cgf_env f E Y)) /\ "
				#"(o = cgf_after A f /\ (r = yo_state h m y k /\ s = yo_state j q (sxd_from1 Y) k)) -> cgf_states o V r s")
			`(mpbird (Lsyl cgrf_statesC anrl) (Lsyl (cgf_statesI ,V ,(from1 'hY) ,V) (iand
				(Lsyl (cgrf_nearMoved hE hY) (iand (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) (Lsyl cgrf_envUp ,(pth 'anl 'anr 'anr)))) ,(pth 'anl 'anl 'anr)))
				anrr))))

		# --The 2nd target finds its values
		(define start "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(define any1 "(cgv_numAny (sx_Cons sx_oAny VS))")
		(define roots (str "(pAdd " any1 " (cgv_numAny S2))"))
		(define others2 (str "(ms (pAdd " roots " (cgv_numOther (sx_Cons sx_oAny VS))))"))
		(define (behind-start n) (str "(pAdd " start " (pMul u8 " n "))"))
		(define (from-start n) (str "(pAdd (pMul u8 " n ") " start ")"))
		(define given (str
			#"(((cgm_matched X Y Z /\ yb_layout Z D) /\ (pr J (sxd_block (cg_reload S2)) e. Z /\ (pr J W2 e. D /\ pr (ms N) C2 e. D))) /\ "
				#"((pr b (pr mz (yo_state h m y j)) e. yo_step (yod_prog X) /\ cgf_near a M0 h m y i k (sxd_from1 E2)) /\ yo_enters (yod_prog X) N (sxd_from1 E2) j)) /\ "
			#"((((sx_isList sxt_OTy VS /\ sx_isList sxt_OTy S2) /\ "
				#"paLT (pAdd (natv (list_len VS)) (natv (list_len S2))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))) /\ "
				#"((cgv_page B /\ cgv_target Z D S2 H2 F2 G2) /\ (cgr_shown L A E2 H2 /\ (abp_ybMap E2 /\ yb_types E2 = yod_ty S2)))) /\ "
			"(cgg_collected m W L (natv (sx_arg1 R)) (natv (sx_arg2 R)) A i B O P Q T K1 K2 W1 W2 C1 C2 (sx_Cons sx_oAny VS) H1 F1 G1 E1 S2 H2 F2 G2 E2 u w z n v g "
				#"/\ mem_raw_storeRel n B u8 T U))"))
		(define free (str #"((obl_store r p s L c g q /\ (obl_split p m d /\ cgm_extra d L (natv (sx_arg1 R)) (natv (sx_arg2 R)) c s g q)) /\ (cgf_heap f i s /\ cgc_addrs s c)) /\ "
			"(cgm_both m U O P T (pAdd T (natv (sx_arg2 R))) " start " (pAdd (pMul u8 " roots #") u8) r x /\ cgc_sent x L f " start " z " roots ")"))
		(define arrived (str #"(cgf_env f E2 e /\ (abp_ybMap e /\ yb_types e = yod_ty S2)) /\ (cgr_stored Z D r " (behind-start any1) " " (behind-start others2) #" (yod_ty S2) F2 G2 t /\ cgr_shown L c e t)"))
		(define (is-given d . path) (apply pth (cons (up d) (append '(anl) path))))
		(define (is-free d . path) (apply pth (cons (up d) (append '(anr) path))))
		(define (sizes d) (is-given d 'anr 'anl 'anl))
		(define (list2 d) (is-given d 'anr 'anl 'anl 'anl 'anr))
		(define (target d) (is-given d 'anr 'anl 'anr 'anl 'anr))
		(define (counts d . path) (apply pth (cons `(Lsyl cgpk_sizes ,(sizes d)) path)))
		(define (page-nat d) `(Lsyl anl ,(is-given d 'anr 'anl 'anr 'anl 'anl)))
		(define (start-nat d) `(sylc pAddNat ,(page-nat d) ,(const 88)))
		(define (others-nat d) `(Lsyl pSuccNat (sylc pAddNat (sylc pAddNat ,(counts d 'anl 'anl 'anl) ,(counts d 'anl 'anr 'anl)) ,(counts d 'anl 'anl 'anr))))
		(theorem F cgrf_pageNat ((B class)) "cgv_page B -> pNat B" 'anl)
		(theorem F cgrf_arrived ((X Y Z R D L N J M0 W A B O P Q T K1 K2 W1 W2 C1 C2 VS H1 F1 G1 E1 S2 H2 F2 G2 E2 U class) (b a h m y i k j u w z n v g r q f s c p d x set) (bound e t l i1 set))
			(str "(" given #") /\ (" free ") -> E. e E. t (" arrived ")")
			(let* ((collected (λ path (apply pth (cons `(Lsyl (!! cgrf_collectedE l) ,(is-given 0 'anr 'anr 'anl)) path))))
					(ready (λ path (apply pth (cons `(Lsyl (!! cgg_readyE i1) ,(collected 'anl 'anr 'anl 'anl)) path))))
					(words (λ path (apply pth (cons `(Lsyl cgrf_outlasts2 (iand (iand ,(sizes 0) ,(target 0)) (iand ,(is-given 0 'anr 'anr) ,(is-free 0 'anr 'anl)))) path))))
					(rank (λ (side) `(Lsyl anl (Lsyl cgv_ranksRank ,(pth (target 0) 'anr side))))))
				`(Lsyl (!! cgrf_carried e t) (iand
					(iand
						(iand (iand ,(is-free 0 'anl 'anr) (iand ,(is-free 0 'anr 'anr) ,(ready 'anr 'anr 'anl 'anr)))
							(iand (iand ,(collected 'anl 'anl 'anr 'anr) (Lsyl anl (Lsyl anl (Lsyl cgv_targetCovers (iand ,(list2 0) ,(target 0)))))) ,(is-given 0 'anr 'anl 'anr 'anr 'anl)))
						(iand ,(is-given 0 'anr 'anl 'anr 'anr 'anr) (Lsyl cgpk_typesFill ,(list2 0))))
					(iand (iand ,(is-free 0 'anr 'anl 'anl) ,(fst (target 0)))
						(iand (iand (iand ,(rank 'anl) ,(rank 'anr)) (iand ,(start-nat 0) ,(counts 0 'anl 'anl 'anl)))
							(iand ,(words 'anr 'anl) (iand ,(words 'anr 'anr) ,(words 'anl)))))))))

		# --On to the program
		(theorem F cgrf_turned ((B N class)) (str #"pNat B /\ pNat N -> " (from-start "N") " = " (behind-start "N")) (proof (by lia)))
		(theorem F cgrf_storedC ((P0 L0 U X Y O Q T F K H class)) #"X = Y /\ O = Q -> (cgr_stored P0 L0 U X O T F K H <-> cgr_stored P0 L0 U Y Q T F K H)" (proof (by congr)))
		(define leads (str "cgr_leads Z D (cgmk_ahead (yod_prog X) (cgm_rel R Y L)) W2 r (sxd_from1 (cgr_w g (cgr_w q (cgr_w " (from-start any1) " (cgr_w " (from-start others2) " (cgr_w C2 mz)))))) b"))
		(theorem F cgrf_onward ((X Y Z R D L N J M0 W A B O P Q T K1 K2 W1 W2 C1 C2 VS H1 F1 G1 E1 S2 H2 F2 G2 E2 U class) (b a h m y i k j u w z n v g r q f s c p d x e t set) (bound o l z1 set)
				(hN "xSet N") (hJ "xSet J") (hE "xSet E2") (hC "xSet C2"))
			(str "((" given #") /\ (" free #")) /\ (" arrived ") -> " leads)
			(let* ((turned (λ (d n) `(Lsyl cgrf_turned (iand ,(page-nat d) ,n)))) (sum 'cge_sumSet)
					# the names come after the 3 parts of the context
					(o-is (at 3 1)) (l-is (at 3 2)) (z-is 'anr) (here (λ path (apply pth (cons (at 4 1) path)))))
				`(!! opsUse o (La1i cgf_afterSet) (!! opsUse l (La1i ,(pS V V V V)) (!! opsUse z1 (La1i ,(pS V V (from1 V) V))
					(Lsyl (cgmk_aheadLeads ,V ,(from1 (cons-set word (cons-set word (cons-set (pS bv64 sum) (cons-set (pS bv64 sum) (cons-set (pS bv64 'hC) (num 0))))))))
						(iand (sylc xElL (Lsyl xEq2 (sylc xPairEq ,same (opsSym ,l-is))) ,(is-given 4 'anl 'anr 'anl 'anl))
							(Lsyl (cgrj_loaded hN hJ ,V ,V ,sum ,sum hC) (iand
								(iand (iand ,(is-given 4 'anl 'anl 'anl) (iand ,(is-free 4 'anl 'anl 'anl) ,(is-free 4 'anl 'anl 'anr 'anr)))
									(iand (iand ,(list2 4) ,(is-given 4 'anl 'anl 'anr 'anl)) ,(is-given 4 'anl 'anl 'anr 'anr)))
								(iand
									(iand (iand (mpbird (Lsyl cgrf_storedC (iand ,(turned 4 (counts 4 'anl 'anl 'anl)) ,(turned 4 (others-nat 4)))) ,(here 'anr 'anl))
											(Lsyl anr (Lsyl cgv_targetCovers (iand ,(list2 4) ,(target 4)))))
										(iand ,(here 'anr 'anr) ,(here 'anl 'anr 'anr)))
									(iand (mpbid (Lsyl cgf_entersSame (Lsyl cgrf_envUp ,(here 'anl 'anl))) ,(is-given 4 'anl 'anr 'anr))
										(iand ,z-is (Lsyl (cgrf_state hE ,V) (iand
											(iand (iand ,(is-given 4 'anl 'anr 'anl 'anr) ,(is-free 4 'anl 'anl 'anr 'anl)) (iand ,(is-free 4 'anl 'anr 'anl) ,(here 'anl 'anl)))
											(iand ,o-is (iand ,l-is ,z-is))))))))))))))))
		(theorem F cgrf_freeE ((M U L C S A I O P T X R Z n g D class) (bound f s c p d x set)) (str
			#"cgd_free M U L C S A I O P T X R Z n g D -> E. f E. s E. c E. p E. d E. x (((obl_store n p s L c g D /\ (obl_split p M d /\ cgm_extra d L C S c s g D)) /\ "
			#"(cgf_heap f I s /\ cgc_addrs s c)) /\ (cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) n x /\ cgc_sent x L f X Z R))") 'Lid)
		(theorem F pub cgrf_refused ((X Y Z R D L N J M0 W A B O P Q T K1 K2 W1 W2 C1 C2 VS H1 F1 G1 E1 S2 H2 F2 G2 E2 U class) (b a h m y i k j u w z n v g set) (bound r q set) (hN "xSet N") (hJ "xSet J") (hE "xSet E2") (hC "xSet C2"))
			(str given " -> A. r A. q (cgd_free m U L (natv (sx_arg1 R)) (natv (sx_arg2 R)) A i O P T " start " " roots " z r g q -> " leads ")")
			(named (all '(r q) `(exp (Lmpd (Lsyl (!! cgrf_freeE f s c p d x) anr) ,(elim '(f s c p d x)
				`(Lmpd (Lsyl (!! cgrf_arrived e t l i1) (iand anll anr)) ,(elim '(e t)
					'(Lsyl (!! cgrf_onward o l z1 hN hJ hE hC) (iand (iand (Lsyl anl anll) anlr) anr))))))))))
		))
