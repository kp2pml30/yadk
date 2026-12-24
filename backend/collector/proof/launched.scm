# From the block that saves the arguments of a `ref_new` to the end of the collection it asks for
(define-library (backend collector proof launched)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof save) F) backend/collector/proof/save:)
		(prefix (only (backend collector proof readied) F) backend/collector/proof/readied:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/launched"))
		(import-unit F backend/collector/proof/save:F)
		(import-unit F backend/collector/proof/readied:F)
		(define str string-append)
		(define (uses names p body) `(Lmpd ,p ,(elim names body)))
		(define (view lemma path p) (apply pth (cons `(Lsyl ,lemma ,p) path)))

		(define any-first "(sx_Cons sx_oAny VS)")
		(define roots-at "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(define (saved w s1) (str "cgv_saved " w " B R K W1 W2 C1 C2 " s1 " H1 F1 K1 S2 H2 F2 K2"))
		(define collected-body (str
			#"(((cgv_paged M W B u w /\ " (saved "w" "S1") #") /\ (cgr_rooted z mz F1 E1 /\ cgr_rooted z (cgv_numAny S1) F2 E2)) /\ "
			"((cgm_ready w L C S A I B O P Q T " roots-at #" (pAdd (cgv_numAny S1) (cgv_numAny S2)) z /\ mem_raw_storeRel w Q u8 mz n) /\ "
				"cgm_collected M n L C S A I B O P T " roots-at " (pAdd (cgv_numAny S1) (cgv_numAny S2)) z v g)) /\\ E. k (obl_space w P k /\\ pAdd P k = Q)"))
		(def F cgg_collected ((M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g class) (dummy k set)) wff collected-body)
		(define (collected s1) (str "cgg_collected M W L C S A I B O P Q T R K W1 W2 C1 C2 " s1 " H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g"))
		(theorem F cgg_collectedI ((M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g class) (bound k set)) (str collected-body " -> " (collected "S1")) 'Lid)
		(theorem F cgg_collectedE ((M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g class) (bound k set)) (str (collected "S1") " -> " collected-body) 'Lid)

		# --What the run goes on with, folded
		(define goes-body (str "A. u A. w A. z A. n A. v A. g (" (collected "S1") " -> cgr_ok P0 L0 R0 N v (sxd_from1 (cgr_w B (cgr_w g mz))) b)"))
		(define (goes n c s s1) (str "cgg_goesOn P0 L0 R0 " n " M W L " c " " s " A I B O P Q T R K W1 W2 C1 C2 " s1 " H1 F1 K1 E1 S2 H2 F2 K2 E2 b"))
		(def F local cgg_goesOn ((P0 L0 R0 N M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b set) (dummy u w z n v g set)) wff goes-body)
		(theorem F cgg_goesOnI ((P0 L0 R0 N M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b set) (bound u w z n v g set))
			(str goes-body " -> " (goes "N" "C" "S" "S1")) 'Lid)
		(theorem F cgg_goesOnE ((P0 L0 R0 N M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b set) (bound u w z n v g set))
			(str (goes "N" "C" "S" "S1") " -> " goes-body) 'Lid)
		(theorem F cgg_goesOnAt ((P0 L0 R0 N M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b set) (bound u w z n v g set))
			(str (goes "N" "C" "S" "S1") " -> " (collected "S1") " -> cgr_ok P0 L0 R0 N v (sxd_from1 (cgr_w B (cgr_w g mz))) b")
			`(Lsyl ,(inst '(u w z n v g)) (!! cgg_goesOnE u w z n v g)))

		# --What the definitions say
		(theorem F cgg_halvesE ((C S B O P Q T class) (bound j set)) (str
			#"cgm_halves C S B O P Q T -> (((pNat B /\ pNat S) /\ (~ paLT B C /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S))))) /\ "
				#"((O = pAdd B u10000 /\ T = pAdd O S) \/ (T = pAdd B u10000 /\ O = pAdd T S))) /\ "
			#"(E. j (pNat j /\ pAdd O (pMul u8 j) = P) /\ ~ paLT (pAdd O S) (pAdd Q u8))") 'Lid)
		(theorem F cgg_pageE ((E S B O Q T class) (bound n set)) (str
			#"cgm_page E S B O Q T -> (mem_raw_readable E B u10000 /\ (cgc_word E B O /\ cgc_word E Q B)) /\ "
			#"(E. n (obl_space E (pAdd Q u8) n /\ pAdd (pAdd Q u8) n = pAdd O S) /\ obl_space E T S)") 'Lid)
		(theorem F cgg_readyE ((U L C S A I B O P Q T X R Z class) (bound n set)) (str
			#"cgm_ready U L C S A I B O P Q T X R Z -> ((cgm_halves C S B O P Q T /\ ((pNat Q /\ ~ paLT Q P) /\ E. n (mem_raw_readable U O n /\ pAdd O n = P))) /\ "
				#"(cgm_page U S B O Q T /\ cgc_rest U L C A I O P)) /\ "
			#"((X = pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))) /\ cgc_word U (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pMul u8 R)) /\ "
				#"((pNat R /\ cgc_fills Z R) /\ (obl_within X (pAdd (pMul u8 R) u8) B u10000 /\ cgc_unsent U L A X Z mz)))") 'Lid)
		(theorem F cgg_savedE ((w B R K W1 W2 C1 C2 S1 H1 F1 K1 S2 H2 F2 K2 class)) (str (saved "w" "S1")
			" -> cgv_head w B R K (pAdd (cgv_numAny S1) (cgv_numAny S2)) (cgv_numAny S1) (cgv_numOther S1) W1 W2 C1 C2"
			#" /\ cgv_filed w " roots-at " (pAdd (cgv_numAny S1) (cgv_numAny S2)) (cgv_numAny S1) (cgv_numOther S1) S1 H1 F1 K1 S2 H2 F2 K2") 'Lid)
		(theorem F cgg_addrs ((U L C A I O P class)) "cgc_rest U L C A I O P -> cgc_addrs I A" '(Lsyl anl (Lsyl anr (Lsyl anl anl))))
		(theorem F cgg_split ((M W B u w class)) "cgv_paged M W B u w -> obl_split u M w" 'anll)
		(theorem F cgg_wordRead ((U Q X class)) "cgc_word U Q X -> mem_raw_readable U Q u8" '(Lsyl anr anl))
		(theorem F cgg_bits0 () "yb_bits u40 mz" `(ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 48))) obl_bits48))
		(theorem F cgg_low_ ((B S class)) #"(pNat B /\ pNat S) /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S))) -> ~ paLT u800000000000 (pAdd B u10000)" (proof (by lia :cert ((0 1)))))
		(theorem F cgg_page ((C S B O P Q T class)) "cgm_halves C S B O P Q T -> cgv_page B"
			(let ((at (λ path (view '(!! cgg_halvesE j) (append '(anl anl) path) 'Lid)))) (named `(iand ,(at 'anl 'anl) (Lsyl cgg_low_ (iand ,(at 'anl) ,(at 'anr 'anr)))))))
		# the objects start behind the page
		(theorem F cgg_past_ ((O Z K P class)) #"((pNat O /\ pNat Z) /\ ~ paLT O Z) /\ (pNat K /\ pAdd O K = P) -> ~ paLT P Z" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgg_self_ ((Z class)) "pNat Z -> ~ paLT Z Z" (proof (by lia)))
		(theorem F cgg_start ((B S O T class))
			#"(pNat B /\ pNat S) /\ ((O = pAdd B u10000 /\ T = pAdd O S) \/ (T = pAdd B u10000 /\ O = pAdd T S)) -> (pNat O /\ pNat (pAdd B u10000)) /\ ~ paLT O (pAdd B u10000)"
			(let* ((end (λ (d) `(sylc pAddNat ,(pth (up d) 'anl 'anl) (La1i ,(bkM-nat #x10000))))) (self (λ (d) `(Lsyl cgg_self_ ,(end d)))) (s-nat (pth (up 1) 'anl 'anr))
					(to (λ (is p) `(mpbird (noteqd (Lsyl word_ltCongL ,is)) ,p))) (t-nat `(mpbird (Lsyl obl_natC anrl) ,(end 1))))
				`(iand (iand
						(Lmpd anr (eord (exp (mpbird (Lsyl obl_natC anrl) ,(end 1))) (exp (mpbird (Lsyl obl_natC anrr) (sylc pAddNat ,t-nat ,s-nat)))))
						,(end 0))
					(Lmpd anr (eord (exp ,(to 'anrl (self 1)))
						(exp (Lsyl cgg_past_ (iand (iand (iand ,t-nat ,(end 1)) ,(to 'anrl (self 1))) (iand ,s-nat (opsSym anrr))))))))))
		(theorem F cgg_past ((C S B O P Q T class)) #"cgm_halves C S B O P Q T -> ~ paLT P (pAdd B u10000)"
			(let ((at (λ path (view '(!! cgg_halvesE j) path 'Lid))))
				(named `(Lmpd ,(at 'anr 'anl) (!! opsElim j (exp (Lsyl cgg_past_ (iand (Lsyl cgg_start (Lsyl (iand (Lsyl anl anl) anr) (Lsyl anl (Lsyl (!! cgg_halvesE i) anl))))
					(iand (sylc pMulNat (La1i ,(bkM-nat 8)) anrl) anrr)))))))))
		(theorem F cgg_spaceC ((U G E class) (l k set)) #"k = l -> (obl_space U G k /\ pAdd G k = E <-> obl_space U G l /\ pAdd G l = E)" (proof (by congr)))
		(theorem F cgg_free ((M W B P Q class) (u w set) (bound h k set))
			#"(cgv_paged M W B u w /\ cgv_page B) /\ ~ paLT P (pAdd B u10000) -> E. h (obl_space W P h /\ pAdd P h = Q) -> E. k (obl_space w P k /\ pAdd P k = Q)"
			`(!! opsElim h (exp (!! xPut k ,V (mpbird (Lsyl cgg_spaceC anr) (Lsyl (iand ,(mps 'cgv_pagedSpace `(iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr))) 'anrl) anrr) anl))))))

		# --The run
		(define behind "(natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))))")
		(define given (str
			#"((((cgr_has P0 L0 N0 (natv J) (cg_save J N0 " any-first #" S2) /\ sx_isNat J) /\ sxd_block (cg_save J N0 " any-first #" S2) = pr (yb_types G) k) /\ "
				#"((sx_isList sxt_OTy VS /\ sx_isList sxt_OTy S2) /\ paLT (pAdd (natv (list_len VS)) (natv (list_len S2))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))))) /\ "
				#"(cgm_passes P0 L0 N0 C S /\ ((sx_isNat S /\ sx_isNat C) /\ yb_bits u40 (natv C)))) /\ "
			#"((((((obl_split m M W /\ cgm_halves (natv C) (natv S) B O P Q T) /\ ((pNat Q /\ ~ paLT Q P) /\ E. h (mem_raw_readable W O h /\ pAdd O h = P))) /\ "
				#"(cgm_page W (natv S) B O Q T /\ cgc_rest W L (natv C) A I O P)) /\ E. h (obl_space W P h /\ pAdd P h = Q)) /\ cgv_enters m G B P Q R K C1 C2 " any-first #" H1 S2 H2) /\ "
			#"(((cgv_blockWord P0 L0 (ms (natv J)) W1 /\ cgv_blockWord P0 L0 (ms (ms (natv J))) W2) /\ (cgv_target P0 L0 " any-first #" H1 F1 K1 /\ cgv_target P0 L0 S2 H2 F2 K2)) /\ "
				#"((cgr_shown L A E1 H1 /\ cgr_shown L A E2 H2) /\ (((abp_ybMap E1 /\ yb_types E1 = yod_ty " any-first #") /\ (abp_ybMap E2 /\ yb_types E2 = yod_ty S2)) /\ pr mz (pr yo_any (yo_ofObj mz)) e. E1))))"))
		(define onward (goes behind "(natv C)" "(natv S)" any-first))
		# from a proof of what is given
		(define (part . path) (λ (hyp) (apply hyp path)))
		(define save-part (part 'anl 'anl)) (define sizes (part 'anl 'anl 'anr)) (define passes (part 'anl 'anr)) (define arena (part 'anr 'anl 'anl 'anl)) (define free (part 'anr 'anl 'anl 'anr)) (define blocks (part 'anr 'anr 'anl))
		(define targets (part 'anr 'anr 'anl 'anr)) (define ghosts (part 'anr 'anr 'anr)) (define halves (part 'anr 'anl 'anl 'anl 'anl 'anl 'anr)) (define page (part 'anr 'anl 'anl 'anl 'anr 'anl))
		(define (is-page hyp) `(Lsyl cgg_page ,(halves hyp)))
		(define (can-read hyp) `(iand ,(is-page hyp) ,(view '(!! cgg_pageE n) '(anl anl) (page hyp))))

		(theorem F cgg_filled ((P0 L0 R0 J N0 C S M W L A I B O P Q T G R K W1 W2 C1 C2 VS H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b k m set) (bound u w z n v g h i set) (hI #"xSet I"))
			(str "((" given #" /\ " onward #") /\ cgv_paged M W B u w) /\ " (saved "u" any-first) " -> cgr_ok P0 L0 R0 (natv N0) u (sxd_from1 (cgr_w P (cgr_w Q mz))) b")
			(let* ((hyp (λ (d) (λ path (apply pth (cons (up d) (append '(anl anl anl) path)))))) (paged (λ (d) (pth (up d) 'anl 'anr)))
					(saved-w (λ (d . path) (view 'cgg_savedE path (at d 1)))) (asked (λ (d . path) (apply pth (cons (at d 2) path)))) (ready (λ (d . path) (view '(!! cgg_readyE n) path (at d 3)))))
				(uses '() (mps 'cgv_savedIn `(iand (iand ,(paged 0) ,(can-read (hyp 0))) ,(pth (sizes (hyp 0)) 'anr)) `(iand ,(pth (sizes (hyp 0)) 'anl) ,(targets (hyp 0))) 'anr)
				(uses '(z) `(Lsyl (!! cgv_asked z) (iand
						(iand (iand (iand ,(saved-w 1 'anr) ,(pth (sizes (hyp 1)) 'anl)) (iand (La1i mEqId) (La1i mEqId))) ,(targets (hyp 1)))
						(iand (iand (iand (Lsyl cgg_addrs ,(pth (arena (hyp 1)) 'anr 'anr)) ,(pth (ghosts (hyp 1)) 'anl)) ,(pth (ghosts (hyp 1)) 'anr))
							(sylc pAddNat ,(pth (is-page (hyp 1)) 'anl) (La1i ,(bkM-nat 88))))))
				(uses '() (mps '(!! cgv_ready h)
						`(iand (iand (iand ,(halves (hyp 2)) ,(pth (arena (hyp 2)) 'anl 'anr)) ,(pth (arena (hyp 2)) 'anr)) (iand (iand ,(is-page (hyp 2)) ,(paged 2)) ,(sizes (hyp 2))))
						(saved-w 2 'anl) (asked 2 'anl))
				(uses '(n) (mps '(!! cgm_storeSome n) `(iand ,(ready 3 'anl 'anl 'anr 'anl 'anl) (Lsyl cgg_wordRead ,(view '(!! cgg_pageE n) '(anl anr anr) (ready 3 'anl 'anr 'anl)))) '(La1i cgg_bits0))
					`(Lsyl (!! cgm_collects v g ,V hI) (iand (iand ,(passes (hyp 4)) (iand (iand (Lsyl cgg_split ,(paged 4)) ,(at 4 3)) ,(at 4 4)))
						,(all '(v g) `(exp (Lmpd
							(Lsyl (!! cgg_collectedI i) (iand (iand (iand (iand ,(paged 5) ,(at 5 1)) ,(asked 5 'anr)) (iand (iand ,(at 5 3) ,(at 5 4)) anr))
								,(mps '(!! cgg_free h i) `(iand (iand ,(paged 5) ,(is-page (hyp 5))) (Lsyl cgg_past ,(halves (hyp 5)))) (free (hyp 5)))))
							(Lsyl (!! cgg_goesOnAt u w z n v g) ,(pth (up 5) 'anl 'anl 'anr)))))))))))))

		(theorem F cgg_launched1 ((P0 L0 R0 J N0 C S M W L A I B O P Q T G R K W1 W2 C1 C2 VS H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b k m set) (bound u w z n v g h i set) (hI #"xSet I") (hG #"xSet G") (hP #"xSet P") (hQ #"xSet Q"))
			(str given #" /\ " onward " -> cgr_ok P0 L0 R0 (natv J) m G b")
			(let* ((hyp (λ path (apply pth (cons 'anl path)))) (open `(Lsyl cgv_besideOpen (iand ,(pth (arena hyp) 'anl 'anl 'anl) ,(can-read hyp)))))
				(mps `(!! cgv_save u ,V hG hP hQ)
					`(iand ,(save-part hyp) (iand (iand (iand ,(is-page hyp) ,(pth open 'anr)) (iand ,(pth open 'anl) ,(hyp 'anr 'anl 'anr))) ,(blocks hyp)))
					(all '(u) `(exp (Lmpd (Lsyl (!! cgv_besideOf w) anrl) (!! opsElim w (exp (Lsyl (!! cgg_filled u w z n v g h i hI) (iand (iand (Lsyl anl anl) anr) (Lsyl anrr anl)))))))))))
		(theorem F pub cgg_launched ((P0 L0 R0 J N0 C S M W L A I B O P Q T G R K W1 W2 C1 C2 VS H1 F1 K1 E1 S2 H2 F2 K2 E2 class) (b k m set) (bound u w z n v g h set) (hI #"xSet I") (hG #"xSet G") (hP #"xSet P") (hQ #"xSet Q"))
			(str given " -> A. u A. w A. z A. n A. v A. g (cgg_collected M W L (natv C) (natv S) A I B O P Q T R K W1 W2 C1 C2 " any-first " H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g -> "
				"cgr_ok P0 L0 R0 " behind " v (sxd_from1 (cgr_w B (cgr_w g mz))) b) -> cgr_ok P0 L0 R0 (natv J) m G b")
			(named '(exp (Lsyl (!! cgg_launched1 u w z n v g h i hI hG hP hQ) (iand anl (Lsyl (!! cgg_goesOnI u w z n v g) anr))))))
	))
