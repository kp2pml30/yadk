# A store to the collector's page between collections
(define-library (backend collector proof paged)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:)
		(prefix (only (backend collector proof grown) F) backend/collector/proof/grown:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/paged"))
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/grown:F)
		(define str string-append)
		(define page-size `(La1i ,(bkM-nat 65536)))
		(define (keeps names p) (foldr (λ (x p) `(!! eximd ,x ,p)) `(exp ,p) names))

		# --Where the window of the store is: all but the page is behind it
		(def F local cgpg_spot ((Y B class)) wff #"pNat Y /\ (~ paLT Y (pAdd B u8) /\ ~ paLT (pAdd B u10000) (pAdd Y u8))")
		(define F (congr-lemmas F '((cgpg_spot 2 #t))))
		(define nats #"((pNat B /\ pNat S) /\ (pNat O /\ pNat T))")
		(define behind (λ (x) (str "~ paLT " x " (pAdd Y u8)")))
		(theorem F cgpg_starts1_ ((B S O T class)) (str nats #" /\ (O = pAdd B u10000 /\ T = pAdd O S) -> ~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000)")
			(proof (by lia :cert (((0 -1)) ((1 -1) (0 -1))))))
		(theorem F cgpg_starts2_ ((B S O T class)) (str nats #" /\ (T = pAdd B u10000 /\ O = pAdd T S) -> ~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000)")
			(proof (by lia :cert (((1 -1) (0 -1)) ((0 -1))))))
		(theorem F cgpg_starts ((C S B O P Q T class)) #"cgm_halves C S B O P Q T -> ~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000)"
			(named `(Lmpd ,(pth '(!! cge_halvesE j) 'anl 'anr) (eord
				(exp (Lsyl cgpg_starts1_ (iand (Lsyl cge_halvesNats anl) anr))) (exp (Lsyl cgpg_starts2_ (iand (Lsyl cge_halvesNats anl) anr)))))))
		(theorem F cgpg_far_ ((X B Y class)) (str #"((pNat X /\ pNat B) /\ pNat Y) /\ (~ paLT X (pAdd B u10000) /\ ~ paLT (pAdd B u10000) (pAdd Y u8)) -> " (behind "X"))
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgpg_over_ ((X O Y class)) (str #"((pNat X /\ pNat O) /\ pNat Y) /\ (~ paLT X O /\ " (behind "O") ") -> " (behind "X")) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgpg_more_ ((X K Y class)) (str #"((pNat X /\ pNat K) /\ pNat Y) /\ " (behind "X") " -> " (behind "(pAdd X K)")) (proof (by lia :cert ((0 1)))))
		(theorem F cgpg_end_ ((O P Y class) (j set)) (str #"((pNat O /\ pNat P) /\ pNat Y) /\ ((pNat j /\ pAdd O (pMul u8 j) = P) /\ " (behind "O") ") -> " (behind "P"))
			(proof (by lia :cert ((0 1) (1 1)))))
		(define placed #"(cgm_halves C S B O P Q T /\ cgpg_spot Y B) /\ ((pNat P /\ pNat Q) /\ ~ paLT Q P)")
		(theorem F cgpg_ends ((C S B O P Q T Y class)) (str placed #" -> (" (behind "O") #" /\ " (behind "T") #") /\ " (behind "Q"))
			(let* ((nat (λ (d . path) (apply pth (cons `(Lsyl cge_halvesNats ,(pth (up d) 'anl 'anl)) path)))) (spot (λ (d . path) (apply pth (cons (up d) (append '(anl anr) path)))))
					(far (λ (side) `(Lsyl cgpg_far_ (iand (iand (iand ,(nat 0 'anr side) ,(nat 0 'anl 'anl)) ,(spot 0 'anl)) (iand (Lsyl ,side (Lsyl cgpg_starts anll)) ,(spot 0 'anr 'anr)))))))
				(named `(iand (iand ,(far 'anl) ,(far 'anr)) (Lmpd ,(pth '(Lsyl (!! cge_halvesE j) anll) 'anr 'anl) ,(elim '(j)
					`(Lsyl cgpg_over_ (iand (iand (iand ,(pth (up 1) 'anr 'anl 'anr) ,(pth (up 1) 'anr 'anl 'anl)) ,(spot 1 'anl)) (iand ,(pth (up 1) 'anr 'anr)
						(Lsyl cgpg_end_ (iand (iand (iand ,(nat 1 'anr 'anl) ,(pth (up 1) 'anr 'anl 'anl)) ,(spot 1 'anl)) (iand anr (Lsyl ,(far 'anl) anl)))))))))))))

		# --The page
		(theorem F cgpg_page ((E U C S B O P Q T Y class))
			(str #"(cge_kept E U Y u8 /\ mem_raw_readable U B u10000) /\ (" placed ") -> cgm_page E S B O Q T -> cgm_page U S B O Q T")
			(let* ((g (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (page (λ (d . path) (apply pth (cons `(Lsyl (!! cge_pageE n) ,(at (+ d 1) 1)) path))))
					(nat (λ (d . path) (apply pth (cons `(Lsyl cge_halvesNats ,(g d 'anr 'anl 'anl)) path)))) (spot (λ (d . path) (apply g (cons d (append '(anr anl anr) path)))))
					(ends (λ (d . path) (apply pth (cons `(Lsyl cgpg_ends ,(g d 'anr)) path)))) (q-nat (λ (d) (g d 'anr 'anr 'anl 'anr)))
					(kept (λ (d nats clear) (mps 'cge_keptAt (g d 'anl 'anl) `(iand ,nats ,clear)))))
				(named `(exp (Lsyl (!! cge_pageI n) (iand
					(iand ,(g 0 'anl 'anr) (iand
						(Lsyl (imp cga_sameWord) (iand ,(kept 0 `(iand ,(nat 0 'anl 'anl) ,eight) `(orrd ,(spot 0 'anr 'anl))) ,(page 0 'anl 'anr 'anl)))
						(Lsyl (imp cga_sameWord) (iand ,(kept 0 `(iand ,(q-nat 0) ,eight) `(orld ,(ends 0 'anr))) ,(page 0 'anl 'anr 'anr)))))
					(iand
						(Lmpd ,(page 0 'anr 'anl) ,(keeps '(n) `(iand (Lsyl (imp cga_sameSpace) (iand ,(kept 1 `(Lsyl cge_spaceNat anrl)
							`(orld (Lsyl cgpg_more_ (iand (iand (iand ,(q-nat 1) ,eight) ,(spot 1 'anl)) ,(ends 1 'anr))))) anrl)) anrr)))
						(Lsyl (imp cga_sameSpace) (iand ,(kept 0 `(iand ,(nat 0 'anr 'anr) ,(nat 0 'anl 'anr)) `(orld ,(ends 0 'anl 'anr))) ,(page 0 'anr 'anr))))))))))

		# --The counts
		(define kept (str #"(cge_kept E U Y u8 /\ ((pNat O /\ pNat Y) /\ " (behind "O") "))"))
		(theorem F cgpg_head_ ((V R C M N O Y Q class)) (str #"(obl_region V R C M N /\ ((pNat O /\ pNat Y) /\ " (behind "O") #")) /\ (~ paLT M O /\ (pNat Q /\ pAdd Q u8 = V)) -> " (behind "Q"))
			(proof (by lia :cert ((2 -1) (0 1) (3 1) (4 1)))))
		(theorem F cgpg_head ((E U Y V R C O M N H class)) (str kept #" /\ (obl_region V R C M N /\ ~ paLT M O) -> cgc_headAt E V H -> cgc_headAt U V H")
			(let ((g (λ (d . path) (apply pth (cons (up d) path)))))
				(named `(exp (Lmpd (Lsyl (!! cgs_headE q) anr) ,(elim '(q) `(Lmpd
					,(mps 'cgc_headNat `(iand ,(g 2 'anr 'anl 'anl 'anl 'anl) (Lsyl obl_regionNz ,(g 2 'anr 'anl))) 'anrl)
					(exp (Lsyl cgs_headI (iand anr (iand (Lsyl anl anlr) (Lsyl (imp cga_sameWord) (iand
						,(mps 'cge_keptAt (g 3 'anl 'anl) `(iand (iand anr ,eight) (orld (Lsyl cgpg_head_ (iand (iand ,(g 3 'anr 'anl) ,(g 3 'anl 'anr)) (iand ,(g 3 'anr 'anr) (iand anr (Lsyl anl anlr))))))))
						(Lsyl anr anlr))))))))))))))
		(define given (str kept #" /\ (cge_placed I /\ cgc_apart I O P)"))
		(define g (λ (d . path) (apply pth (cons (up d) path))))
		(define old (λ (d . path) (apply pth (cons `(Lsyl (!! cge_countsE v r b s d h i) ,(at d 1)) path))))
		(theorem F cgpg_heads ((I E U O P Y class) (bound v r b s d h i q n u m c set))
			(str given " -> cgm_counts E I O P -> A. v A. r A. b A. s A. d (cgc_obj I v r b s d -> E. h (cgc_headAt U v h /\\ cgc_head r b h))")
			`(exp ,(all '(v r b s d) `(exp (Lmpd ,(mps (inst '(v r b s d)) `(Lsyl (!! cge_placedE v r b s d q n) ,(g 2 'anr 'anl)) 'anr) ,(elim '(q n)
				`(Lmpd (Lsyl (!! cgi_tileOf u m) anr) ,(elim '(u m) `(Lmpd anr ,(elim '(c) `(Lmpd ,(mps (inst '(v r b s d)) (old 5 'anl) (at 5 2)) ,(keeps '(h)
					`(iand ,(mps 'cgpg_head `(iand ,(g 6 'anl) (iand ,(snd (at 6 5)) ,(fst (mps '(!! cgi_apartIn v r b s d u m) (g 6 'anr 'anr) `(iand ,(at 6 2) ,(at 6 4)))))) 'anrl) anrr)))))))))))))
		(theorem F cgpg_places ((I E U O P Y class) (bound v r b s d h i set))
			(str given #" -> cgm_counts E I O P -> A. i (pNat i /\ (~ paLT i O /\ paLT i P) -> mem_raw_readable U i u1 \/ cgm_used I i)")
			`(exp (!! iald i (exp (Lmpd ,(mps (inst '(i)) (old 2 'anr) 'anr) (eord
				(exp (orld ,(mps 'cga_sameRead (mps 'cge_keptAt (g 3 'anl 'anl) `(iand (iand (Lsyl anl anlr) (La1i ,(bkM-nat 1)))
					(orld (Lsyl cgpg_over_ (iand (iand (iand (Lsyl anl anlr) ,(g 3 'anl 'anr 'anl 'anl)) ,(g 3 'anl 'anr 'anl 'anr)) (iand (Lsyl anl (Lsyl anr anlr)) ,(g 3 'anl 'anr 'anr))))))) 'anr)))
				(exp (orrd anr))))))))
		(theorem F cgpg_counts ((I E U O P Y class)) (str given " -> cgm_counts E I O P -> cgm_counts U I O P")
			(named `(exp (Lsyl (!! cge_countsI v r b s d h i) (iand (imp (!! cgpg_heads v r b s d h i q n u m c)) (imp (!! cgpg_places v r b s d h i)))))))

		# --All of it: the page is the one at `B`
		(define inner #"(cgm_halves C S b o P Q t /\ cgm_page E S b o Q t) /\ (cgm_counts E I o P /\ cgc_apart I o P)")
		(theorem F cgpg_opened ((N M W F E L C S A I P Q B class) (bound b o t set))
			(str #"cgm_extra E L C S A I P Q /\ ((~ Q = mz /\ mem_raw_loadRel N Q u8 B) /\ ((obl_split N M W /\ obl_split M F E) /\ pNat Q)) -> E. b E. o E. t ((" inner #") /\ b = B)")
			(named `(Lmpd (Lsyl anr (Lsyl (!! cge_extraE b o t) anl)) (eord
				(exp (sylc absurd ,(g 1 'anr 'anl 'anl) (Lsyl anr anrl)))
				,(keeps '(b o t) `(iand anr ,(mps 'abp_loadUniq
					(mps 'obl_loaded `(Lsyl obl_splitSym ,(g 1 'anr 'anr 'anl 'anl)) `(iand ,(g 1 'anr 'anr 'anr)
						,(mps 'obl_loaded (g 1 'anr 'anr 'anl 'anr) `(iand ,(g 1 'anr 'anr 'anr) ,(pth `(Lsyl (!! cge_pageE n9) ,(pth 'anr 'anl 'anr)) 'anl 'anr 'anr)))))
					(g 1 'anr 'anl 'anr))))))))
		(theorem F cgpg_low_ ((Y B class)) #"(pNat Y /\ pNat B) /\ ~ paLT Y (pAdd B u8) -> ~ paLT Y B" (proof (by lia :cert ((0 1)))))
		(theorem F cgpg_within ((Y B class)) #"pNat B /\ cgpg_spot Y B -> obl_within Y u8 B u10000"
			`(iand (iand ,(pth 'anr 'anl) ,eight) (iand (Lsyl cgpg_low_ (iand (iand ,(pth 'anr 'anl) anl) ,(pth 'anr 'anr 'anl))) ,(pth 'anr 'anr 'anr))))
		(theorem F cgpg_self ((Y class)) "pNat Y -> (pNat Y /\\ pNat u8) /\\ obl_within Y u8 Y u8"
			(let ((nats `(iand Lid ,eight))) `(iand ,nats (iand ,nats (iand ordIrrefl (Lsyl ordIrrefl (sylc pAddNat Lid ,eight)))))))
		(theorem F pub cgd_rooted ((F L C S A H P Q B Y V class) (n m e set) (bound t u x set)) (str
			#"((obl_store n m H L A P Q /\ (obl_split m F e /\ cgm_extra e L C S A H P Q)) /\ (~ Q = mz /\ mem_raw_loadRel n Q u8 B)) /\ "
			#"((pNat Y /\ (~ paLT Y (pAdd B u8) /\ ~ paLT (pAdd B u10000) (pAdd Y u8))) /\ yb_bits u40 V) -> "
			#"E. t E. u E. x (mem_raw_storeRel n Y u8 V t /\ (obl_store t u H L A P Q /\ (obl_split u F x /\ cgm_extra x L C S A H P Q)))")
			# 1 the arena, 2 the page, 3 the memories after the store
			(let* ((split (λ (d) (g d 'anl 'anl 'anr 'anl))) (extra (λ (d) (g d 'anl 'anl 'anr 'anr))) (facts (λ (d . path) (apply pth (cons `(Lsyl (!! cge_extraE b9 o9 t9) ,(extra d)) (cons 'anl path)))))
					(end (λ (d . path) (apply pth (cons `(Lsyl obl_storeEnd ,(g d 'anl 'anl 'anl)) path)))) (y-nat (λ (d) (g d 'anr 'anl 'anl)))
					(arena (λ (d . path) (apply pth (cons (at d 1) path)))) (page (λ (d . path) (apply pth (cons (at d 2) path)))) (after (λ (d . path) (apply pth (cons (at d 3) path))))
					(spot (λ (d) `(mpbird ,(congr 'congr_cgpg_spot same (page d 'anr)) ,(g d 'anr 'anl)))) (halves (λ (d) (page d 'anl 'anl 'anl)))
					(b-nat (λ (d) `(Lsyl anl (Lsyl anl (Lsyl cge_halvesNats ,(halves d)))))) (o-nat (λ (d) `(Lsyl anl (Lsyl anr (Lsyl cge_halvesNats ,(halves d))))))
					(whole (λ (d) `(Lsyl anl (Lsyl anl (Lsyl (!! cge_pageE n9) ,(page d 'anl 'anl 'anr))))))
					(places (λ (d) `(iand (iand ,(halves d) ,(spot d)) (iand ,(end d 'anl) ,(end d 'anr 'anl)))))
					(kept (λ (d) (mps 'cge_keptWrite `(iand (Lsyl cgpg_self ,(y-nat d)) ,(after d 'anl 'anr 'anr 'anr)) '(La1i cge_keptSelf)))))
				(named `(Lmpd (Lsyl (!! cge_storeE w1 k1) ,(g 0 'anl 'anl 'anl)) ,(elim '(w1 k1) `(Lmpd
					(Lsyl (!! cgpg_opened b1 o1 t1) (iand ,(extra 1) (iand ,(g 1 'anl 'anr) (iand (iand ,(arena 1 'anl 'anl) ,(split 1)) ,(end 1 'anl 'anr))))) ,(elim '(b1 o1 t1) `(Lmpd
					,(mps '(!! cge_put t u x) `(iand (iand (iand ,(arena 2 'anl 'anl) ,(split 2)) (iand ,(arena 2 'anl 'anr) ,(facts 2 'anr)))
							(iand ,(y-nat 2) ,(mps 'cgc_readIn `(iand ,(whole 2) (iand ,(b-nat 2) ,page-size)) `(Lsyl cgpg_within (iand ,(b-nat 2) ,(spot 2))))))
						(g 2 'anr 'anr)) ,(keeps '(t u x) `(iand ,(after 3 'anl 'anl) (iand
							(Lsyl (obl_storeI ,V ,V) (iand (iand ,(after 3 'anr 'anl 'anl) ,(after 3 'anr 'anr 'anl)) ,(arena 3 'anr)))
							(iand ,(after 3 'anr 'anl 'anr) (Lsyl (!! cge_extraI b1 o1 t1) (iand (iand ,(facts 3 'anl) ,(after 3 'anr 'anr 'anr)) (orrd ,(ex '(b1 o1 t1) `(iand
								(iand ,(halves 3) ,(mps 'cgpg_page `(iand (iand ,(kept 3) ,(mps 'abp_readKeep (y-nat 3) (after 3 'anl 'anr) (whole 3))) ,(places 3)) (page 3 'anl 'anl 'anr)))
								(iand ,(mps 'cgpg_counts `(iand (iand ,(kept 3) (iand (iand ,(o-nat 3) ,(y-nat 3)) ,(pth `(Lsyl cgpg_ends ,(places 3)) 'anl 'anl)))
										(iand (Lsyl (!! cge_placedOf v9 r9 c9 s9 d9 y9 z9 k9 w9 u9 e9) (iand ,(arena 3 'anr 'anl) ,(facts 3 'anl 'anr 'anl))) ,(page 3 'anl 'anr 'anr))) (page 3 'anl 'anr 'anl))
									,(page 3 'anl 'anr 'anr)))))))))))))))))))
	))
