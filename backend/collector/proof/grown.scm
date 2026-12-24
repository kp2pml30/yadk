# The state of the collector with a new object in the free part
(define-library (backend collector proof grown)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof counted) F) backend/collector/proof/counted:)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:)
		(prefix (only (backend collector proof room) F) backend/collector/proof/room:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/grown"))
		(import-unit F backend/collector/proof/counted:F)
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/clear:F)
		(import-unit F backend/collector/proof/room:F)
		(define str string-append)

		# -- The 2 halves and the page
		(define base #"((pNat B /\ pNat S) /\ (~ paLT B C /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S)))))")
		(define sides #"((O = pAdd B u10000 /\ T = pAdd O S) \/ (T = pAdd B u10000 /\ O = pAdd T S))")
		(define last "~ paLT (pAdd O S) (pAdd Q u8)")
		(theorem F cge_halvesE ((C S B O P Q T class) (bound j set))
			(str "cgm_halves C S B O P Q T -> (" base #" /\ " sides #") /\ (E. j (pNat j /\ pAdd O (pMul u8 j) = P) /\ " last ")") 'Lid)
		(theorem F cge_halvesI ((C S B O P Q T class) (bound j set))
			(str "(" base #" /\ " sides #") /\ (E. j (pNat j /\ pAdd O (pMul u8 j) = P) /\ " last ") -> cgm_halves C S B O P Q T") 'Lid)
		(theorem F cge_nats ((B S O T C class)) (str base #" /\ " sides " -> pNat O /\\ pNat T")
			(let* ((nat (λ (eq p q) `(mpbird (Lsyl bNatCong ,eq) (sylc pAddNat ,p ,q)))) (b '(Lsyl anl (Lsyl anl anll))) (s '(Lsyl anr (Lsyl anl anll)))
					(both (λ (first second) `(exp (Lmpd ,(nat first b `(La1i ,(bkM-nat 65536))) (exp (iand ,@(second (nat (pth 'anl 'anr 'anr) 'anr '(Lsyl anr (Lsyl anl (Lsyl anl anll)))))))))))
				)
				`(Lmpd anr (eord ,(both 'anrl (λ (p) (list 'anr p))) ,(both 'anrl (λ (p) (list p 'anr)))))))
		(define nats "(pNat O /\\ pNat T)")
		(theorem F cge_more_ ((O P J V R K class) (j m set))
			#"(((pNat j /\ pAdd O (pMul u8 j) = P) /\ pNat O) /\ (obl_region V R (pMul u8 K) P J /\ pNat K)) /\ (finiteNat m /\ m = pAdd j (pAdd (pAdd R u1) K)) -> pNat m /\ pAdd O (pMul u8 m) = pAdd P J"
			(proof (by lia :cert (#false ((0 1) (2 -1) (1 1) (3 8))))))
		(define all-nats "((pNat B /\\ pNat S) /\\ (pNat O /\\ pNat T))")
		(define at-p "(pNat j /\\ pAdd O (pMul u8 j) = P)")
		(theorem F cge_start1_ ((B S O T P class) (j set)) (str "(" all-nats #" /\ (pNat P /\ " at-p #")) /\ (O = pAdd B u10000 /\ T = pAdd O S) -> ~ paLT P (pAdd B u10000)") (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cge_start2_ ((B S O T P class) (j set)) (str "(" all-nats #" /\ (pNat P /\ " at-p #")) /\ (T = pAdd B u10000 /\ O = pAdd T S) -> ~ paLT P (pAdd B u10000)") (proof (by lia :cert ((1 -1) (2 -1) (0 1)))))
		(theorem F cge_start_ ((B S O T P class) (j set)) (str "(" all-nats #" /\ (pNat P /\ " at-p #")) /\ " sides #" -> ~ paLT P (pAdd B u10000)")
			'(Lmpd anr (eord (exp (Lsyl cge_start1_ (iand (Lsyl anl anl) anr))) (exp (Lsyl cge_start2_ (iand (Lsyl anl anl) anr))))))
		(theorem F cge_startWord_ ((B P class)) #"(pNat B /\ pNat P) /\ ~ paLT P (pAdd B u10000) -> ~ paLT P (pAdd B u8)" (proof (by lia :cert ((0 1)))))
		(theorem F cge_behind_ ((P J Q class)) #"((pNat P /\ pNat J) /\ pNat Q) /\ ~ paLT Q (pAdd P J) -> ~ paLT (pAdd Q u8) (pAdd P J)" (proof (by lia :cert ((0 1)))))
		(define ends (str "((" all-nats #" /\ (pNat P /\ " at-p #")) /\ ((pNat J /\ pNat Q) /\ (" last #" /\ ~ paLT Q (pAdd P J))))"))
		(theorem F cge_other1_ ((B S O T P Q J class) (j set)) (str ends #" /\ (O = pAdd B u10000 /\ T = pAdd O S) -> ~ paLT T (pAdd P J)") (proof (by lia :cert ((4 1) (3 1) (2 -1)))))
		(theorem F cge_other2_ ((B S O T P Q J class) (j set)) (str ends #" /\ (T = pAdd B u10000 /\ O = pAdd T S) -> ~ paLT P (pAdd T S)") (proof (by lia :cert ((2 -1) (0 1)))))
		(theorem F cge_other ((B S O T P Q J class) (j set)) (str ends #" /\ " sides #" -> obl_clear P J T S")
			'(Lmpd anr (eord (exp (orld (Lsyl cge_other1_ (iand (Lsyl anl anl) anr)))) (exp (orrd (Lsyl cge_other2_ (iand (Lsyl anl anl) anr)))))))
		(theorem F cge_halvesNats ((C S B O P Q T class)) (str "cgm_halves C S B O P Q T -> " all-nats)
			(named `(Lmpd cge_halvesE (exp (iand (Lsyl anl (Lsyl anl anrl)) (Lsyl cge_nats (Lsyl anl anr)))))))
		(theorem F pub cge_halvesMore ((C S B O P Q T J V R Y class))
			#"(cgm_halves C S B O P Q T /\ ~ paLT Q (pAdd P J)) /\ (cgc_tile V R Y P J /\ pNat Y) -> cgm_halves C S B O (pAdd P J) Q T"
			(let ((h (λ (d . path) (apply pth (cons `(Lsyl (!! cge_halvesE j) (Lsyl anl (Lsyl anl ,(up d)))) path)))))
				(begin `(Lsyl (!! cge_halvesI i) (iand ,(h 0 'anl) (iand
					(Lmpd ,(h 0 'anr 'anl) ,(elim '(j) `(Lmpd (Lsyl anl (Lsyl anr anl)) ,(elim '(c) `(Lmpd (Lsyl anl (Lsyl (!! cgi_roundE k) anrl)) ,(elim '(k) `(!! opsUseNat m
						(sylc pAddNat (Lsyl anl ,(at 3 1)) (sylc pAddNat (sylc pAddNat ,(pth (at 3 2) 'anr 'anl 'anl 'anr) (La1i ,(bkM-nat 1))) (Lsyl anl anr)))
						,(put-names '() `((i ,V)) (λ (lf eq) (lf '(and (pNat i) (= (pAdd O (pMul (u8) i)) (pAdd P J))) `(Lsyl cge_more_ (iand (iand (iand ,(at 4 1) (Lsyl anl (Lsyl anr (Lsyl cge_halvesNats (Lsyl anl (Lsyl anl ,(up 4)))))))
							(iand (mpbid ,(congr 'congr_obl_region same same (pth (at 4 3) 'anr) same same) (Lsyl anr ,(at 4 2))) (Lsyl anl ,(at 4 3)))) anr))))))))))))
					,(h 0 'anr 'anr)))))))

		(define page (λ (e q) (str "(mem_raw_readable " e " B u10000 /\\ (cgc_word " e " B O /\\ cgc_word " e #" Q B)) /\ (E. n (obl_space " e " (pAdd Q u8) n /\\ pAdd (pAdd Q u8) n = pAdd O S) /\\ obl_space " e " T S)")))
		(theorem F cge_pageE ((E S B O Q T class) (bound n set)) (str "cgm_page E S B O Q T -> " (page "E" "Q")) 'Lid)
		(theorem F cge_pageI ((E S B O Q T class) (bound n set)) (str (page "E" "Q") " -> cgm_page E S B O Q T") 'Lid)
		(theorem F cge_spaceNat ((W P N class)) "obl_space W P N -> pNat P /\\ pNat N" 'anl)
		(theorem F pub cge_pageMore ((E U C S B O P Q T J class))
			#"cge_kept E U P J /\ ((pNat P /\ (pNat J /\ pNat Q)) /\ (cgm_halves C S B O P Q T /\ ~ paLT Q (pAdd P J))) -> cgm_page E S B O Q T -> cgm_page U S B O Q T"
			(let* ((g (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (h (λ (d) (g d 'anr 'anr 'anl))) (n (λ (d . path) (apply pth (cons `(Lsyl cge_halvesNats ,(h d)) path))))
					(p-nat (λ (d) (g d 'anr 'anl 'anl))) (b-nat (λ (d) (n d 'anl 'anl)))
					(page (λ (d . path) (apply pth (cons `(Lsyl (!! cge_pageE n) ,(at (+ d 1) 1)) path)))) (kept (λ (d nats clear) (mps 'cge_keptAt (g d 'anl) `(iand ,nats ,clear))))
					(j-nat (λ (d) (g d 'anr 'anl 'anr 'anl))))
				(begin `(exp (Lmpd ,(pth `(Lsyl (!! cge_halvesE j) ,(h 0)) 'anr 'anl) ,(elim '(j) (let* ((d 1)
						(low `(Lsyl cge_start_ (iand (iand ,(n d) (iand ,(p-nat d) anr)) (Lsyl anr (Lsyl anl (Lsyl (!! cge_halvesE j) ,(h d)))))))
						(next-nat (λ (d) `(Lsyl anl (Lsyl cge_spaceNat (Lsyl anl ,(page d 'anr 'anl))))))
						)
					`(Lmpd ,(g 1 'anr 'anl 'anr 'anr) (exp (Lsyl (!! cge_pageI n) (iand
						(iand (Lsyl (imp cga_sameRead) (iand ,(kept 2 `(iand ,(b-nat 2) (La1i ,(bkM-nat 65536))) `(orrd (Lsyl ,low anl))) ,(page 2 'anl 'anl)))
							(iand (Lsyl (imp cga_sameWord) (iand ,(kept 2 `(iand ,(b-nat 2) ,eight) `(orrd (Lsyl cge_startWord_ (iand (iand ,(b-nat 2) ,(p-nat 2)) (Lsyl ,low anl))))) ,(page 2 'anl 'anr 'anl)))
								(Lsyl (imp cga_sameWord) (iand ,(kept 2 `(iand anr ,eight) `(orld ,(g 2 'anr 'anr 'anr))) ,(page 2 'anl 'anr 'anr)))))
						(iand
							(Lmpd ,(page 2 'anr 'anl) (!! eximd n (exp (iand (Lsyl (imp cga_sameSpace) (iand ,(kept 3 `(Lsyl cge_spaceNat anrl) `(orld (Lsyl cge_behind_ (iand (iand (iand ,(p-nat 3) ,(j-nat 3)) anlr) ,(g 3 'anr 'anr 'anr))))) anrl)) anrr))))
							(Lsyl (imp cga_sameSpace) (iand ,(kept 2 `(iand ,(n 2 'anr 'anr) ,(n 2 'anl 'anr))
								`(Lsyl cge_other (iand (iand (iand ,(n 2) (iand ,(p-nat 2) anlr)) (iand (iand ,(j-nat 2) anr) (iand ,(pth `(Lsyl (!! cge_halvesE j) ,(h 2)) 'anr 'anr) ,(g 2 'anr 'anr 'anr)))) ,(pth `(Lsyl (!! cge_halvesE j) ,(h 2)) 'anl 'anr))))
								,(page 2 'anr 'anr)))))))))))))))

		# -- The counts
		(theorem F congr_seq_win ((A B K N class) (i j set)) #"A = B /\ (K = N /\ i = j) -> (seq_win A K i <-> seq_win B N j)" (proof (by congr)))
		(theorem F cge_self_ ((A I class)) #"(pNat A /\ pNat I) /\ A = I -> ~ paLT I A /\ paLT I (pAdd A u1)" (proof (by lia :cert (((0 1)) ((0 -1))))))
		(theorem F cge_step_ ((I P class)) #"(pNat I /\ pNat P) /\ paLT I P -> ~ paLT P (pAdd I u1)" (proof (by lia :cert ((0 1)))))
		(theorem F cge_octetAt ((E U P J A class) (x set) (bound i j set)) #"cge_kept E U P J /\ ((pNat A /\ pNat P) /\ (paLT A P /\ A = i)) -> bytes_at E i x -> bytes_at U i x"
			(let* ((nat '(Lsyl anl (Lsyl anl (Lsyl anr anl)))) (one `(La1i ,(bkM-nat 1))) (eq '(Lsyl anr (Lsyl anr (Lsyl anr anl)))) (i-nat `(mpbid (Lsyl bNatCong ,eq) ,nat)))
				`(exp (Lmpd (Lsyl (!! cga_sliceFrom i j) (iand (Lsyl cgr_winI (iand (iand ,nat (iand ,i-nat ,one)) (Lsyl cge_self_ (iand (iand ,nat ,i-nat) ,eq)))) anr))
					(!! opsElim j (exp (Lsyl anr (Lsyl (!! cga_sliceTo i j) (iand anrl (mpbird (Lsyl cgc_atC
						(Lsyl ,(mps 'cge_keptAt 'anl `(iand (iand (Lsyl anl (Lsyl anl anr)) ,one) (orrd (Lsyl cge_step_ (iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))))))) anll)) anrr))))))))))
		(theorem F cge_octet ((E U P J class) (x set) (bound i set)) #"cge_kept E U P J /\ ((pNat i /\ pNat P) /\ paLT i P) -> bytes_at E i x -> bytes_at U i x"
			(named `(!! opsUse a (La1i ,V) (Lsyl (!! cge_octetAt i) (iand anll (iand (iand (mpbird (Lsyl bNatCong anr) ,(pth 'anl 'anr 'anl 'anl)) ,(pth 'anl 'anr 'anl 'anr))
				(iand (mpbird (Lsyl congr_paLT (iand anr ,same)) ,(pth 'anl 'anr 'anr)) anr)))))))
		(theorem F cge_low_ ((V R B U N P Q class)) #"(obl_region V R B U N /\ (pNat P /\ ~ paLT P (pAdd U N))) /\ (pNat Q /\ pAdd Q u8 = V) -> ~ paLT P (pAdd Q u8)" (proof (by lia :cert ((2 1) (1 -1) (3 1)))))
		(theorem F cge_headKeep ((E U P J V R B M N H class)) #"(cge_kept E U P J /\ pNat P) /\ (obl_region V R B M N /\ ~ paLT P (pAdd M N)) -> cgc_headAt E V H -> cgc_headAt U V H"
			(named `(exp (Lmpd (Lsyl (!! cgs_headE q) anr) ,(elim '(q) (let ((region (λ (d) `(Lsyl anl (Lsyl anr (Lsyl anl ,(up d)))))))
				`(Lmpd ,(mps 'cgc_headNat `(iand (Lsyl anl (Lsyl anl (Lsyl anl ,(region 1)))) (Lsyl obl_regionNz ,(region 1))) 'anrl)
					(exp (Lsyl cgs_headI (iand anr (iand (Lsyl anl anlr) (Lsyl (imp cga_sameWord) (iand
						,(mps 'cge_keptAt '(Lsyl anl (Lsyl anl (Lsyl anl anll))) `(iand (iand anr ,eight) (orrd (Lsyl cge_low_ (iand (iand ,(region 2) (iand (Lsyl anr (Lsyl anl (Lsyl anl anll))) (Lsyl anr (Lsyl anr (Lsyl anl anll))))) (iand anr (Lsyl anl anlr)))))))
						(Lsyl anr anlr))))))))))))))
		(define counts (λ (e i p) (str "A. v A. r A. b A. s A. d (cgc_obj " i " v r b s d -> E. h (cgc_headAt " e #" v h /\ cgc_head r b h)) /\ A. i (pNat i /\ (~ paLT i O /\ paLT i " p ") -> E. x bytes_at " e #" i x \/ cgm_used " i " i)")))
		(theorem F cge_countsE ((E I O P class) (bound v r b s d h i x set)) (str "cgm_counts E I O P -> " (counts "E" "I" "P")) 'Lid)
		(theorem F cge_countsI ((E I O P class) (bound v r b s d h i x set)) (str (counts "E" "I" "P") " -> cgm_counts E I O P") 'Lid)
		(define used #"E. v E. r E. b E. s E. d E. q E. n ((cgc_obj I v r b s d /\ obl_region v r b q n) /\ seq_win q n x)")
		(theorem F cge_usedE ((I class) (x set) (bound v r b s d q n set)) (str "cgm_used I x -> " used) 'Lid)
		(theorem F cge_usedI ((I class) (x set) (bound v r b s d q n set)) (str used " -> cgm_used I x") 'Lid)
		(define ex7 (λ (names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names)))
		(theorem F cge_usedMore ((I P J H class) (v x y k s d z set)) #"cgb_added I P J H v x y k s d -> cgm_used I z -> cgm_used H z"
			(named `(exp (Lsyl (!! cge_usedI o r b t c q n) (Lmpd (Lsyl (!! cge_usedE o r b t c q n) anr) ,(ex7 '(o r b t c q n)
				`(exp (iand (iand ,(mps '(!! cgb_objOld e) `(iand (Lsyl anl (Lsyl anl (Lsyl anr (Lsyl (!! cgb_parts e) anll)))) (Lsyl anr (Lsyl anr (Lsyl (!! cgb_parts e) anll)))) '(Lsyl anl anrl)) (Lsyl anr anrl)) anrr))))))))
		(define placed-is "A. v A. r A. b A. s A. d (cgc_obj I v r b s d -> E. q E. n obl_region v r b q n)")
		(define (filled-is v x y) (str #"A. i (seq_win P J i -> E. x bytes_at U i x \/ E. q E. n (obl_region " v " " x " " y #" q n /\ seq_win q n i))"))
		(def F cge_placed ((I class) (dummy v r b s d q n set)) wff placed-is)
		(def F cge_filled ((U V X Y P J class) (dummy i x q n set)) wff (filled-is "V" "X" "Y"))
		(theorem F cge_placedE ((I class) (bound v r b s d q n set)) (str "cge_placed I -> " placed-is) 'Lid)
		(theorem F cge_placedI ((I class) (bound v r b s d q n set)) (str placed-is " -> cge_placed I") 'Lid)
		(theorem F cge_filledE ((U V X Y P J class) (bound i x q n set)) (str "cge_filled U V X Y P J -> " (filled-is "V" "X" "Y")) 'Lid)
		(theorem F cge_filledI ((U V X Y P J class) (bound i x q n set)) (str (filled-is "V" "X" "Y") " -> cge_filled U V X Y P J") 'Lid)
		(define placed "cge_placed I")
		(define padded "cge_filled U v0 x0 y0 P J")
		(define grows (str #"((cgb_added I P J H v0 x0 y0 k0 s0 d0 /\ cgc_apart I O P) /\ ((pNat O /\ (pNat P /\ pNat J)) /\ " placed #")) /\ ((cge_kept E U P J /\ (cgc_headAt U v0 h0 /\ cgc_head x0 y0 h0)) /\ " padded ")"))
		(define g (λ (d . path) (apply pth (cons (up (+ d 1)) path))))
		(define is (λ (d) `(Lsyl anr (Lsyl anr (Lsyl (!! cgb_parts e) ,(g d 'anl 'anl 'anl))))))
		(define old (λ (d . path) (apply pth (cons `(Lsyl (!! cge_countsE v r b s d h i x) ,(at (+ d 1) 1)) path))))
		(define p-nat (λ (d) (g d 'anl 'anr 'anl 'anr 'anl)))
		(theorem F cge_headsMore ((I E U O P J H class) (v0 x0 y0 k0 s0 d0 h0 set) (bound v r b s d h i x q n e q2 q3 set))
			(str grows " -> cgm_counts E I O P -> A. v A. r A. b A. s A. d (cgc_obj H v r b s d -> E. h (cgc_headAt U v h /\\ cgc_head r b h))")
			`(exp ,(all '(v r b s d) `(exp (Lmpd ,(mps 'cgb_objE (is 1) 'anr) (eord
				(exp ,(put-names '() `((h ,V)) (λ (lf eq) (lf '(and (cgc_headAt U v h) (cgc_head r b h)) `(iand (mpbird ,(congr 'congr_cgc_headAt same 'anrl same) ,(g 2 'anr 'anl 'anr 'anl))
					(mpbird ,(congr 'congr_cgc_head (pth 'anr 'anr 'anl 'anl) (pth 'anr 'anr 'anl 'anr) same) ,(g 2 'anr 'anl 'anr 'anr)))))))
				(exp (Lmpd ,(mps (inst '(v r b s d)) `(Lsyl (!! cge_placedE v r b s d q n) ,(g 2 'anl 'anr 'anr)) 'anrr) ,(elim '(q n) `(Lmpd ,(mps (inst '(v r b s d)) (old 3 'anl) '(Lsyl anr anlr)) (!! eximd h (exp (iand
					,(mps 'cge_headKeep `(iand (iand ,(g 4 'anr 'anl 'anl) ,(p-nat 4)) (iand anlr ,(mps '(!! cgb_oldBelow v r b s d q n q2 q3) `(iand ,(g 4 'anl 'anl 'anr) ,(p-nat 4)) `(iand (Lsyl anr ,(at 5 3)) anlr)))) 'anrl)
					anrr)))))))))))))
		(theorem F cge_usedNew ((H class) (v0 x0 y0 s0 d0 q0 n0 i set) (bound v r b s d q n set)) #"cgc_obj H v0 x0 y0 s0 d0 /\ (obl_region v0 x0 y0 q0 n0 /\ seq_win q0 n0 i) -> cgm_used H i"
			`(Lsyl (!! cge_usedI v r b s d q n) ,(put-names '() `((v ,V) (r ,V) (b ,V) (s ,V) (d ,V) (q ,V) (n ,V)) (λ (lf eq)
				(lf '(and (and (cgc_obj H v r b s d) (obl_region v r b q n)) (seq_win q n i)) '(iand (iand anl anrl) anrr))))))
		(theorem F cge_placesMore ((I E U O P J H class) (v0 x0 y0 k0 s0 d0 h0 set) (bound v r b s d h i x q n e q2 n2 set))
			(str grows " -> cgm_counts E I O P -> A. i (pNat i /\\ (~ paLT i O /\\ paLT i (pAdd P J)) -> E. x bytes_at U i x \\/ cgm_used H i)")
			`(exp (!! iald i (exp (casesd
				(exp (Lmpd ,(mps (inst '(i)) (old 2 'anr) '(iand (Lsyl anl anlr) (iand (Lsyl anl (Lsyl anr anlr)) anr))) (eord
					(exp (orld (imp (!! eximd x ,(mps '(!! cge_octet i) `(iand ,(g 2 'anr 'anl 'anl) (iand (iand (Lsyl anl (Lsyl anr anl)) ,(p-nat 2)) anr)))))))
					(exp (orrd ,(mps 'cge_usedMore (g 3 'anl 'anl 'anl) 'anr))))))
				(exp (Lmpd ,(mps (inst '(i)) `(Lsyl (!! cge_filledE i x q n) ,(g 2 'anr 'anr)) `(Lsyl cgr_winI (iand (iand ,(p-nat 2) (iand (Lsyl anl anlr) ,(g 2 'anl 'anr 'anl 'anr 'anr))) (iand anr (Lsyl anr (Lsyl anr anlr)))))) (eord
					(exp (orld anr))
					(exp (orrd (imp ,(elim '(q n) `(Lsyl (!! cge_usedNew v r b s d q2 n2) (iand ,(mps 'cgb_objNew `(iand (Lsyl cgb_tileNz (Lsyl anl (Lsyl anl (Lsyl (!! cgb_parts e) ,(g 3 'anl 'anl 'anl))))) ,(is 3))) anr))))))))))))))
		(theorem F cge_countsMore ((I E U O P J H class) (v0 x0 y0 k0 s0 d0 h0 set)) (str grows " -> cgm_counts E I O P -> cgm_counts U H O (pAdd P J)")
			(named `(exp (Lsyl (!! cge_countsI v r b s d h i x) (iand (imp (!! cge_headsMore v r b s d h i x)) (imp (!! cge_placesMore v r b s d h i x)))))))

		# -- Where all of the new object is: its slots and octets, the word below these, and the rest of its last word
		(define spot #"(obl_region V X C P J /\ ((pNat Y /\ pNat K) /\ pAdd Y K = C))")
		(theorem F cge_unitIn_ ((V X C P J Z class)) #"obl_region V X C P J /\ (pNat Z /\ pAdd Z u8 = V) -> (pNat Z /\ pNat u8) /\ (~ paLT Z P /\ ~ paLT (pAdd P J) (pAdd Z u8))" (proof (by lia :cert (#false (((0 1) (2 -1)) ((2 1) (1 -1)))))))
		(theorem F cge_unitIn ((V X C P J Z class)) #"obl_region V X C P J /\ (pNat Z /\ pAdd Z u8 = V) -> obl_within Z u8 P J" 'cge_unitIn_)
		(theorem F cge_restNat ((V X C P J Y K class)) (str spot " -> pNat (pAdd V Y) /\\ pNat K")
			'(iand (sylc pAddNat (Lsyl anl (Lsyl anl (Lsyl anl anl))) (Lsyl anl (Lsyl anl anr))) (Lsyl anr (Lsyl anl anr))))
		(theorem F cge_restIn_ ((V X C P J Y K class)) (str spot " -> ~ paLT (pAdd V Y) P /\\ ~ paLT (pAdd P J) (pAdd (pAdd V Y) K)") (proof (by lia :cert (((0 1)) ((2 1) (1 -1))))))
		(theorem F cge_restIn ((V X C P J Y K class)) (str spot " -> obl_within (pAdd V Y) K P J") '(iand cge_restNat cge_restIn_))
		(theorem F cge_apart_ ((V X C P J Y K Z class)) (str spot #" /\ (pNat Z /\ pAdd Z u8 = V) -> ~ paLT (pAdd V Y) (pAdd Z u8)") (proof (by lia :cert ((3 1)))))
		(theorem F cge_inside ((V X C P J Y K class)) (str spot " -> obl_region V X Y P (pAdd (pAdd (pMul u8 X) u8) Y)")
			'(Lsyl cgi_regionRound (iand anl (Lsyl anl (Lsyl anl anr)))))
		(theorem F cge_innerFits_ ((V X C P J Y K class)) (str spot " -> ~ paLT J (pAdd (pAdd (pMul u8 X) u8) Y)") (proof (by lia :cert ((2 1) (0 1) (1 -1)))))
		(theorem F cge_ownWord1_ ((V X Y U N Z class)) #"obl_region V X Y U N /\ (pNat Z /\ pAdd Z u8 = V) -> ~ paLT Z (pAdd U (pMul u8 X)) /\ ~ paLT V (pAdd Z u8)" (proof (by lia :cert (((0 1) (2 -1)) ((2 1))))))
		(theorem F cge_ownRest1_ ((V X Y U N class)) #"obl_region V X Y U N -> ~ paLT (pAdd V Y) (pAdd U (pMul u8 X)) /\ ~ paLT (pAdd V Y) (pAdd V Y)" (proof (by lia :cert (((0 1)) #false))))
		(theorem F cge_ownWord ((V X Y Z class)) #"pNat Z /\ pAdd Z u8 = V -> cgb_apartOf V X Y Z u8"
			(named `(!! iald u (!! iald n (exp (Lsyl (anim orr orl) (Lsyl cge_ownWord1_ (iand anr anl))))))))
		(theorem F cge_ownRest ((V X Y K class)) #"T. -> cgb_apartOf V X Y (pAdd V Y) K"
			(named `(!! iald u (!! iald n (exp (Lsyl (anim orr orr) (Lsyl cge_ownRest1_ anr)))))))
		(theorem F cge_restEnd_ ((V X C P J Y K class)) (str spot " -> pAdd (pAdd V Y) K = pAdd P J") (proof (by lia :cert ((1 -1) (2 1)))))
		(theorem F cge_innerEnd_ ((V X C P J Y K class)) (str spot " -> pAdd P (pAdd (pAdd (pMul u8 X) u8) Y) = pAdd V Y") (proof (by lia :cert ((0 1)))))
		(theorem F cge_ownOctet ((V X Y U N class) (i set) (bound q n q1 n1 set)) #"obl_region V X Y U N /\ seq_win U N i -> E. q E. n (obl_region V X Y q n /\ seq_win q n i)"
			`(!! opsUseNat q1 (Lsyl anl (Lsyl obl_regionNat anl)) (!! opsUseNat n1 (Lsyl anr (Lsyl obl_regionNat (Lsyl anl anl))) ,(put-names '() `((q ,V) (n ,V)) (λ (lf eq)
				(lf '(and (obl_region V X Y q n) (seq_win q n i))
					`(iand (mpbird ,(congr 'congr_obl_region same same same '(Lsyl anr anlr) 'anrr) (Lsyl anl anll)) (mpbird ,(congr 'congr_seq_win '(Lsyl anr anlr) 'anrr same) (Lsyl anr anll)))))))))
		(theorem F cge_padded ((V X C P J Y K U class) (bound i x q n j set))
			(str spot #" /\ mem_raw_readable U (pAdd V Y) K -> cge_filled U V X Y P J")
			(let* ((s (λ (d) `(Lsyl anl ,(up (+ d 1))))) (win `(Lsyl cgr_winNat (iand (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anll)))))) anlr))) (inner '(pAdd (pAdd (pMul (u8) X) (u8)) Y))
					(m-nat `(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl cge_inside ,(s 1))))))) (p-nat `(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl cge_inside ,(s 1))))))))
				`(!! iald i (exp (casesd
					(exp (orrd (Lsyl (!! cge_ownOctet q n q1 n1) (iand (Lsyl cge_inside ,(s 1)) (Lsyl cgr_winI (iand (iand ,p-nat (iand (Lsyl anl ,win) ,m-nat)) (iand (Lsyl anl (Lsyl anr ,win)) (mpbird (Lsyl congr_paLT (iand ,same (Lsyl cge_innerEnd_ ,(s 1)))) anr))))))))
					(exp (orld (Lmpd (Lsyl (!! cgr_winE j) (Lsyl cgr_winI (iand (iand (Lsyl anl (Lsyl cge_restNat ,(s 1))) (iand (Lsyl anl ,win) (Lsyl anr (Lsyl cge_restNat ,(s 1)))))
							(iand anr (mpbird (Lsyl congr_paLT (iand ,same (Lsyl cge_restEnd_ ,(s 1)))) (Lsyl anr (Lsyl anr ,win)))))))
						,(elim '(j) `(Lsyl (!! obl_has j i x) (iand (iand (Lsyl anl (Lsyl cge_restNat ,(s 2))) (Lsyl anr ,(up 3))) anr)))))))))))

		# -- All of it
		(theorem F cge_headLt_ ((R B H class)) #"(pNat R /\ pNat B) /\ cgc_head R B H -> pNat H /\ paLT H u10000000000000000" (proof (by lia :cert (#false ((0 1) (1 4294967296) (2 1))))))
		(theorem F cge_headBits ((R B H class)) #"(pNat R /\ pNat B) /\ cgc_head R B H -> yb_bits u40 H"
			`(Lsyl (iand (La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64)))) (iand anl (mpbird (La1i (ordLtCongR abp_pow64)) anr))) cge_headLt_))
		(theorem F cge_storeE ((N M H L A P Q class) (bound w k set))
			#"obl_store N M H L A P Q -> E. w E. k ((obl_split N M w /\ obl_under w) /\ (obl_heap w L A H P k /\ (pAdd P k = Q /\ ~ paLT u800000000000 Q)))" 'Lid)
		(define extra (λ (e a i p) (str "((cgc_low L " i " C /\\ (cgc_addrs " i " " a " /\\ cgc_sound " i ")) /\\ obl_under " e ") /\\ (((" p " = mz /\\ Q = mz) /\\ cgc_apart " i " mz mz) \\/ "
			"E. b E. o E. t ((cgm_halves C S b o " p " Q t /\\ cgm_page " e " S b o Q t) /\\ (cgm_counts " e " " i " o " p " /\\ cgc_apart " i " o " p ")))")))
		(theorem F cge_extraE ((E L C S A I P Q class) (bound b o t set)) (str "cgm_extra E L C S A I P Q -> " (extra "E" "A" "I" "P")) 'Lid)
		(theorem F cge_extraI ((E L C S A I P Q class) (bound b o t set)) (str (extra "E" "A" "I" "P") " -> cgm_extra E L C S A I P Q") 'Lid)
		(define new #"(((cgc_tile v x y P J /\ (pNat y /\ ~ (x = mz /\ y = mz))) /\ obl_empty x y s d) /\ H = yb_set I v (yo_object k x y s d))")

		# the state of the collector, for a memory that is as it was but for the tile of the object
		(theorem F cge_region0_ ((V X C P J class)) "obl_region V X C P J -> paLT mz (pAdd P J)" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F cge_noRoom ((V X Y P J Q class) (p wff)) #"cgc_tile V X Y P J /\ ~ paLT Q (pAdd P J) -> Q = mz -> p"
			(named `(exp (sylc absurd (mpbid (noteqd (Lsyl congr_paLT (iand anr ,same))) anlr) (Lsyl (!! eex c (Lsyl cge_region0_ anr)) anll))))
		)
		(theorem F cge_reach1_ ((B S O T P C class) (j set)) (str "((" all-nats #" /\ (pNat P /\ " at-p #")) /\ (pNat C /\ ~ paLT B C)) /\ (O = pAdd B u10000 /\ T = pAdd O S) -> ~ paLT O C /\ ~ paLT P O") (proof (by lia :cert (((3 1) (1 -1)) ((0 1))))))
		(theorem F cge_reach2_ ((B S O T P C class) (j set)) (str "((" all-nats #" /\ (pNat P /\ " at-p #")) /\ (pNat C /\ ~ paLT B C)) /\ (T = pAdd B u10000 /\ O = pAdd T S) -> ~ paLT O C /\ ~ paLT P O") (proof (by lia :cert (((3 1) (1 -1) (2 -1)) ((0 1))))))
		(theorem F cge_reach ((C S B O P Q T class)) #"cgm_halves C S B O P Q T /\ (pNat C /\ pNat P) -> (pNat O /\ pNat C) /\ (~ paLT O C /\ ~ paLT P O)"
			(named `(iand (iand (Lsyl anl (Lsyl anr (Lsyl cge_halvesNats anl))) (Lsyl anl anr)) (Lmpd ,(pth '(Lsyl (!! cge_halvesE j) anl) 'anr 'anl) ,(elim '(j)
				(let ((given `(iand (iand (iand (Lsyl cge_halvesNats (Lsyl anl (Lsyl anl anl))) (iand (Lsyl anr (Lsyl anr (Lsyl anl anl))) (Lsyl anr anl)))
						(iand (Lsyl anl (Lsyl anr (Lsyl anl anl))) ,(pth '(Lsyl (!! cge_halvesE j) (Lsyl anl (Lsyl anl anl))) 'anl 'anl 'anr 'anl))) anr)))
					`(Lmpd ,(pth '(Lsyl (!! cge_halvesE j) (Lsyl anl anl)) 'anl 'anr) (eord (exp (Lsyl cge_reach1_ ,given)) (exp (Lsyl cge_reach2_ ,given))))))))))
		(define more (str new #" /\ ((~ paLT Q (pAdd P J) /\ (~ E. e pr v e e. I /\ (pNat C /\ pNat Q))) /\ ((cge_kept E U P J /\ (cgc_headAt U v h /\ cgc_head x y h)) /\ (obl_under U /\ (cge_filled U v x y P J /\ cge_placed I))))"))
		(theorem F cge_extraMore ((E U L C S A I P Q J H class) (v x y k s d h set) (bound b o t e i z q n r l set)) (str more #" -> cgm_extra E L C S A I P Q -> cgm_extra U L C S (yb_set A v v) H (pAdd P J) Q")
			(let* ((g (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (tile (λ (d) (g d 'anl 'anl 'anl 'anl))) (y-nat (λ (d) (g d 'anl 'anl 'anl 'anr 'anl))) (added (λ (d) `(iand ,(g d 'anl 'anl 'anl) (iand (iand ,(g d 'anr 'anl 'anr 'anl) ,(g d 'anl 'anl 'anr)) ,(g d 'anl 'anr)))))
					(room (λ (d) (g d 'anr 'anl 'anl))) (nats (λ (d) (g d 'anr 'anl 'anr 'anr))) (place (λ (d) `(Lsyl anr (Lsyl cgi_tileNat ,(tile d))))) (old (λ (d . path) (apply pth (cons `(Lsyl (!! cge_extraE b o t) ,(at (+ d 1) 1)) path)))))
				`(exp (Lmpd ,(old 0 'anr) (eord (exp ,(mps 'cge_noRoom `(iand ,(tile 1) ,(room 1)) '(Lsyl anr (Lsyl anl anr)))) ,(foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp
					,(let ((up1 (λ (p) p)) (halves '(Lsyl anl (Lsyl anl anr))) (page '(Lsyl anr (Lsyl anl anr))) (counts '(Lsyl anl (Lsyl anr anr))) (apart '(Lsyl anr (Lsyl anr anr))))
						(let* ((d 1) (reach `(Lsyl cge_reach (iand ,halves (iand (Lsyl anl ,(nats d)) (Lsyl anl ,(place d))))))
								(store (mps 'cgb_addedStore `(iand ,(added d) ,reach) `(iand ,(old d 'anl 'anl) ,apart))))
							`(Lsyl (!! cge_extraI b o t) (iand (iand (Lsyl anl ,store) ,(g d 'anr 'anr 'anr 'anl)) (orrd ,(ex '(b o t) `(iand
								(iand (Lsyl cge_halvesMore (iand (iand ,halves ,(room d)) (iand ,(tile d) ,(y-nat d))))
									,(mps 'cge_pageMore `(iand ,(g d 'anr 'anr 'anl 'anl) (iand (iand (Lsyl anl ,(place d)) (iand (Lsyl anr ,(place d)) (Lsyl anr ,(nats d)))) (iand ,halves ,(room d)))) page))
								(iand ,(mps 'cge_countsMore `(iand (iand (iand ,(added d) ,apart) (iand (iand (Lsyl anl (Lsyl anl ,reach)) ,(place d)) ,(g d 'anr 'anr 'anr 'anr 'anr))) (iand ,(g d 'anr 'anr 'anl) ,(g d 'anr 'anr 'anr 'anr 'anl))) counts)
									(Lsyl anr ,store))))))))))
					'(b o t)))))))

		# the heap with the object, and the 2 windows cut out of it
		(theorem F cge_heapSpace ((W L A H P N class)) "obl_heap W L A H P N -> obl_space W P N" '(Lsyl anl anl))
		(theorem F cge_heapCells ((W L A H P N class)) "obl_heap W L A H P N -> obl_cells W L A H P N" (pth 'anl 'anr 'anr))
		(define tight #"((pNat K /\ (pAdd P K = Q /\ ~ paLT Q (pAdd P J))) /\ obl_region V X C P J)")
		(theorem F cge_unitSpace_ ((P K Q J V X C Z class)) (str tight #" /\ (pNat Z /\ pAdd Z u8 = V) -> ~ paLT K (pAdd (pMul u8 X) u8) /\ pAdd P (pMul u8 X) = Z") (proof (by lia :cert (((1 1) (2 -1) (4 1) (0 -1)) ((3 -1) (1 1))))))
		(theorem F cge_restSpace_ ((P K Q J V X C Y N class)) (str tight #" /\ ((pNat Y /\ pNat N) /\ pAdd Y N = C) -> ~ paLT K (pAdd (pAdd (pAdd (pMul u8 X) u8) Y) N) /\ pAdd P (pAdd (pAdd (pMul u8 X) u8) Y) = pAdd V Y") (proof (by lia :cert (((3 1) (1 1) (2 -1) (4 1) (0 -1)) ((1 1))))))
		(theorem F cge_free ((A K P J N class)) "obl_within A K P J -> obl_clear A K (pAdd P J) N" '(orld (Lsyl anr anr)))
		(theorem F cge_cutHeap ((I O P J H B W L N C K Z class) (v x y k s d set))
			(str #"((cgb_added I P J H v x y k s d /\ cgc_apart I O P) /\ (cgc_addrs H B /\ pNat P)) /\ ((obl_region v x C P J /\ ((pNat y /\ pNat K) /\ pAdd y K = C)) /\ (pNat Z /\ pAdd Z u8 = v)) -> "
				"obl_heap W L B H (pAdd P J) N -> obl_heap (seq_write (seq_write W Z mz u8) (pAdd v y) mz K) L B H (pAdd P J) N")
			(let* ((spare (λ (nats in own) (mps 'cgb_addedSpare `(iand anll (iand ,nats (Lsyl anl (Lsyl anr ,in)))) own)))
					(unit '(Lsyl cge_unitIn (iand (Lsyl anl anrl) anrr))) (rest '(Lsyl cge_restIn anrl))
					(cut (λ (in own) `(Lsyl cga_heapCut (iand (iand (Lsyl anl ,in) (iand ,(pth 'anl 'anr 'anl) ,(spare `(Lsyl anl ,in) in own))) (Lsyl cge_free ,in))))))
				`(syld ,(cut unit '(Lsyl cge_ownWord anrr)) ,(cut rest '(La1i (ax_mp tru cge_ownRest))))))
		(theorem F cge_placedOf ((W L A I P N class) (bound v r b s d q n k w o e set)) "obl_heap W L A I P N /\\ cgc_addrs I A -> cge_placed I"
			`(Lsyl (!! cge_placedI v r b s d q n) ,(all '(v r b s d) `(exp (Lmpd (Lsyl anr anr) ,(elim '(k) `(Lmpd ,(mps '(!! obl_cellsAt v k r b s d) '(Lsyl cge_heapCells (Lsyl anl anll)) 'anr) (eord
				(exp (sylc absurd (Lsyl cgn_objNn (Lsyl anr anll)) anrl))
				(exp (Lmpd (Lsyl anr anr) ,(elim '(w) `(Lmpd (Lsyl (!! cgi_bodyRegion q n) (Lsyl anl anrr)) (!! eximd q (!! eximd n (exp
					(mpbird ,(congr 'congr_obl_region `(Lsyl anl ,(mps '(!! cga_addrSame v w e) '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anll)))) '(Lsyl anl anlr))) same same same same) anr))))))))))))))))
		(theorem F cge_apartEq ((I O P T Q class)) #"O = T /\ P = Q -> (cgc_apart I O P <-> cgc_apart I T Q)" (proof (by congr)))
		(theorem F cge_apartSome ((E L C S A I P Q class) (bound b o t set)) "cgm_extra E L C S A I P Q -> E. o cgc_apart I o P"
			`(Lmpd ,(pth '(!! cge_extraE b o t) 'anr) (eord
				(exp ,(put-names '() `((o ,(num 0))) (λ (lf eq) `(mpbird (Lsyl cge_apartEq (iand anr (Lsyl anl (Lsyl anl anlr)))) (Lsyl anr anlr)))))
				(!! opsElim b (!! eximd o (!! opsElim t (exp (Lsyl anr (Lsyl anr anr)))))))))
		(theorem F cge_cutNew ((I P J H A W L N C K Z class) (v x y k s d set) (bound o e w f set))
			(str #"E. o cgc_apart I o P -> (cgb_added I P J H v x y k s d /\ (cgc_addrs I A /\ pNat P)) /\ ((obl_region v x C P J /\ ((pNat y /\ pNat K) /\ pAdd y K = C)) /\ (pNat Z /\ pAdd Z u8 = v)) -> "
				"obl_heap W L (yb_set A v v) H (pAdd P J) N -> obl_heap (seq_write (seq_write W Z mz u8) (pAdd v y) mz K) L (yb_set A v v) H (pAdd P J) N")
			(let ((added (pth 'anr 'anl 'anl)))
				`(!! eex o (exp (Lsyl cge_cutHeap (iand (iand (iand ,added anl) (iand
					(Lsyl (!! cgb_addrsMore o w f e) (iand ,(pth 'anr 'anl 'anr 'anl) (iand ,(pth `(Lsyl (!! cgb_parts e) ,added) 'anr 'anl 'anl) ,(pth `(Lsyl (!! cgb_parts e) ,added) 'anr 'anr)))) ,(pth 'anr 'anl 'anr 'anr))) (Lsyl anr anr)))))))
		(theorem F pub cge_grown ((F L C S A P Q J I H Z class) (m n e v x y k s d h set) (bound t u f set))
			(str #"(((obl_store m n I L A P Q /\ obl_split n F e) /\ pNat C) /\ cgm_extra e L C S A I P Q) /\ (" new #" /\ ((cgc_head x y h /\ ~ paLT Q (pAdd P J)) /\ (pNat Z /\ pAdd Z u8 = v))) -> "
				#"E. t E. u E. f ((mem_raw_storeRel m Z u8 h t /\ obl_split u F f) /\ (obl_store t u H L (yb_set A v v) (pAdd P J) Q /\ cgm_extra f L C S (yb_set A v v) H (pAdd P J) Q))")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (tile (λ (d) (g d 'anr 'anl 'anl 'anl 'anl))) (y-nat (λ (d) (g d 'anr 'anl 'anl 'anl 'anr 'anl))) (x-nat (λ (d) `(Lsyl anr (Lsyl anl (Lsyl cgi_tileNat ,(tile d))))))
					(place (λ (d) `(Lsyl anr (Lsyl cgi_tileNat ,(tile d))))) (p-nat (λ (d) `(Lsyl anl ,(place d)))) (j-nat (λ (d) `(Lsyl anr ,(place d)))) (extra (λ (d) (g d 'anl 'anr)))
					(empty (λ (d) (g d 'anr 'anl 'anl 'anr))) (is (λ (d) (g d 'anr 'anl 'anr))) (head (λ (d) (g d 'anr 'anr 'anl 'anl))) (room (λ (d) (g d 'anr 'anr 'anl 'anr))) (z (λ (d) (g d 'anr 'anr 'anr)))
					# 1 the arena, 2 its size, 3 the rest of the last word, 4 what is free, 5 the name is new
					(heap (λ (d) (pth (at d 1) 'anr 'anl))) (end (λ (d) (pth (at d 1) 'anr 'anr 'anl))) (space (λ (d) `(Lsyl cge_heapSpace ,(heap d)))) (k-nat (λ (d) `(Lsyl anr (Lsyl anl ,(space d)))))
					(region (λ (d) `(Lsyl anr ,(at d 2)))) (spot (λ (d) `(iand ,(region d) (iand (iand ,(y-nat d) (Lsyl indNatCv (Lsyl anl ,(at d 3)))) (Lsyl anr ,(at d 3))))))
					(bump (λ (d) `(iand (Lsyl cge_inside ,(spot d)) (iand (iand ,(j-nat d) (Lsyl indNatCv (Lsyl anl ,(at d 4)))) (iand (Lsyl cge_innerFits_ ,(spot d)) (Lsyl anr ,(at d 4)))))))
					(tight (λ (d) `(iand (iand ,(k-nat d) (iand ,(end d) ,(room d))) ,(region d))))
					(read (λ (d by nats) `(Lsyl anl (Lsyl anr ,(mps 'obl_spaceAt (space d) `(iand ,nats ,by))))))
					(times (λ (d) `(sylc pMulNat ,eight ,(x-nat d))))
					(added (λ (d) `(iand ,(g d 'anr 'anl 'anl 'anl) (iand (iand (Lsyl anl ,(at d 5)) ,(empty d)) ,(is d)))))
					# 6 the memories with the counts
					(mem (λ (d . path) (apply pth (cons (at d 6) (append '(anl anl anr) path))))) (cut (λ (d) (pth (at d 6) 'anl 'anr))) (kept (λ (d) (pth (at d 6) 'anr 'anl))) (word (λ (d) (pth (at d 6) 'anr 'anr 'anl))) (rest (λ (d) (pth (at d 6) 'anr 'anr 'anr)))
					(bits (λ (d) `(Lsyl cge_headBits (iand (iand ,(x-nat d) ,(y-nat d)) ,(head d))))) (addrs (λ (d) (pth `(Lsyl (!! cge_extraE b9 o9 t9) ,(extra d)) 'anl 'anl 'anr 'anl))))
				(named `(Lmpd (Lsyl (!! cge_storeE w1 k1) ,(g 0 'anl 'anl 'anl 'anl)) ,(elim '(w1 k1) `(Lmpd ,(tile 1) ,(elim '(c1) `(Lmpd
					,(mps '(!! cgc_left l1) `(iand ,(y-nat 2) (Lsyl cgi_roundNat ,(fst (at 2 2)))) `(Lsyl anl (Lsyl anr (Lsyl (!! cgi_roundE j9) ,(fst (at 2 2)))))) ,(elim '(l1) `(Lmpd
					(Lsyl (!! obl_restOf i1) (iand (iand ,(fst (space 3)) ,(j-nat 3)) (iand ,(end 3) ,(room 3)))) ,(elim '(i1) `(Lmpd
					,(mps '(!! obl_newName e9 u9) (heap 4) (bump 4)) (exp (Lmpd
					,(mps '(!! cge_counted t u v1 f) `(iand (iand (iand ,(pth (at 5 1) 'anl 'anl) ,(g 5 'anl 'anl 'anl 'anr)) (iand ,(pth (at 5 1) 'anl 'anr) ,(pth (extra 5) 'anl 'anr)))
							(iand ,(place 5) (iand (Lsyl cge_unitIn (iand ,(region 5) ,(z 5))) (Lsyl cge_restIn ,(spot 5)))))
						`(iand (iand (iand ,(read 5 `(Lsyl cge_unitSpace_ (iand ,(tight 5) ,(z 5))) `(iand ,(times 5) ,eight)) ,(read 5 `(Lsyl cge_restSpace_ (iand ,(tight 5) (Lsyl anr ,(spot 5)))) `(iand (sylc pAddNat (sylc pAddNat ,(times 5) ,eight) ,(y-nat 5)) (Lsyl indNatCv (Lsyl anl ,(at 5 3))))))
							(orld (Lsyl cge_apart_ (iand ,(spot 5) ,(z 5))))) ,(bits 5))) (!! eximd t (!! eximd u (!! opsElim v1 (!! eximd f (exp
							(iand (iand ,(pth (at 6 6) 'anl 'anl 'anl) ,(mem 6 'anl 'anr)) (iand
								(Lsyl (obl_storeI ,V ,V) (iand (iand ,(mem 6 'anl 'anl) ,(mem 6 'anr 'anl)) (iand
									(mpbird ,(congr 'congr_obl_heap (cut 6) same same same same same) ,(mps '(!! cge_cutNew o7 e7 w7 f7) `(Lsyl (!! cge_apartSome b8 o7 t8) ,(extra 6)) `(iand (iand ,(added 6) (iand ,(addrs 6) ,(p-nat 6))) (iand ,(spot 6) ,(z 6))) `(mpbird ,(congr 'congr_obl_heap same same same (is 6) same same) ,(mps 'obl_heapNew (heap 6) (bump 6) (empty 6)))))
									(iand (Lsyl obl_restEnd (iand (iand ,(place 6) (Lsyl indNatCv (Lsyl anl ,(at 6 4)))) (iand (Lsyl anr ,(at 6 4)) ,(end 6)))) ,(pth (at 6 1) 'anr 'anr 'anr)))))
								,(mps 'cge_extraMore `(iand ,(g 6 'anr 'anl) (iand (iand ,(room 6) (iand (Lsyl anl ,(at 6 5)) (iand ,(g 6 'anl 'anl 'anr) (Lsyl anr (Lsyl anl (Lsyl obl_storeEnd ,(g 6 'anl 'anl 'anl 'anl)))))))
									(iand (iand ,(kept 6) (iand (Lsyl cgs_headI (iand (Lsyl anl ,(z 6)) (iand (Lsyl anr ,(z 6)) ,(word 6)))) ,(head 6)))
										(iand ,(mem 6 'anr 'anr) (iand (Lsyl cge_padded (iand ,(spot 6) ,(rest 6))) (Lsyl (!! cge_placedOf v9 r9 b9 s9 d9 y9 n9 k9 w9 o9 e9) (iand ,(heap 6) ,(addrs 6))))))))
									(extra 6)))))))))))))))))))))))
		))
