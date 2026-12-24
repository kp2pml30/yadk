# A round of the scan: the runs of its 2 loops, one after the other
(define-library (backend collector proof round)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof between) F) backend/collector/proof/between:)
		(prefix (only (backend collector proof copying) F) backend/collector/proof/copying:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/round"))
		(import-unit F backend/collector/proof/between:F)
		(import-unit F backend/collector/proof/copying:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define octets-block "(natv (nat_add N0 (sx_B0 (sx_B1 sx_Z))))")

		# --The octets
		(define copying "(cgm_copying M W L C A I f O P T E X Y y s J V N H Q R K Z)")
		(define (copy-at x y n) (str "cgm_copyAt M W L C A I f O P T E X Y y s J V N H Q R K Z v " x " " y " " n))
		(define rooted #"(cgm_sides B O P T E /\ ((pNat N /\ cgc_fills V N) /\ obl_within J (pMul u8 N) B u10000))")
		(define scan-rest #"(cgr_scanAll P0 L0 R0 N0 P Q1 (cgm_scanning M W L C A I O P T E J V N) b n /\ ((pNat n /\ cgm_words T s) /\ ~ paLT (pAdd y (pMul u8 n)) E))")
		(define on (str "(cgr_has P0 L0 N0 " octets-block " (cg_octets N0) /\\ " rooted ") /\\ " scan-rest))
		(define end "(pAdd (cgm_behind Q R) K)")
		(theorem F cgy_octetsAllAt ((P0 L0 R0 N0 X1 X2 X3 X4 X7 D K class) (b set) (bound u x y set))
			(str "cgr_octetsAll P0 L0 R0 N0 X1 X2 X3 X4 X7 D b K -> pr u (pr x (pr y K)) e. D -> cgr_ok P0 L0 R0 " octets-block
				" u (sxd_from1 (cgr_w X1 (cgr_w X2 (cgr_w X3 (cgr_w X4 (cgr_w x (cgr_w y (cgr_w X7 mz)))))))) b")
			(inst '(u x y)))
		(theorem F cgy_copyC ((M W L C A I O P T E X Y J V N H Q R K Z U class) (f y s v z j m set)) (str "m = U -> (" (copy-at "z" "j" "m") " <-> " (copy-at "z" "j" "U") ")") (proof (by congr)))
		(theorem F cgy_copyBack ((M W L C A I O P T E X Y J V N H Q R K Z class) (f y s v z j k set) (bound m set)) (str (copy-at "z" "j" "k") " -> pr v (pr z (pr j k)) e. " copying)
			`(Lsyl (bi2i (!! cgm_copyIn m ,V)) (!! xPut m ,V (iand anr (mpbird (Lsyl cgy_copyC anr) anl)))))
		(theorem F cgy_turnsC ((X Y D class)) "X = Y -> (cgr_octetsTurns X D <-> cgr_octetsTurns Y D)" (proof (by congr)))
		(theorem F cgy_stopsC ((P0 L0 R0 N0 X1 X2 X3 X4 X Y D b class)) "X = Y -> (cgr_octetsStops P0 L0 R0 N0 X1 X2 X3 X4 X D b <-> cgr_octetsStops P0 L0 R0 N0 X1 X2 X3 X4 Y D b)" (proof (by congr)))
		(theorem F cgy_octetsRun1 ((P0 L0 R0 N0 M W L C A I B O P T E J V N Q1 X Y H Q R K Z class) (b n k f y s g set) (bound v z j u x t w m set) (hP #"xSet P") (hQ #"xSet Q1"))
			(str "(" on ") /\\ ((pNat k /\\ " (copy-at "z" "j" "k") ") /\\ g = " end ") -> cgr_ok P0 L0 R0 " octets-block
				" v (sxd_from1 (cgr_w P (cgr_w Q1 (cgr_w y (cgr_w s (cgr_w z (cgr_w j (cgr_w g mz)))))))) b")
			`(Lmpd (Lsyl (!! cgy_copyBack m) ,(pth 'anr 'anl 'anr)) (Lsyl (!! cgy_octetsAllAt v z j)
				,(mps `(cgr_octetsLoop hP hQ ,V ,V ,V)
					`(iand ,(pth 'anl 'anl 'anl) (iand
						(mpbird (Lsyl cgy_stopsC anrr) (Lsyl (!! cgy_octetsStops u x t w (!! cgm_octetsDone w)) ,(pth 'anl 'anr)))
						(mpbird (Lsyl cgy_turnsC anrr) (Lsyl cgm_octetsTurns ,(pth 'anl 'anl 'anr)))))
					(pth 'anr 'anl 'anl)))))
		(theorem F pub cgy_octetsRun ((P0 L0 R0 N0 M W L C A I B O P T E J V N Q1 X Y H Q R K Z class) (b n k f y s g set) (bound v z j set) (hP #"xSet P") (hQ #"xSet Q1"))
			(str "(" on ") /\\ ((pNat k /\\ " (copy-at "z" "j" "k") ") /\\ g = " end ") -> cgr_ok P0 L0 R0 " octets-block
				" v (sxd_from1 (cgr_w P (cgr_w Q1 (cgr_w y (cgr_w s (cgr_w z (cgr_w j (cgr_w g mz)))))))) b")
			'(!! cgy_octetsRun1 v z j u x t w m hP hQ))

		# --The places
		(theorem F cgy_oldEnds ((Q R K Y P class))
			#"((pNat Q /\ pNat R) /\ (pNat K /\ pNat P)) /\ (pAdd (pAdd (pMul u8 R) u8) K = Y /\ ~ paLT P (pAdd Q Y)) -> ~ paLT P (pAdd (pAdd Q (pMul u8 R)) u8) /\ ~ paLT P (pAdd (pAdd (pAdd Q (pMul u8 R)) u8) K)"
			(proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F cgy_newEnd ((X R E class)) #"((pNat X /\ pNat R) /\ pNat E) /\ ~ paLT E (pAdd X (pAdd (pMul u8 R) u8)) -> ~ paLT E (pAdd (pAdd X (pMul u8 R)) u8)" (proof (by lia :cert ((0 1)))))
		(theorem F cgy_wordTo ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT B A /\ ~ paLT u800000000000 B) -> pNat A /\ yb_bits u40 A" '(iand anll (Lsyl obl_bits48 cgm_below_)))
		(theorem F cgy_places1 ((U L C A I F B O P T E X Y S G H Q R K Z class) (bound k n m set))
			#"cgm_sides B O P T E /\ (cgc_inv U L C A I F O P T E X Y S G /\ cgc_hole I F X Y H Q R K Z) -> ((pNat (pAdd (pAdd Q (pMul u8 R)) u8) /\ yb_bits u40 (pAdd (pAdd Q (pMul u8 R)) u8)) /\ (pNat (pAdd (pAdd X (pMul u8 R)) u8) /\ yb_bits u40 (pAdd (pAdd X (pMul u8 R)) u8))) /\ (pNat (pAdd (pAdd (pAdd Q (pMul u8 R)) u8) K) /\ yb_bits u40 (pAdd (pAdd (pAdd Q (pMul u8 R)) u8) K))"
			(let* ((nums (λ path (apply pth (append (list '(Lsyl (!! cgy_numbers k n m) anr) 'anl) path)))) (nat-q '(Lsyl anr (Lsyl (!! cgy_numbers k n m) anr)))
					(nat-x (nums 'anl 'anl 'anl)) (nat-r (nums 'anl 'anr 'anl)) (nat-k (nums 'anl 'anr 'anr)) (nat-e (nums 'anr 'anr 'anl 'anl 'anr)) (nat-p (pth 'anl 'anl 'anl 'anr 'anr))
					(behind (λ (nat) `(sylc pAddNat (sylc pAddNat ,nat (sylc pMulNat ,eight ,nat-r)) ,eight))) (top (λ (s) (pth 'anl 'anr 'anr s)))
					(old `(Lsyl cgy_oldEnds (iand (iand (iand ,nat-q ,nat-r) (iand ,nat-k ,nat-p)) (iand ,(nums 'anr 'anl) (Lsyl ,(pth 'anl 'anr 'anr) (Lsyl cgc_holeAt anr))))))
					(word (λ (nat nat-top le top) `(Lsyl cgy_wordTo (iand (iand ,nat ,nat-top) (iand ,le ,top))))))
				`(iand (iand
						,(word (behind nat-q) nat-p `(Lsyl anl ,old) (top 'anl))
						,(word (behind nat-x) nat-e `(Lsyl cgy_newEnd (iand (iand (iand ,nat-x ,nat-r) ,nat-e) (Lsyl anr (Lsyl cgy_lastHalf ,(nums))))) (top 'anr)))
					,(word `(sylc pAddNat ,(behind nat-q) ,nat-k) nat-p `(Lsyl anr ,old) (top 'anl)))))
		(theorem F pub cgy_places ((U L C A I F B O P T E X Y S G H Q R K Z class))
			#"cgm_sides B O P T E /\ (cgc_inv U L C A I F O P T E X Y S G /\ cgc_hole I F X Y H Q R K Z) -> ((pNat (cgm_behind Q R) /\ yb_bits u40 (cgm_behind Q R)) /\ (pNat (cgm_behind X R) /\ yb_bits u40 (cgm_behind X R))) /\ (pNat (pAdd (cgm_behind Q R) K) /\ yb_bits u40 (pAdd (cgm_behind Q R) K))"
			(named 'cgy_places1))

		# --Behind the slots
		(define (stored v z j g) (str "(cgr_put u x t H " v " " z " " j " /\\ cgr_sum " z " K " g ") /\\ cgr_ok P0 L0 R0 " octets-block " " v
			" (sxd_from1 (cgr_w P (cgr_w Q1 (cgr_w y (cgr_w s (cgr_w " z " (cgr_w " j " (cgr_w " g " mz)))))))) b"))
		(define next (str "E. v E. z E. j E. g (" (stored "v" "z" "j" "g") ")"))
		# folded, so that its names can be those of the proof
		(def F local cgy_slotsNext ((P0 L0 R0 N0 P Q1 H K y s x t u b class) (dummy v z j g set)) wff next)
		(theorem F cgy_slotsNextI ((P0 L0 R0 N0 P Q1 H K y s x t u b class) (bound v z j g set)) (str next " -> cgy_slotsNext P0 L0 R0 N0 P Q1 H K y s x t u b") 'Lid)
		(theorem F cgy_holeOf ((I F B X Y H Q R K Z class)) #"cgm_place I F B X Y H Q X R K Z /\ ~ Y = mz -> cgc_hole I F X Y H Q R K Z /\ cgc_fills Z R"
			`(iand (Lmpd (Lsyl anr anl) (eord (exp anrl) (exp (sylc absurd (Lsyl anr anl) ,(pth 'anr 'anl 'anr))))) (Lsyl anl anl)))
		(theorem F cgy_storeC ((U A D X V class)) "A = D -> (mem_raw_storeRel U A u8 X V <-> mem_raw_storeRel U D u8 X V)" (proof (by congr)))
		(theorem F cgy_copyAtC ((M W L C A I F O P T E X Y S G J V N H Q R K Z U A1 A2 D1 D2 k class))
			(let ((at (λ (x y) (str "cgm_copyAt M W L C A I F O P T E X Y S G J V N H Q R K Z U " x " " y " k")))) (str #"A1 = D1 /\ A2 = D2 -> (" (at "A1" "A2") " <-> " (at "D1" "D2") ")"))
			`,(congr 'congr_cgm_copyAt same same same same same same same same same same same same same same same same same same same same same same same same 'anl 'anr same))
		(define loop-on (str "(cgr_has P0 L0 N0 " octets-block " (cg_octets N0) /\\ " rooted
			#") /\ (cgr_scanAll P0 L0 R0 N0 P Q1 (cgm_scanning M W L C A I O P T E J V N) b n /\ (pNat n /\ ~ paLT (pAdd y (pMul u8 n)) E))"))
		(define sizes #"((pNat k /\ pMul u8 k = K) /\ (yb_bits u40 H /\ ~ Y = mz))")
		(define state (str #"((cgm_both M W O P T E X (pAdd (pMul u8 R) u8) u w /\ (cgc_inv w L C A I f O P T E X Y y s /\ cgc_sent w L f J V N)) /\ "
			#"cgm_place I f B X Y H Q X R K Z) /\ (cgc_sent w L f X Z R /\ cgm_words T s)"))
		(theorem F cgy_slotsEnd ((P0 L0 R0 N0 M W L C A I B O P T E J V N Q1 X Y H Q R K Z class) (b n k y u s x t w f set) (bound v z j g set) (hP #"xSet P") (hQ #"xSet Q1"))
			(str "((" loop-on ") /\\ " sizes ") /\\ ((x = pAdd Q (pMul u8 R) /\\ t = pAdd X (pMul u8 R)) /\\ (" state ")) -> cgy_slotsNext P0 L0 R0 N0 P Q1 H K y s x t u b")
			(let*
				# 1 has the hole and the contents, 2 the places, 3 the store and the copy, 4 to 6 the places as names
				((given (λ (d . path) (apply pth (append (list (up d) 'anl 'anl) path)))) (size (λ (d . path) (apply pth (append (list (up d) 'anl 'anr) path)))) (is (λ (d s) (pth (up d) 'anr 'anl s)))
					(st (λ (d . path) (apply pth (append (list (up d) 'anr 'anr) path)))) (root (λ (d) (given d 'anl 'anr))) (z-is (snd (at 6 4))) (j-is (snd (at 6 5))) (g-is (snd (at 6 6)))
					(bits (λ (eq p) `(mpbird ,(congr 'congr_yb_bits same eq) ,p))))
				`(Lmpd (Lsyl cgy_holeOf (iand ,(st 0 'anl 'anr) ,(size 0 'anr 'anr))) (exp
					(Lmpd (Lsyl cgy_places (iand ,(pth (root 1) 'anl) (iand ,(st 1 'anl 'anl 'anr 'anl) (Lsyl anl ,(at 1 1))))) (exp
						(Lmpd (Lsyl (!! cgy_between v) (iand (iand ,(root 2) (iand ,(size 2 'anr 'anl) ,(size 2 'anl))) (iand (iand ,(st 2 'anl 'anl) (Lsyl anl ,(at 2 1))) (iand (Lsyl anr ,(at 2 1)) ,(st 2 'anr 'anl)))))
							(!! opsElim v (exp (!! opsUseNat z ,(pth (at 3 2) 'anl 'anl 'anl) (!! opsUseNat j ,(pth (at 4 2) 'anl 'anr 'anl) (!! opsUseNat g ,(pth (at 5 2) 'anr 'anl)
								(Lsyl (!! cgy_slotsNextI v z j g) ,(ex '(v z j g) `(iand (iand
									(iand (mpbird (Lsyl cgy_storeC ,(is 6 'anr)) (Lsyl anl ,(at 6 3))) (iand
										(iand (mEqTrd ,(congr 'congr_pAdd (is 6 'anl) same) (opsSym ,z-is)) ,(bits z-is (pth (at 6 2) 'anl 'anl 'anr)))
										(iand (mEqTrd ,(congr 'congr_pAdd (is 6 'anr) same) (opsSym ,j-is)) ,(bits j-is (pth (at 6 2) 'anl 'anr 'anr)))))
									(iand (mEqTrd ,(congr 'congr_pAdd z-is same) (opsSym ,g-is)) ,(bits g-is (pth (at 6 2) 'anr 'anr))))
									(Lsyl (!! cgy_octetsRun v z j hP hQ) (iand
										(iand ,(given 6 'anl) (iand ,(given 6 'anr 'anl) (iand (iand ,(given 6 'anr 'anr 'anl) ,(st 6 'anr 'anr)) ,(given 6 'anr 'anr 'anr))))
										(iand (iand ,(size 6 'anl 'anl) (mpbird (Lsyl cgy_copyAtC (iand ,z-is ,j-is)) (Lsyl anr ,(at 6 3)))) ,g-is))))))))))))))))))
		(theorem F cgy_slotsStops1 ((P0 L0 R0 N0 M W L C A I B O P T E J V N Q1 X Y H Q R K Z X7 D class) (b n k y set) (bound u s x t w f v z j g set) (hP #"xSet P") (hQ #"xSet Q1")
				(sd #"pr u (pr s (pr x (pr t mz))) e. D -> (x = pAdd Q (pMul u8 R) /\ t = pAdd X (pMul u8 R)) /\ E. w E. f (((cgm_both M W O P T E X (pAdd (pMul u8 R) u8) u w /\ (cgc_inv w L C A I f O P T E X Y y s /\ cgc_sent w L f J V N)) /\ cgm_place I f B X Y H Q X R K Z) /\ (cgc_sent w L f X Z R /\ cgm_words T s))"))
			(str "(" loop-on ") /\\ (" sizes " /\\ X7 = pAdd Q (pMul u8 R)) -> A. u A. s A. x A. t (pr u (pr s (pr x (pr t mz))) e. D -> x = X7 /\\ cgy_slotsNext P0 L0 R0 N0 P Q1 H K y s x t u b)")
			(all '(u s x t) `(exp (Lmpd (Lsyl anl (Lsyl sd anr)) (exp (iand (mEqTrd ,(pth 'anr 'anl) (opsSym ,(pth 'anl 'anl 'anr 'anr)))
				(Lmpd (Lsyl anr (Lsyl sd anlr)) ,(elim '(w f) `(Lsyl (!! cgy_slotsEnd v z j g hP hQ)
					(iand (iand ,(pth (up 1) 'anl 'anl 'anl) ,(pth (up 1) 'anl 'anl 'anr 'anl)) (iand ,(snd (up 1)) anr)))))))))))
		(theorem F pub cgy_slotsStops ((P0 L0 R0 N0 M W L C A I B O P T E J V N Q1 X Y H Q R K Z X7 D class) (b n k y set) (bound u s x t w f set) (hP #"xSet P") (hQ #"xSet Q1")
				(sd #"pr u (pr s (pr x (pr t mz))) e. D -> (x = pAdd Q (pMul u8 R) /\ t = pAdd X (pMul u8 R)) /\ E. w E. f (((cgm_both M W O P T E X (pAdd (pMul u8 R) u8) u w /\ (cgc_inv w L C A I f O P T E X Y y s /\ cgc_sent w L f J V N)) /\ cgm_place I f B X Y H Q X R K Z) /\ (cgc_sent w L f X Z R /\ cgm_words T s))"))
			(str "(" loop-on ") /\\ (" sizes " /\\ X7 = pAdd Q (pMul u8 R)) -> cgr_slotsStops P0 L0 R0 N0 P Q1 y X7 H K D b")
			'(!! cgy_slotsStops1 u s x t w f v z j g hP hQ sd))
	))
