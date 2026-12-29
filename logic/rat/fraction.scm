(define-library (logic rat fraction)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic word multiple) F) logic/word/multiple:))
	(export F)
	(begin
		(define F (unit "logic/rat/fraction"))
		(import-unit F logic/word/multiple:F)
		(def F same_frac ((A B C D class)) wff #"pNat C ∧ pNat D ∧ ¬ D = mz ∧ pMul A D = pMul C B")
		(def F least_frac ((A B C D class) (dummy e f set)) wff #"same_frac A B C D ∧ ∀ e ∀ f (same_frac A B e f → ¬ paLT f D)")
		(def F frac ((A B class) (dummy c d z set)) class #"{z | ∃ c ∃ d (least_frac A B c d ∧ z ∈_class pair c d)}")
		(theorem F nat_is_set ((A class)) #"pNat A → is_set A" '(!! eximi n anr))
		(theorem F at ((bound x set) (G q wff) (p (wff x)) (A class) (s #"G → is_set A") (a #"G → ∀ x p") (h #"x = A → (p ↔ q)")) #"G → q"
			'(!! opsUse x s (mpbid (Lsyl h anr) (Lsyl (!! eal x) (anwl a)))))
		(theorem F at_set ((bound x set) (q wff) (p (wff x)) (A class) (h #"x = A → (p ↔ q)")) #"is_set A → ∀ x p → q"
			'(a3d (exp (sylib exnal (Lmpd anl (!! eximd x (exp (sylc (con3d (bi1d h)) anr anlr))))))))
		(theorem F with ((bound x set) (G q wff) (p (wff x)) (A class) (s #"G → is_set A") (a #"G → q") (h #"x = A → (p ↔ q)")) #"G → ∃ x p"
			'(Lmpd s (!! eximd x (exp (mpbird (Lsyl h anr) (anwl a))))))
		(theorem F same_num ((A B C D class)) #"same_frac A B C D → pNat C" '(Lsyl anll anl))
		(theorem F same_den ((A B C D class)) #"same_frac A B C D → pNat D" '(Lsyl anlr anl))
		(theorem F same_ne ((A B C D class)) #"same_frac A B C D → ¬ D = mz" 'anlr)
		(theorem F same_mul ((A B C D class)) #"same_frac A B C D → pMul A D = pMul C B" 'anr)
		(theorem F least_same ((A B C D class)) #"least_frac A B C D → same_frac A B C D" (with-dummies (i j) 'anl))
		(theorem F least_all ((bound e f set) (A B C D class)) #"least_frac A B C D → ∀ e ∀ f (same_frac A B e f → ¬ paLT f D)" 'anr)
		(theorem F least_not ((A B C D E H class)) #"least_frac A B C D ∧ same_frac A B E H → ¬ paLT H D"
			(proof
				(he #"e = E → (∀ f (same_frac A B e f → ¬ paLT f D) ↔ ∀ f (same_frac A B E f → ¬ paLT f D))" (by congr))
				(hf #"f = H → ((same_frac A B E f → ¬ paLT f D) ↔ (same_frac A B E H → ¬ paLT H D))" (by congr))
				(Lmpd anr (!! at f (Lsyl nat_is_set (Lsyl same_den anr)) (!! at e (Lsyl nat_is_set (Lsyl same_num anr)) (Lsyl (!! least_all e f) anl) he) hf))))
		(theorem F some_least ((bound p q set) (A B C D class)) #"least_frac A B C D → ∃ p ∃ q least_frac A B p q"
			(proof
				(hp #"p = C → (∃ q least_frac A B p q ↔ ∃ q least_frac A B C q)" (by congr))
				(hq #"q = D → (least_frac A B C q ↔ least_frac A B C D)" (by congr))
				(!! with p (Lsyl nat_is_set (Lsyl same_num least_same)) (!! with q (Lsyl nat_is_set (Lsyl same_den least_same)) Lid hq) hp)))
		(theorem F below_at ((bound c d set) (A B N C D class) (E wff))
			#"∀ c ∀ d (same_frac A B c d ∧ paLT d N → E) ∧ (same_frac A B C D ∧ paLT D N) → E"
			(proof
				(hc #"c = C → (∀ d (same_frac A B c d ∧ paLT d N → E) ↔ ∀ d (same_frac A B C d ∧ paLT d N → E))" (by congr))
				(hd #"d = D → ((same_frac A B C d ∧ paLT d N → E) ↔ (same_frac A B C D ∧ paLT D N → E))" (by congr))
				(Lmpd anr (sylc (!! at_set d hd) (Lsyl nat_is_set (Lsyl same_den anrl)) (sylc (!! at_set c hc) (Lsyl nat_is_set (Lsyl same_num anrl)) anl)))))
		(theorem F none ((bound e f set) (P R (wff e f))) #"¬ ∃ e ∃ f (P ∧ R) → ∀ e ∀ f (P → ¬ R)"
			'(bi1i (bitr (bicom notnot) (!! aleqi e (bitr (bicom notnot) (!! aleqi f (bicom notnot)))))))
		# Where a fraction has a denominator below N, there is one with the least
		(theorem F lower ((bound c d set) (e f p q set) (E wff) (A B Y class))
			#"((pNat Y ∧ ∀ c ∀ d (same_frac A B c d ∧ paLT d Y → E)) ∧ (same_frac A B p q ∧ paLT q (ms Y))) ∧ (same_frac A B e f ∧ paLT f q) → E"
			'(Lsyl (!! below_at c d) (iand (Lsyl anr anll) (iand anrl (lt_step (Lsyl same_den anrl) (Lsyl same_den (Lsyl anl anlr)) (Lsyl anl anll) anrr (Lsyl anr anlr))))))
		(theorem F descend_step ((bound c d p q set) (m n set) (A B Y class))
			#"(pNat Y ∧ ∀ c ∀ d (same_frac A B c d ∧ paLT d Y → ∃ p ∃ q least_frac A B p q)) ∧ (same_frac A B m n ∧ paLT n (ms Y)) → ∃ p ∃ q least_frac A B p q"
			'(casesd
				(Lcom12 (!! eex e (!! eex f (expcom (!! lower c d)))))
				(exp (Lsyl (!! some_least p q) (iand (Lsyl anl anlr) (Lsyl (!! none e f) anr))))))
		(theorem F descend ((bound c d p q set) (A B N class))
			#"pNat N → ∀ c ∀ d (same_frac A B c d ∧ paLT d N → ∃ p ∃ q least_frac A B p q)"
			(proof
				(h0 #"x = mz → (∀ c ∀ d (same_frac A B c d ∧ paLT d x → ∃ p ∃ q least_frac A B p q) ↔ ∀ c ∀ d (same_frac A B c d ∧ paLT d mz → ∃ p ∃ q least_frac A B p q))" (by congr))
				(ha #"x = N → (∀ c ∀ d (same_frac A B c d ∧ paLT d x → ∃ p ∃ q least_frac A B p q) ↔ ∀ c ∀ d (same_frac A B c d ∧ paLT d N → ∃ p ∃ q least_frac A B p q))" (by congr))
				(hy #"x = y → (∀ c ∀ d (same_frac A B c d ∧ paLT d x → ∃ p ∃ q least_frac A B p q) ↔ ∀ c ∀ d (same_frac A B c d ∧ paLT d y → ∃ p ∃ q least_frac A B p q))" (by congr))
				(hs #"x = ms y → (∀ c ∀ d (same_frac A B c d ∧ paLT d x → ∃ p ∃ q least_frac A B p q) ↔ ∀ c ∀ d (same_frac A B c d ∧ paLT d (ms y) → ∃ p ∃ q least_frac A B p q))" (by congr))
				(b #"∀ c ∀ d (same_frac A B c d ∧ paLT d mz → ∃ p ∃ q least_frac A B p q)"
					(!! ax_gen c (!! ax_gen d (sylc absurd (Lsyl ordZeroLeast (Lsyl same_den anl)) anr))))
				(s #"pNat y ∧ ∀ c ∀ d (same_frac A B c d ∧ paLT d y → ∃ p ∃ q least_frac A B p q) → ∀ e ∀ f (same_frac A B e f ∧ paLT f (ms y) → ∃ p ∃ q least_frac A B p q)"
					(!! iald e (!! iald f (exp (!! descend_step c d p q)))))
				(!! interpInd x y h0 ha hy hs b (exp (Lsyl (!! iald c (!! iald d (exp (!! below_at e f)))) s)))))
		(theorem F pub least_frac_exists ((A B class) (bound c d set)) #"pNat A ∧ pNat B ∧ ¬ B = mz → ∃ c ∃ d least_frac A B c d"
			'(Lsyl (!! below_at e f) (iand (Lsyl (!! descend e f) (Lsyl pSuccNat anlr))
				(iand (iand Lid (La1i mEqId)) (Lsyl ordLtSuccSelf anlr)))))
		(theorem F least_unique ((G wff) (A B C D E H class) (b #"G → pNat B") (n #"G → ¬ B = mz")
				(l #"G → least_frac A B C D") (m #"G → least_frac A B E H")) #"G → C = E ∧ D = H"
			(proof
				(s #"G → same_frac A B C D" (Lsyl least_same l))
				(t #"G → same_frac A B E H" (Lsyl least_same m))
				(d #"G → D = H" (eq_of_not_lt (Lsyl same_den s) (Lsyl same_den t) (Lsyl least_not (iand m s)) (Lsyl least_not (iand l t))))
				(iand (mul_cancel (Lsyl same_num s) (Lsyl same_num t) b n
						(mEqTrd (opsSym (Lsyl same_mul s)) (mEqTrd (Lsyl Tmuleq2 d) (Lsyl same_mul t)))) d)))
		(theorem F pub frac_least ((A B C D class)) #"pNat A ∧ pNat B ∧ ¬ B = mz → least_frac A B C D → frac A B = pair C D"
			(proof
				(in #"((pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D) ∧ (least_frac A B c d ∧ u ∈_class pair c d) → u ∈_class pair C D"
					(mpbid (Lsyl bCEval (Lsyl (imp pair_eq) (least_unique (Lsyl anlr anll) (Lsyl anr anll) anrl anlr))) anrr))
				(hc #"c = C → (∃ d (least_frac A B c d ∧ u ∈_class pair c d) ↔ ∃ d (least_frac A B C d ∧ u ∈_class pair C d))" (by congr))
				(hd #"d = D → ((least_frac A B C d ∧ u ∈_class pair C d) ↔ (least_frac A B C D ∧ u ∈_class pair C D))" (by congr))
				(exp (!! iald u (bitrd (La1i (!! mBeta z (!! exeqd c (!! exeqd d (aneq2d mem_at)))))
					(ibid (Lcom12 (!! eex c (!! eex d (expcom in))))
						(exp (!! with c (Lsyl nat_is_set (Lsyl same_num (Lsyl least_same anlr)))
							(!! with d (Lsyl nat_is_set (Lsyl same_den (Lsyl least_same anlr))) (iand anlr anr) hd) hc))))))))
		# From A D = C B, C / D is E / H where A / B is
		(theorem F cross_same ((G wff) (A B C D E H class) (a #"G → pNat A") (b #"G → pNat B") (c #"G → pNat C") (d #"G → pNat D")
				(n #"G → ¬ B = mz") (x #"G → pMul A D = pMul C B")) #"G → same_frac A B E H → same_frac C D E H"
			(proof
				(ga #"G ∧ same_frac A B E H → pNat A" (anwl a))
				(gb #"G ∧ same_frac A B E H → pNat B" (anwl b))
				(gc #"G ∧ same_frac A B E H → pNat C" (anwl c))
				(gd #"G ∧ same_frac A B E H → pNat D" (anwl d))
				(ge #"G ∧ same_frac A B E H → pNat E" (Lsyl same_num anr))
				(gh #"G ∧ same_frac A B E H → pNat H" (Lsyl same_den anr))
				(s1 #"G ∧ same_frac A B E H → pMul (pMul C H) B = pMul (pMul C B) H" (by poly))
				(s2 #"G ∧ same_frac A B E H → pMul (pMul A D) H = pMul (pMul A H) D" (by poly))
				(s3 #"G ∧ same_frac A B E H → pMul (pMul E B) D = pMul (pMul E D) B" (by poly))
				(e #"G ∧ same_frac A B E H → pMul C H = pMul E D"
					(mul_cancel (sylc pMulNat gc gh) (sylc pMulNat ge gd) gb (anwl n)
						(mEqTrd s1 (mEqTrd (Lsyl Tmuleq1 (opsSym (anwl x))) (mEqTrd s2 (mEqTrd (Lsyl Tmuleq1 (Lsyl same_mul anr)) s3))))))
				(exp (iand (Lsyl anl anr) e))))
		(theorem F cross_frac ((G wff) (A B C D class) (a #"G → pNat A") (b #"G → pNat B") (n #"G → ¬ B = mz")
				(c #"G → pNat C") (d #"G → pNat D") (m #"G → ¬ D = mz") (x #"G → pMul A D = pMul C B")) #"G → frac A B = frac C D"
			(let ((iff '(ibid (cross_same a b c d n x) (cross_same c d a b m (opsSym x)))))
				`(!! mAbsCond z (!! exeqd p (!! exeqd q (aneq1d (aneqd ,iff (!! aleqd e (!! aleqd f (imeq1d ,iff))))))))))
		(theorem F frac_same ((G wff) (A B C D class) (a #"G → pNat A") (b #"G → pNat B") (n #"G → ¬ B = mz")
				(c #"G → pNat C") (d #"G → pNat D") (m #"G → ¬ D = mz") (x #"G → frac A B = frac C D")) #"G → pMul A D = pMul C B"
			(proof
				(la #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → least_frac A B p q" anlr)
				(lc #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → least_frac C D r s" anr)
				(sa #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → same_frac A B p q" (Lsyl least_same la))
				(sc #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → same_frac C D r s" (Lsyl least_same lc))
				(ga #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pNat A" (anwll a))
				(gb #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pNat B" (anwll b))
				(gc #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pNat C" (anwll c))
				(gd #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pNat D" (anwll d))
				(gp #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pNat p" (Lsyl same_num sa))
				(gq #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pNat q" (Lsyl same_den sa))
				(i #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → p = r ∧ q = s"
					(Lsyl pair_inj_set (mEqTrd (opsSym (sylc frac_least (iand (iand ga gb) (anwll n)) la))
						(mEqTrd (anwll x) (sylc frac_least (iand (iand gc gd) (anwll m)) lc)))))
				(cq #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pMul C q = pMul p D"
					(mEqTrd (Lsyl Tmuleq2 (Lsyl anr i)) (mEqTrd (Lsyl same_mul sc) (Lsyl Tmuleq1 (opsSym (Lsyl anl i))))))
				(s1 #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pMul (pMul A D) q = pMul (pMul A q) D" (by poly))
				(s2 #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pMul (pMul p B) D = pMul (pMul p D) B" (by poly))
				(s3 #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pMul (pMul C q) B = pMul (pMul C B) q" (by poly))
				(e #"((G ∧ least_frac A B p q) ∧ least_frac C D r s) → pMul A D = pMul C B"
					(mul_cancel (sylc pMulNat ga gd) (sylc pMulNat gc gb) gq (Lsyl same_ne sa)
						(mEqTrd s1 (mEqTrd (Lsyl Tmuleq1 (Lsyl same_mul sa)) (mEqTrd s2 (mEqTrd (Lsyl Tmuleq1 (opsSym cq)) s3))))))
				(Lmpd (Lsyl (!! least_frac_exists p q) (iand (iand a b) n)) (Lcom12 (!! eex p (!! eex q (expcom
					(Lmpd (anwl (Lsyl (!! least_frac_exists r s) (iand (iand c d) m))) (Lcom12 (!! eex r (!! eex s (expcom e))))))))))))
		(theorem F pub frac_eq ((A B C D class)) #"pNat A ∧ pNat B ∧ ¬ B = mz → pNat C ∧ pNat D ∧ ¬ D = mz → (frac A B = frac C D ↔ pMul A D = pMul C B)"
			(let ((ps '((anwl (Lsyl anll anl)) (anwl (Lsyl anlr anl)) (anwl (Lsyl anr anl)) (anwl (Lsyl anll anr)) (anwl (Lsyl anlr anr)) (anwl (Lsyl anr anr)))))
				`(exp (ibid (exp (frac_same ,@ps anr)) (exp (cross_frac ,@ps anr))))))))
