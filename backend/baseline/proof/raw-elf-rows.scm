(define-library (backend baseline proof raw-elf-rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an mp*)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(prefix (only (backend baseline proof raw-elf) F) backend/baseline/proof/raw-elf:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rows"))
		(import-unit F backend/baseline/proof/raw-elf:F)

		(theorem F rbe_oneWord ((W L class) (bound b c d set)) #"yb_layout W L → pr b c ∈ L → pr b d ∈ L → c = d"
			(with-dummies (w e) '(Lsyl (!! eal d) (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl anr anl))))))
		(theorem F rbe_layoutWord ((W L B A C class) (hb #"xSet B") (ha #"xSet A"))
			#"yb_layout W L ∧ (pr B A ∈ L ∧ pr B C ∈ L) → xSet C → A = C"
			(let ((at (λ (eq h) `(mpbird (Lsyl sxx_elEq (sylc pair_eq ,(an 'l 'l 'r) ,eq)) ,h))))
				`(exp (!! opsUse b (La1i hb) (!! opsUse a (La1i ha) (!! opsUse c ,(an 'l 'l 'r)
					(mEqTrd (opsSym anlr) (mEqTrd
						,(mp* '(!! rbe_oneWord b a c) (an 'l 'l 'l 'l 'l)
							(at 'anlr (an 'l 'l 'l 'l 'r 'l)) (at 'anr (an 'l 'l 'l 'l 'r 'r))) anr))))))))
		(theorem F rbe_rowCong ((W E L Ls Z R S class))
			#"R = S → (rbe_row W E L Ls Z R ↔ rbe_row W E L Ls Z S)"
			'(!! exeqd l (!! exeqd u (!! exeqd t (!! exeqd k (!! exeqd i (aneq1d (aneq2d Teqeq1))))))))
		(theorem F rbe_rowFor ((W E L Ls Z R class) (hr #"xSet R"))
			#"rbe_rows W E L Ls Z ∧ R ∈ W → rbe_row W E L Ls Z R"
			(with-dummies (b d) '(!! opsUse r (La1i hr)
				(mpbid (Lsyl rbe_rowCong anr)
					(Lmpd (mpbird (Lsyl sxx_elEq anr) anlr) (Lsyl (!! eal r) (Lsyl anl anll)))))))
		(define (under rule names body) (foldr (λ (x p) `(!! ,rule ,x ,p)) body names))
		(theorem F pub rbe_rowAt ((W E L Ls Z B D A class) (bound l u t k i set) (hb #"xSet B") (hd #"xSet D") (ha #"xSet A"))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (pr B D ∈ W ∧ pr B A ∈ L) → ∃ l ∃ u ∃ t ∃ k ∃ i ( (((sx_isNat l ∧ paLT (natv l) (natv Z)) ∧ (rbe_sig u t ∧ (natv l = mz → u = sx_Nil))) ∧ (B = natv l ∧ D = pr t k)) ∧ ((((pNat i ∧ paLT (x_addr i) elf_codeEnd) ∧ A = x_addr i) ∧ (natv (bl_address (ab_quad_at Ls l)) = x_addr i ∧ abl_fourI Ls (sx_iLab l) (x_addr i))) ∧ rbe_Code W E L Ls Z k (bl_enter u) (ab_params u (sx_B1 sx_Z)) i))"
			(let* ((parts `(xInjD hb hd sxd_natvSet (xSetP xSetS xSetS) ,(an 'r 'l 'r)))
					(at-b `(mpbird (Lsyl sxx_elEq (sylc pair_eq (Lsyl anl ,parts) (La1i mEqId))) ,(an 'r 'r 'l 'l 'r)))
					(addr-set `(Lsyl ws_natSet (sylc pAddNat (La1i ,(nat #x400000)) ,(an 'r 'r 'l 'l 'l 'l))))
					(addr `(sylc (rbe_layoutWord hb ha) (iand ,(an 'l 'l 'l) (iand ,(an 'l 'r 'r) ,at-b)) ,addr-set)))
				`(Lmpd (Lsyl (rbe_rowFor (xSetP hb hd)) (iand anlr anrl))
					,(under 'eximd '(l u t k i) `(exp (iand
						(iand ,(an 'r 'l 'l) ,parts)
						(iand (iand (iand ,(an 'r 'r 'l 'l 'l) ,addr) ,(an 'r 'r 'l 'r)) ,(an 'r 'r 'r))))))))

		(theorem F rbe_addrCong ((Ls X Y A B class))
			#"X = Y ∧ A = B → ((x_word A ∧ (abl_fourI Ls (sx_iLab X) A ∧ paLT A elf_codeEnd)) ↔ (x_word B ∧ (abl_fourI Ls (sx_iLab Y) B ∧ paLT B elf_codeEnd)))"
			(proof (by congr)))
		(theorem F pub rbe_addrAt ((W E L Ls Z X class) (d w set))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ (sx_isNat X ∧ (pr (natv X) d ∈ W ∧ pr (natv X) w ∈ L)) → natv (bl_address (ab_quad_at Ls X)) = w ∧ (x_word w ∧ (abl_fourI Ls (sx_iLab X) w ∧ paLT w elf_codeEnd))"
			(let* ((label (mp* 'natvInj (an 'l 'r 'l) (an 'r 'l 'l 'l 'l) (an 'r 'l 'r 'l)))
					(word (an 'r 'r 'l 'l 'r))
					(num `(sylc pAddNat (La1i ,(nat #x400000)) ,(an 'r 'r 'l 'l 'l 'l)))
					(limit (an 'r 'r 'l 'l 'l 'r))
					(small (mp* 'ordTrans num limit `(La1i ,(lt #x80000000 (expt 2 64)))))
					(decode `(Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq (La1i mEqId) ,label)))))
				`(Lmpd (Lsyl (!! rbe_rowAt l u t k i sxd_natvSet xSetS xSetS) (iand anl anrr))
					,(under 'opsElim '(l u t k i) `(exp (iand
						(mEqTrd ,decode (mEqTrd ,(an 'r 'r 'l 'r 'l) (opsSym ,word)))
						(mpbird (Lsyl rbe_addrCong (iand ,label ,word))
							(iand (iand ,num ,small) (iand ,(an 'r 'r 'l 'r 'r) ,limit)))))))))

		(theorem F rbe_sigCong ((U S T class)) #"S = T → (rbe_sig U S ↔ rbe_sig U T)" (proof (by congr)))
		(theorem F rbe_bodyCong ((W E L Ls Z K J U V I class))
			#"K = J ∧ U = V → (rbe_Code W E L Ls Z K (bl_enter U) (ab_params U (sx_B1 sx_Z)) I ↔ rbe_Code W E L Ls Z J (bl_enter V) (ab_params V (sx_B1 sx_Z)) I)"
			'(Lsyl sx_indCong (sylc pair_eq anl (sylc pair_eq (Lsyl bl_enterEq anr)
				(sylc pair_eq (sylc ab_paramsEq anr (La1i mEqId)) (La1i mEqId))))))
		(theorem F pub rbe_reentry ((W E L Ls Z T A K class) (bound u i set) (ht #"xSet T") (ha #"xSet A") (hk #"xSet K"))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ yb_blockAt W L T A K → ∃ u ∃ i ((rbe_sig u T ∧ (pNat i ∧ A = x_addr i)) ∧ rbe_Code W E L Ls Z K (bl_enter u) (ab_params u (sx_B1 sx_Z)) i)"
			(let ((parts `(xInjD ht hk xSetS xSetS ,(an 'l 'r 'r))))
				`(!! opsUse b anr (Lsyl
					(!! eex l (!! eximi u (!! eex t (!! eex k (!! eximi i (iand
						(iand (mpbird (Lsyl rbe_sigCong (Lsyl anl ,parts)) ,(an 'l 'l 'r 'l))
							(iand ,(an 'r 'l 'l 'l 'l) ,(an 'r 'l 'l 'r)))
						(mpbird (Lsyl rbe_bodyCong (iand (Lsyl anr ,parts) (La1i mEqId))) anrr)))))))
					(Lsyl (!! rbe_rowAt l u t k i xSetS (xSetP ht hk) ha) (iand anll (iand anrr anrl)))))))
		(theorem F rbe_pcSet () #"xSet (pAdd elf_entry (Tb0 (Tb1 u2)))"
			(let ((plus (λ (a b) `(ax_mp ,b (ax_mp ,a pAddNat)))))
				`(ax_mp ,(plus (plus (nat #x400000) (plus (nat #x80) (plus (nat #x20) (nat #x10)))) (nat 10)) ws_natSet)))
		(theorem F rbe_entryWord ((W E L class)) #"rbe_entry W E L → pr mz (pAdd elf_entry (Tb0 (Tb1 u2))) ∈ L"
			(with-dummies (k) 'anrr))
		(theorem F pub rbe_entryAt ((W E L Ls Z class) (bound k i set))
			#"(yb_layout W L ∧ rbe_rows W E L Ls Z) ∧ rbe_entry W E L → ∃ k ∃ i ((pr mz (pr mz k) ∈ W ∧ (pNat i ∧ pAdd elf_entry (Tb0 (Tb1 u2)) = x_addr i)) ∧ rbe_Code W E L Ls Z k (bl_enter sx_Nil) (ab_params sx_Nil (sx_B1 sx_Z)) i)"
			(let* ((zero '(ax_mp pZeroNat ws_natSet))
					(parts `(xInjD ,zero xSetS xSetS xSetS ,(an 'r 'l 'r 'r)))
					(nil-u `(Lmpd (opsSym ,(an 'r 'l 'r 'l)) ,(an 'r 'l 'l 'r 'r))))
				`(Lmpd ,(an 'r 'r 'l) (!! eximd k (exp (Lmpd
					(Lsyl (!! rbe_rowAt l u t j i ,zero (xSetP ,zero xSetS) rbe_pcSet) (iand anll (iand anr (Lsyl rbe_entryWord anlr))))
					,(under 'opsElim '(l u t j) `(!! eximd i (exp (iand
						(iand anlr (iand ,(an 'r 'r 'l 'l 'l 'l) ,(an 'r 'r 'l 'l 'r)))
						(mpbird (Lsyl rbe_bodyCong (iand (Lsyl anr ,parts) (opsSym ,nil-u))) ,(an 'r 'r 'r))))))))))))
))
