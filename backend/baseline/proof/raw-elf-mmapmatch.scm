(define-library (backend baseline proof raw-elf-mmapmatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an)
		(prefix (only (backend baseline proof raw-elf-rwmatch) F) backend/baseline/proof/raw-elf-rwmatch:)
		(prefix (only (backend baseline proof raw-elf-mmapeffect) F) backend/baseline/proof/raw-elf-mmapeffect:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mmapmatch"))
		(import-unit F backend/baseline/proof/raw-elf-rwmatch:F)
		(import-unit F backend/baseline/proof/raw-elf-mmapeffect:F)

		(theorem F rbe_mmapUse ((Q wff) (u g d c e t n x a j set) (bound k set) (h #"yb_at g a (yb_bv u40) k → Q"))
			#"ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u → Q"
			(proof (by cases (open ym_mmap_step) h)))
		(theorem F pub rbe_invertMmap ((W L M class) (s u g d c e t n i x a j set) (bound k set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (linux_amd64_mmap a) j → ∃ k yb_at g a (yb_bv u40) k"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_mmap a) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_mmap a) j u)" (rbe_letEdge ym_pair_set))
				(at #"yb_at g a (yb_bv u40) k1 → yb_at g a (yb_bv u40) k1" Lid)
				(arg #"yb_at g a (yb_bv u40) k1 → ∃ k yb_at g a (yb_bv u40) k" (by exi at k1))
				(use #"yi_lets W L M g d c e t n x (linux_amd64_mmap a) j u → ∃ k yb_at g a (yb_bv u40) k" (yi_map_only (!! rbe_mmapUse k1 arg)))
				(by taut edge use)))
		(theorem F pub rbe_liftMmap ((W L M class) (s u g d c e t n i x a j set))
			#"(s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_mmap a) j) ∧ ym_mmap_step g d c e t n x (linux_amd64_mmap a) j u → related (ym_step W L M) s u"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_mmap a) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_mmap a) j u)" (rbe_letEdge ym_pair_set))
				(by taut edge (yi_lets W L M g d c e t n x (linux_amd64_mmap a) j u))))

		(theorem F rbe_mmapSite ((N V class) (n p r k L set) (bound o e c s m n2 set))
			#"(abl_atSys N V n p k ∧ pNat N) ∧ ((x_reg r x_rax = Tb1 u4 ∧ elf_mmapAsk r) ∧ x_reg r x_rsi = L) → (∃ o pr (elf_state p r k) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state p r k) o ∈ elf_regStep N → ∃ e ∃ c (o = pr e c ∧ ∃ s ∃ m ∃ n2 (abl_back N V p r k c s m n2 ∧ (linux_amd64_mmapRel n L (x_reg s x_rax) n2 ∧ e = mz))))"
			'(iand (Lsyl (!! abl_mmapHas o) (iand anll anrl)) @ !! iald o @ exp
				@ Lmpd (Lsyl (!! rbe_outcome e c (xSetP xSetS (xSetP xSetS xSetS))) anr)
				@ !! eximd e @ !! eximd c @ exp @ iand anr
				@ sylc (!! abl_mmapStep s m n2) anll (sylc xElL (Lsyl xEq2 anr) anlr)))
		(theorem F rbe_mmapNat ((M K R D class)) #"linux_amd64_mmapRel M K R D → pNat R"
			(with-dummies (i b) '(eori (Lsyl rbe_errorNat anl) (Lsyl anl anll))))
		(theorem F rbe_mmapRelEq ((M K R S D class))
			#"R = S → (linux_amd64_mmapRel M K R D ↔ linux_amd64_mmapRel M K S D)" (proof (by congr)))
		(theorem F rbe_mmapResult ((M K R D class) (bound r set))
			#"linux_amd64_mmapRel M K R D → ∃ r (r = R ∧ linux_amd64_mmapRel M K r D)"
			'(Lmpd rbe_mmapNat @ !! eximd r @ exp @ iand anrr (mpbird (Lsyl rbe_mmapRelEq anrr) anl)))

		(theorem F pub rbe_matchMmap ((W L N V class) (s g d c e t n i x a j m k pc R K set) (bound o l c2 s2 k2 m2 r u set))
			#"((s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_mmap a) j) ∧ (yb_at g a (yb_bv u40) k ∧ pNat k)) ∧ ((abl_atSys N V m pc K ∧ pNat N) ∧ ((x_reg R x_rax = Tb1 u4 ∧ elf_mmapAsk R) ∧ x_reg R x_rsi = k)) → (∃ o pr (elf_state pc R K) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep N → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back N V pc R K c2 s2 k2 m2 ∧ (l = mz ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_mmapRel m k r m2 ∧ ∃ u (related (ym_step W L m) s u ∧ rbe_mmapEffect g d c e t n x j a k r m m2 u)))))))"
			(let ((both '(Lsyl (!! rbe_mmapSite o l c2 s2 k2 m2) anr))
					(step `(Lsyl rbe_liftMmap (iand ,(an 'l 'l 'l 'l 'l) anrl)))
					(args (an 'l 'l 'l 'r)))
				`(iand (Lsyl anl ,both) @ !! iald o @ syld (Lsyl (!! eal o) (Lsyl anr ,both))
					@ !! eximd l @ !! eximd c2 @ anim2d @ !! eximd s2 @ !! eximd k2 @ !! eximd m2
					@ anim2d @ exp @ iand anrr @ Lmpd (Lsyl (!! rbe_mmapResult r) anrl) @ !! eximd r @ exp
					@ iand anrl @ iand anrr @ Lmpd (Lsyl (!! rbe_makeMmap u) (iand (Lsyl anl ,args) (iand (Lsyl anr ,args) anrr)))
					@ !! eximd u @ exp @ iand ,step anrr)))
	))
