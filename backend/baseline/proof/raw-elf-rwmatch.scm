(define-library (backend baseline proof raw-elf-rwmatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an)
		(prefix (only (backend baseline proof raw-elf-rwsite) F) backend/baseline/proof/raw-elf-rwsite:)
		(prefix (only (backend baseline proof raw-elf-rweffect) F) backend/baseline/proof/raw-elf-rweffect:)
		(prefix (only (backend baseline proof raw-elf-rwpre) F) backend/baseline/proof/raw-elf-rwpre:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rwmatch"))
		(import-unit F backend/baseline/proof/raw-elf-rwsite:F)
		(import-unit F backend/baseline/proof/raw-elf-rweffect:F)
		(import-unit F backend/baseline/proof/raw-elf-rwpre:F)

		# Counts and errors both supply a set for the result register
		(theorem F rbe_errorNat ((R class)) #"linux_amd64_error R → pNat R" (with-dummies (a) 'anl))
		(theorem F rbe_readNat ((M F B K R D E class)) #"linux_amd64_readRel M F B K R D E → pNat R"
			'(rsyl anr @ !! eex z @ !! eex i @ rsyl anrr @ eori anll (Lsyl rbe_errorNat anl)))
		(theorem F rbe_writeNat ((M F B K R E class)) #"linux_amd64_writeRel M F B K R E → pNat R"
			'(rsyl anrr @ eori anl rbe_errorNat))
		(theorem F rbe_readRelEq ((M F B K R S D E class))
			#"R = S → (linux_amd64_readRel M F B K R D E ↔ linux_amd64_readRel M F B K S D E)" (proof (by congr)))
		(theorem F rbe_writeRelEq ((M F B K R S E class))
			#"R = S → (linux_amd64_writeRel M F B K R E ↔ linux_amd64_writeRel M F B K S E)" (proof (by congr)))
		(define (result nat eq)
			`(Lmpd ,nat @ !! eximd r @ exp @ iand anrr (mpbird (Lsyl ,eq anrr) anl)))
		(theorem F rbe_readResult ((M F B K R D E class) (bound r set))
			#"linux_amd64_readRel M F B K R D E → ∃ r (r = R ∧ linux_amd64_readRel M F B K r D E)"
			(result 'rbe_readNat 'rbe_readRelEq))
		(theorem F rbe_writeResult ((M F B K R E class) (bound r set))
			#"linux_amd64_writeRel M F B K R E → ∃ r (r = R ∧ linux_amd64_writeRel M F B K r E)"
			(result 'rbe_writeNat 'rbe_writeRelEq))

		# Keep the event and machine return fixed while constructing the raw successor
		(define (under names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		(define (match-call site back result make raw lift)
			(let* ((both `(Lsyl ,site anr))
					(step `(Lsyl ,lift (iand ,(an 'l 'l 'l 'l 'l) anrl)))
					(pair (under raw `(exp (iand ,step anrr))))
					(new `(Lsyl ,make (iand ,(an 'l 'l 'l 'r) anrr)))
					(keep (under back `(anim2d @ exp @ Lmpd (Lsyl ,result anr) @ !! eximd r @ exp
						@ iand anrl @ iand anrr (Lmpd ,new ,pair)))))
				`(iand (Lsyl anl ,both) @ !! iald o @ syld (Lsyl (!! eal o) (Lsyl anr ,both))
					@ !! eximd l @ !! eximd c2 @ anim2d ,keep)))

		(theorem F pub rbe_matchRead ((W L N V class) (s g d c e t n i0 x f a b j m v p k q y pc R K set) (bound o l c2 s2 k2 m2 r z i h w u set))
			#"((s = ym_state g d c e t n i0 ∧ i0 = yb_let x (linux_amd64_read f a b) j) ∧ (rbe_rwArgs m g d f a b v p k q ∧ ym_running y)) ∧ (abl_ask N V m pc R K v p k mz ∧ (mem_raw_readable m p k ∧ pNat p)) → (∃ o pr (elf_state pc R K) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep N → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back N V pc R K c2 s2 k2 m2 ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_readRel m v p k r m2 l ∧ ∃ z ∃ i ∃ h ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_readEffect g d c e t n x j f v p k q y r l m m2 z i h w u))))))"
			(match-call '(!! rbe_readSite o l c2 s2 k2 m2) '(s2 k2 m2) '(!! rbe_readResult r)
				'(!! rbe_makeRead z i h w u) '(z i h w u) 'rbe_liftRead))

		(theorem F pub rbe_matchWrite ((W L N V class) (s g d c e t n i0 x f a b j m v p k q y pc R K set) (bound o l c2 s2 k2 r z h w u set))
			#"((s = ym_state g d c e t n i0 ∧ i0 = yb_let x (linux_amd64_write f a b) j) ∧ (rbe_rwArgs m g d f a b v p k q ∧ ym_running y)) ∧ (abl_ask N V m pc R K v p k u1 ∧ (mem_raw_readable m p k ∧ pNat p)) → (∃ o pr (elf_state pc R K) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep N → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 (abl_back N V pc R K c2 s2 k2 m ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_writeRel m v p k r l ∧ ∃ z ∃ h ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_writeEffect g d c e t n x j f v p k q y r l m z h w u))))))"
			(match-call '(!! rbe_writeSite o l c2 s2 k2) '(s2 k2) '(!! rbe_writeResult r)
				'(!! rbe_makeWrite z h w u) '(z h w u) 'rbe_liftWrite))
	))
