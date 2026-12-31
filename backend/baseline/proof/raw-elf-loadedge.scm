(define-library (backend baseline proof raw-elf-loadedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-rwpre) F) backend/baseline/proof/raw-elf-rwpre:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-loadedge"))
		(import-unit F backend/baseline/proof/raw-elf-rwpre:F)
		(def F rbe_loadArgs ((M G A K L O P class)) wff
			#"(yb_at G A (yb_bv u40) P ∧ ym_access P K L O) ∧ (ym_mapped M P K ∧ ym_load_order O)")

		(theorem F rbe_loadUse ((W L M class) (u g d c e t n x a k l o j set) (bound p set) (Q wff)
				(h #"(yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o) → Q"))
			#"ym_let_step W L M g d c e t n x (ym_load a k l o) j u → Q"
			(proof
				(pure #"ym_pure W L (ym_load a k l o) g d v r → Q" (yi_load_no_pure set_is_set))
				(bad #"ym_false W L (ym_load a k l o) g v → Q" (yi_load_no_false set_is_set))
				(by cases (open ym_let_step) pure bad h)))
		(theorem F rbe_loadPack ((M class) (g a k l o p1 set) (bound p set))
			#"(yb_at g a (yb_bv u40) p1 ∧ ym_access p1 k l o) ∧ (ym_mapped M p1 k ∧ ym_load_order o) → ∃ p rbe_loadArgs M g a k l o p"
			(proof (by builds (open rbe_loadArgs))))
		(theorem F pub rbe_invertLoad ((W L M class) (s u g d c e t n i x a k l o j set) (bound p set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (ym_load a k l o) j → ∃ p rbe_loadArgs M g a k l o p"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (ym_load a k l o) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (ym_load a k l o) j u)" (rbe_letEdge ym_pair_set))
				(args #"yi_lets W L M g d c e t n x (ym_load a k l o) j u → ∃ p rbe_loadArgs M g a k l o p" (Lsyl (!! rbe_loadUse p1 (!! rbe_loadPack p)) yi_load_only))
				(by taut edge args)))

		(theorem F rbe_loadMake ((W L M class) (u g d c e t n x a k l o j p y w m set))
			#"(((yb_at g a (yb_bv u40) p ∧ ym_access p k l o) ∧ (ym_mapped M p k ∧ ym_load_order o)) ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m)) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j → ym_let_step W L M g d c e t n x (ym_load a k l o) j u"
			(proof (by builds (open ym_let_step))))
		(theorem F pub rbe_liftLoad ((W L M class) (s u g d c e t n i x a k l o j p y w m set))
			#"(s = ym_state g d c e t n i ∧ i = yb_let x (ym_load a k l o) j) ∧ ((rbe_loadArgs M g a k l o p ∧ (yb_bits (pMul u8 k) y ∧ ym_actions kind_read p k o y empty_class (ym_deps d a) c w m)) ∧ u = ym_state (yb_set g x (pr (yb_bv (pMul u8 k)) y)) (ym_deps_set d x (ym_new n m)) c e (bytes_cat t n w) (pAdd n m) j) → related (ym_step W L M) s u"
			(proof
				(on #"ym_let_step W L M g d c e t n x (ym_load a k l o) j u → yi_lets W L M g d c e t n x (ym_load a k l o) j u" (by taut (yi_lets W L M g d c e t n x (ym_load a k l o) j u)))
				(mpbird (Lsyl (rbe_letEdge ym_pair_set) anl) (Lsyl on (Lsyl rbe_loadMake anr)))))
	))
