(define-library (backend baseline proof raw-elf-fusededge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd)
		(prefix (only (backend baseline proof raw-elf-intlet) F) backend/baseline/proof/raw-elf-intlet:)
		(prefix (only (backend baseline proof raw-elf-branchedge) F) backend/baseline/proof/raw-elf-branchedge:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-fusededge"))
		(import-unit F backend/baseline/proof/raw-elf-intlet:F)
		(import-unit F backend/baseline/proof/raw-elf-branchedge:F)

		# The second edge supplies set witnesses for both updated maps
		(theorem F rbe_stateMaps ((G D C E T N K class) (a f z w l o k set))
			#"ym_state G D C E T N K = ym_state a f z w l o k → G = a ∧ D = f"
			(let ((split '(ym_pair_sets ym_pair_set ym_pair_set)))
				`(iand ,(fst split) (Lsyl anl (Lsyl ,split ,(snd split))))))
		(theorem F rbe_edgeMaps ((W L M G D C E T N K class) (m u set))
			#"m = ym_state G D C E T N K ∧ related (ym_step W L M) m u → is_set G ∧ is_set D"
			(let ((maps '(Lsyl rbe_stateMaps (mEqTrd (opsSym anll) anrl))))
				`(Lmpd (Lsyl (bi1i (!! yi_step_is a f z w l o k)) anr) @ !! opsElim a @ !! opsElim f @ !! opsElim z
					@ !! opsElim w @ !! opsElim l @ !! opsElim o @ !! opsElim k @ exp
					@ iand (Lsyl (!! iex a) (opsSym ,(fst maps))) (Lsyl (!! iex f) (opsSym ,(snd maps))))))

		(define (arms g d x)
			(define (side bit arm)
				(string-append "(yb_at " g " " x " (yb_bv u1) " bit #" ∧ u = ym_state " g " " d
					" (union_class c (ym_deps " d " " x ")) e t n " arm ")"))
			(string-append (side "u1" "i") #" ∨ " (side "mz" "j")))
		(theorem F rbe_midBranch ((m G D c e t n k b class)) #"m = ym_state G D c e t n k ∧ k = b → m = ym_state G D c e t n b"
			(proof (eq #"k = b → (m = ym_state G D c e t n k ↔ m = ym_state G D c e t n b)" (by congr)) (mpbid (Lsyl eq anr) anl)))
		(theorem F rbe_fusedBranchEq ((x X i j class)) #"x = X → yb_branch x i j = yb_branch X i j" (proof (by congr)))
		(theorem F rbe_fusedHead ((G D X a f k m c e t n i j class))
			#"(a = G ∧ f = D) ∧ k = yb_branch X i j → (m = ym_state a f c e t n k ↔ m = ym_state G D c e t n (yb_branch X i j))"
			(proof (by congr)))
		(theorem F rbe_fusedArms ((G D X a f x u c e t n i j class))
			(string-append #"(a = G ∧ f = D) ∧ x = X → (" (arms "a" "f" "x") #" ↔ " (arms "G" "D" "X") ")") (proof (by congr)))
		(theorem F rbe_fusedNext ((W L M G D X class) (m u c e t n i j set) (hx #"is_set X"))
			(string-append #"m = ym_state G D c e t n (yb_branch X i j) ∧ related (ym_step W L M) m u → " (arms "G" "D" "X"))
			(let* ((names `(iand (iand ,(at 4 1) ,(at 4 2)) anlr))
					(mid `(mpbird (Lsyl rbe_fusedHead (iand ,(fst names) (mEqTrd anr (Lsyl rbe_fusedBranchEq anlr)))) ,(fst (up 4)))))
				`(!! opsUse a (Lsyl anl rbe_edgeMaps) @ !! opsUse f (anwl (Lsyl anr rbe_edgeMaps))
					@ !! opsUse x (La1i hx) @ !! opsUse k (La1i ym_pair_set)
					@ mpbid (Lsyl rbe_fusedArms ,names) @ Lsyl rbe_invertBranch (iand (iand ,mid ,(snd (up 4))) anr))))

		(theorem F rbe_boundBit ((G X V B class) (hx #"is_set X"))
			#"yb_at (yb_set G X V) X (yb_bv u1) B → V = pr (yb_bv u1) B"
			(proof
				(eq #"i = x ∧ z = y → ((i = X ∧ z = V ∨ ¬ i = X ∧ pr i z ∈ G) ↔ (x = X ∧ y = V ∨ ¬ x = X ∧ pr x y ∈ G))" (by congr))
				(atx #"pr x y ∈ yb_set G X V ↔ (x = X ∧ y = V ∨ ¬ x = X ∧ pr x y ∈ G)" (!! ym_rel_class i z eq))
				(px #"x = X ∧ y = pr (yb_bv u1) B → (pr x y ∈ yb_set G X V ↔ pr X (pr (yb_bv u1) B) ∈ yb_set G X V)" (by congr))
				(putxy #"x = X ∧ y = pr (yb_bv u1) B → (pr x y ∈ yb_set G X V ↔ yb_at (yb_set G X V) X (yb_bv u1) B)" px)
				(hit #"x = X ∧ y = pr (yb_bv u1) B ∧ yb_at (yb_set G X V) X (yb_bv u1) B → y = V" (by taut atx putxy))
				(!! opsUse x (La1i hx) @ !! opsUse y (La1i ym_pair_set)
					@ mEqTrd (opsSym (Lsyl hit (iand (iand anlr anr) anll))) anr)))

		(theorem F rbe_tailEq ((x A y z class)) #"y = z → yb_let x A y = yb_let x A z" (proof (by congr)))
		(theorem F pub rbe_openFused ((G Q wff) (W L M X F T Y B class) (s m u g d c e t n b i j set) (bound v h set)
				(ht #"is_set T") (h9 #"¬ T = Tb1 u4") (h10 #"¬ T = Tb0 (Tb1 u2)")
				(h18 #"¬ T = Tb0 (Tb1 u4)") (h19 #"¬ T = Tb1 (Tb1 u4)")
				(hdec #"sxd_op F = pr u1 (pr T (pr Y B))")
				(hs #"G → s = ym_state g d c e t n b ∧ (related (ym_step W L M) s m ∧ related (ym_step W L M) m u)")
				(hi #"G → b = yb_let (natv X) (sxd_op F) (yb_branch (natv X) i j)")
				(hpost #"G ∧ ((m = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) c e t n (yb_branch (natv X) i j) ∧ rbe_intFx (pr u1 (pr T (pr Y B))) g d v h) ∧ ((v = pr (yb_bv u1) u1 ∧ u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) (union_class c (ym_deps (ym_deps_set d (natv X) h) (natv X))) e t n i) ∨ (v = pr (yb_bv u1) mz ∧ u = ym_state (yb_set g (natv X) v) (ym_deps_set d (natv X) h) (union_class c (ym_deps (ym_deps_set d (natv X) h) (natv X))) e t n j))) → Q"))
			#"G → Q"
			(let* ((first '(iand (Lsyl anl hs) (Lsyl anrl hs)))
					(body '(mEqTrd (anwl hi) (Lsyl rbe_tailEq (opsSym anr))))
					(next '(Lsyl (rbe_fusedNext sxd_natvSet) (iand (Lsyl rbe_midBranch (iand anrl anlr)) (Lsyl anrr (Lsyl hs anll)))))
					(bit '(exp (iand (Lsyl (rbe_boundBit sxd_natvSet) anrl) anrr))))
				`(!! opsUse k (La1i ym_pair_set) @ !! rbe_openInt x v h ht h9 h10 h18 h19 hdec (anwl ,first) ,body
					@ Lsyl hpost @ iand anll (iand (iand (Lsyl rbe_midBranch (iand anrl anlr)) anrr) (Lmpd ,next (orimd ,bit ,bit))))))
	))
