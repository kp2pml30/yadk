(define-library (logic relation closure)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic relation basic) F) logic/relation/basic:))
	(export F)
	(begin
		(define F (unit "logic/relation/closure"))
		(import-unit F logic/relation/basic:F)
		(def F reaches ((R class) (a b set) (dummy n v w set)) wff #"∃ n foldVal a (relationClass v w (related R v w)) n b")
		(def F closure ((R class) (dummy x y z set)) class #"relation x y (∃ z (reaches R x z ∧ related R z y))")
		(def F acyclic ((R class)) wff #"irreflexive (closure R)")
		(def F local steps ((R class) (dummy v w set)) class #"relationClass v w (related R v w)")
		(def F local carried ((P class) (dummy i u set)) class #"relationClass i u (u ∈ P)")
		(define F (congr-lemmas F '((closure 1 #false) (acyclic 1 #true))))
		(theorem F reaches_fold ((R class) (a b set) (bound n set)) #"reaches R a b ↔ ∃ n foldVal a (steps R) n b"
			(proof (e #"reaches R a b ↔ ∃ n foldVal a (relationClass s t (related R s t)) n b" Lbiid) e))
		(theorem F steps_at ((R class) (a b set)) #"iterEdge a b (steps R) ↔ related R a b"
			(proof
				(c #"v = a ∧ w = b → (related R v w ↔ related R a b)" (by subst))
				(e1 #"v = a ↔ v =s a" mSetEq)
				(e2 #"w = b ↔ w =s b" mSetEq)
				(h #"v =s a → w =s b → (related R v w ↔ related R a b)" (by taut c e1 e2))
				(!! relationAt v w h)))
		(theorem F carried_at ((P class) (n v set)) #"iterEdge n v (carried P) ↔ v ∈ P"
			(proof
				(c #"u = v → (u ∈ P ↔ v ∈ P)" (by subst))
				(e #"u = v ↔ u =s v" mSetEq)
				(h #"i =s n → u =s v → (u ∈ P ↔ v ∈ P)" (by taut c e))
				(!! relationAt i u h)))
		(theorem F pub reaches_refl ((R class) (a set)) #"reaches R a a"
			(proof
				(z #"zEmpty e → foldVal a (steps R) e a" foldZero)
				(o #"zEmpty e → ∃ n foldVal a (steps R) n a" (by exi z e))
				(f #"∃ n foldVal a (steps R) n a" (ax_mp (!! emptySet e) (!! eex e o)))
				(r #"reaches R a a ↔ ∃ n foldVal a (steps R) n a" (!! reaches_fold n))
				(by taut f r)))
		(theorem F star_step_bound ((R class) (a set) (bound y z set)) #"reaches R a y ∧ related R y z → reaches R a z"
			(proof
				(ry #"reaches R a y ↔ ∃ n foldVal a (steps R) n y" (!! reaches_fold n))
				(rz #"reaches R a z ↔ ∃ m foldVal a (steps R) m z" (!! reaches_fold m))
				(fs #"foldVal a (steps R) n y → zSucc n m → iterEdge y z (steps R) → foldVal a (steps R) m z" foldSucc)
				(ed #"iterEdge y z (steps R) ↔ related R y z" steps_at)
				(k1 #"(related R y z ∧ foldVal a (steps R) n y) ∧ zSucc n m → foldVal a (steps R) m z" (by taut fs ed))
				(k0 #"(related R y z ∧ foldVal a (steps R) n y) ∧ zSucc n m → ∃ m foldVal a (steps R) m z" (Lsyl (!! iex m) k1))
				(k2 #"(related R y z ∧ foldVal a (steps R) n y) ∧ zSucc n m → reaches R a z" (by taut k0 rz))
				(k3 #"related R y z ∧ foldVal a (steps R) n y → reaches R a z" (!! opsUse m (La1i successorExists) k2))
				(k5 #"related R y z → (∃ n foldVal a (steps R) n y → reaches R a z)" (!! opsElim n (exp k3)))
				(by taut k5 ry)))
		(theorem F pub reaches_step ((R class) (a b c set)) #"reaches R a b ∧ related R b c → reaches R a c"
			(proof
				(s #"reaches R a y ∧ related R y z → reaches R a z" star_step_bound)
				(al #"∀ y ∀ z (reaches R a y ∧ related R y z → reaches R a z)" (!! ax_gen y (!! ax_gen z s)))
				(i #"T. → (reaches R a b ∧ related R b c → reaches R a c)" (by inst al b c))
				(ax_mp tru i)))
		(theorem F pub reaches_induction ((R P class) (a b set) (bound x y set))
			#"a ∈ P → ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → reaches R a b → b ∈ P"
			(proof
				(ca #"iterEdge e a (carried P) ↔ a ∈ P" carried_at)
				(b1 #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (zEmpty e → iterEdge e a (carried P))" (by taut ca))
				(b2 #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → ∀ e (zEmpty e → iterEdge e a (carried P))" (!! iald e b1))
				(h #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P)" anr)
				(j #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (v ∈ P ∧ related R v w → w ∈ P)" (by inst h v w))
				(c1 #"iterEdge n v (carried P) ↔ v ∈ P" carried_at)
				(c2 #"iterEdge m w (carried P) ↔ w ∈ P" carried_at)
				(ed #"iterEdge v w (steps R) ↔ related R v w" steps_at)
				(s1 #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (iterEdge n v (carried P) → zSucc n m → iterEdge v w (steps R) → iterEdge m w (carried P))"
					(by taut j c1 c2 ed))
				(s2 #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → ∀ n ∀ m ∀ v ∀ w (iterEdge n v (carried P) → zSucc n m → iterEdge v w (steps R) → iterEdge m w (carried P))"
					(!! iald n (!! iald m (!! iald v (!! iald w s1)))))
				(st #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → foldStable a (steps R) (carried P)" (iand b2 s2))
				(fi #"foldStable a (steps R) (carried P) → foldVal a (steps R) k b → iterEdge k b (carried P)" foldInduction)
				(c3 #"iterEdge k b (carried P) ↔ b ∈ P" carried_at)
				(f #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (foldVal a (steps R) k b → b ∈ P)" (by taut st fi c3))
				(g #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (∃ k foldVal a (steps R) k b → b ∈ P)" (!! opsElim k f))
				(r #"reaches R a b ↔ ∃ k foldVal a (steps R) k b" (!! reaches_fold k))
				(o #"a ∈ P ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (reaches R a b → b ∈ P)" (by taut g r))
				(exp o)))
		(theorem F closure_star ((R class) (a c set) (bound z set)) #"related (closure R) a c ↔ ∃ z (reaches R a z ∧ related R z c)"
			(proof
				(s #"x = a ∧ y = c → (∃ z (reaches R x z ∧ related R z y) ↔ ∃ z (reaches R a z ∧ related R z c))" (by subst))
				(!! related_relation x y s)))
		(theorem F pub related_closure_base ((R class) (a b set)) #"related R a b → related (closure R) a b"
			(proof
				(cs #"related (closure R) a b ↔ ∃ z (reaches R a z ∧ related R z b)" (!! closure_star z))
				(r #"reaches R a a" reaches_refl)
				(w #"related R a b → reaches R a a ∧ related R a b" (by taut r))
				(e #"related R a b → ∃ z (reaches R a z ∧ related R z b)" (by exi w a))
				(by taut cs e)))
		(theorem F pub related_closure_step ((R class) (a b c set)) #"related (closure R) a b ∧ related R b c → related (closure R) a c"
			(proof
				(ss #"reaches R a z ∧ related R z b → reaches R a b" reaches_step)
				(w #"related R b c ∧ (reaches R a z ∧ related R z b) → reaches R a b ∧ related R b c" (by taut ss))
				(e #"related R b c ∧ (reaches R a z ∧ related R z b) → ∃ u (reaches R a u ∧ related R u c)" (by exi w b))
				(g #"related R b c → (∃ z (reaches R a z ∧ related R z b) → ∃ u (reaches R a u ∧ related R u c))" (!! opsElim z (exp e)))
				(c1 #"related (closure R) a b ↔ ∃ z (reaches R a z ∧ related R z b)" (!! closure_star z))
				(c2 #"related (closure R) a c ↔ ∃ u (reaches R a u ∧ related R u c)" (!! closure_star u))
				(by taut g c1 c2)))
		(theorem F pub closure_induction ((R P class) (a b set) (bound x y set))
			#"∀ y (related R a y → y ∈ P) → ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → related (closure R) a b → b ∈ P"
			(proof
				(h1 #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → ∀ y (related R a y → y ∈ P)" anl)
				(h2 #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P)" anr)
				(j1 #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (related R a q → q ∈ P)" (by inst h1 q))
				(j2 #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (p ∈ P ∧ related R p q → q ∈ P)" (by inst h2 p q))
				(e #"p = a → (related R p q ↔ related R a q)" (by subst))
				(mp #"p ∈ adjoin_class P a ↔ p ∈ P ∨ p = a" in_adjoin)
				(mq #"q ∈ adjoin_class P a ↔ q ∈ P ∨ q = a" in_adjoin)
				(st #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (p ∈ adjoin_class P a ∧ related R p q → q ∈ adjoin_class P a)"
					(by taut j1 j2 e mp mq))
				(al #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → ∀ p ∀ q (p ∈ adjoin_class P a ∧ related R p q → q ∈ adjoin_class P a)"
					(!! iald p (!! iald q st)))
				(ma #"a ∈ adjoin_class P a ↔ a ∈ P ∨ a = a" in_adjoin)
				(ia #"a = a" mEqId)
				(si #"a ∈ adjoin_class P a → ∀ p ∀ q (p ∈ adjoin_class P a ∧ related R p q → q ∈ adjoin_class P a) → reaches R a u → u ∈ adjoin_class P a"
					(!! reaches_induction p q))
				(mu #"u ∈ adjoin_class P a ↔ u ∈ P ∨ u = a" in_adjoin)
				(j3 #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (related R a b → b ∈ P)" (by inst h1 b))
				(j4 #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (u ∈ P ∧ related R u b → b ∈ P)" (by inst h2 u b))
				(e2 #"u = a → (related R u b ↔ related R a b)" (by subst))
				(w #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (reaches R a u ∧ related R u b → b ∈ P)"
					(by taut ma ia al si mu j3 j4 e2))
				(g #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (∃ u (reaches R a u ∧ related R u b) → b ∈ P)"
					(!! opsElim u w))
				(cs #"related (closure R) a b ↔ ∃ u (reaches R a u ∧ related R u b)" (!! closure_star u))
				(k #"∀ y (related R a y → y ∈ P) ∧ ∀ x ∀ y (x ∈ P ∧ related R x y → y ∈ P) → (related (closure R) a b → b ∈ P)" (by taut g cs))
				(exp k)))
		# `seen T a`: what `a` stands in `T` to
		(def F local seen ((T class) (a set) (dummy v set)) class #"{v | related T a v}")
		(theorem F in_seen ((T class) (a b set)) #"b ∈ seen T a ↔ related T a b"
			(proof (c #"v = b → (related T a v ↔ related T a b)" (by subst)) (!! in_abs v c)))
		(theorem F pub related_closure_trans ((R class) (a b c set)) #"related (closure R) a b ∧ related (closure R) b c → related (closure R) a c"
			(proof
				(mx #"x ∈ seen (closure R) a ↔ related (closure R) a x" in_seen)
				(my #"y ∈ seen (closure R) a ↔ related (closure R) a y" in_seen)
				(mc #"c ∈ seen (closure R) a ↔ related (closure R) a c" in_seen)
				(s1 #"related (closure R) a b ∧ related R b y → related (closure R) a y" related_closure_step)
				(s2 #"related (closure R) a x ∧ related R x y → related (closure R) a y" related_closure_step)
				(b1 #"related (closure R) a b → (related R b y → y ∈ seen (closure R) a)" (by taut my s1))
				(b2 #"x ∈ seen (closure R) a ∧ related R x y → y ∈ seen (closure R) a" (by taut mx my s2))
				(a1 #"related (closure R) a b → ∀ y (related R b y → y ∈ seen (closure R) a)" (!! iald y b1))
				(a2 #"∀ x ∀ y (x ∈ seen (closure R) a ∧ related R x y → y ∈ seen (closure R) a)" (!! ax_gen x (!! ax_gen y b2)))
				(ci #"∀ y (related R b y → y ∈ seen (closure R) a) → ∀ x ∀ y (x ∈ seen (closure R) a ∧ related R x y → y ∈ seen (closure R) a) → related (closure R) b c → c ∈ seen (closure R) a"
					(!! closure_induction x y))
				(by taut mc a1 a2 ci)))
		(theorem F pub transitive_closure ((R class)) #"transitive (closure R)"
			(proof
				(k #"related (closure R) x y ∧ related (closure R) y z → related (closure R) x z" related_closure_trans)
				(!! ax_gen x (!! ax_gen y (!! ax_gen z k)))))
		# `below R T`: what `R` relates, `T` does
		(def F local below ((R T class) (dummy x y set)) wff #"∀ x ∀ y (related R x y → related T x y)")
		(theorem F below_base ((R class)) #"below R (closure R)"
			(proof (k #"related R x y → related (closure R) x y" related_closure_base) (!! ax_gen x (!! ax_gen y k))))
		(theorem F pub sub_closure ((C R class)) #"relation_on C R → R ⊆ closure R"
			(proof
				(s #"relation_on C R → below R (closure R) → R ⊆ closure R" (!! sub_of_related x y))
				(b #"below R (closure R)" below_base)
				(by taut s b)))
		(theorem F closure_below ((R T class) (a b set)) #"below R T ∧ transitive T → related (closure R) a b → related T a b"
			(proof
				(mx #"x ∈ seen T a ↔ related T a x" in_seen)
				(my #"y ∈ seen T a ↔ related T a y" in_seen)
				(mb #"b ∈ seen T a ↔ related T a b" in_seen)
				(r1 #"below R T ∧ transitive T → (related R a y → related T a y)" (by inst (below R T) a y))
				(r2 #"below R T ∧ transitive T → (related R x y → related T x y)" (by inst (below R T) x y))
				(tt #"below R T ∧ transitive T → (related T a x ∧ related T x y → related T a y)" (by inst (transitive T) a x y))
				(b1 #"below R T ∧ transitive T → (related R a y → y ∈ seen T a)" (by taut my r1))
				(b2 #"below R T ∧ transitive T → (x ∈ seen T a ∧ related R x y → y ∈ seen T a)" (by taut mx my r2 tt))
				(a1 #"below R T ∧ transitive T → ∀ y (related R a y → y ∈ seen T a)" (!! iald y b1))
				(a2 #"below R T ∧ transitive T → ∀ x ∀ y (x ∈ seen T a ∧ related R x y → y ∈ seen T a)" (!! iald x (!! iald y b2)))
				(ci #"∀ y (related R a y → y ∈ seen T a) → ∀ x ∀ y (x ∈ seen T a ∧ related R x y → y ∈ seen T a) → related (closure R) a b → b ∈ seen T a"
					(!! closure_induction x y))
				(by taut mb a1 a2 ci)))
		(theorem F closure_sub_of_below ((R T class)) #"below R T ∧ transitive T → closure R ⊆ T"
			(proof
				(cb #"below R T ∧ transitive T → related (closure R) x y → related T x y" closure_below)
				(cs #"related (closure R) x y ↔ ∃ z (reaches R x z ∧ related R z y)" (!! closure_star z))
				(h #"(below R T ∧ transitive T) ∧ ∃ z (reaches R x z ∧ related R z y) → related T x y" (by taut cb cs))
				(!! relation_sub x y h)))
		(theorem F pub closure_least ((R T class)) #"R ⊆ T → transitive T → closure R ⊆ T"
			(proof
				(k #"R ⊆ T → (related R x y → related T x y)" related_sub)
				(b #"R ⊆ T → below R T" (!! iald x (!! iald y k)))
				(c #"below R T ∧ transitive T → closure R ⊆ T" closure_sub_of_below)
				(by taut b c)))
		(theorem F pub closure_least_at ((R T class) (a b set) (bound x y set))
			#"∀ x ∀ y (related R x y → related T x y) → transitive T → related (closure R) a b → related T a b"
			(proof
				(c #"below R T ∧ transitive T → related (closure R) a b → related T a b" closure_below)
				(u #"below R T ↔ ∀ x ∀ y (related R x y → related T x y)" Lbiid)
				(by taut c u)))
		(theorem F pub closure_right ((R class) (a c set) (bound b set))
			#"related (closure R) a c ↔ related R a c ∨ ∃ b (related (closure R) a b ∧ related R b c)"
			(proof
				(cs #"related (closure R) a c ↔ ∃ u (reaches R a u ∧ related R u c)" (!! closure_star u))
				(sx #"p ∈ adjoin_class (seen (closure R) a) a ↔ p ∈ seen (closure R) a ∨ p = a" in_adjoin)
				(sy #"q ∈ adjoin_class (seen (closure R) a) a ↔ q ∈ seen (closure R) a ∨ q = a" in_adjoin)
				(su #"u ∈ adjoin_class (seen (closure R) a) a ↔ u ∈ seen (closure R) a ∨ u = a" in_adjoin)
				(sa #"a ∈ adjoin_class (seen (closure R) a) a ↔ a ∈ seen (closure R) a ∨ a = a" in_adjoin)
				(mx #"p ∈ seen (closure R) a ↔ related (closure R) a p" in_seen)
				(my #"q ∈ seen (closure R) a ↔ related (closure R) a q" in_seen)
				(mu #"u ∈ seen (closure R) a ↔ related (closure R) a u" in_seen)
				(ia #"a = a" mEqId)
				(ba #"related R a q → related (closure R) a q" related_closure_base)
				(st #"related (closure R) a p ∧ related R p q → related (closure R) a q" related_closure_step)
				(e #"p = a → (related R p q ↔ related R a q)" (by subst))
				(b2 #"p ∈ adjoin_class (seen (closure R) a) a ∧ related R p q → q ∈ adjoin_class (seen (closure R) a) a" (by taut sx sy mx my ba st e))
				(a2 #"∀ p ∀ q (p ∈ adjoin_class (seen (closure R) a) a ∧ related R p q → q ∈ adjoin_class (seen (closure R) a) a)"
					(!! ax_gen p (!! ax_gen q b2)))
				(si #"a ∈ adjoin_class (seen (closure R) a) a → ∀ p ∀ q (p ∈ adjoin_class (seen (closure R) a) a ∧ related R p q → q ∈ adjoin_class (seen (closure R) a) a) → reaches R a u → u ∈ adjoin_class (seen (closure R) a) a"
					(!! reaches_induction p q))
				(sc #"reaches R a u → related (closure R) a u ∨ u = a" (by taut sa ia a2 si su mu))
				(e2 #"u = a → (related R u c ↔ related R a c)" (by subst))
				(i2 #"related (closure R) a u ∧ related R u c → related (closure R) a u ∧ related R u c" Lid)
				(x2 #"related (closure R) a u ∧ related R u c → ∃ b (related (closure R) a b ∧ related R b c)" (by exi i2 u))
				(w2 #"reaches R a u ∧ related R u c → related R a c ∨ ∃ b (related (closure R) a b ∧ related R b c)" (by taut sc e2 x2))
				(fw #"∃ u (reaches R a u ∧ related R u c) → related R a c ∨ ∃ b (related (closure R) a b ∧ related R b c)" (!! eex u w2))
				(bc #"related R a c → related (closure R) a c" related_closure_base)
				(s3 #"related (closure R) a b ∧ related R b c → related (closure R) a c" related_closure_step)
				(bw #"∃ b (related (closure R) a b ∧ related R b c) → related (closure R) a c" (!! eex b s3))
				(by taut cs fw bc bw)))
		# `first R a`: what `a` reaches by a step and then as `closure R` says, or by the step alone
		(def F local first ((R class) (a set) (dummy v b set)) class #"{v | related R a v ∨ ∃ b (related R a b ∧ related (closure R) b v)}")
		(theorem F in_first ((R class) (a c set) (bound b set)) #"c ∈ first R a ↔ related R a c ∨ ∃ b (related R a b ∧ related (closure R) b c)"
			(proof
				(s #"v = c → (related R a v ∨ ∃ b (related R a b ∧ related (closure R) b v) ↔ related R a c ∨ ∃ b (related R a b ∧ related (closure R) b c))" (by subst))
				(!! in_abs v s)))
		# Nothing is related by the closure of a relation that relates nothing
		(theorem F closure_none ((R class) (a b set) (bound z set) (h #"¬ related R z b")) #"¬ related (closure R) a b"
			(proof
				(al #"∀ z ¬ related R z b" (!! ax_gen z h))
				(i #"T. → ¬ related R a b" (by inst al a))
				(cr #"related (closure R) a b ↔ related R a b ∨ ∃ z (related (closure R) a z ∧ related R z b)" (!! closure_right z))
				(k #"related (closure R) a z ∧ related R z b → ¬ related (closure R) a b" (by taut h))
				(g #"∃ z (related (closure R) a z ∧ related R z b) → ¬ related (closure R) a b" (!! eex z k))
				(by taut i cr g)))
		(theorem F pub closure_left ((R class) (a c set) (bound b set))
			#"related (closure R) a c ↔ related R a c ∨ ∃ b (related R a b ∧ related (closure R) b c)"
			(proof
				(mx #"x ∈ first R a ↔ related R a x ∨ ∃ b (related R a b ∧ related (closure R) b x)" (!! in_first b))
				(my #"y ∈ first R a ↔ related R a y ∨ ∃ d (related R a d ∧ related (closure R) d y)" (!! in_first d))
				(mc #"c ∈ first R a ↔ related R a c ∨ ∃ b (related R a b ∧ related (closure R) b c)" (!! in_first b))
				(bx #"related R x y → related (closure R) x y" related_closure_base)
				(s1 #"related R x y ∧ related R a x → related R a x ∧ related (closure R) x y" (by taut bx))
				(s2 #"related R x y ∧ related R a x → ∃ d (related R a d ∧ related (closure R) d y)" (by exi s1 x))
				(st #"related (closure R) b x ∧ related R x y → related (closure R) b y" related_closure_step)
				(s3 #"related R x y ∧ (related R a b ∧ related (closure R) b x) → related R a b ∧ related (closure R) b y" (by taut st))
				(s4 #"related R x y ∧ (related R a b ∧ related (closure R) b x) → ∃ d (related R a d ∧ related (closure R) d y)" (by exi s3 b))
				(s5 #"related R x y → (∃ b (related R a b ∧ related (closure R) b x) → ∃ d (related R a d ∧ related (closure R) d y))"
					(!! opsElim b (exp s4)))
				(b1 #"related R a y → y ∈ first R a" (by taut my))
				(b2 #"x ∈ first R a ∧ related R x y → y ∈ first R a" (by taut mx my s2 s5))
				(a1 #"∀ y (related R a y → y ∈ first R a)" (!! ax_gen y b1))
				(a2 #"∀ x ∀ y (x ∈ first R a ∧ related R x y → y ∈ first R a)" (!! ax_gen x (!! ax_gen y b2)))
				(ci #"∀ y (related R a y → y ∈ first R a) → ∀ x ∀ y (x ∈ first R a ∧ related R x y → y ∈ first R a) → related (closure R) a c → c ∈ first R a"
					(!! closure_induction x y))
				(bc #"related R a c → related (closure R) a c" related_closure_base)
				(ba #"related R a b → related (closure R) a b" related_closure_base)
				(tr #"related (closure R) a b ∧ related (closure R) b c → related (closure R) a c" related_closure_trans)
				(s6 #"related R a b ∧ related (closure R) b c → related (closure R) a c" (by taut ba tr))
				(bw #"∃ b (related R a b ∧ related (closure R) b c) → related (closure R) a c" (!! eex b s6))
				(by taut mc a1 a2 ci bc bw)))
		(theorem F pub closure_mono ((R S class)) #"R ⊆ S → closure R ⊆ closure S"
			(proof
				(s #"R ⊆ S → related R x y → related S x y" related_sub)
				(b #"related S x y → related (closure S) x y" related_closure_base)
				(k #"R ⊆ S → (related R x y → related (closure S) x y)" (by taut s b))
				(bl #"R ⊆ S → below R (closure S)" (!! iald x (!! iald y k)))
				(t #"transitive (closure S)" transitive_closure)
				(c #"below R (closure S) ∧ transitive (closure S) → closure R ⊆ closure S" closure_sub_of_below)
				(by taut bl t c)))
		(theorem F pub closure_idem ((R class)) #"closure (closure R) = closure R"
			(proof
				(bl #"below (closure R) (closure R)" (!! ax_gen x (!! ax_gen y Lid)))
				(t #"transitive (closure R)" transitive_closure)
				(c #"below (closure R) (closure R) ∧ transitive (closure R) → closure (closure R) ⊆ closure R" closure_sub_of_below)
				(cs #"related (closure R) x y ↔ ∃ z (reaches R x z ∧ related R z y)" (!! closure_star z))
				(b #"related (closure R) x y → related (closure (closure R)) x y" related_closure_base)
				(h #"T. ∧ ∃ z (reaches R x z ∧ related R z y) → related (closure (closure R)) x y" (by taut cs b))
				(o #"closure R ⊆ closure (closure R)" (ax_mp tru (!! relation_sub x y h)))
				(a #"closure (closure R) ⊆ closure R ∧ closure R ⊆ closure (closure R) → closure (closure R) = closure R" sub_antisym)
				(by taut bl t c o a)))
		# `pairs_of C`: all pairs of members of `C`
		(def F local pairs_of ((C class) (dummy u v set)) class #"relation u v (u ∈ C ∧ v ∈ C)")
		(theorem F related_square ((C class) (a b set)) #"related (pairs_of C) a b ↔ a ∈ C ∧ b ∈ C"
			(proof (c #"u = a ∧ v = b → (u ∈ C ∧ v ∈ C ↔ a ∈ C ∧ b ∈ C)" (by subst)) (!! related_relation u v c)))
		(theorem F pub relation_on_closure ((C R class)) #"relation_on C R → relation_on C (closure R)"
			(proof
				(q1 #"related (pairs_of C) x y ↔ x ∈ C ∧ y ∈ C" related_square)
				(q2 #"related (pairs_of C) y z ↔ y ∈ C ∧ z ∈ C" related_square)
				(q3 #"related (pairs_of C) x z ↔ x ∈ C ∧ z ∈ C" related_square)
				(t1 #"related (pairs_of C) x y ∧ related (pairs_of C) y z → related (pairs_of C) x z" (by taut q1 q2 q3))
				(t #"transitive (pairs_of C)" (!! ax_gen x (!! ax_gen y (!! ax_gen z t1))))
				(ra #"relation_on C R → related R x y → x ∈ C ∧ y ∈ C" relation_on_at)
				(k #"relation_on C R → (related R x y → related (pairs_of C) x y)" (by taut ra q1))
				(bl #"relation_on C R → below R (pairs_of C)" (!! iald x (!! iald y k)))
				(cb #"below R (pairs_of C) ∧ transitive (pairs_of C) → related (closure R) x y → related (pairs_of C) x y" closure_below)
				(cs #"related (closure R) x y ↔ ∃ z (reaches R x z ∧ related R z y)" (!! closure_star z))
				(h #"relation_on C R ∧ ∃ z (reaches R x z ∧ related R z y) → x ∈ C ∧ y ∈ C" (by taut t bl cb cs q1))
				(!! relation_on_relation x y h)))
		(theorem F pub closure_of_transitive_at ((R class) (a b set)) #"transitive R → (related (closure R) a b ↔ related R a b)"
			(proof
				(bl #"below R R" (!! ax_gen x (!! ax_gen y Lid)))
				(cb #"below R R ∧ transitive R → related (closure R) a b → related R a b" closure_below)
				(bs #"related R a b → related (closure R) a b" related_closure_base)
				(by taut bl cb bs)))
		(theorem F pub closure_of_transitive ((C R class)) #"relation_on C R ∧ transitive R → closure R = R"
			(proof
				(bl #"below R R" (!! ax_gen x (!! ax_gen y Lid)))
				(c #"below R R ∧ transitive R → closure R ⊆ R" closure_sub_of_below)
				(s #"relation_on C R → R ⊆ closure R" sub_closure)
				(a #"closure R ⊆ R ∧ R ⊆ closure R → closure R = R" sub_antisym)
				(by taut bl c s a)))
		(theorem F pub acyclic_at ((R class) (a set)) #"acyclic R → ¬ related (closure R) a a" (proof (by inst (acyclic R) a)))
		(theorem F pub acyclic_irreflexive ((R class)) #"acyclic R → irreflexive R"
			(proof
				(i #"acyclic R → ¬ related (closure R) x x" acyclic_at)
				(b #"related R x x → related (closure R) x x" related_closure_base)
				(k #"acyclic R → ¬ related R x x" (by taut i b))
				(!! iald x k)))
		(theorem F pub acyclic_sub ((R S class)) #"S ⊆ R → acyclic R → acyclic S"
			(proof
				(m #"S ⊆ R → closure S ⊆ closure R" closure_mono)
				(i #"closure S ⊆ closure R → acyclic R → acyclic S" irreflexive_sub)
				(by taut m i)))
		(theorem F pub acyclic_of_order ((R class)) #"irreflexive R ∧ transitive R → acyclic R"
			(proof
				(i #"irreflexive R ∧ transitive R → ¬ related R x x" (by inst (irreflexive R) x))
				(c #"transitive R → (related (closure R) x x ↔ related R x x)" closure_of_transitive_at)
				(k #"irreflexive R ∧ transitive R → ¬ related (closure R) x x" (by taut i c))
				(!! iald x k)))))
