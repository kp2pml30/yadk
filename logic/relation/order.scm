(define-library (logic relation order)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(core mm1)
		(prefix (only (logic relation closure) F) logic/relation/closure:))
	(export F)
	(begin
		(define F (unit "logic/relation/order"))
		(import-unit F logic/relation/closure:F)
		(def F strict_order ((C R class)) wff #"relation_on C R ∧ irreflexive R ∧ transitive R")
		(def F down_closed ((C R D class) (dummy x y set)) wff #"D ⊆ C ∧ ∀ x ∀ y (related R x y ∧ y ∈ D → x ∈ D)")
		(def F maximal ((C R A class) (dummy x set)) wff #"A ∈ C ∧ ∀ x (x ∈ C → ¬ related R A x)")
		(def F minimal ((C R A class) (dummy x set)) wff #"A ∈ C ∧ ∀ x (x ∈ C → ¬ related R x A)")
		(def F before ((R A class) (dummy x set)) class #"{x | related R x A}")
		(define F (congr-lemmas F '((strict_order 2 #true) (down_closed 3 #true) (maximal 3 #true) (minimal 3 #true) (before 2 #false))))
		(theorem F pub strict_order_on ((C R class) (a b set)) #"strict_order C R → related R a b → a ∈ C ∧ b ∈ C"
			(proof
				(u #"strict_order C R ↔ relation_on C R ∧ irreflexive R ∧ transitive R" Lbiid)
				(r #"relation_on C R → related R a b → a ∈ C ∧ b ∈ C" relation_on_at)
				(by taut u r)))
		(theorem F pub strict_order_irrefl ((C R class) (a set)) #"strict_order C R → ¬ related R a a"
			(proof
				(u #"strict_order C R ↔ relation_on C R ∧ irreflexive R ∧ transitive R" Lbiid)
				(i #"irreflexive R → ¬ related R a a" irreflexive_at)
				(by taut u i)))
		(theorem F pub strict_order_trans ((C R class) (a b c set)) #"strict_order C R → related R a b ∧ related R b c → related R a c"
			(proof
				(u #"strict_order C R ↔ relation_on C R ∧ irreflexive R ∧ transitive R" Lbiid)
				(t #"transitive R → related R a b ∧ related R b c → related R a c" transitive_at)
				(by taut u t)))
		(theorem F pub strict_order_asym ((C R class) (a b set)) #"strict_order C R → related R a b → ¬ related R b a"
			(proof
				(i #"strict_order C R → ¬ related R a a" strict_order_irrefl)
				(t #"strict_order C R → related R a b ∧ related R b a → related R a a" strict_order_trans)
				(by taut i t)))
		(theorem F pub strict_order_inverse ((C R class)) #"strict_order C R → strict_order C (inverse R)"
			(proof
				(u #"strict_order C R ↔ relation_on C R ∧ irreflexive R ∧ transitive R" Lbiid)
				(v #"strict_order C (inverse R) ↔ relation_on C (inverse R) ∧ irreflexive (inverse R) ∧ transitive (inverse R)" Lbiid)
				(r #"relation_on C R → relation_on C (inverse R)" relation_on_inverse)
				(i #"irreflexive R → irreflexive (inverse R)" irreflexive_inverse)
				(t #"transitive R → transitive (inverse R)" transitive_inverse)
				(by taut u v r i t)))
		(theorem F pub strict_order_restrict ((C D R class)) #"strict_order C R → strict_order D (restrict R D)"
			(proof
				(u #"strict_order C R ↔ relation_on C R ∧ irreflexive R ∧ transitive R" Lbiid)
				(v #"strict_order D (restrict R D) ↔ relation_on D (restrict R D) ∧ irreflexive (restrict R D) ∧ transitive (restrict R D)" Lbiid)
				(r #"relation_on D (restrict R D)" relation_on_restrict)
				(s #"restrict R D ⊆ R" restrict_sub)
				(i #"restrict R D ⊆ R → irreflexive R → irreflexive (restrict R D)" irreflexive_sub)
				(t #"transitive R → transitive (restrict R D)" transitive_restrict)
				(by taut u v r s i t)))
		(theorem F pub strict_order_acyclic ((C R class)) #"strict_order C R → acyclic R ∧ closure R = R"
			(proof
				(u #"strict_order C R ↔ relation_on C R ∧ irreflexive R ∧ transitive R" Lbiid)
				(a #"irreflexive R ∧ transitive R → acyclic R" acyclic_of_order)
				(c #"relation_on C R ∧ transitive R → closure R = R" closure_of_transitive)
				(by taut u a c)))
		(theorem F pub down_closed_intro ((bound x y set) (G wff) (C R D class) (s #"G → D ⊆ C") (h #"G ∧ (related R x y ∧ y ∈ D) → x ∈ D"))
			#"G → down_closed C R D"
			'(iand s (!! iald x (!! iald y (exp h)))))
		(theorem F pub down_closed_at ((C R D class) (a b set)) #"down_closed C R D → related R a b ∧ b ∈ D → a ∈ D"
			(proof
				(h #"down_closed C R D → ∀ x ∀ y (related R x y ∧ y ∈ D → x ∈ D)" anr)
				(by inst h a b)))
		(theorem F pub down_closed_sub ((C R D class)) #"down_closed C R D → D ⊆ C" (with-dummies (x y) 'anl))
		(theorem F pub down_closed_empty ((C R class)) #"down_closed C R empty_class"
			(proof
				(s #"T. → empty_class ⊆ C" (La1i empty_sub))
				(n #"¬ y ∈ empty_class" in_empty)
				(h #"T. ∧ (related R x y ∧ y ∈ empty_class) → x ∈ empty_class" (by taut n))
				(ax_mp tru (!! down_closed_intro x y s h))))
		(theorem F pub down_closed_all ((C R class)) #"relation_on C R → down_closed C R C"
			(proof
				(s #"relation_on C R → C ⊆ C" (La1i sub_refl))
				(r #"relation_on C R → related R x y → x ∈ C ∧ y ∈ C" relation_on_at)
				(h #"relation_on C R ∧ (related R x y ∧ y ∈ C) → x ∈ C" (by taut r))
				(!! down_closed_intro x y s h)))
		(theorem F pub down_closed_union ((C R D E class)) #"down_closed C R D ∧ down_closed C R E → down_closed C R (union_class D E)"
			(proof
				(s1 #"down_closed C R D → D ⊆ C" down_closed_sub)
				(s2 #"down_closed C R E → E ⊆ C" down_closed_sub)
				(us #"D ⊆ C ∧ E ⊆ C → union_class D E ⊆ C" union_sub)
				(s #"down_closed C R D ∧ down_closed C R E → union_class D E ⊆ C" (by taut s1 s2 us))
				(d1 #"down_closed C R D → related R x y ∧ y ∈ D → x ∈ D" down_closed_at)
				(d2 #"down_closed C R E → related R x y ∧ y ∈ E → x ∈ E" down_closed_at)
				(ux #"x ∈ union_class D E ↔ x ∈ D ∨ x ∈ E" in_union)
				(uy #"y ∈ union_class D E ↔ y ∈ D ∨ y ∈ E" in_union)
				(h #"(down_closed C R D ∧ down_closed C R E) ∧ (related R x y ∧ y ∈ union_class D E) → x ∈ union_class D E" (by taut d1 d2 ux uy))
				(!! down_closed_intro x y s h)))
		(theorem F pub down_closed_inter ((C R D E class)) #"down_closed C R D ∧ down_closed C R E → down_closed C R (inter_class D E)"
			(proof
				(s1 #"down_closed C R D → D ⊆ C" down_closed_sub)
				(il #"inter_class D E ⊆ D" inter_sub_left)
				(tr #"inter_class D E ⊆ D ∧ D ⊆ C → inter_class D E ⊆ C" sub_trans)
				(s #"down_closed C R D ∧ down_closed C R E → inter_class D E ⊆ C" (by taut s1 il tr))
				(d1 #"down_closed C R D → related R x y ∧ y ∈ D → x ∈ D" down_closed_at)
				(d2 #"down_closed C R E → related R x y ∧ y ∈ E → x ∈ E" down_closed_at)
				(ux #"x ∈ inter_class D E ↔ x ∈ D ∧ x ∈ E" in_inter)
				(uy #"y ∈ inter_class D E ↔ y ∈ D ∧ y ∈ E" in_inter)
				(h #"(down_closed C R D ∧ down_closed C R E) ∧ (related R x y ∧ y ∈ inter_class D E) → x ∈ inter_class D E" (by taut d1 d2 ux uy))
				(!! down_closed_intro x y s h)))
		(theorem F pub in_before ((R class) (a b set)) #"b ∈ before R a ↔ related R b a"
			(proof (c #"x = b → (related R x a ↔ related R b a)" (by subst)) (!! in_abs x c)))
		(theorem F pub down_closed_before ((C R class) (a set)) #"relation_on C R ∧ transitive R → down_closed C R (before R a)"
			(proof
				(lx #"x ∈ before R a ↔ related R x a" in_before)
				(ly #"y ∈ before R a ↔ related R y a" in_before)
				(r #"relation_on C R → related R x a → x ∈ C ∧ a ∈ C" relation_on_at)
				(k #"relation_on C R ∧ transitive R → (x ∈ before R a → x ∈ C)" (by taut lx r))
				(s #"relation_on C R ∧ transitive R → before R a ⊆ C" (!! iald x k))
				(t #"transitive R → related R x y ∧ related R y a → related R x a" transitive_at)
				(h #"(relation_on C R ∧ transitive R) ∧ (related R x y ∧ y ∈ before R a) → x ∈ before R a" (by taut lx ly t))
				(!! down_closed_intro x y s h)))
		(theorem F pub down_closed_adjoin_before ((C R class) (a set))
			#"relation_on C R ∧ transitive R ∧ a ∈ C → down_closed C R (adjoin_class (before R a) a)"
			(proof
				(lx #"x ∈ before R a ↔ related R x a" in_before)
				(ly #"y ∈ before R a ↔ related R y a" in_before)
				(ax #"x ∈ adjoin_class (before R a) a ↔ x ∈ before R a ∨ x = a" in_adjoin)
				(ay #"y ∈ adjoin_class (before R a) a ↔ y ∈ before R a ∨ y = a" in_adjoin)
				(r #"relation_on C R → related R x a → x ∈ C ∧ a ∈ C" relation_on_at)
				(e #"x = a → (x ∈ C ↔ a ∈ C)" (by subst))
				(k #"relation_on C R ∧ transitive R ∧ a ∈ C → (x ∈ adjoin_class (before R a) a → x ∈ C)" (by taut lx ax r e))
				(s #"relation_on C R ∧ transitive R ∧ a ∈ C → adjoin_class (before R a) a ⊆ C" (!! iald x k))
				(t #"transitive R → related R x y ∧ related R y a → related R x a" transitive_at)
				(f #"y = a → (related R x y ↔ related R x a)" (by subst))
				(h #"(relation_on C R ∧ transitive R ∧ a ∈ C) ∧ (related R x y ∧ y ∈ adjoin_class (before R a) a) → x ∈ adjoin_class (before R a) a"
					(by taut lx ly ax ay t f))
				(!! down_closed_intro x y s h)))
		(theorem F pub down_closed_adjoin ((C R D class) (a set) (bound x set))
			#"down_closed C R D ∧ a ∈ C ∧ ∀ x (related R x a → x ∈ D) → down_closed C R (adjoin_class D a)"
			(proof
				(hx #"down_closed C R D ∧ a ∈ C ∧ ∀ x (related R x a → x ∈ D) → ∀ x (related R x a → x ∈ D)" anr)
				(j #"down_closed C R D ∧ a ∈ C ∧ ∀ x (related R x a → x ∈ D) → (related R u a → u ∈ D)" (by inst hx u))
				(au #"u ∈ adjoin_class D a ↔ u ∈ D ∨ u = a" in_adjoin)
				(av #"v ∈ adjoin_class D a ↔ v ∈ D ∨ v = a" in_adjoin)
				(ds #"down_closed C R D → D ⊆ C" down_closed_sub)
				(su #"D ⊆ C → u ∈ D → u ∈ C" sub_mem)
				(e #"u = a → (u ∈ C ↔ a ∈ C)" (by subst))
				(k #"down_closed C R D ∧ a ∈ C ∧ ∀ x (related R x a → x ∈ D) → (u ∈ adjoin_class D a → u ∈ C)" (by taut au ds su e))
				(s #"down_closed C R D ∧ a ∈ C ∧ ∀ x (related R x a → x ∈ D) → adjoin_class D a ⊆ C" (!! iald u k))
				(d #"down_closed C R D → related R u v ∧ v ∈ D → u ∈ D" down_closed_at)
				(f #"v = a → (related R u v ↔ related R u a)" (by subst))
				(h #"(down_closed C R D ∧ a ∈ C ∧ ∀ x (related R x a → x ∈ D)) ∧ (related R u v ∧ v ∈ adjoin_class D a) → u ∈ adjoin_class D a"
					(by taut j au av d f))
				(!! down_closed_intro u v s h)))
		(theorem F pub maximal_in ((C R class) (a set)) #"maximal C R a → a ∈ C" (with-dummies (x) 'anl))
		(theorem F pub maximal_at ((C R class) (a b set)) #"maximal C R a → b ∈ C → ¬ related R a b"
			(proof (h #"maximal C R a → ∀ x (x ∈ C → ¬ related R a x)" anr) (by inst h b)))
		(theorem F pub minimal_in ((C R class) (a set)) #"minimal C R a → a ∈ C" (with-dummies (x) 'anl))
		(theorem F pub minimal_at ((C R class) (a b set)) #"minimal C R a → b ∈ C → ¬ related R b a"
			(proof (h #"minimal C R a → ∀ x (x ∈ C → ¬ related R x a)" anr) (by inst h b)))
		(theorem F pub minimal_inverse ((C R class) (a set)) #"minimal C R a ↔ maximal C (inverse R) a"
			(proof
				(v #"related (inverse R) a x ↔ related R x a" related_inverse)
				(p #"(x ∈ C → ¬ related R x a) ↔ (x ∈ C → ¬ related (inverse R) a x)" (by taut v))
				(q #"∀ x (x ∈ C → ¬ related R x a) ↔ ∀ x (x ∈ C → ¬ related (inverse R) a x)" (!! aleqi x p))
				(w1 #"minimal C R a ↔ a ∈ C ∧ ∀ x (x ∈ C → ¬ related R x a)" Lbiid)
				(w2 #"maximal C (inverse R) a ↔ a ∈ C ∧ ∀ x (x ∈ C → ¬ related (inverse R) a x)" Lbiid)
				(by taut q w1 w2)))
		(theorem F pub down_closed_remove ((C R D class) (a set)) #"down_closed C R D ∧ maximal D R a → down_closed C R (remove_class D a)"
			(proof
				(s1 #"down_closed C R D → D ⊆ C" down_closed_sub)
				(rs #"remove_class D a ⊆ D" remove_sub)
				(tr #"remove_class D a ⊆ D ∧ D ⊆ C → remove_class D a ⊆ C" sub_trans)
				(s #"down_closed C R D ∧ maximal D R a → remove_class D a ⊆ C" (by taut s1 rs tr))
				(rx #"x ∈ remove_class D a ↔ x ∈ D ∧ ¬ x = a" in_remove)
				(ry #"y ∈ remove_class D a ↔ y ∈ D ∧ ¬ y = a" in_remove)
				(d #"down_closed C R D → related R x y ∧ y ∈ D → x ∈ D" down_closed_at)
				(m #"maximal D R a → y ∈ D → ¬ related R a y" maximal_at)
				(e #"x = a → (related R x y ↔ related R a y)" (by subst))
				(h #"(down_closed C R D ∧ maximal D R a) ∧ (related R x y ∧ y ∈ remove_class D a) → x ∈ remove_class D a" (by taut rx ry d m e))
				(!! down_closed_intro x y s h)))))
