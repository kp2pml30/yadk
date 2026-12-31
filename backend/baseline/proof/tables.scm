# Ranges of the memory that a store leaves as they were, and tables: what holds of each entry of a range
(define-library (backend baseline proof tables)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof ops) F) backend/baseline/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/tables"))
		(import-unit F backend/baseline/proof/ops:F)

		(theorem F yv_nat_0 () #"pNat mz" (bkM-nat 0))
		(theorem F yv_nat_8 () #"pNat u8" (bkM-nat 8))
		(theorem F yv_nat_16 () #"pNat u10" (bkM-nat 16))

		# --Ranges
		(def F yv_inside ((R K P J class)) wff #"pNat R ∧ (¬ paLT R P ∧ ¬ paLT J (pAdd R K))")
		(theorem F pub yv_inside_is ((Q wff) (R K P J class) (n #"Q → pNat R") (l #"Q → ¬ paLT R P") (u #"Q → ¬ paLT J (pAdd R K)")) #"Q → yv_inside R K P J"
			(proof (d #"yv_inside R K P J ↔ pNat R ∧ (¬ paLT R P ∧ ¬ paLT J (pAdd R K))" Lbiid) (by taut d n l u)))
		(def F yv_alike ((M N P J class) (dummy r set)) wff #"∀ r (yv_inside r u8 P J → yw_get N r = yw_get M r)")
		(theorem F yv_alike_set ((M N P J class) (r set)) #"yv_alike M N P J → yv_inside r u8 P J → yw_get N r = yw_get M r" (proof (by inst (yv_alike M N P J) r)))
		(theorem F yv_alike_all ((Q wff) (M N P J class) (bound r set) (h #"Q → yv_inside r u8 P J → yw_get N r = yw_get M r")) #"Q → yv_alike M N P J"
			(proof (e #"Q → ∀ r (yv_inside r u8 P J → yw_get N r = yw_get M r)" (!! iald r h)) e))
		(theorem F yv_alike_at0 ((Q wff) (M N P J R class) (bound r set) (h #"Q → yv_alike M N P J") (i #"Q → yv_inside R u8 P J")) #"Q → yw_get N R = yw_get M R"
			(proof
				(d #"yv_inside R u8 P J ↔ pNat R ∧ (¬ paLT R P ∧ ¬ paLT J (pAdd R u8))" Lbiid)
				(g #"Q → pNat R" (by taut i d))
				(a #"yv_alike M N P J → yv_inside r u8 P J → yw_get N r = yw_get M r" yv_alike_set)
				(c1 #"r = R → (yv_inside r u8 P J ↔ yv_inside R u8 P J)" (by congr))
				(c2 #"r = R → (yw_get N r = yw_get M r ↔ yw_get N R = yw_get M R)" (by congr))
				(k #"Q ∧ (finiteNat r ∧ r = R) → yw_get N R = yw_get M R" (by taut a h i c1 c2))
				(!! opsUseNat r g k)))
		(theorem F pub yv_alike_at ((Q wff) (M N P J R class) (h #"Q → yv_alike M N P J") (i #"Q → yv_inside R u8 P J")) #"Q → yw_get N R = yw_get M R" (proof (!! yv_alike_at0 r h i)))
		(theorem F yv_alike_then0 ((Q wff) (L M N P J class) (bound r set) (h #"Q → yv_alike L M P J") (k #"Q → yv_alike M N P J")) #"Q → yv_alike L N P J"
			(proof
				(a #"yv_alike L M P J → yv_inside r u8 P J → yw_get M r = yw_get L r" yv_alike_set)
				(b #"yv_alike M N P J → yv_inside r u8 P J → yw_get N r = yw_get M r" yv_alike_set)
				(t #"yw_get N r = yw_get M r → yw_get M r = yw_get L r → yw_get N r = yw_get L r" (exp (mEqTrd anl anr)))
				(e #"Q → yv_inside r u8 P J → yw_get N r = yw_get L r" (by taut a b h k t))
				(!! yv_alike_all r e)))
		(theorem F pub yv_alike_then ((Q wff) (L M N P J class) (h #"Q → yv_alike L M P J") (k #"Q → yv_alike M N P J")) #"Q → yv_alike L N P J" (proof (!! yv_alike_then0 r h k)))
		(theorem F yv_within ((R K P J X Y class))
			#"((((pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)) ∧ pNat K) ∧ (¬ paLT P X ∧ ¬ paLT Y J)) ∧ (pNat R ∧ (¬ paLT R P ∧ ¬ paLT J (pAdd R K))) → ¬ paLT R X ∧ ¬ paLT Y (pAdd R K)"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(theorem F yv_alike_in0 ((Q wff) (M N P J X Y class) (bound r set) (n #"Q → (pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)") (h #"Q → yv_alike M N X Y") (l #"Q → ¬ paLT P X") (u #"Q → ¬ paLT Y J")) #"Q → yv_alike M N P J"
			(proof
				(a #"yv_alike M N X Y → yv_inside r u8 X Y → yw_get N r = yw_get M r" yv_alike_set)
				(d #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(f #"yv_inside r u8 X Y ↔ pNat r ∧ (¬ paLT r X ∧ ¬ paLT Y (pAdd r u8))" Lbiid)
				(w #"((((pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)) ∧ pNat u8) ∧ (¬ paLT P X ∧ ¬ paLT Y J)) ∧ (pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))) → ¬ paLT r X ∧ ¬ paLT Y (pAdd r u8)" yv_within)
				(m #"pNat u8" yv_nat_8)
				(e #"Q → yv_inside r u8 P J → yw_get N r = yw_get M r" (by taut a d f w m n h l u))
				(!! yv_alike_all r e)))
		(theorem F pub yv_alike_in ((Q wff) (M N P J X Y class) (n #"Q → (pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)") (h #"Q → yv_alike M N X Y") (l #"Q → ¬ paLT P X") (u #"Q → ¬ paLT Y J")) #"Q → yv_alike M N P J"
			(proof (!! yv_alike_in0 r n h l u)))

		# --Windows that a range is clear of
		(def F yv_clear ((S P J class) (dummy r set)) wff #"∀ r (yv_inside r u8 P J → ya_out S r u8)")
		(theorem F yv_clear_set ((S P J class) (r set)) #"yv_clear S P J → yv_inside r u8 P J → ya_out S r u8" (proof (by inst (yv_clear S P J) r)))
		(theorem F yv_clear_all ((Q wff) (S P J class) (bound r set) (h #"Q → yv_inside r u8 P J → ya_out S r u8")) #"Q → yv_clear S P J"
			(proof (e #"Q → ∀ r (yv_inside r u8 P J → ya_out S r u8)" (!! iald r h)) e))
		(theorem F yv_clear_none0 ((Q wff) (P J class) (bound r set)) #"Q → yv_clear empty_class P J"
			(proof (a #"yv_inside r u8 P J → ya_out empty_class r u8" ya_out_none) (e #"Q → yv_inside r u8 P J → ya_out empty_class r u8" (La1i a)) (!! yv_clear_all r e)))
		(theorem F pub yv_clear_none ((Q wff) (P J class)) #"Q → yv_clear empty_class P J" (proof (!! yv_clear_none0 r)))
		(theorem F yv_clear_and0 ((Q wff) (S P J R K class) (bound r set) (h #"Q ∧ yv_inside r u8 P J → ya_apart R K r u8") (k #"Q → yv_clear S P J")) #"Q → yv_clear (union_class (ym_window R K) S) P J"
			(proof
				(a #"yv_clear S P J → yv_inside r u8 P J → ya_out S r u8" yv_clear_set)
				(b #"Q ∧ yv_inside r u8 P J → ya_out S r u8" (by taut a k))
				(e #"Q → yv_inside r u8 P J → ya_out (union_class (ym_window R K) S) r u8" (exp (ya_out_and h b)))
				(!! yv_clear_all r e)))
		(theorem F yv_below_all ((R K r P class)) #"((pNat R ∧ pNat K) ∧ (pNat P ∧ pNat r)) ∧ (¬ paLT P (pAdd R K) ∧ ¬ paLT r P) → ¬ paLT r (pAdd R K)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F yv_above_all ((R r K J class)) #"((pNat R ∧ pNat K) ∧ (pNat J ∧ pNat r)) ∧ (¬ paLT R J ∧ ¬ paLT J (pAdd r K)) → ¬ paLT R (pAdd r K)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F yv_clear_below0 ((Q wff) (S P J R K class) (bound r set) (k #"pNat K") (n #"Q → pNat R ∧ pNat P") (l #"Q → ¬ paLT P (pAdd R K)") (h #"Q → yv_clear S P J")) #"Q → yv_clear (union_class (ym_window R K) S) P J"
			(proof
				(d #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(m #"pNat u8" yv_nat_8)
				(w #"((pNat R ∧ pNat K) ∧ (pNat P ∧ pNat r)) ∧ (¬ paLT P (pAdd R K) ∧ ¬ paLT r P) → ¬ paLT r (pAdd R K)" yv_below_all)
				(n1 #"Q ∧ yv_inside r u8 P J → pNat R" (by taut n)) (n2 #"Q ∧ yv_inside r u8 P J → pNat r" (by taut d))
				(x #"Q ∧ yv_inside r u8 P J → ¬ paLT r (pAdd R K)" (by taut d w k n l))
				(a #"Q ∧ yv_inside r u8 P J → ya_apart R K r u8" (yv_apart_below k m n1 n2 x))
				(!! yv_clear_and0 r a h)))
		(theorem F pub yv_clear_below ((Q wff) (S P J R K class) (k #"pNat K") (n #"Q → pNat R ∧ pNat P") (l #"Q → ¬ paLT P (pAdd R K)") (h #"Q → yv_clear S P J")) #"Q → yv_clear (union_class (ym_window R K) S) P J"
			(proof (!! yv_clear_below0 r k n l h)))
		(theorem F yv_clear_above0 ((Q wff) (S P J R K class) (bound r set) (k #"pNat K") (n #"Q → pNat R ∧ pNat J") (l #"Q → ¬ paLT R J") (h #"Q → yv_clear S P J")) #"Q → yv_clear (union_class (ym_window R K) S) P J"
			(proof
				(d #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(m #"pNat u8" yv_nat_8)
				(w #"((pNat R ∧ pNat u8) ∧ (pNat J ∧ pNat r)) ∧ (¬ paLT R J ∧ ¬ paLT J (pAdd r u8)) → ¬ paLT R (pAdd r u8)" yv_above_all)
				(n1 #"Q ∧ yv_inside r u8 P J → pNat R" (by taut n)) (n2 #"Q ∧ yv_inside r u8 P J → pNat r" (by taut d))
				(x #"Q ∧ yv_inside r u8 P J → ¬ paLT R (pAdd r u8)" (by taut d w m n l))
				(a #"Q ∧ yv_inside r u8 P J → ya_apart R K r u8" (yv_apart_above k m n1 n2 x))
				(!! yv_clear_and0 r a h)))
		(theorem F pub yv_clear_above ((Q wff) (S P J R K class) (k #"pNat K") (n #"Q → pNat R ∧ pNat J") (l #"Q → ¬ paLT R J") (h #"Q → yv_clear S P J")) #"Q → yv_clear (union_class (ym_window R K) S) P J"
			(proof (!! yv_clear_above0 r k n l h)))
		(def F yv_beside ((A E P J class)) wff #"¬ paLT P E ∨ ¬ paLT A J")
		(theorem F yv_beside_top ((R K E P class)) #"((pNat R ∧ pNat K) ∧ (pNat E ∧ pNat P)) ∧ (¬ paLT E (pAdd R K) ∧ ¬ paLT P E) → ¬ paLT P (pAdd R K)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F yv_beside_low ((R A J class)) #"((pNat R ∧ pNat A) ∧ pNat J) ∧ (¬ paLT R A ∧ ¬ paLT A J) → ¬ paLT R J" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub yv_clear_beside ((Q wff) (S P J R K A E class) (k #"pNat K") (n #"Q → (pNat A ∧ pNat E) ∧ (pNat P ∧ pNat J)") (r #"Q → pNat R") (b #"Q → yv_beside A E P J")
				(l #"Q → ¬ paLT R A") (u #"Q → ¬ paLT E (pAdd R K)") (h #"Q → yv_clear S P J"))
			#"Q → yv_clear (union_class (ym_window R K) S) P J"
			(proof
				(d #"yv_beside A E P J ↔ ¬ paLT P E ∨ ¬ paLT A J" Lbiid)
				(o #"Q → ¬ paLT P E ∨ ¬ paLT A J" (by taut b d))
				(t #"((pNat R ∧ pNat K) ∧ (pNat E ∧ pNat P)) ∧ (¬ paLT E (pAdd R K) ∧ ¬ paLT P E) → ¬ paLT P (pAdd R K)" yv_beside_top)
				(w #"((pNat R ∧ pNat A) ∧ pNat J) ∧ (¬ paLT R A ∧ ¬ paLT A J) → ¬ paLT R J" yv_beside_low)
				(n1 #"Q ∧ ¬ paLT P E → pNat R ∧ pNat P" (by taut n r)) (l1 #"Q ∧ ¬ paLT P E → ¬ paLT P (pAdd R K)" (by taut t k n r u))
				(a #"Q ∧ ¬ paLT P E → yv_clear (union_class (ym_window R K) S) P J" (yv_clear_below k n1 l1 (yz_lift h)))
				(n2 #"Q ∧ ¬ paLT A J → pNat R ∧ pNat J" (by taut n r)) (l2 #"Q ∧ ¬ paLT A J → ¬ paLT R J" (by taut w n r l))
				(c #"Q ∧ ¬ paLT A J → yv_clear (union_class (ym_window R K) S) P J" (yv_clear_above k n2 l2 (yz_lift h)))
				(yv_cases o a c)))
		# what is in A .. E and what is in I .. J
		(theorem F yv_apart_sides ((Q wff) (P K R L A E I J class) (k #"pNat K") (g #"pNat L") (n #"Q → (pNat A ∧ pNat E) ∧ (pNat I ∧ pNat J)") (p #"Q → pNat P") (r #"Q → pNat R") (b #"Q → yv_beside A E I J")
				(l #"Q → ¬ paLT P A") (u #"Q → ¬ paLT E (pAdd P K)") (v #"Q → ¬ paLT R I") (z #"Q → ¬ paLT J (pAdd R L)"))
			#"Q → ¬ paLT R (pAdd P K) ∨ ¬ paLT P (pAdd R L)"
			(proof
				(d #"yv_beside A E I J ↔ ¬ paLT I E ∨ ¬ paLT A J" Lbiid)
				(t1 #"((pNat P ∧ pNat K) ∧ (pNat E ∧ pNat I)) ∧ (¬ paLT E (pAdd P K) ∧ ¬ paLT I E) → ¬ paLT I (pAdd P K)" yv_beside_top)
				(t2 #"((pNat P ∧ pNat K) ∧ (pNat I ∧ pNat R)) ∧ (¬ paLT I (pAdd P K) ∧ ¬ paLT R I) → ¬ paLT R (pAdd P K)" yv_beside_top)
				(w1 #"((pNat R ∧ pNat L) ∧ (pNat J ∧ pNat A)) ∧ (¬ paLT J (pAdd R L) ∧ ¬ paLT A J) → ¬ paLT A (pAdd R L)" yv_beside_top)
				(w2 #"((pNat R ∧ pNat L) ∧ (pNat A ∧ pNat P)) ∧ (¬ paLT A (pAdd R L) ∧ ¬ paLT P A) → ¬ paLT P (pAdd R L)" yv_beside_top)
				(by taut d t1 t2 w1 w2 k g n p r b l u v z)))
		(theorem F pub yv_apart_beside ((Q wff) (P K R L A E I J class) (k #"pNat K") (g #"pNat L") (n #"Q → (pNat A ∧ pNat E) ∧ (pNat I ∧ pNat J)") (p #"Q → pNat P") (r #"Q → pNat R") (b #"Q → yv_beside A E I J")
				(l #"Q → ¬ paLT P A") (u #"Q → ¬ paLT E (pAdd P K)") (v #"Q → ¬ paLT R I") (z #"Q → ¬ paLT J (pAdd R L)"))
			#"Q → ya_apart P K R L"
			(proof
				(o #"Q → ¬ paLT R (pAdd P K) ∨ ¬ paLT P (pAdd R L)" (yv_apart_sides k g n p r b l u v z))
				(yv_cases o (yv_apart_below k g (yz_lift p) (yz_lift r) anr) (yv_apart_above k g (yz_lift p) (yz_lift r) anr))))
		(theorem F pub yv_beside_apart ((Q wff) (P K R L A E I J class) (k #"pNat K") (g #"pNat L") (n #"Q → (pNat A ∧ pNat E) ∧ (pNat I ∧ pNat J)") (p #"Q → pNat P") (r #"Q → pNat R") (b #"Q → yv_beside A E I J")
				(l #"Q → ¬ paLT P A") (u #"Q → ¬ paLT E (pAdd P K)") (v #"Q → ¬ paLT R I") (z #"Q → ¬ paLT J (pAdd R L)"))
			#"Q → ya_apart R L P K"
			(proof
				(o #"Q → ¬ paLT R (pAdd P K) ∨ ¬ paLT P (pAdd R L)" (yv_apart_sides k g n p r b l u v z))
				(yv_cases o (yv_apart_above g k (yz_lift r) (yz_lift p) anr) (yv_apart_below g k (yz_lift r) (yz_lift p) anr))))
		(theorem F yv_alike_of0 ((Q wff) (M N S P J X Y class) (bound r set) (m #"Q → yi_memory M") (o #"Q → yi_memory N") (s #"Q → ya_same_but M N S") (p #"Q → yv_piece M X Y")
				(n #"Q → (pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)") (l #"Q → ¬ paLT P X") (u #"Q → ¬ paLT Y J") (c #"Q → yv_clear S P J"))
			#"Q → yv_alike M N P J"
			(proof
				(d #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(w #"((((pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)) ∧ pNat u8) ∧ (¬ paLT P X ∧ ¬ paLT Y J)) ∧ (pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))) → ¬ paLT r X ∧ ¬ paLT Y (pAdd r u8)" yv_within)
				(m8 #"pNat u8" yv_nat_8)
				(p1 #"Q ∧ yv_inside r u8 P J → yv_piece M X Y" (by taut p)) (n1 #"Q ∧ yv_inside r u8 P J → pNat r" (by taut d))
				(l1 #"Q ∧ yv_inside r u8 P J → ¬ paLT r X" (by taut d w m8 n l u)) (u1 #"Q ∧ yv_inside r u8 P J → ¬ paLT Y (pAdd r u8)" (by taut d w m8 n l u))
				(a #"Q ∧ yv_inside r u8 P J → ya_area M r u8" (yv_piece_in m8 p1 n1 l1 u1))
				(b #"yv_clear S P J → yv_inside r u8 P J → ya_out S r u8" yv_clear_set)
				(b1 #"Q ∧ yv_inside r u8 P J → ya_out S r u8" (by taut b c))
				(e #"Q ∧ yv_inside r u8 P J → yw_get N r = yw_get M r" (yv_get_same (yz_lift m) (yz_lift o) (yz_lift s) a b1))
				(!! yv_alike_all r (exp e))))
		(theorem F pub yv_alike_of ((Q wff) (M N S P J X Y class) (m #"Q → yi_memory M") (o #"Q → yi_memory N") (s #"Q → ya_same_but M N S") (p #"Q → yv_piece M X Y") (n #"Q → (pNat X ∧ pNat Y) ∧ (pNat P ∧ pNat J)")
				(l #"Q → ¬ paLT P X") (u #"Q → ¬ paLT Y J") (c #"Q → yv_clear S P J"))
			#"Q → yv_alike M N P J"
			(proof (!! yv_alike_of0 r m o s p n l u c)))

		# --Multiples
		(theorem F yv_div_by0 ((Q wff) (K N P T class) (bound k j set) (n #"Q → pNat T") (e #"Q → pAdd N (pMul T K) = P")) #"Q → yl_div K N P"
			(proof
				(c #"k = T → (pAdd N (pMul k K) = P ↔ pAdd N (pMul T K) = P)" (by congr))
				(t #"Q ∧ (finiteNat k ∧ k = T) → finiteNat k ∧ pAdd N (pMul k K) = P" (by taut e c))
				(t1 #"Q ∧ (finiteNat k ∧ k = T) → ∃ j (finiteNat j ∧ pAdd N (pMul j K) = P)" (by exi t k))
				(t2 #"Q → ∃ j (finiteNat j ∧ pAdd N (pMul j K) = P)" (!! opsUseNat k n t1))
				t2))
		(theorem F pub yv_div_by ((Q wff) (K N P T class) (n #"Q → pNat T") (e #"Q → pAdd N (pMul T K) = P")) #"Q → yl_div K N P" (proof (!! yv_div_by0 i j n e)))
		# yv_div_go_K: from a multiple of K to one that differs by others, T - U of them
		(define (put-theorem F name kind binders statement . steps)
			(put F 'decls (cons (list 'theorem name kind (assert-text "theorem" name binders statement) (cons (cons ':steps steps) binders)) (get F 'decls '()))))
		(define (div-go F n)
			(define c (let ((t (term->text (num n)))) (if (< n 24) t (string-append "(" t ")"))))
			(define k (number->string n))
			(define name (string-append "yv_div_go_" k))
			(define (sym . parts) (string->symbol (foldr string-append "" parts)))
			(define plain
				(string-append "((((pNat A ∧ pNat B) ∧ (pNat N ∧ pNat P)) ∧ (pNat T ∧ pNat U)) ∧ pNat k) ∧ (pAdd N (pMul k " c ") = P ∧ pAdd (pAdd A P) (pMul T " c ") = pAdd (pAdd B N) (pMul U " c "))"))
			(define facts (string-append "(" plain ") ∧ ¬ paLT B A"))
			(define hyps "((((pNat A ∧ pNat B) ∧ (pNat N ∧ pNat P)) ∧ (pNat T ∧ pNat U)) ∧ ¬ paLT B A) ∧ pAdd (pAdd A P) (pMul T ")
			(define given (string-append hyps c ") = pAdd (pAdd B N) (pMul U " c ")"))
			(define one (string-append "(" given ") ∧ (finiteNat k ∧ pAdd N (pMul k " c ") = P)"))
			(define (with-room F)
				(put-theorem F (sym name "_room") 'local '((A B N P T U k class)) (string-append facts " → ¬ paLT (pAdd k T) U")
					(list 'a (string-append plain " ∧ paLT (pAdd k T) U → paLT B A") (list 'by 'lia ':cert (list '(1 -1) (list 2 n) '(0 -1)))) '(by taut a)))
			(define (with-sum F)
				(put-theorem F (sym name "_sum") 'local '((A B N P T U k j class)) (string-append "(" facts ") ∧ (pNat j ∧ pAdd j U = pAdd k T) → pAdd A (pMul j " c ") = B") (list 'by 'lia ':cert (list '(1 1) (list 2 n) '(0 1)))))
			(define (with-one F)
				(put-theorem F (sym name "_one") 'local '((A B N P T U class) (k set)) (string-append one " → yl_div " c " A B")
					(list 'f "finiteNat k → pNat k" 'indNatCv) (list 's "pNat k → pNat T → pNat (pAdd k T)" 'pAddNat) (list 'a (string-append facts " → ¬ paLT (pAdd k T) U") (sym name "_room"))
					(list 'l "yl_le U (pAdd k T) ↔ (pNat U ∧ pNat (pAdd k T)) ∧ ¬ paLT (pAdd k T) U" 'Lbiid) (list 'h (string-append one " → yl_le U (pAdd k T)") '(by taut f s a l))
					(list 'i (string-append one " → yl_is (yx_less U (pAdd k T)) U (pAdd k T)") '(yx_less_is h))
					(list 'd "yl_is (yx_less U (pAdd k T)) U (pAdd k T) ↔ (pNat (yx_less U (pAdd k T)) ∧ (pNat U ∧ pNat (pAdd k T))) ∧ pAdd (yx_less U (pAdd k T)) U = pAdd k T" 'Lbiid)
					(list 'b (string-append "(" facts ") ∧ (pNat (yx_less U (pAdd k T)) ∧ pAdd (yx_less U (pAdd k T)) U = pAdd k T) → pAdd A (pMul (yx_less U (pAdd k T)) " c ") = B") (sym name "_sum"))
					(list 'n (string-append one " → pNat (yx_less U (pAdd k T))") '(by taut i d))
					(list 'e (string-append one " → pAdd A (pMul (yx_less U (pAdd k T)) " c ") = B") '(by taut i d f b)) '(yv_div_by n e)))
			(define (with-all F)
				(put-theorem F (sym name "_all") 'local '((A B N P T U class) (bound k set)) (string-append given " → yl_div " c " N P → yl_div " c " A B")
					(list 'o (string-append one " → yl_div " c " A B") (sym name "_one")) (list 'r (string-append given " → (∃ k (finiteNat k ∧ pAdd N (pMul k " c ") = P)) → yl_div " c " A B") '(!! opsElim k (exp o))) 'r))
			(define binders
				(list '(Q wff) '(A B N P T U class) '(a #"Q → pNat A") '(b #"Q → pNat B") '(n #"Q → pNat N") '(p #"Q → pNat P") '(t #"pNat T") '(u #"pNat U") '(l #"Q → ¬ paLT B A")
					(list 'e (string-append "Q → pAdd (pAdd A P) (pMul T " c ") = pAdd (pAdd B N) (pMul U " c ")")) (list 'h (string-append "Q → yl_div " c " N P"))))
			(put-theorem (with-all (with-one (with-sum (with-room F)))) (sym name) 'pub binders (string-append "Q → yl_div " c " A B")
				(list 'g (string-append given " → yl_div " c " N P → yl_div " c " A B") (list '!! (sym name "_all") 'i)) '(by taut g a b n p t u l e h)))
		(define F (div-go F 8))
		(define F (div-go F 16))
		(define F (div-go F 24))
		(define F (div-go F 160))
		(theorem F yv_div_same_at ((K class)) #"pNat K → pAdd mz (pMul mz K) = mz" (proof (by lia)))
		(theorem F pub yv_div_same ((Q wff) (K class) (k #"pNat K")) #"Q → yl_div K mz mz"
			(proof (a #"pNat K → pAdd mz (pMul mz K) = mz" yv_div_same_at) (z #"Q → pNat mz" (La1i yv_nat_0)) (e #"Q → pAdd mz (pMul mz K) = mz" (La1i (ax_mp k a))) (yv_div_by z e)))
		# a multiple of 160 that isn't 0 is at least 160
		(theorem F yv_div_next_at ((N P k class)) #"((pNat N ∧ pNat P) ∧ pNat k) ∧ (pAdd N (pMul k (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = P ∧ paLT N P) → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))"
			(proof
				(a #"((pNat N ∧ pNat P) ∧ pNat k) ∧ (pAdd N (pMul k (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = P ∧ paLT k u1) → ¬ paLT N P" (by lia :cert ((0 -1) (1 160))))
				(b #"((pNat N ∧ pNat P) ∧ pNat k) ∧ (pAdd N (pMul k (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = P ∧ ¬ paLT k u1) → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))" (by lia :cert ((0 1) (1 160))))
				(by taut a b)))
		(theorem F yv_div_next_all ((N P class) (bound k set)) #"((pNat N ∧ pNat P) ∧ paLT N P) → yl_div (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) N P → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))"
			(proof
				(f #"finiteNat k → pNat k" indNatCv)
				(a #"((pNat N ∧ pNat P) ∧ pNat k) ∧ (pAdd N (pMul k (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = P ∧ paLT N P) → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))" yv_div_next_at)
				(b #"((pNat N ∧ pNat P) ∧ paLT N P) ∧ (finiteNat k ∧ pAdd N (pMul k (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = P) → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))" (by taut f a))
				(c #"((pNat N ∧ pNat P) ∧ paLT N P) → (∃ k (finiteNat k ∧ pAdd N (pMul k (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = P)) → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))" (!! opsElim k (exp b)))
				c))
		(theorem F pub yv_div_next_160 ((Q wff) (N P class) (n #"Q → pNat N ∧ pNat P") (l #"Q → paLT N P") (d #"Q → yl_div (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) N P")) #"Q → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))"
			(proof (a #"((pNat N ∧ pNat P) ∧ paLT N P) → yl_div (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) N P → ¬ paLT P (pAdd N (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))" (!! yv_div_next_all k)) (by taut n l d a)))
		# 2 entries of a table are the same or apart, for entries of 8 and of 16 octets
		(theorem F yv_index_same ((k j set)) #"(finiteNat k ∧ finiteNat j) ∧ (¬ paLT k j ∧ ¬ paLT j k) → k = j"
			(proof (p #"(pNat k ∧ pNat j) ∧ (¬ paLT k j ∧ ¬ paLT j k) → k = j" yz_point) (f #"finiteNat k → pNat k" indNatCv) (g #"finiteNat j → pNat j" indNatCv) (by taut p f g)))
		(theorem F yv_index_8 ((P k j class)) #"((pNat P ∧ pNat k) ∧ pNat j) ∧ paLT k j → ¬ paLT (pAdd P (pMul j u8)) (pAdd (pAdd P (pMul k u8)) u8)" (proof (by lia :cert ((0 8)))))
		(theorem F yv_index_16 ((P k j class)) #"((pNat P ∧ pNat k) ∧ pNat j) ∧ paLT k j → ¬ paLT (pAdd P (pMul j u10)) (pAdd (pAdd P (pMul k u10)) u10)" (proof (by lia :cert ((0 16)))))
		(theorem F yv_entries_8_at ((P R X class) (k j set)) #"(pNat P ∧ (finiteNat j ∧ pAdd P (pMul j u8) = X)) ∧ (finiteNat k ∧ pAdd P (pMul k u8) = R) → ¬ paLT R (pAdd X u8) ∨ (¬ paLT X (pAdd R u8) ∨ R = X)"
			(proof
				(a #"((pNat P ∧ pNat k) ∧ pNat j) ∧ paLT k j → ¬ paLT (pAdd P (pMul j u8)) (pAdd (pAdd P (pMul k u8)) u8)" yv_index_8)
				(b #"((pNat P ∧ pNat j) ∧ pNat k) ∧ paLT j k → ¬ paLT (pAdd P (pMul k u8)) (pAdd (pAdd P (pMul j u8)) u8)" yv_index_8)
				(s #"(finiteNat k ∧ finiteNat j) ∧ (¬ paLT k j ∧ ¬ paLT j k) → k = j" yv_index_same)
				(f #"finiteNat k → pNat k" indNatCv) (g #"finiteNat j → pNat j" indNatCv)
				(c #"k = j → pAdd P (pMul k u8) = pAdd P (pMul j u8)" (by congr))
				(c1 #"pAdd P (pMul k u8) = R ∧ pAdd P (pMul j u8) = X → (paLT (pAdd P (pMul j u8)) (pAdd (pAdd P (pMul k u8)) u8) ↔ paLT X (pAdd R u8))" (by congr))
				(c2 #"pAdd P (pMul k u8) = R ∧ pAdd P (pMul j u8) = X → (paLT (pAdd P (pMul k u8)) (pAdd (pAdd P (pMul j u8)) u8) ↔ paLT R (pAdd X u8))" (by congr))
				(c3 #"pAdd P (pMul k u8) = R ∧ pAdd P (pMul j u8) = X → (pAdd P (pMul k u8) = pAdd P (pMul j u8) ↔ R = X)" (by congr))
				(by taut a b s f g c c1 c2 c3)))
		(theorem F yv_entries_16_at ((P R X class) (k j set)) #"(pNat P ∧ (finiteNat j ∧ pAdd P (pMul j u10) = X)) ∧ (finiteNat k ∧ pAdd P (pMul k u10) = R) → ¬ paLT R (pAdd X u10) ∨ (¬ paLT X (pAdd R u10) ∨ R = X)"
			(proof
				(a #"((pNat P ∧ pNat k) ∧ pNat j) ∧ paLT k j → ¬ paLT (pAdd P (pMul j u10)) (pAdd (pAdd P (pMul k u10)) u10)" yv_index_16)
				(b #"((pNat P ∧ pNat j) ∧ pNat k) ∧ paLT j k → ¬ paLT (pAdd P (pMul k u10)) (pAdd (pAdd P (pMul j u10)) u10)" yv_index_16)
				(s #"(finiteNat k ∧ finiteNat j) ∧ (¬ paLT k j ∧ ¬ paLT j k) → k = j" yv_index_same)
				(f #"finiteNat k → pNat k" indNatCv) (g #"finiteNat j → pNat j" indNatCv)
				(c #"k = j → pAdd P (pMul k u10) = pAdd P (pMul j u10)" (by congr))
				(c1 #"pAdd P (pMul k u10) = R ∧ pAdd P (pMul j u10) = X → (paLT (pAdd P (pMul j u10)) (pAdd (pAdd P (pMul k u10)) u10) ↔ paLT X (pAdd R u10))" (by congr))
				(c2 #"pAdd P (pMul k u10) = R ∧ pAdd P (pMul j u10) = X → (paLT (pAdd P (pMul k u10)) (pAdd (pAdd P (pMul j u10)) u10) ↔ paLT R (pAdd X u10))" (by congr))
				(c3 #"pAdd P (pMul k u10) = R ∧ pAdd P (pMul j u10) = X → (pAdd P (pMul k u10) = pAdd P (pMul j u10) ↔ R = X)" (by congr))
				(by taut a b s f g c c1 c2 c3)))
		(theorem F yv_entries_8 ((P R X class) (bound k j set)) #"pNat P → yl_div u8 P X → yl_div u8 P R → ¬ paLT R (pAdd X u8) ∨ (¬ paLT X (pAdd R u8) ∨ R = X)"
			(proof
				(a #"(pNat P ∧ (finiteNat j ∧ pAdd P (pMul j u8) = X)) ∧ (finiteNat k ∧ pAdd P (pMul k u8) = R) → ¬ paLT R (pAdd X u8) ∨ (¬ paLT X (pAdd R u8) ∨ R = X)" yv_entries_8_at)
				(b #"pNat P ∧ (finiteNat j ∧ pAdd P (pMul j u8) = X) → (∃ k (finiteNat k ∧ pAdd P (pMul k u8) = R)) → ¬ paLT R (pAdd X u8) ∨ (¬ paLT X (pAdd R u8) ∨ R = X)" (!! opsElim k (exp a)))
				(c #"pNat P → (∃ j (finiteNat j ∧ pAdd P (pMul j u8) = X)) → (∃ k (finiteNat k ∧ pAdd P (pMul k u8) = R)) → ¬ paLT R (pAdd X u8) ∨ (¬ paLT X (pAdd R u8) ∨ R = X)" (!! opsElim j (exp b)))
				c))
		(theorem F yv_entries_16 ((P R X class) (bound k j set)) #"pNat P → yl_div u10 P X → yl_div u10 P R → ¬ paLT R (pAdd X u10) ∨ (¬ paLT X (pAdd R u10) ∨ R = X)"
			(proof
				(a #"(pNat P ∧ (finiteNat j ∧ pAdd P (pMul j u10) = X)) ∧ (finiteNat k ∧ pAdd P (pMul k u10) = R) → ¬ paLT R (pAdd X u10) ∨ (¬ paLT X (pAdd R u10) ∨ R = X)" yv_entries_16_at)
				(b #"pNat P ∧ (finiteNat j ∧ pAdd P (pMul j u10) = X) → (∃ k (finiteNat k ∧ pAdd P (pMul k u10) = R)) → ¬ paLT R (pAdd X u10) ∨ (¬ paLT X (pAdd R u10) ∨ R = X)" (!! opsElim k (exp a)))
				(c #"pNat P → (∃ j (finiteNat j ∧ pAdd P (pMul j u10) = X)) → (∃ k (finiteNat k ∧ pAdd P (pMul k u10) = R)) → ¬ paLT R (pAdd X u10) ∨ (¬ paLT X (pAdd R u10) ∨ R = X)" (!! opsElim j (exp b)))
				c))

		# --Tables of numbers
		(def F yv_table ((M P J B class) (dummy r set)) wff #"∀ r (yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r))")
		(theorem F yv_table_set ((M P J B class) (r set)) #"yv_table M P J B → yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" (proof (by inst (yv_table M P J B) r)))
		(theorem F yv_table_all ((Q wff) (M P J B class) (bound r set) (h #"Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT B (yw_get M r)")) #"Q → yv_table M P J B"
			(proof (g #"Q → yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" (exp h)) (e #"Q → ∀ r (yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r))" (!! iald r g)) e))
		(theorem F yv_table_at0 ((Q wff) (M P J B R class) (bound r set) (h #"Q → yv_table M P J B") (i #"Q → yv_inside R u8 P J") (d #"Q → yl_div u8 P R")) #"Q → ¬ paLT B (yw_get M R)"
			(proof
				(e #"yv_inside R u8 P J ↔ pNat R ∧ (¬ paLT R P ∧ ¬ paLT J (pAdd R u8))" Lbiid)
				(g #"Q → pNat R" (by taut i e))
				(a #"yv_table M P J B → yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" yv_table_set)
				(c1 #"r = R → (yv_inside r u8 P J ∧ yl_div u8 P r ↔ yv_inside R u8 P J ∧ yl_div u8 P R)" (by congr))
				(c2 #"r = R → (paLT B (yw_get M r) ↔ paLT B (yw_get M R))" (by congr))
				(k #"Q ∧ (finiteNat r ∧ r = R) → ¬ paLT B (yw_get M R)" (by taut a h i d c1 c2))
				(!! opsUseNat r g k)))
		(theorem F pub yv_table_at ((Q wff) (M P J B R class) (h #"Q → yv_table M P J B") (i #"Q → yv_inside R u8 P J") (d #"Q → yl_div u8 P R")) #"Q → ¬ paLT B (yw_get M R)"
			(proof (!! yv_table_at0 r h i d)))
		(theorem F yv_table_same0 ((Q wff) (M N P J B class) (bound r set) (a #"Q → yv_alike M N P J") (h #"Q → yv_table M P J B")) #"Q → yv_table N P J B"
			(proof
				(b #"yv_alike M N P J → yv_inside r u8 P J → yw_get N r = yw_get M r" yv_alike_set)
				(t #"yv_table M P J B → yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" yv_table_set)
				(c #"yw_get N r = yw_get M r → (paLT B (yw_get N r) ↔ paLT B (yw_get M r))" (by congr))
				(k #"Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT B (yw_get N r)" (by taut a h b t c))
				(!! yv_table_all r k)))
		(theorem F pub yv_table_same ((Q wff) (M N P J B class) (a #"Q → yv_alike M N P J") (h #"Q → yv_table M P J B")) #"Q → yv_table N P J B" (proof (!! yv_table_same0 r a h)))
		(theorem F yv_table_put0 ((Q wff) (M N P J B X class) (bound r k j set) (a #"Q → yv_alike M N P X") (b #"Q → yv_alike M N (pAdd X u8) J") (n #"Q → pNat P") (d #"Q → yl_div u8 P X")
				(v #"Q → ¬ paLT B (yw_get N X)") (h #"Q → yv_table M P J B"))
			#"Q → yv_table N P J B"
			(proof
				(e1 #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid) (e2 #"yv_inside r u8 P X ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT X (pAdd r u8))" Lbiid)
				(e3 #"yv_inside r u8 (pAdd X u8) J ↔ pNat r ∧ (¬ paLT r (pAdd X u8) ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(s #"pNat P → yl_div u8 P X → yl_div u8 P r → ¬ paLT r (pAdd X u8) ∨ (¬ paLT X (pAdd r u8) ∨ r = X)" (!! yv_entries_8 k j))
				(b1 #"yv_alike M N P X → yv_inside r u8 P X → yw_get N r = yw_get M r" yv_alike_set)
				(b2 #"yv_alike M N (pAdd X u8) J → yv_inside r u8 (pAdd X u8) J → yw_get N r = yw_get M r" yv_alike_set)
				(t #"yv_table M P J B → yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" yv_table_set)
				(c #"yw_get N r = yw_get M r → (paLT B (yw_get N r) ↔ paLT B (yw_get M r))" (by congr))
				(c1 #"r = X → (paLT B (yw_get N r) ↔ paLT B (yw_get N X))" (by congr))
				(k1 #"Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT B (yw_get N r)" (by taut a b n d v h e1 e2 e3 s b1 b2 t c c1))
				(!! yv_table_all r k1)))
		(theorem F pub yv_table_put
			((Q wff) (M N P J B X class) (a #"Q → yv_alike M N P X") (b #"Q → yv_alike M N (pAdd X u8) J") (n #"Q → pNat P") (d #"Q → yl_div u8 P X") (v #"Q → ¬ paLT B (yw_get N X)") (h #"Q → yv_table M P J B"))
			#"Q → yv_table N P J B" (proof (!! yv_table_put0 r i j a b n d v h)))
		# --More and fewer entries, and a table of a memory that this one is alike to
		(theorem F yv_table_part_at ((P J I r class)) #"((pNat P ∧ pNat J) ∧ (pNat I ∧ pNat r)) ∧ (¬ paLT J I ∧ ¬ paLT I (pAdd r u8)) → ¬ paLT J (pAdd r u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F yv_table_part0 ((Q wff) (M P J I B class) (bound r set) (n #"Q → (pNat P ∧ pNat J) ∧ pNat I") (l #"Q → ¬ paLT J I") (h #"Q → yv_table M P J B")) #"Q → yv_table M P I B"
			(proof
				(a #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid) (b #"yv_inside r u8 P I ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT I (pAdd r u8))" Lbiid)
				(w #"((pNat P ∧ pNat J) ∧ (pNat I ∧ pNat r)) ∧ (¬ paLT J I ∧ ¬ paLT I (pAdd r u8)) → ¬ paLT J (pAdd r u8)" yv_table_part_at)
				(t #"yv_table M P J B → yv_inside r u8 P J ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" yv_table_set)
				(k #"Q ∧ (yv_inside r u8 P I ∧ yl_div u8 P r) → ¬ paLT B (yw_get M r)" (by taut a b w t n l h))
				(!! yv_table_all r k)))
		(theorem F pub yv_table_part ((Q wff) (M P J I B class) (n #"Q → (pNat P ∧ pNat J) ∧ pNat I") (l #"Q → ¬ paLT J I") (h #"Q → yv_table M P J B")) #"Q → yv_table M P I B" (proof (!! yv_table_part0 r n l h)))
		(theorem F yv_table_none_at ((P J r class)) #"((pNat P ∧ pNat J) ∧ pNat r) ∧ (¬ paLT P J ∧ ¬ paLT r P) → paLT J (pAdd r u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F yv_table_none0 ((Q wff) (M P J B class) (bound r set) (n #"Q → pNat P ∧ pNat J") (l #"Q → ¬ paLT P J")) #"Q → yv_table M P J B"
			(proof
				(a #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(w #"((pNat P ∧ pNat J) ∧ pNat r) ∧ (¬ paLT P J ∧ ¬ paLT r P) → paLT J (pAdd r u8)" yv_table_none_at)
				(k #"Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT B (yw_get M r)" (by taut a w n l))
				(!! yv_table_all r k)))
		(theorem F pub yv_table_none ((Q wff) (M P J B class) (n #"Q → pNat P ∧ pNat J") (l #"Q → ¬ paLT P J")) #"Q → yv_table M P J B" (proof (!! yv_table_none0 r n l)))
		# the 1 entry more is at X
		(theorem F yv_table_more_at ((P J X r class)) #"(((pNat P ∧ pNat J) ∧ (pNat X ∧ pNat r)) ∧ pAdd X u8 = J) ∧ ¬ paLT r (pAdd X u8) → paLT J (pAdd r u8)" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F yv_table_more0 ((Q wff) (M P J X B class) (bound r k j set) (n #"Q → (pNat P ∧ pNat J) ∧ pNat X") (e #"Q → pAdd X u8 = J") (d #"Q → yl_div u8 P X") (v #"Q → ¬ paLT B (yw_get M X)") (h #"Q → yv_table M P X B")) #"Q → yv_table M P J B"
			(proof
				(a #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid) (b #"yv_inside r u8 P X ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT X (pAdd r u8))" Lbiid)
				(w #"(((pNat P ∧ pNat J) ∧ (pNat X ∧ pNat r)) ∧ pAdd X u8 = J) ∧ ¬ paLT r (pAdd X u8) → paLT J (pAdd r u8)" yv_table_more_at)
				(s #"pNat P → yl_div u8 P X → yl_div u8 P r → ¬ paLT r (pAdd X u8) ∨ (¬ paLT X (pAdd r u8) ∨ r = X)" (!! yv_entries_8 k j))
				(t #"yv_table M P X B → yv_inside r u8 P X ∧ yl_div u8 P r → ¬ paLT B (yw_get M r)" yv_table_set)
				(c #"r = X → (paLT B (yw_get M r) ↔ paLT B (yw_get M X))" (by congr))
				(k1 #"Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT B (yw_get M r)" (by taut a b w s t c n e d v h))
				(!! yv_table_all r k1)))
		(theorem F pub yv_table_more ((Q wff) (M P J X B class) (n #"Q → (pNat P ∧ pNat J) ∧ pNat X") (e #"Q → pAdd X u8 = J") (d #"Q → yl_div u8 P X") (v #"Q → ¬ paLT B (yw_get M X)") (h #"Q → yv_table M P X B")) #"Q → yv_table M P J B"
			(proof (!! yv_table_more0 r i j n e d v h)))
		(theorem F pub yv_top_at ((Q wff) (M N P J B R class) (a #"Q → yv_alike M N P J") (i #"Q → yv_inside R u8 P J") (h #"Q → ¬ paLT B (yw_get N R)")) #"Q → ¬ paLT B (yw_get M R)"
			(proof (e #"Q → yw_get N R = yw_get M R" (yv_alike_at a i)) (c #"yw_get N R = yw_get M R → (paLT B (yw_get N R) ↔ paLT B (yw_get M R))" (by congr)) (by taut e c h)))
		(theorem F pub yv_top_of ((Q wff) (M N P J B R class) (a #"Q → yv_alike M N P J") (i #"Q → yv_inside R u8 P J") (h #"Q → ¬ paLT B (yw_get M R)")) #"Q → ¬ paLT B (yw_get N R)"
			(proof (e #"Q → yw_get N R = yw_get M R" (yv_alike_at a i)) (c #"yw_get N R = yw_get M R → (paLT B (yw_get N R) ↔ paLT B (yw_get M R))" (by congr)) (by taut e c h)))
		(theorem F pub yv_table_is ((Q wff) (M P J R K B class) (e #"Q → P = R") (f #"Q → J = K") (h #"Q → yv_table M R K B")) #"Q → yv_table M P J B"
			(proof (c #"P = R ∧ J = K → (yv_table M P J B ↔ yv_table M R K B)" (by congr)) (by taut c e f h)))

		# --The table of places
		(def F yv_kind ((K V C class)) wff #"(¬ yw_eq u40 (yw_trunc u40 u8 K) u1 = mz → yl_le V (Tb1 (Tb1 (Tb1 u1)))) ∧ (¬ yw_ltu u40 u2 (yw_trunc u40 u8 K) = mz → yl_le (pAdd V u1) C)")
		(theorem F yv_when_le0 ((A B N P M R X Y class)) #"(yl_sum N R X ∧ yl_sum P M Y) ∧ (yl_is A N P ∧ yl_is B M R) → yl_le A B → yl_le Y X"
			(proof
				(a1 #"yl_sum N R X ↔ (pNat N ∧ pNat R) ∧ pAdd N R = X" Lbiid) (a2 #"yl_sum P M Y ↔ (pNat P ∧ pNat M) ∧ pAdd P M = Y" Lbiid)
				(b1 #"yl_is A N P ↔ (pNat A ∧ (pNat N ∧ pNat P)) ∧ pAdd A N = P" Lbiid) (b2 #"yl_is B M R ↔ (pNat B ∧ (pNat M ∧ pNat R)) ∧ pAdd B M = R" Lbiid)
				(d #"yl_le A B ↔ (pNat A ∧ pNat B) ∧ ¬ paLT B A" Lbiid) (e #"yl_le Y X ↔ (pNat Y ∧ pNat X) ∧ ¬ paLT X Y" Lbiid)
				(k1 #"pNat N → pNat R → pNat (pAdd N R)" pAddNat) (k2 #"pNat P → pNat M → pNat (pAdd P M)" pAddNat)
				(c1 #"pAdd N R = X → (pNat (pAdd N R) ↔ pNat X)" (by congr)) (c2 #"pAdd P M = Y → (pNat (pAdd P M) ↔ pNat Y)" (by congr))
				(c3 #"pAdd N R = X ∧ pAdd P M = Y → (paLT (pAdd N R) (pAdd P M) ↔ paLT X Y)" (by congr))
				(l #"(((pNat A ∧ (pNat N ∧ pNat P)) ∧ (pNat B ∧ (pNat M ∧ pNat R))) ∧ (pAdd A N = P ∧ pAdd B M = R)) ∧ ¬ paLT B A → ¬ paLT (pAdd N R) (pAdd P M)" (by lia :cert ((0 -1) (1 1) (2 1))))
				(by taut a1 a2 b1 b2 d e k1 k2 c1 c2 c3 l)))
		(theorem F pub yv_when_le ((Q C wff) (A B N P M R X Y class) (x #"yl_sum N R X") (y #"yl_sum P M Y") (a #"Q → yl_is A N P") (b #"Q → yl_is B M R") (h #"Q → C → yl_le A B")) #"Q → C → yl_le Y X"
			(proof (k #"(yl_sum N R X ∧ yl_sum P M Y) ∧ (yl_is A N P ∧ yl_is B M R) → yl_le A B → yl_le Y X" yv_when_le0) (by taut k x y a b h)))
		(def F yv_places ((M P J C class) (dummy r set)) wff #"∀ r (yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C)")
		(theorem F yv_places_set ((M P J C class) (r set)) #"yv_places M P J C → yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C" (proof (by inst (yv_places M P J C) r)))
		(theorem F yv_places_all ((Q wff) (M P J C class) (bound r set) (h #"Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C")) #"Q → yv_places M P J C"
			(proof (g #"Q → yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C" (exp h))
				(e #"Q → ∀ r (yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C)" (!! iald r g)) e))
		(theorem F yv_places_at0 ((Q wff) (M P J C R class) (bound r set) (h #"Q → yv_places M P J C") (i #"Q → yv_inside R u10 P J") (d #"Q → yl_div u10 P R")) #"Q → yv_kind (yw_get M R) (yw_get M (pAdd R u8)) C"
			(proof
				(e #"yv_inside R u10 P J ↔ pNat R ∧ (¬ paLT R P ∧ ¬ paLT J (pAdd R u10))" Lbiid)
				(g #"Q → pNat R" (by taut i e))
				(a #"yv_places M P J C → yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C" yv_places_set)
				(c1 #"r = R → (yv_inside r u10 P J ∧ yl_div u10 P r ↔ yv_inside R u10 P J ∧ yl_div u10 P R)" (by congr))
				(c2 #"r = R → (yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C ↔ yv_kind (yw_get M R) (yw_get M (pAdd R u8)) C)" (by congr))
				(k #"Q ∧ (finiteNat r ∧ r = R) → yv_kind (yw_get M R) (yw_get M (pAdd R u8)) C" (by taut a h i d c1 c2))
				(!! opsUseNat r g k)))
		(theorem F pub yv_places_at ((Q wff) (M P J C R class) (h #"Q → yv_places M P J C") (i #"Q → yv_inside R u10 P J") (d #"Q → yl_div u10 P R")) #"Q → yv_kind (yw_get M R) (yw_get M (pAdd R u8)) C"
			(proof (!! yv_places_at0 r h i d)))
		(theorem F yv_halves ((r P J class)) #"(pNat P ∧ pNat J) ∧ yv_inside r u10 P J → yv_inside r u8 P J ∧ yv_inside (pAdd r u8) u8 P J"
			(proof
				(a #"yv_inside r u10 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u10))" Lbiid) (b #"yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
				(c #"yv_inside (pAdd r u8) u8 P J ↔ pNat (pAdd r u8) ∧ (¬ paLT (pAdd r u8) P ∧ ¬ paLT J (pAdd (pAdd r u8) u8))" Lbiid)
				(n #"pNat r → pNat u8 → pNat (pAdd r u8)" pAddNat) (e #"pNat u8" yv_nat_8)
				(l1 #"((pNat P ∧ pNat J) ∧ pNat r) ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u10)) → ¬ paLT J (pAdd r u8)" (by lia :cert ((1 1))))
				(l2 #"((pNat P ∧ pNat J) ∧ pNat r) ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u10)) → ¬ paLT (pAdd r u8) P" (by lia :cert ((0 1))))
				(l3 #"((pNat P ∧ pNat J) ∧ pNat r) ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u10)) → ¬ paLT J (pAdd (pAdd r u8) u8)" (by lia :cert ((1 1))))
				(by taut a b c n e l1 l2 l3)))
		(theorem F yv_kind_same ((M N P J C class) (r set)) #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C → yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C"
			(proof
				(h #"(pNat P ∧ pNat J) ∧ yv_inside r u10 P J → yv_inside r u8 P J ∧ yv_inside (pAdd r u8) u8 P J" yv_halves)
				(a #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yv_alike M N P J" anr)
				(i1 #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yv_inside r u8 P J" (by taut h)) (i2 #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yv_inside (pAdd r u8) u8 P J" (by taut h))
				(e1 #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yw_get N r = yw_get M r" (yv_alike_at a i1))
				(e2 #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yw_get N (pAdd r u8) = yw_get M (pAdd r u8)" (yv_alike_at a i2))
				(c #"yw_get N r = yw_get M r ∧ yw_get N (pAdd r u8) = yw_get M (pAdd r u8) → (yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C ↔ yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C)" (by congr))
				(by taut e1 e2 c)))
		(theorem F yv_places_same0 ((Q wff) (M N P J C class) (bound r set) (n #"Q → pNat P ∧ pNat J") (a #"Q → yv_alike M N P J") (h #"Q → yv_places M P J C")) #"Q → yv_places N P J C"
			(proof
				(t #"yv_places M P J C → yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C" yv_places_set)
				(s #"((pNat P ∧ pNat J) ∧ yv_inside r u10 P J) ∧ yv_alike M N P J → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C → yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C" yv_kind_same)
				(k #"Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C" (by taut t s n a h))
				(!! yv_places_all r k)))
		(theorem F pub yv_places_same ((Q wff) (M N P J C class) (n #"Q → pNat P ∧ pNat J") (a #"Q → yv_alike M N P J") (h #"Q → yv_places M P J C")) #"Q → yv_places N P J C" (proof (!! yv_places_same0 r n a h)))
		(theorem F yv_places_put0 ((Q wff) (M N P J C X class) (bound r k j set) (a #"Q → yv_alike M N P X") (b #"Q → yv_alike M N (pAdd X u10) J") (n #"Q → pNat P ∧ pNat J") (x #"Q → pNat X") (d #"Q → yl_div u10 P X")
				(v #"Q → yv_kind (yw_get N X) (yw_get N (pAdd X u8)) C") (h #"Q → yv_places M P J C"))
			#"Q → yv_places N P J C"
			(proof
				(e1 #"yv_inside r u10 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u10))" Lbiid) (e2 #"yv_inside r u10 P X ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT X (pAdd r u10))" Lbiid)
				(e3 #"yv_inside r u10 (pAdd X u10) J ↔ pNat r ∧ (¬ paLT r (pAdd X u10) ∧ ¬ paLT J (pAdd r u10))" Lbiid)
				(s #"pNat P → yl_div u10 P X → yl_div u10 P r → ¬ paLT r (pAdd X u10) ∨ (¬ paLT X (pAdd r u10) ∨ r = X)" (!! yv_entries_16 k j))
				(m #"pNat u10" yv_nat_16) (m1 #"pNat X → pNat u10 → pNat (pAdd X u10)" pAddNat)
				(s1 #"((pNat P ∧ pNat X) ∧ yv_inside r u10 P X) ∧ yv_alike M N P X → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C → yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C" yv_kind_same)
				(s2 #"((pNat (pAdd X u10) ∧ pNat J) ∧ yv_inside r u10 (pAdd X u10) J) ∧ yv_alike M N (pAdd X u10) J → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C → yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C" yv_kind_same)
				(t #"yv_places M P J C → yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C" yv_places_set)
				(c #"r = X → (yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C ↔ yv_kind (yw_get N X) (yw_get N (pAdd X u8)) C)" (by congr))
				(k1 #"Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → yv_kind (yw_get N r) (yw_get N (pAdd r u8)) C" (by taut a b n x d v h e1 e2 e3 s m m1 s1 s2 t c))
				(!! yv_places_all r k1)))
		(theorem F pub yv_places_put ((Q wff) (M N P J C X class) (a #"Q → yv_alike M N P X") (b #"Q → yv_alike M N (pAdd X u10) J") (n #"Q → pNat P ∧ pNat J") (x #"Q → pNat X") (d #"Q → yl_div u10 P X")
				(v #"Q → yv_kind (yw_get N X) (yw_get N (pAdd X u8)) C") (h #"Q → yv_places M P J C"))
			#"Q → yv_places N P J C" (proof (!! yv_places_put0 r i j a b n x d v h)))
))
