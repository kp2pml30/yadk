# Memory behind a `read` and a `mmap` again: what both leave as it was, and where a new area is
(define-library (backend baseline proof start-areas)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-suc)
		(only (backend baseline proof formulas) decls-text)
		(prefix (only (backend baseline proof start-memory) F) backend/baseline/proof/start-memory:)
		(prefix (only (backend baseline proof start-entry) F) backend/baseline/proof/start-entry:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-areas"))
		(import-unit F backend/baseline/proof/start-memory:F)
		(import-unit F backend/baseline/proof/start-entry:F)

		# --A new area has no address of another one
		(theorem F ys_fresh_apart ((M I K R J class) (a set) (bound i set))
			#"(yi_memory M ∧ ya_area M R J) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class → a ∈ ym_window I K → ¬ seq_win R J a"
			(proof
				(p #"yi_memory M → ya_area M R J → ym_mapped M R J" ya_area_mapped)
				(q #"ym_mapped M R J → word_below J i → value_defined M (pAdd R i)" (by inst (ym_mapped M R J) i))
				(c #"pAdd R i = a → (value_defined M (pAdd R i) ↔ value_defined M a)" (by congr))
				(d #"a ∈ ym_domain M ↔ value_defined M a" (by member))
				(n #"a ∈ inter_class (ym_domain M) (ym_window I K) ↔ a ∈ ym_domain M ∧ a ∈ ym_window I K" in_inter)
				(e #"inter_class (ym_domain M) (ym_window I K) = empty_class → (a ∈ inter_class (ym_domain M) (ym_window I K) ↔ a ∈ empty_class)" (by congr))
				(z #"¬ a ∈ empty_class" in_empty)
				(k #"word_below J i ∧ pAdd R i = a → (yi_memory M ∧ ya_area M R J) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class → ¬ a ∈ ym_window I K" (by taut p q c d n e z))
				(k1 #"(∃ i (word_below J i ∧ pAdd R i = a)) → (yi_memory M ∧ ya_area M R J) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class → ¬ a ∈ ym_window I K" (!! eex i k))
				(k2 #"seq_win R J a → (yi_memory M ∧ ya_area M R J) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class → ¬ a ∈ ym_window I K" k1)
				(by taut k2)))
		(theorem F ys_fresh_out ((M N I K R J class) (bound a i set)) #"(yi_memory M ∧ ya_area M R J) ∧ yw_fresh M K N I → ya_out (ym_window I K) R J"
			(proof
				(d #"yw_fresh M K N I ↔ ((ym_page I ∧ ¬ paLT u800000000000 (pAdd I K)) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class) ∧ N = seq_write M I (seq_rep mz K) K" Lbiid)
				(a1 #"(yi_memory M ∧ ya_area M R J) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class → a ∈ ym_window I K → ¬ seq_win R J a" (!! ys_fresh_apart i))
				(k #"(yi_memory M ∧ ya_area M R J) ∧ yw_fresh M K N I → a ∈ ym_window I K → ¬ seq_win R J a" (by taut d a1))
				(!! ya_out_of a k)))
		(theorem F ys_fresh_same ((M N I K class)) #"pNat K ∧ yw_fresh M K N I → ya_same_but M N (ym_window I K)"
			(proof
				(d #"yw_fresh M K N I ↔ ((ym_page I ∧ ¬ paLT u800000000000 (pAdd I K)) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class) ∧ N = seq_write M I (seq_rep mz K) K" Lbiid)
				(p #"ym_page I → pNat I" yz_page_nat)
				(z #"pNat K → bytes_seq (seq_rep mz K) K" yi_zeros)
				(s #"bytes_seq (seq_rep mz K) K ∧ pNat I → ya_same_but M (seq_write M I (seq_rep mz K) K) (ym_window I K)" ya_write_same)
				(c #"N = seq_write M I (seq_rep mz K) K → (ya_same_but M N (ym_window I K) ↔ ya_same_but M (seq_write M I (seq_rep mz K) K) (ym_window I K))" (by congr))
				(by taut d p z s c)))
		(theorem F ys_far ((A B class)) #"(pNat A ∧ pNat B) ∧ ¬ paLT u800000000000 (pAdd A B) → paLT (pAdd A B) word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F ys_fresh_area0 ((M I K class) (i set) (bound a b j set)) #"pNat K ∧ pNat I → word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd I i) b ∈ seq_write M I (seq_rep mz K) K)"
			(proof
				(z #"pNat K → bytes_seq (seq_rep mz K) K" yi_zeros)
				(o #"(bytes_seq (seq_rep mz K) K ∧ pNat I) ∧ seq_win I K a → ∃ b (word_below word_mod8 b ∧ pr a b ∈ seq_write M I (seq_rep mz K) K)" (!! ya_put_octet b j))
				(s #"a = pAdd I i → pAdd I i = a" (opsSym Lid))
				(w0 #"word_below K i ∧ pAdd I i = a → word_below K i ∧ pAdd I i = a" Lid)
				(w1 #"word_below K i ∧ pAdd I i = a → ∃ j (word_below K j ∧ pAdd I j = a)" (by exi w0 i))
				(w2 #"word_below K i ∧ pAdd I i = a → seq_win I K a" w1)
				(c #"a = pAdd I i → (word_below word_mod8 b ∧ pr a b ∈ seq_write M I (seq_rep mz K) K ↔ word_below word_mod8 b ∧ pr (pAdd I i) b ∈ seq_write M I (seq_rep mz K) K)" (by congr))
				(c1 #"a = pAdd I i → ((∃ b (word_below word_mod8 b ∧ pr a b ∈ seq_write M I (seq_rep mz K) K)) ↔ ∃ b (word_below word_mod8 b ∧ pr (pAdd I i) b ∈ seq_write M I (seq_rep mz K) K))" (!! exeqd b c))
				(k #"((pNat K ∧ pNat I) ∧ word_below K i) ∧ (finiteNat a ∧ a = pAdd I i) → ∃ b (word_below word_mod8 b ∧ pr (pAdd I i) b ∈ seq_write M I (seq_rep mz K) K)" (by taut z o s w2 c1))
				(n1 #"word_below K i → pNat i" (word_belowNat Lid))
				(n2 #"pNat I → pNat i → pNat (pAdd I i)" pAddNat)
				(n #"(pNat K ∧ pNat I) ∧ word_below K i → pNat (pAdd I i)" (by taut n1 n2))
				(exp (!! opsUseNat a n k))))
		(theorem F ys_fresh_area ((M N I K class) (bound i a b j set)) #"pNat K ∧ yw_fresh M K N I → ya_area N I K"
			(proof
				(d #"yw_fresh M K N I ↔ ((ym_page I ∧ ¬ paLT u800000000000 (pAdd I K)) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class) ∧ N = seq_write M I (seq_rep mz K) K" Lbiid)
				(p #"ym_page I → pNat I" yz_page_nat)
				(f #"(pNat I ∧ pNat K) ∧ ¬ paLT u800000000000 (pAdd I K) → paLT (pAdd I K) word_mod64" ys_far)
				(s #"pNat K ∧ yw_fresh M K N I → (pNat I ∧ pNat K) ∧ paLT (pAdd I K) word_mod64" (by taut d p f))
				(h #"pNat K ∧ pNat I → word_below K i → ∃ b (word_below word_mod8 b ∧ pr (pAdd I i) b ∈ seq_write M I (seq_rep mz K) K)" (!! ys_fresh_area0 a b j))
				(t #"(pNat I ∧ pNat K) ∧ paLT (pAdd I K) word_mod64 → ya_area (seq_write M I (seq_rep mz K) K) I K" (!! ya_area_of i b Lid (Lsyl h (iand (Lsyl anr anl) (Lsyl anl anl)))))
				(c #"N = seq_write M I (seq_rep mz K) K → (ya_area N I K ↔ ya_area (seq_write M I (seq_rep mz K) K) I K)" (by congr))
				(by taut d s t c)))

		# --Two areas with an address in common
		(theorem F ys_meet ((P K R J class) (bound a k j i l set))
			#"(((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ paLT mz J) ∧ (¬ paLT R P ∧ paLT R (pAdd P K)) → ∃ i (seq_win P K i ∧ seq_win R J i)"
			(proof
				(b #"(pNat R ∧ pNat P) ∧ ¬ paLT R P → ∃ k (finiteNat k ∧ pAdd P k = R)" (!! ya_behind k))
				(nk #"finiteNat k → pNat k" indNatCv)
				(l1 #"((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat k)) ∧ (paLT R (pAdd P K) ∧ pAdd P k = R) → paLT k K" (by lia :cert ((0 1) (1 1))))
				(s #"a = R → R = a" (opsSym Lid))
				(t #"pAdd P k = R ∧ a = R → pAdd P k = a" (mEqTrd anl (Lsyl s anr)))
				(w #"word_below K k ↔ finiteNat k ∧ paLT k K" Lbiid)
				(u0 #"word_below K k ∧ pAdd P k = a → word_below K k ∧ pAdd P k = a" Lid)
				(u1 #"word_below K k ∧ pAdd P k = a → ∃ i (word_below K i ∧ pAdd P i = a)" (by exi u0 k))
				(u2 #"word_below K k ∧ pAdd P k = a → seq_win P K a" u1)
				(z0 #"pNat R → pAdd R mz = R" (by lia))
				(z1 #"j = mz → pAdd R j = pAdd R mz" (by congr))
				(z2 #"(pNat R ∧ j = mz) ∧ a = R → pAdd R j = a" (mEqTrd (Lsyl (mEqTrd (Lsyl z1 anr) (Lsyl z0 anl)) anl) (Lsyl s anr)))
				(z3 #"j = mz → (paLT j J ↔ paLT mz J)" (by congr))
				(w2 #"word_below J j ↔ finiteNat j ∧ paLT j J" Lbiid)
				(v0 #"word_below J j ∧ pAdd R j = a → word_below J j ∧ pAdd R j = a" Lid)
				(v1 #"word_below J j ∧ pAdd R j = a → ∃ l (word_below J l ∧ pAdd R l = a)" (by exi v0 j))
				(v2 #"word_below J j ∧ pAdd R j = a → seq_win R J a" v1)
				(v3 #"((pNat R ∧ paLT mz J) ∧ a = R) ∧ (finiteNat j ∧ j = mz) → seq_win R J a" (by taut z2 z3 w2 v2))
				(v4 #"(pNat R ∧ paLT mz J) ∧ a = R → seq_win R J a" (!! opsUseNat j (La1i pZeroNat) v3))
				(m0 #"((finiteNat k ∧ pAdd P k = R) ∧ ((((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ paLT mz J) ∧ (¬ paLT R P ∧ paLT R (pAdd P K)))) ∧ (finiteNat a ∧ a = R) → seq_win P K a ∧ seq_win R J a" (by taut nk l1 t w u2 v4))
				(m1 #"((finiteNat k ∧ pAdd P k = R) ∧ ((((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ paLT mz J) ∧ (¬ paLT R P ∧ paLT R (pAdd P K)))) ∧ (finiteNat a ∧ a = R) → ∃ i (seq_win P K i ∧ seq_win R J i)" (by exi m0 a))
				(m2 #"(finiteNat k ∧ pAdd P k = R) ∧ ((((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ paLT mz J) ∧ (¬ paLT R P ∧ paLT R (pAdd P K))) → ∃ i (seq_win P K i ∧ seq_win R J i)" (!! opsUseNat a (Lsyl (Lsyl anl (Lsyl anr (Lsyl anl anl))) anr) m1))
				(m3 #"(∃ k (finiteNat k ∧ pAdd P k = R)) → (((pNat P ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ paLT mz J) ∧ (¬ paLT R P ∧ paLT R (pAdd P K)) → ∃ i (seq_win P K i ∧ seq_win R J i)" (!! eex k (exp m2)))
				(by taut b m3)))
		(theorem F ys_out_meet ((I K R J class) (bound a set)) #"ya_out (ym_window I K) R J → ¬ ∃ a (seq_win I K a ∧ seq_win R J a)"
			(proof
				(o #"ya_out (ym_window I K) R J → a ∈ ym_window I K → ¬ seq_win R J a" ya_out_at)
				(w #"a ∈ ym_window I K ↔ seq_win I K a" ya_in_window)
				(k #"seq_win I K a ∧ seq_win R J a → ¬ ya_out (ym_window I K) R J" (by taut o w))
				(k1 #"(∃ a (seq_win I K a ∧ seq_win R J a)) → ¬ ya_out (ym_window I K) R J" (!! eex a k))
				(by taut k1)))
		(theorem F ys_out_beside ((I K R J class) (bound a k j i l set))
			#"(((pNat I ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ (paLT mz K ∧ paLT mz J)) ∧ ya_out (ym_window I K) R J → yv_beside I (pAdd I K) R (pAdd R J)"
			(proof
				(m1 #"(((pNat I ∧ pNat K) ∧ (pNat R ∧ pNat J)) ∧ paLT mz J) ∧ (¬ paLT R I ∧ paLT R (pAdd I K)) → ∃ a (seq_win I K a ∧ seq_win R J a)" (!! ys_meet i k j a l))
				(m2 #"(((pNat R ∧ pNat J) ∧ (pNat I ∧ pNat K)) ∧ paLT mz K) ∧ (¬ paLT I R ∧ paLT I (pAdd R J)) → ∃ a (seq_win R J a ∧ seq_win I K a)" (!! ys_meet i k j a l))
				(t #"seq_win R J a ∧ seq_win I K a → seq_win I K a ∧ seq_win R J a" (iand anr anl))
				(t1 #"(∃ a (seq_win R J a ∧ seq_win I K a)) → ∃ a (seq_win I K a ∧ seq_win R J a)" (!! eximi a t))
				(o #"ya_out (ym_window I K) R J → ¬ ∃ a (seq_win I K a ∧ seq_win R J a)" (!! ys_out_meet a))
				(u #"(pNat I ∧ pNat R) ∧ paLT R I → ¬ paLT I R" (by lia :cert ((0 1))))
				(b #"yv_beside I (pAdd I K) R (pAdd R J) ↔ ¬ paLT R (pAdd I K) ∨ ¬ paLT I (pAdd R J)" Lbiid)
				(by taut m1 m2 t1 o u b)))

		# --A part of an area
		(theorem F ys_area_part ((Q wff) (M P N R K class) (bound x1 x2 set) (h #"Q → ya_area M P N") (r #"Q → pNat R") (k #"Q → pNat K") (l #"Q → ¬ paLT R P") (u #"Q → ¬ paLT (pAdd P N) (pAdd R K)")) #"Q → ya_area M R K"
			(proof
				(s #"ya_area M P N → (pNat P ∧ pNat N) ∧ paLT (pAdd P N) word_mod64" ya_area_size)
				(p #"Q → yv_piece M P (pAdd P N)" (!! ys_piece_of x1 x2 h (Lsyl (Lsyl (Lsyl anr anl) s) h) (La1i mEqId)))
				(yv_piece_by k p r l u)))
		(theorem F ys_fresh_get ((Q wff) (M N I K R class) (bound a i set) (m #"Q → yi_memory M") (n #"Q → yi_memory N") (k #"Q → pNat K") (f #"Q → yw_fresh M K N I") (a8 #"Q → ya_area M R u8")) #"Q → yw_get N R = yw_get M R"
			(proof
				(s #"pNat K ∧ yw_fresh M K N I → ya_same_but M N (ym_window I K)" ys_fresh_same)
				(o #"(yi_memory M ∧ ya_area M R u8) ∧ yw_fresh M K N I → ya_out (ym_window I K) R u8" (!! ys_fresh_out a i))
				(yv_get_same m n (Lsyl s (iand k f)) a8 (Lsyl o (iand (iand m a8) f)))))

		# --Errors are far above what a `read` may give
		(theorem F ys_no_error ((R class) (bound e set)) #"paLT R u8000000000000000 → ¬ linux_amd64_error R"
			(proof
				(d #"linux_amd64_error R → pNat R ∧ ∃ e ((word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64)" Lid)
				(n #"finiteNat e → pNat e" indNatCv)
				(w #"word_below u1000 e ↔ finiteNat e ∧ paLT e u1000" Lbiid)
				(l #"((pNat R ∧ pNat e) ∧ (paLT e u1000 ∧ paLT R u8000000000000000)) → ¬ pAdd R e = word_mod64" (by lia :cert (lt ((1 1) (0 1)))))
				(k #"(word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64 → pNat R → ¬ paLT R u8000000000000000" (by taut n w l))
				(k1 #"(∃ e ((word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64)) → pNat R → ¬ paLT R u8000000000000000" (!! eex e k))
				(by taut d k1)))
		(define mm0
			(decls-text F '("start-memory.mm0" "start-entry.mm0")
				"Written by `../tests/safe.sh`: where an area of `mmap` is, and what a `read` and a `mmap` leave as it was"))
))
