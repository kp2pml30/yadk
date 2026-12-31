# From each state of `yr_D`, those of `yr_R` at the blocks that have a proof, the compiler goes only to states of `yr_R`: it isn't stuck there and does nothing undefined.
# `yr_W` and `yr_I` are the same on any run. `open` in members.scm has the other blocks. They are in `yr_R` and not in `yr_D`, so nothing is said of them
(define-library (backend baseline proof whole)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof states) members name-of number-of-block theorem groups-of tree-of placed joined-up run-binder) states:)
		(only (backend baseline proof closed) goes-theorems joined-goes keeps-theorem kind-of-state)
		(only (backend baseline proof members) proved proved-groups)
		(only (backend baseline proof formulas) add-decls decls-text)
		(prefix (only (model yair raw compose) F) model/yair/raw/compose:)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (backend baseline proof safe-next) F) backend/baseline/proof/safe-next:)
		(prefix (only (backend baseline proof safe-places) F) backend/baseline/proof/safe-places:)
		(prefix (only (backend baseline proof safe-numbers) F) backend/baseline/proof/safe-numbers:)
		(prefix (only (backend baseline proof safe-control) F) backend/baseline/proof/safe-control:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/whole"))
		(import-unit F model/yair/raw/compose:F)
		(import-unit F backend/baseline/proof/members:F)
		(import-unit F backend/baseline/proof/safe-next:F)
		(import-unit F backend/baseline/proof/safe-places:F)
		(import-unit F backend/baseline/proof/safe-numbers:F)
		(import-unit F backend/baseline/proof/safe-control:F)
		# the theorem of each block that has one, by its name
		(define safe
			(fold (λ (ff d) (if (eq? (car d) 'theorem) (put ff (cadr d) d) ff)) empty
				(foldr (λ (F r) (append (get F 'decls '()) r)) '() (list backend/baseline/proof/safe-next:F backend/baseline/proof/safe-places:F backend/baseline/proof/safe-numbers:F backend/baseline/proof/safe-control:F))))
		(define (safe-of b) (get safe (string->symbol (string-append "yv_" (symbol->string (states:name-of b)))) #false))
		(def F yr_W ((L class) (dummy x a i s b c o e u z r set)) class #"{x | ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_D L a i s b c o e u z r}")

		(define F (add-decls F (foldr (λ (b r) (append (goes-theorems kind-of-state (safe-of b) b) r)) '() proved)))
		(define F (add-decls F (joined-goes kind-of-state 'yr_done proved-groups)))
		(define F (add-decls F (keeps-theorem 'yr_keeps_run kind-of-state 'yr_D 'yr_done '() '())))

		# --On any run
		(theorem F pub yr_W_is ((L class) (x set) (bound a i s b c o e u z r set)) #"x ∈ yr_W L ↔ ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_D L a i s b c o e u z r" (proof (by member)))
		(theorem F yr_D_sub0 ((L class) (bound a i s b c o e u z r x set)) #"yr_D L a i s b c o e u z r ⊆ yr_W L"
			(proof
				(m #"x ∈ yr_W L ↔ ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_D L a i s b c o e u z r" (!! yr_W_is a i s b c o e u z r))
				(k #"x ∈ yr_D L a i s b c o e u z r → ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_D L a i s b c o e u z r"
					(Lsyl (!! iex a) (Lsyl (!! iex i) (Lsyl (!! iex s) (Lsyl (!! iex b) (Lsyl (!! iex c) (Lsyl (!! iex o) (Lsyl (!! iex e) (Lsyl (!! iex u) (Lsyl (!! iex z) (!! iex r)))))))))))
				(h #"x ∈ yr_D L a i s b c o e u z r → x ∈ yr_W L" (by taut m k))
				(!! ax_gen x h)))
		(theorem F yr_D_sub1 ((L X class) (a i s b c o e u z r set) (bound d f g h j k l m n p y set)) #"X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L"
			(proof
				(w #"yr_D L d f g h j k l m n p ⊆ yr_W L" (!! yr_D_sub0 d f g h j k l m n p y))
				(t #"yr_D L d f g h j k l m n p ⊆ yr_W L → X ∈ yr_D L d f g h j k l m n p → X ∈ yr_W L" sub_mem)
				(q #"d = a ∧ (f = i ∧ (g = s ∧ (h = b ∧ (j = c ∧ (k = o ∧ (l = e ∧ (m = u ∧ (n = z ∧ p = r)))))))) → (X ∈ yr_D L d f g h j k l m n p ↔ X ∈ yr_D L a i s b c o e u z r)" (by congr))
				(v0 #"d = a → f = i → g = s → h = b → j = c → k = o → l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (by taut w t q))
				(v1 #"f = i → g = s → h = b → j = c → k = o → l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 d v0)))
				(v2 #"g = s → h = b → j = c → k = o → l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 f v1)))
				(v3 #"h = b → j = c → k = o → l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 g v2)))
				(v4 #"j = c → k = o → l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 h v3)))
				(v5 #"k = o → l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 j v4)))
				(v6 #"l = e → m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 k v5)))
				(v7 #"m = u → n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 l v6)))
				(v8 #"n = z → p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 m v7)))
				(v9 #"p = r → X ∈ yr_D L a i s b c o e u z r → X ∈ yr_W L" (ax_mp set_is_set (!! yi_val0 n v8)))
				(ax_mp set_is_set (!! yi_val0 p v9))))
		(theorem F yr_R_sub0 ((L J class) (bound a i s b c o e u z r x set)) #"yr_R L J a i s b c o e u z r ⊆ yr_I L J"
			(proof
				(m #"x ∈ yr_I L J ↔ ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_R L J a i s b c o e u z r" (!! yr_I_is a i s b c o e u z r))
				(k #"x ∈ yr_R L J a i s b c o e u z r → ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_R L J a i s b c o e u z r"
					(Lsyl (!! iex a) (Lsyl (!! iex i) (Lsyl (!! iex s) (Lsyl (!! iex b) (Lsyl (!! iex c) (Lsyl (!! iex o) (Lsyl (!! iex e) (Lsyl (!! iex u) (Lsyl (!! iex z) (!! iex r)))))))))))
				(h #"x ∈ yr_R L J a i s b c o e u z r → x ∈ yr_I L J" (by taut m k))
				(!! ax_gen x h)))
		(theorem F yr_keeps0 ((P L J class) (bound q t y v w x a i s b c o e u z r set) (has #"blb_has P") (links #"yw_links P L ∧ yw_alone L")) #"yk_safe P L (yr_W L) (yr_I L J) yg_all"
			(proof
				(m #"x ∈ yr_W L ↔ ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_D L a i s b c o e u z r" (!! yr_W_is a i s b c o e u z r))
				(n #"yk_safe P L (yr_D L a i s b c o e u z r) (yr_R L J a i s b c o e u z r) yg_all" (yr_keeps_run has links))
				(f #"yk_safe P L (yr_D L a i s b c o e u z r) (yr_R L J a i s b c o e u z r) yg_all → pr q (pr (yb_types y) t) ∈ P ∧ pair q (pair y (pair v w)) ∈ yr_D L a i s b c o e u z r → yi_body P L (yr_R L J a i s b c o e u z r) yg_all y t v w" yk_safe_at)
				(sub #"yr_R L J a i s b c o e u z r ⊆ yr_I L J" (!! yr_R_sub0 a i s b c o e u z r x))
				(refl #"yg_all ⊆ yg_all" sub_refl)
				(more #"yr_R L J a i s b c o e u z r ⊆ yr_I L J ∧ yg_all ⊆ yg_all → yi_body P L (yr_R L J a i s b c o e u z r) yg_all y t v w → yi_body P L (yr_I L J) yg_all y t v w" yi_more)
				(c1 #"x = pair q (pair y (pair v w)) → (x ∈ yr_D L a i s b c o e u z r ↔ pair q (pair y (pair v w)) ∈ yr_D L a i s b c o e u z r)" (by congr))
				(g #"x ∈ yr_D L a i s b c o e u z r → x = pair q (pair y (pair v w)) → pr q (pr (yb_types y) t) ∈ P → yi_body P L (yr_I L J) yg_all y t v w" (by taut n f sub refl more c1))
				(g1 #"(∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r x ∈ yr_D L a i s b c o e u z r) → x = pair q (pair y (pair v w)) → pr q (pr (yb_types y) t) ∈ P → yi_body P L (yr_I L J) yg_all y t v w"
					(!! eex a (!! eex i (!! eex s (!! eex b (!! eex c (!! eex o (!! eex e (!! eex u (!! eex z (!! eex r g)))))))))))
				(c2 #"x = pair q (pair y (pair v w)) → (x ∈ yr_W L ↔ pair q (pair y (pair v w)) ∈ yr_W L)" (by congr))
				(h #"x = pair q (pair y (pair v w)) → pr q (pr (yb_types y) t) ∈ P ∧ pair q (pair y (pair v w)) ∈ yr_W L → yi_body P L (yr_I L J) yg_all y t v w" (by taut m g1 c2))
				(j #"pr q (pr (yb_types y) t) ∈ P ∧ pair q (pair y (pair v w)) ∈ yr_W L → yi_body P L (yr_I L J) yg_all y t v w" (ax_mp ym_pair_set (!! eex x h)))
				(!! ax_gen q (!! ax_gen t (!! ax_gen y (!! ax_gen v (!! ax_gen w j)))))))
		(theorem F pub yr_keeps ((P L J class) (has #"blb_has P") (links #"yw_links P L ∧ yw_alone L")) #"yk_safe P L (yr_W L) (yr_I L J) yg_all"
			(proof (!! yr_keeps0 q t y v w x a i s b c o e u z r has links)))

		# `yr_W` is a part of `yr_I`
		(define F (add-decls F (states:joined-up 'yr_any (list states:run-binder) '() '(L A In Stop Blocks Count Opens Opens_end Out End Source B Z) "yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B Z" 'yr_done proved-groups)))
		(theorem F pub yr_D_in ((L J A In Stop Blocks Count Opens Opens_end Out End Source class) (x y set))
			#"pair x y ∈ yr_D L A In Stop Blocks Count Opens Opens_end Out End Source → pair x y ∈ yr_R L J A In Stop Blocks Count Opens Opens_end Out End Source"
			(proof
				(a #"pair x y ∈ yr_D L A In Stop Blocks Count Opens Opens_end Out End Source ↔ yr_done L A In Stop Blocks Count Opens Opens_end Out End Source x y" yr_D_is)
				(b #"yr_done L A In Stop Blocks Count Opens Opens_end Out End Source x y → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source x y" yr_any_yr_done)
				(c #"pair x y ∈ yr_R L J A In Stop Blocks Count Opens Opens_end Out End Source ↔ yr_any L A In Stop Blocks Count Opens Opens_end Out End Source x y ∨ pair x y ∈ J" yr_R_is)
				(by taut a b c)))
		(theorem F yr_W_in0 ((L J class) (x y set) (bound p a i s b c o e u z r q set)) #"pair x y ∈ yr_W L → pair x y ∈ yr_I L J"
			(proof
				(m #"p ∈ yr_W L ↔ ∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r p ∈ yr_D L a i s b c o e u z r" (!! yr_W_is a i s b c o e u z r))
				(n #"pair x y ∈ yr_D L a i s b c o e u z r → pair x y ∈ yr_R L J a i s b c o e u z r" yr_D_in)
				(sub #"yr_R L J a i s b c o e u z r ⊆ yr_I L J" (!! yr_R_sub0 a i s b c o e u z r q))
				(f #"yr_R L J a i s b c o e u z r ⊆ yr_I L J → pair x y ∈ yr_R L J a i s b c o e u z r → pair x y ∈ yr_I L J" sub_mem)
				(c1 #"p = pair x y → (p ∈ yr_D L a i s b c o e u z r ↔ pair x y ∈ yr_D L a i s b c o e u z r)" (by congr))
				(g #"p ∈ yr_D L a i s b c o e u z r → p = pair x y → pair x y ∈ yr_I L J" (by taut n sub f c1))
				(g1 #"(∃ a ∃ i ∃ s ∃ b ∃ c ∃ o ∃ e ∃ u ∃ z ∃ r p ∈ yr_D L a i s b c o e u z r) → p = pair x y → pair x y ∈ yr_I L J"
					(!! eex a (!! eex i (!! eex s (!! eex b (!! eex c (!! eex o (!! eex e (!! eex u (!! eex z (!! eex r g)))))))))))
				(c2 #"p = pair x y → (p ∈ yr_W L ↔ pair x y ∈ yr_W L)" (by congr))
				(h #"p = pair x y → pair x y ∈ yr_W L → pair x y ∈ yr_I L J" (by taut m g1 c2))
				(ax_mp ym_pair_set (!! eex p h))))
		(theorem F pub yr_W_in ((L J class) (x y set)) #"pair x y ∈ yr_W L → pair x y ∈ yr_I L J" (proof (!! yr_W_in0 p a i s b c o e u z r q)))
		# the 1st block of the loop is one of them
		(define next (find (λ (b) (eq? (states:name-of b) 'next)) proved))
		(define F
			(add-decls F
				(list (states:theorem 'yr_set_next 'local '() "is_set bln_next" (list ':steps (list 'n "is_set bln_next" (list 'ax_mp (bkM-nat (states:number-of-block 'next)) 'yn_number)) 'n))
					(states:placed 'yr_done proved-groups next))))
		(theorem F pub yr_next_run ((P L M H A In Stop Blocks Count Opens Opens_end Out End Source class) (has #"blb_has P") (m #"is_set M") (h #"is_set H"))
			#"yi_memory M ∧ (yv_state M A In Stop Blocks Count Opens Opens_end Out End Source ∧ yb_bits u40 A) → pr bln_next (pr (yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz))) blb_next) ∈ P ∧ pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) (pair M H)) ∈ yr_D L A In Stop Blocks Count Opens Opens_end Out End Source"
			(proof
				(t0 #"yb_bits u40 A → yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) = sxd_from1 (sxd_cons (yb_bv u40) mz)" (yg_types_from1 (yg_types_cons ym_pair_set (Lsyl yn_number (yz_nat Lid)) (La1i yg_types_none))))
				(b0 #"blb_has P → pr bln_next (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) blb_next) ∈ P" blb_at_next)
				(c0 #"yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) = sxd_from1 (sxd_cons (yb_bv u40) mz) → (pr bln_next (pr (yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz))) blb_next) ∈ P ↔ pr bln_next (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) blb_next) ∈ P)" (by congr))
				(i0 #"yi_memory M ∧ (yv_state M A In Stop Blocks Count Opens Opens_end Out End Source ∧ yb_bits u40 A) → yr_is_next L A In Stop Blocks Count Opens Opens_end Out End Source bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) (pair M H))" (!! yr_to_next vm vh m h Lid))
				(d0 #"yr_is_next L A In Stop Blocks Count Opens Opens_end Out End Source bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) (pair M H)) → yr_done L A In Stop Blocks Count Opens Opens_end Out End Source bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) (pair M H))" yr_done_next)
				(w0 #"pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) (pair M H)) ∈ yr_D L A In Stop Blocks Count Opens Opens_end Out End Source ↔ yr_done L A In Stop Blocks Count Opens Opens_end Out End Source bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz)) (pair M H))" (yr_D_at yr_set_next ym_pair_set))
				(by taut has t0 b0 c0 i0 d0 w0)))
		(theorem F pub yr_next ((P L M H class) (a i s b c o e u z r set) (has #"blb_has P") (m #"is_set M") (h #"is_set H"))
			#"yi_memory M ∧ (yv_state M a i s b c o e u z r ∧ yb_bits u40 a) → pr bln_next (pr (yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz))) blb_next) ∈ P ∧ pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) ∈ yr_W L"
			(proof
				(n #"yi_memory M ∧ (yv_state M a i s b c o e u z r ∧ yb_bits u40 a) → pr bln_next (pr (yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz))) blb_next) ∈ P ∧ pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) ∈ yr_D L a i s b c o e u z r" (yr_next_run has m h))
				(f #"pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) ∈ yr_D L a i s b c o e u z r → pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) ∈ yr_W L" (!! yr_D_sub1 d f1 g h1 j k l m1 n1 p y))
				(by taut n f)))
		(define mm0
			(decls-text F '("../../../model/yair/raw/compose.mm0" "members.mm0" "safe-next.mm0" "safe-places.mm0" "safe-numbers.mm0" "safe-control.mm0")
				"Written by `../tests/safe.sh`: from `yr_D`, the states of `yr_R` at the blocks with a proof, the compiler goes to states of `yr_R` alone, and so from `yr_W` to `yr_I` alone, on any run. README.md has the blocks without one"))
))
