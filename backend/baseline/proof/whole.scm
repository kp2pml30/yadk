# From each state of `yr_W`, those of `yr_I` at the blocks that have a proof, the compiler goes only to states of `yr_I`: it isn't stuck there and does nothing undefined.
# `open` has the other blocks. They are in `yr_I` and not in `yr_W`, so nothing is said of them
(define-library (backend baseline proof whole)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof states) members name-of number-of-block theorem groups-of tree-of placed joined-up) states:)
		(only (backend baseline proof closed) goes-theorems)
		(only (backend baseline proof formulas) add-decls decls-text)
		(prefix (only (model yair raw compose) F) model/yair/raw/compose:)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (backend baseline proof safe-next) F) backend/baseline/proof/safe-next:)
		(prefix (only (backend baseline proof safe-places) F) backend/baseline/proof/safe-places:)
		(prefix (only (backend baseline proof safe-numbers) F) backend/baseline/proof/safe-numbers:)
		(prefix (only (backend baseline proof safe-control) F) backend/baseline/proof/safe-control:))
	(export F mm0 open)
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
		(define proved (filter safe-of states:members))
		(define open (map states:name-of (filter (λ (b) (not (safe-of b))) states:members)))
		(define groups (states:groups-of "yr_done_" proved))

		(define F (add-decls F (states:tree-of 'yr_done groups)))
		(def F yr_W ((L class) (dummy x y set)) class #"relationClass x y (yr_done L x y)")
		(def F yr_does ((P L J class) (q t y v w set)) wff #"yi_env P ∧ (yw_links P L ∧ yw_alone L) → pr q (pr (yb_types y) t) ∈ P → yi_body P L (yr_I L J) yg_all y t v w")
		(theorem F yr_done_same ((L B C Y Z class)) #"B = C ∧ Y = Z → (yr_done L B Y ↔ yr_done L C Z)" (proof (by congr)))
		(theorem F yr_W_is0 ((L class) (x y set) (bound c d set)) #"pair x y ∈ yr_W L ↔ yr_done L x y"
			(proof
				(r #"c = x ∧ d = y → (yr_done L c d ↔ yr_done L x y)" yr_done_same)
				(k #"pair x y ∈ relationClass c d (yr_done L c d) ↔ yr_done L x y" (!! ym_rel_class c d r))
				k))
		(theorem F yr_W_is ((L class) (x y set)) #"pair x y ∈ yr_W L ↔ yr_done L x y" (proof (!! yr_W_is0 c d)))
		(theorem F yr_W_at ((L B Z class) (b #"is_set B") (z #"is_set Z")) #"pair B Z ∈ yr_W L ↔ yr_done L B Z"
			(proof
				(a #"pair x y ∈ yr_W L ↔ yr_done L x y" yr_W_is)
				(c #"x = B ∧ y = Z → (yr_done L x y ↔ yr_done L B Z)" yr_done_same)
				(d #"x = B ∧ y = Z → (pair x y ∈ yr_W L ↔ pair B Z ∈ yr_W L)" (by congr))
				(k1 #"x = B → y = Z → (pair B Z ∈ yr_W L ↔ yr_done L B Z)" (by taut a c d))
				(k2 #"y = Z → (pair B Z ∈ yr_W L ↔ yr_done L B Z)" (ax_mp b (!! yi_val0 x k1)))
				(ax_mp z (!! yi_val0 y k2))))

		(define F (add-decls F (foldr (λ (b r) (append (goes-theorems (safe-of b) b) r)) '() proved)))
		(define F
			(add-decls F
				(states:joined-up 'yr_goes '((P L J class) (q t y v w set) (has "blb_has P")) '(has) '(L (cv q) (pair (cv y) (pair (cv v) (cv w)))) "yr_does P L J q t y v w" 'yr_done groups)))
		(theorem F yr_keeps0 ((P L J class) (bound q t y v w c k g set) (has #"blb_has P") (links #"yw_links P L ∧ yw_alone L")) #"yk_safe P L (yr_W L) (yr_I L J) yg_all"
			(proof
				(one #"yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ c ∀ k (pr c k ∈ P → ∃ g (yb_bits u40 g ∧ pr c g ∈ L))" Lid)
				(a #"yr_done L q (pair y (pair v w)) → yr_does P L J q t y v w" (yr_goes_yr_done has))
				(i #"pair q (pair y (pair v w)) ∈ yr_W L ↔ yr_done L q (pair y (pair v w))" (yr_W_at set_is_set ym_pair_set))
				(d #"yr_does P L J q t y v w → yi_env P ∧ (yw_links P L ∧ yw_alone L) → pr q (pr (yb_types y) t) ∈ P → yi_body P L (yr_I L J) yg_all y t v w" Lid)
				(b #"pr q (pr (yb_types y) t) ∈ P ∧ pair q (pair y (pair v w)) ∈ yr_W L → yi_body P L (yr_I L J) yg_all y t v w" (by taut a i d one links))
				(!! ax_gen q (!! ax_gen t (!! ax_gen y (!! ax_gen v (!! ax_gen w b)))))))
		(theorem F pub yr_keeps ((P L J class) (has #"blb_has P") (links #"yw_links P L ∧ yw_alone L")) #"yk_safe P L (yr_W L) (yr_I L J) yg_all"
			(proof (!! yr_keeps0 q t y v w c k g has links)))

		# `yr_W` is a part of `yr_I`
		(define F (add-decls F (states:joined-up 'yr_any '((L B Z class)) '() '(L B Z) "yr_any L B Z" 'yr_done groups)))
		(theorem F pub yr_W_in ((L J class) (x y set)) #"pair x y ∈ yr_W L → pair x y ∈ yr_I L J"
			(proof
				(a #"pair x y ∈ yr_W L ↔ yr_done L x y" yr_W_is)
				(b #"yr_done L x y → yr_any L x y" yr_any_yr_done)
				(c #"pair x y ∈ yr_I L J ↔ yr_any L x y ∨ pair x y ∈ J" yr_I_is)
				(by taut a b c)))
		# the 1st block of the loop is one of them
		(define next (find (λ (b) (eq? (states:name-of b) 'next)) proved))
		(define F
			(add-decls F
				(list (states:theorem 'yr_set_next 'local '() "is_set bln_next" (list ':steps (list 'n "is_set bln_next" (list 'ax_mp (bkM-nat (states:number-of-block 'next)) 'yn_number)) 'n))
					(states:placed 'yr_done groups next))))
		(theorem F pub yr_next ((P L M H class) (a i s b c o e u z r set) (has #"blb_has P") (m #"is_set M") (h #"is_set H"))
			#"yi_memory M ∧ (yv_state M a i s b c o e u z r ∧ yb_bits u40 a) → pr bln_next (pr (yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz))) blb_next) ∈ P ∧ pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) ∈ yr_W L"
			(proof
				(t0 #"yi_memory M → yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) = sxd_from1 (sxd_cons (yb_bv u40) mz)" (yg_types_from1 (yg_types_cons ym_pair_set (La1i set_is_set) (La1i yg_types_none))))
				(b0 #"blb_has P → pr bln_next (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) blb_next) ∈ P" blb_at_next)
				(c0 #"yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) = sxd_from1 (sxd_cons (yb_bv u40) mz) → (pr bln_next (pr (yb_types (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz))) blb_next) ∈ P ↔ pr bln_next (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) blb_next) ∈ P)" (by congr))
				(i0 #"yi_memory M ∧ (yv_state M a i s b c o e u z r ∧ yb_bits u40 a) → yr_is_next L bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H))" (!! yr_to_next vm vh va vi vs vb vc vo ve vu vz vr m h set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set set_is_set Lid))
				(d0 #"yr_is_next L bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) → yr_done L bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H))" yr_done_next)
				(w0 #"pair bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H)) ∈ yr_W L ↔ yr_done L bln_next (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) a) mz)) (pair M H))" (yr_W_at yr_set_next ym_pair_set))
				(by taut has t0 b0 c0 i0 d0 w0)))
		(define mm0
			(decls-text F '("../../../model/yair/raw/compose.mm0" "members.mm0" "safe-next.mm0" "safe-places.mm0" "safe-numbers.mm0" "safe-control.mm0")
				"Written by `../tests/safe.sh`: from `yr_W`, the states of `yr_I` at the blocks with a proof, the compiler goes to states of `yr_I` alone. README.md has the blocks without one"))
))
