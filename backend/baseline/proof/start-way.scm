# From `compile` with an input of rank 0 that becomes an ELF the compiler comes to `next` in a state of `ys_first`, or it exits with code 1: `ys_to_next`
(define-library (backend baseline proof start-way)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof formulas) arena-size run-names add-decls decls-text)
		(only (backend baseline proof closed) class-of-tree)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(prefix (only (backend baseline proof start-arena) F) backend/baseline/proof/start-arena:)
		(prefix (only (backend baseline proof start-next) F) backend/baseline/proof/start-next:)
		(prefix (only (backend baseline proof start-entry) F) backend/baseline/proof/start-entry:))
	(export F mm0 run arguments with-run ready run-of-given)
	(begin
		(define F (unit "backend/baseline/proof/start-way"))
		(import-unit F backend/baseline/proof/start-arena:F)
		(import-unit F backend/baseline/proof/start-next:F)
		(import-unit F backend/baseline/proof/start-entry:F)
		(define str string-append)
		(define size (str "(" (term->text (num arena-size)) ")"))
		(define run "A In Stop Blocks Count Opens Opens_end Out End")
		(define full (str run " Source"))
		(define arguments "(sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz))")
		(define with-run (append run-names '(class)))
		# the run for these arguments of `compile`
		(define (run-of-given M A In N Room)
			(str A " " In " (pAdd " In " " N ") (pAdd " A " blc_size_arena) (ys_count " M " " In " " N ") (ys_opens " A " " N ") (ys_opens_end " A " " N ") (ys_out " A " " N ") (pAdd " A " " Room ") " M))
		(define from-given (run-of-given "M" "A" "In" "N" "Room"))
		(define found (str "yi_memory M ∧ (ys_state M " full " ∧ (yv_at_start_next L M " full " ∧ yb_bits u40 A))"))
		# where Source is the memory that `compile` was started with, and M the one at the first `next`
		(define ready
			(str "(yi_memory M ∧ (yv_state M " run " M ∧ yb_bits u40 A)) ∧ (((yv_alike Source M In Stop ∧ yj_rows L M A) ∧ (ys_arena M A ∧ ya_area M A blc_size_arena)) ∧ "
				"((ys_header M Out ∧ yw_get M (pAdd A blf_pos) = pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ (yj_all M A Count Opens Opens_end Out End ∧ yv_op (yw_get M (pAdd A (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))))"))
		(define F
			(add-decls F
				(list
					(named 'ys_next_area 'local
						(list '(Q wff) (append '(L M) with-run) '(m "Q → yi_memory M") '(p1 "Q → yb_bits u40 A") (list 's (str "Q → ys_state M " full)) (list 'f (str "Q → yv_at_start_next L M " full)))
						"Q → ya_area M A blc_size_arena"
						(list ':steps
							(list 'u (str "ys_state M " full " → yv_piece M A (pAdd A " size ")") '(Lsyl anl anl))
							(list 'l "pNat A → ¬ paLT A A" '(by lia))
							(list 'e (str "pNat A → ¬ paLT (pAdd A " size ") (pAdd A " size ")") '(by lia))
							'(q "Q → pNat A" (anld (ys_next_places m p1 s f)))
							(list 'r (str "Q → ya_area M A " size) (list 'yv_piece_in (bkM-nat arena-size) '(Lsyl u s) 'q '(Lsyl l q) '(Lsyl e q)))
							'r))
					(list 'def 'ys_ready 'pub (def-text 'ys_ready (list (append '(L M) with-run)) 'wff ready) #false)
					(list 'def 'ys_is_first 'pub
						(def-text 'ys_is_first (list (append '(L) (append run-names '(B Z class))) '(dummy m h set)) 'wff
							(str "B = bln_next ∧ ∃ m ∃ h (Z = pair " arguments " (pair m h) ∧ ys_ready L m " full ")")) #false)
					(named 'ys_ready_is 'local (list (append '(L M) with-run)) (str found " → ys_ready L M " full)
						(list ':steps
							(list 'm (str found " → yi_memory M") 'anl)
							(list 's (str found " → ys_state M " full) 'anrl)
							(list 'f (str found " → yv_at_start_next L M " full) '(Lsyl anrl anr))
							(list 'p1 (str found " → yb_bits u40 A") '(Lsyl anr (Lsyl anr anr)))
							'(iand (iand m (iand (ys_next_state m p1 s f) p1))
								(iand (iand (iand (ys_next_input m p1 s f) (ys_next_rows m p1 s f)) (iand (iand (ys_next_order m p1 s f) (anrd (ys_next_places m p1 s f))) (ys_next_area m p1 s f)))
									(iand (iand (ys_next_header m p1 s f) (ys_next_pos m p1 s f)) (iand (ys_next_log m p1 s f) (ys_next_op m p1 s f))))))))))
		(define F (add-decls F (class-of-tree 'ys_first 'ys_is_first)))
		(theorem F ys_pairs_in ((A B class) (bound x y s set) (p "yi_pairs A") (h #"pair x y ∈ A → pair x y ∈ B")) #"A ⊆ B"
			(proof
				(a #"yi_pairs A → s ∈ A → ∃ x ∃ y s = pair x y" (by inst (yi_pairs A) s))
				(c1 #"s = pair x y → (s ∈ A ↔ pair x y ∈ A)" (by congr)) (c2 #"s = pair x y → (s ∈ B ↔ pair x y ∈ B)" (by congr))
				(k #"s = pair x y → s ∈ A → s ∈ B" (by taut c1 c2 h))
				(e #"(∃ x ∃ y s = pair x y) → s ∈ A → s ∈ B" (!! eex x (!! eex y k)))
				(i #"s ∈ A → s ∈ B" (by taut a p e))
				(!! ax_gen s i)))
		(theorem F ys_sub_at0 ((X A B class) (bound q set) (x #"is_set X") (h #"A ⊆ B")) #"X ∈ A → X ∈ B"
			(proof
				(i #"q ∈ A → q ∈ B" (ax_mp h sub_mem))
				(a #"q = X → (q ∈ A ↔ X ∈ A)" (by congr)) (b #"q = X → (q ∈ B ↔ X ∈ B)" (by congr))
				(k #"q = X → X ∈ A → X ∈ B" (by taut i a b))
				(ax_mp x (!! yi_val0 q k))))
		(theorem F ys_sub_at ((X A B class) (x #"is_set X") (h #"A ⊆ B")) #"X ∈ A → X ∈ B" (proof (!! ys_sub_at0 q x h)))
		(define start "pair bln_compile (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) (sxd_cons (pr (yb_bv u40) In) (sxd_cons (pr (yb_bv u40) N) (sxd_cons (pr (yb_bv u40) Room) mz))))) (pair M H))")
		(define region (str "(union_class (ys_D L " from-given ") (ys_N L " from-given "))"))
		(define until (str "yk_until P L " region " ys_refused (ys_first L " from-given ")"))
		(define F
			(add-decls F
				(list
					(named 'ys_first_from 'local (list (append '(L) with-run) '(bound x y s m h c d set)) (str "ys_N L " full " ⊆ ys_first L " full)
						(list ':steps
							(list 'a (str "pair x y ∈ ys_N L " full " ↔ yr_is_start_next L " full " x y") 'ys_N_is)
							(list 'b (str "pair x y ∈ ys_first L " full " ↔ ys_is_first L " full " x y") 'ys_first_is)
							(list 'r (str "yr_ok_start_next L m " full " → ys_ready L m " full) 'ys_ready_is)
							(list 'k (str "y = pair " arguments " (pair m h) ∧ yr_ok_start_next L m " full " → y = pair " arguments " (pair m h) ∧ ys_ready L m " full) '(by taut r))
							(list 'e (str "(∃ m ∃ h (y = pair " arguments " (pair m h) ∧ yr_ok_start_next L m " full ")) → ∃ m ∃ h (y = pair " arguments " (pair m h) ∧ ys_ready L m " full ")")
								'(!! eximi m (!! eximi h k)))
							(list 'u (str "yr_is_start_next L " full " x y ↔ x = bln_next ∧ ∃ m ∃ h (y = pair " arguments " (pair m h) ∧ yr_ok_start_next L m " full ")") 'Lbiid)
							(list 'v (str "ys_is_first L " full " x y ↔ x = bln_next ∧ ∃ m ∃ h (y = pair " arguments " (pair m h) ∧ ys_ready L m " full ")") 'Lbiid)
							(list 'i (str "pair x y ∈ ys_N L " full " → pair x y ∈ ys_first L " full) '(by taut a b u v e))
							(list 'p (str "yi_pairs (ys_N L " full ")") '(!! yi_rel_pairs c d))
							'(!! ys_pairs_in x y s p i)))
					(named 'ys_given_at 'local (list '(L M H A In N Room class) '(bound x1 x2 x3 set) '(sm "is_set M") '(sh "is_set H")) (str "ys_given M A In N Room → " start " ∈ " region)
						(list ':steps
							'(g "ys_given M A In N Room → ys_given M A In N Room" Lid)
							'(m0 "ys_given M A In N Room → yi_memory M" (Lsyl anl (Lsyl anl anl)))
							(list 'e (str "ys_given M A In N Room → ys_state M " from-given " ∧ yv_at_compile L M " from-given " A In N Room") '(!! ys_entry x1 x2 x3 g))
							'(b "ys_given M A In N Room → yb_bits u40 A ∧ (yb_bits u40 In ∧ (yb_bits u40 N ∧ yb_bits u40 Room))" (ys_given_bits g))
							'(ys_at_compile sm sh (iand m0 (iand (Lsyl anl e) (iand (Lsyl anr e) b))))))
					(named 'ys_to_next0 'local
						(list '(P L M H A In N Room class) '(bound x y s m h c d x1 x2 x3 set) '(has "blb_has P") '(links "yw_links P L ∧ yw_alone L") '(sm "is_set M") '(sh "is_set H"))
						(str "ys_given M A In N Room → " start " ∈ " until)
						(list ':steps
							(list 'i (str "ys_given M A In N Room → " start " ∈ " region) '(!! ys_given_at x1 x2 x3 sm sh))
							(list 'u (str region " ⊆ yk_until P L " region " ys_refused (ys_N L " from-given ")") '(ys_until has links))
							(list 'n (str "ys_N L " from-given " ⊆ ys_first L " from-given) '(!! ys_first_from x y s m h c d))
							(list 'v (str "yk_until P L " region " ys_refused (ys_N L " from-given ") ⊆ " until) '(ax_mp (iani (iani sub_refl sub_refl) n) yk_until_more))
							(list 'k1 (str start " ∈ " region " → " start " ∈ yk_until P L " region " ys_refused (ys_N L " from-given ")") '(ys_sub_at ym_pair_set u))
							(list 'k2 (str start " ∈ yk_until P L " region " ys_refused (ys_N L " from-given ") → " start " ∈ " until) '(ys_sub_at ym_pair_set v))
							'(Lsyl k2 (Lsyl k1 i))))
					(named 'ys_to_next 'pub
						(list '(P L M H A In N Room class) '(has "blb_has P") '(links "yw_links P L ∧ yw_alone L") '(sm "is_set M") '(sh "is_set H"))
						(str "ys_given M A In N Room → " start " ∈ " until)
						'(:steps (!! ys_to_next0 x y s m h c d x1 x2 x3 has links sm sh))))))
		(define mm0
			(decls-text F '("start-arena.mm0" "start-next.mm0" "start-entry.mm0") "Written by `../tests/safe.sh`: from `compile` for an input of rank 0 that becomes an ELF to the first `next` of the loop, or to the exit of `refused` with code 1"))
))
