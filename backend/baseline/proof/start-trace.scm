# From `compile` to the first `next` the compiler does nothing that is seen outside, but for the text of a refusal: `ys_trace_safe`
(define-library (backend baseline proof start-trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend baseline proof states) name-of number-of-block)
		(rename (only (backend baseline proof states) theorem name-with) (theorem named))
		(only (backend baseline proof closed) goes-theorems joined-goes keeps-theorem state-class end-parts set-proof set-of-block set-of-list picked run-text)
		(only (backend baseline proof start-shape) start-base)
		(only (backend baseline proof formulas) add-decls decls-text run-names)
		(prefix (only (backend baseline proof start-keeps) F begun groups safe) keeps:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-trace"))
		(import-unit F keeps:F)
		(define str string-append)

		# T is the trace at `compile`
		(def F ys_loud ((B class)) wff #"B = bln_refused ∨ (B = bln_digits ∨ B = bln_refused_18)")
		(define loud '(refused digits refused_18))
		(define F (add-decls F (state-class 'ys_traced '(T) (λ (b _ m h) (str "(ys_loud " b " ∨ " h " = T)")))))
		(theorem F ys_traced_same ((B C X Y M N H K T class)) #"B = C ∧ (X = Y ∧ (M = N ∧ H = K)) → (ys_loud B ∨ H = T ↔ ys_loud C ∨ K = T)" (proof (by congr)))
		(theorem F ys_calm ((Q wff) (B C H T class) (c #"¬ ys_loud B") (h #"Q → ys_loud B ∨ H = T")) #"Q → ys_loud C ∨ H = T" (proof (by taut c h)))
		(define (bln b) (str "bln_" (symbol->string b)))
		(define bases (fold (λ (r b) (let ((base (start-base (name-of b)))) (if (or (memq base r) (memq base loud)) r (cons base r)))) '(next) keeps:begun))
		(define F
			(add-decls F
				(append
					(map (λ (b) (named (name-with "ys_loud_" b) 'local '() (str "ys_loud " (bln b)) (list ':steps (list 'e (str (bln b) " = " (bln b)) 'mEqId) (list 'by 'taut 'e (list 'ys_loud (list (name-with "bln_" b))))))) loud)
					(map
						(λ (b)
							(named (name-with "ys_calm_" b) 'local '() (str "¬ ys_loud " (bln b))
								(cons ':steps
									(append (map (λ (l) (list (name-with "n_" l) (str "¬ " (bln b) " = " (bln l)) (bkM-ne (number-of-block b) (number-of-block l)))) loud)
										(list (append '(by taut) (append (map (λ (l) (name-with "n_" l)) loud) (list (list 'ys_loud (list (name-with "bln_" b)))))))))))
						bases))))
		(define (premise _ b args mem trace) (list 'or (list 'ys_loud b) (list 'wceq trace 'T)))
		(define (trace-end x name)
			(define e (end-parts x))
			(define said (premise #false (list (name-with "bln_" (start-base name))) #false #false '(cv vh)))
			(list 'ys_traced_in (set-of-block (vector-ref e 1)) (set-of-list (vector-ref e 2)) (set-proof (vector-ref e 3)) (set-proof (vector-ref e 4))
				(if (memq (vector-ref e 1) loud) (list 'orld (list 'La1i (name-with "ys_loud_" (vector-ref e 1))))
					(list 'ys_calm (name-with "ys_calm_" (start-base name)) (picked (vector-ref e 0) (λ (t) (equal? t said)))))))
		(define kind
			(vector "yt" '(T) '(ys_traced T) premise (λ (h name from) #false) trace-end '(ys_traced_same)
				'(ys_refused) 'ys_does (λ (status) (if (= status 1) 'ys_refused_in (error "start-trace: an exit with code " status))) #true))
		(define F (add-decls F (foldr (λ (b r) (append (goes-theorems kind (get keeps:safe (name-with "yv_" (name-of b)) #false) b) r)) '() keeps:begun)))
		(define F (add-decls F (joined-goes kind 'ys_done keeps:groups)))
		(define F (add-decls F (keeps-theorem 'ys_trace_run kind 'ys_D 'ys_done '(("(ys_traced T)" ys_traced_on "(ys_loud q ∨ w = T)")) '())))

		# --With `ys_keeps_run`
		(theorem F ys_sub_both ((D N C class) (bound x set)) #"inter_class (union_class D N) C ⊆ union_class (inter_class D C) (inter_class N C)"
			(proof
				(a #"x ∈ inter_class (union_class D N) C ↔ x ∈ union_class D N ∧ x ∈ C" in_inter)
				(b #"x ∈ union_class D N ↔ x ∈ D ∨ x ∈ N" in_union)
				(c #"x ∈ union_class (inter_class D C) (inter_class N C) ↔ x ∈ inter_class D C ∨ x ∈ inter_class N C" in_union)
				(d #"x ∈ inter_class D C ↔ x ∈ D ∧ x ∈ C" in_inter) (e #"x ∈ inter_class N C ↔ x ∈ N ∧ x ∈ C" in_inter)
				(k #"x ∈ inter_class (union_class D N) C → x ∈ union_class (inter_class D C) (inter_class N C)" (by taut a b c d e))
				(!! ax_gen x k)))
		(theorem F ys_sub_first ((A B class) (bound x set)) #"inter_class A B ⊆ A"
			(proof (a #"x ∈ inter_class A B ↔ x ∈ A ∧ x ∈ B" in_inter) (k #"x ∈ inter_class A B → x ∈ A" (by taut a)) (!! ax_gen x k)))
		(theorem F ys_safe_in ((P L D N C E class) (bound x set) (a #"yk_safe P L D (union_class D N) E") (b #"yk_safe P L (inter_class D C) C E"))
			#"yk_safe P L (inter_class D C) (union_class (inter_class D C) (inter_class N C)) E"
			(proof
				(s #"inter_class D C ⊆ D" (!! ys_sub_first x))
				(a1 #"yk_safe P L (inter_class D C) (union_class D N) E" (ax_mp a (ax_mp (iani s (iani sub_refl sub_refl)) yk_safe_more)))
				(b1 #"yk_part P L (inter_class D C) C E" (ax_mp b yk_safe_part))
				(c #"yk_safe P L (inter_class D C) (inter_class (union_class D N) C) (inter_class E E)" (ax_mp (iani a1 b1) yk_safe_both))
				(t #"inter_class (union_class D N) C ⊆ union_class (inter_class D C) (inter_class N C)" (!! ys_sub_both x))
				(e #"inter_class E E ⊆ E" (!! ys_sub_first x))
				(ax_mp c (ax_mp (iani sub_refl (iani t e)) yk_safe_more))))
		(define D (str "(inter_class (ys_D" run-text ") (ys_traced T))"))
		(define N (str "(inter_class (ys_N" run-text ") (ys_traced T))"))
		(define binders (list (append '(P L T) (append run-names '(class))) '(has "blb_has P") '(links "yw_links P L ∧ yw_alone L")))
		(define F
			(add-decls F
				(list
					(named 'ys_trace_safe 'pub binders (str "yk_safe P L " D " (union_class " D " " N ") ys_refused")
						'(:steps (!! ys_safe_in x (ys_keeps_run has links) (ys_trace_run has links)))))))
		(define mm0
			(decls-text F '("start-keeps.mm0")
				"Written by `../tests/safe.sh`: the trace `T` at `compile` is that at the first `next` too. Only the blocks of a refusal add to it"))
))
