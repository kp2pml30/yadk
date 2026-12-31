# `yj_keeps_rows`: from the states of `yr_D`, `go` and `finish_34` that are in `yj_J1`, the compiler goes only to states of `yr_R` that are in `yj_J1` too
(define-library (backend baseline proof read-all)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof formulas) add-decls decls-text run-names)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(prefix (only (backend baseline proof whole) F) backend/baseline/proof/whole:)
		(prefix (only (backend baseline proof rowed) F) backend/baseline/proof/rowed:)
		(prefix (only (backend baseline proof read-blocks) F) backend/baseline/proof/read-blocks:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/read-all"))
		(import-unit F backend/baseline/proof/whole:F)
		(import-unit F backend/baseline/proof/rowed:F)
		(import-unit F backend/baseline/proof/read-blocks:F)
		(define str string-append)
		(theorem F yk_safe_sum ((P L W V K J E class) (a #"yk_safe P L (inter_class W K) J E") (b #"yk_safe P L (inter_class V K) J E")) #"yk_safe P L (inter_class (union_class W V) K) J E"
			(proof
				(i #"x ∈ inter_class (union_class W V) K ↔ x ∈ union_class W V ∧ x ∈ K" in_inter)
				(u #"x ∈ union_class W V ↔ x ∈ W ∨ x ∈ V" in_union)
				(w #"x ∈ inter_class W K ↔ x ∈ W ∧ x ∈ K" in_inter)
				(v #"x ∈ inter_class V K ↔ x ∈ V ∧ x ∈ K" in_inter)
				(s #"x ∈ union_class (inter_class W K) (inter_class V K) ↔ x ∈ inter_class W K ∨ x ∈ inter_class V K" in_union)
				(m #"x ∈ inter_class (union_class W V) K → x ∈ union_class (inter_class W K) (inter_class V K)" (by taut i u w v s))
				(l #"inter_class (union_class W V) K ⊆ union_class (inter_class W K) (inter_class V K)" (!! ax_gen x m))
				(t #"yk_safe P L (union_class (inter_class W K) (inter_class V K)) J E" (ax_mp (iani a b) yk_safe_union))
				(ax_mp t (ax_mp (iani l (iani sub_refl sub_refl)) yk_safe_more))))
		(theorem F yk_safe_with ((P L W I J class) (a #"yk_safe P L W I yg_all") (b #"yk_safe P L W J yg_all")) #"yk_safe P L W (inter_class I J) yg_all"
			(proof
				(p #"yk_part P L W J yg_all" (ax_mp b yk_safe_part))
				(t #"yk_safe P L W (inter_class I J) (inter_class yg_all yg_all)" (ax_mp (iani a p) yk_safe_both))
				(ax_mp t (ax_mp (iani sub_refl (iani sub_refl inter_sub_left)) yk_safe_more))))

		(define run-of (foldr (λ (x r) (str " " (symbol->string x) r)) "" run-names))
		(define D (str "(yr_D L" run-of ")"))
		(define E (str "(yr_E L" run-of ")"))
		(define R (str "(yr_R L J" run-of ")"))
		(define J1 "(yj_J1 A Source)")
		(define both (str "(inter_class " R " " J1 ")"))
		(define (safe-text from to) (str "yk_safe P L (inter_class " from " " J1 ") " to " yg_all"))
		(define run (append run-names '(class)))
		(define has '((has "blb_has P") (links "yw_links P L ∧ yw_alone L")))
		(define F
			(add-decls F
				(list
					(named 'yj_part 'pub (cons (append '(P L) run) has) (str "yk_part P L (inter_class " D " " J1 ") " J1 " yg_all") '(:steps (ax_mp (yj_keeps has links) yk_safe_part)))
					(named 'yj_keeps_rows 'pub (cons (append '(P L J) run) (append has '((rows "yj_rows L Source A") (rest "yj_rest J")))) (safe-text (str "(union_class " D " " E ")") both)
						(list ':steps
							(list 'a (str "yk_safe P L " D " " R " yg_all") '(yr_keeps_run has links))
							(list 'b (safe-text D R) '(ax_mp a (ax_mp (iani inter_sub_left (iani sub_refl sub_refl)) yk_safe_more)))
							(list 'c (safe-text D both) '(yk_safe_with b (yj_keeps has links)))
							(list 'd (safe-text E both) '(yk_safe_with (yr_keeps_rowed has links rows rest) (yj_keeps_rowed has links rows)))
							'(yk_safe_sum c d))))))
		(define mm0 (decls-text F '("whole.mm0" "rowed.mm0" "read-blocks.mm0") "Written by `../tests/safe.sh`: from the states of `yr_D`, `go` and `finish_34` that are in `yj_J1`, the compiler goes only to such states of `yr_R`"))
))
