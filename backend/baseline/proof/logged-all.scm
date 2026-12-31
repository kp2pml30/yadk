# `yh_keeps_all`: from the states of the 358 blocks in `yr_D`, `yr_E` and `yr_G` that are in `yj_J1` and `yj_J2`, the compiler goes only to such states of `yr_R`
(define-library (backend baseline proof logged-all)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof formulas) add-decls decls-text run-names)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(only (backend baseline proof read) in-J1)
		(only (backend baseline proof logged) in-J2)
		(prefix (only (backend baseline proof read-all) F) backend/baseline/proof/read-all:)
		(prefix (only (backend baseline proof logged-blocks) F) backend/baseline/proof/logged-blocks:)
		(prefix (only (backend baseline proof recorded) F) backend/baseline/proof/recorded:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/logged-all"))
		(import-unit F backend/baseline/proof/read-all:F)
		(import-unit F backend/baseline/proof/logged-blocks:F)
		(import-unit F backend/baseline/proof/recorded:F)
		(define str string-append)
		(theorem F yk_safe_fewer ((P L W V J E class) (a #"yk_safe P L W J E") (s #"V ⊆ W")) #"yk_safe P L V J E" (proof (ax_mp a (ax_mp (iani s (iani sub_refl sub_refl)) yk_safe_more))))
		(theorem F yk_first ((W I K class) (bound x set)) #"inter_class W (inter_class I K) ⊆ inter_class W I"
			(proof
				(a #"x ∈ inter_class W (inter_class I K) ↔ x ∈ W ∧ x ∈ inter_class I K" in_inter)
				(b #"x ∈ inter_class I K ↔ x ∈ I ∧ x ∈ K" in_inter)
				(c #"x ∈ inter_class W I ↔ x ∈ W ∧ x ∈ I" in_inter)
				(d #"x ∈ inter_class W (inter_class I K) → x ∈ inter_class W I" (by taut a b c))
				(!! ax_gen x d)))
		(theorem F yk_second ((W I K class) (bound x set)) #"inter_class W (inter_class I K) ⊆ inter_class W K"
			(proof
				(a #"x ∈ inter_class W (inter_class I K) ↔ x ∈ W ∧ x ∈ inter_class I K" in_inter)
				(b #"x ∈ inter_class I K ↔ x ∈ I ∧ x ∈ K" in_inter)
				(c #"x ∈ inter_class W K ↔ x ∈ W ∧ x ∈ K" in_inter)
				(d #"x ∈ inter_class W (inter_class I K) → x ∈ inter_class W K" (by taut a b c))
				(!! ax_gen x d)))

		(define run-of (foldr (λ (x r) (str " " (symbol->string x) r)) "" run-names))
		(define (of-run name) (str "(" name run-of ")"))
		(define J1 (car in-J1))
		(define J2 (car in-J2))
		(define both (str "(inter_class " J1 " " J2 ")"))
		(define R (of-run "yr_R L J"))
		(define some (str "(union_class " (of-run "yr_D L") " " (of-run "yr_E L") ")"))
		(define G (of-run "yr_G L"))
		(define to (str "(inter_class (inter_class " R " " J1 ") " J2 ")"))
		(define (safe-text from to) (str "yk_safe P L (inter_class " from " " both ") " to " yg_all"))
		(define F
			(add-decls F
				(list
					(named 'yh_keeps_all 'pub (cons (append '(P L J) (append run-names '(class))) '((has "blb_has P") (links "yw_links P L ∧ yw_alone L") (rows "yj_rows L Source A") (rest "yj_rest J")))
						(safe-text (str "(union_class " some " " G ")") to)
						(list ':steps
							(list 'a (safe-text some (str "(inter_class " R " " J1 ")")) '(yk_safe_fewer (yj_keeps_rows has links rows rest) (!! yk_first x)))
							(list 'b (safe-text (of-run "yr_D L") J2) '(yk_safe_fewer (yh_keeps has links) (!! yk_second x)))
							(list 'c (safe-text some J2) '(yk_safe_sum b (yh_keeps_rowed has links rows)))
							(list 'd (safe-text some to) '(yk_safe_with a c))
							(list 'e (safe-text G (str "(inter_class " R " " J1 ")")) '(yk_safe_with (yr_keeps_recorded has links rows rest) (yj_keeps_recorded has links rows)))
							(list 'f (safe-text G to) '(yk_safe_with e (yh_keeps_recorded has links rows)))
							'(yk_safe_sum d f))))))
		(define mm0
			(decls-text F '("read-all.mm0" "logged-blocks.mm0" "recorded.mm0")
				"Written by `../tests/safe.sh`: from the states of 358 blocks that are in `yj_J1` and `yj_J2`, the compiler goes only to such states of `yr_R`"))
))
