# The state of `ys_first` in which the compiler comes to `next` is 1 from which `yh_keeps_all` goes on: `ys_ready_goes`
(define-library (backend baseline proof start-whole)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof formulas) add-decls decls-text)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(prefix (only (backend baseline proof whole) F) backend/baseline/proof/whole:)
		(only (backend baseline proof start-way) run arguments with-run ready)
		(prefix (only (backend baseline proof start-way) F) backend/baseline/proof/start-way:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-whole"))
		(import-unit F backend/baseline/proof/whole:F)
		(import-unit F backend/baseline/proof/start-way:F)
		(define str string-append)
		(define full (str run " Source"))
		(theorem F ys_in_both0 ((Q wff) (X A B class) (bound q set) (x #"is_set X") (a #"Q → X ∈ A") (b #"Q → X ∈ B")) #"Q → X ∈ inter_class A B"
			(proof
				(m #"q ∈ inter_class A B ↔ q ∈ A ∧ q ∈ B" in_inter)
				(c #"q = X → (q ∈ inter_class A B ↔ X ∈ inter_class A B)" (by congr)) (d #"q = X → (q ∈ A ↔ X ∈ A)" (by congr)) (e #"q = X → (q ∈ B ↔ X ∈ B)" (by congr))
				(k #"q = X → Q → X ∈ inter_class A B" (by taut m c d e a b))
				(ax_mp x (!! yi_val0 q k))))
		(theorem F ys_in_both ((Q wff) (X A B class) (x #"is_set X") (a #"Q → X ∈ A") (b #"Q → X ∈ B")) #"Q → X ∈ inter_class A B" (proof (!! ys_in_both0 q x a b)))
		(define F
			(add-decls F
				(list
					# the M at that `next` is the Source of the loop
					(named 'ys_ready_goes 'pub (list (append '(P L M H) with-run) '(has "blb_has P") '(sm "is_set M") '(sh "is_set H"))
						(str "ys_ready L M " full " → pr bln_next (pr (yb_types " arguments ") blb_next) ∈ P ∧ pair bln_next (pair " arguments " (pair M H)) ∈ inter_class (yr_D L " run " M) (inter_class (yj_J1 A M) (yj_J2 A Count Opens Opens_end Out End))")
						(list ':steps
							(list 'g (str "ys_ready L M " full " → " ready) 'Lid)
							(list 'n (str "ys_ready L M " full " → pr bln_next (pr (yb_types " arguments ") blb_next) ∈ P ∧ pair bln_next (pair " arguments " (pair M H)) ∈ yr_D L " run " M")
								'(Lsyl (yr_next_run has sm sh) (Lsyl anl g)))
							(list 'j1 (str "ys_ready L M " full " → pair bln_next (pair " arguments " (pair M H)) ∈ yj_J1 A M") '(ys_J1_at sm sh (Lsyl (Lsyl anr (Lsyl anr (Lsyl anr anr))) g)))
							(list 'j2 (str "ys_ready L M " full " → pair bln_next (pair " arguments " (pair M H)) ∈ yj_J2 A Count Opens Opens_end Out End") '(ys_J2_at sm sh (Lsyl (Lsyl anl (Lsyl anr (Lsyl anr anr))) g)))
							'(iand (Lsyl anl n) (ys_in_both ym_pair_set (Lsyl anr n) (ys_in_both ym_pair_set j1 j2))))))))
		(define mm0
			(decls-text F '("whole.mm0" "start-way.mm0") "Written by `../tests/safe.sh`: the loop goes on from the first `next`"))
))
