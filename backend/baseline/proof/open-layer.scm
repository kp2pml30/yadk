# What the loop takes from layer 1: a class of states that has `lc_layer`, that the program keeps from its states in `ob_K`, and that the program is safe once the loop is in `ob_to`
(define-library (backend baseline proof open-layer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof formulas) run-names)
		(only (backend baseline proof closed) set-of-block)
		(only (backend baseline proof regs-adds) rule stated-as)
		(prefix (only (backend baseline proof open-all) F) backend/baseline/proof/open-all:)
		(prefix (only (backend baseline proof loop-known) F) backend/baseline/proof/loop-known:)
		(prefix (only (backend baseline proof open-to) F) backend/baseline/proof/open-to:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/open-layer"))
		(import-unit F backend/baseline/proof/open-all:F)
		(import-unit F backend/baseline/proof/loop-known:F)
		(import-unit F backend/baseline/proof/open-to:F)
		(define cat string-append)
		(define (both a b) (cat "(inter_class " a " " b ")"))
		(define (sub a b) (cat a " ⊆ " b))
		(define (use-sub x a b) (cat (sub a b) " → " x " ∈ " a " → " x " ∈ " b))

		# --The blocks without a walk, with any state
		(def F pub ob_rest ((dummy q z set)) class "relationClass q z (lc_left q)")
		(rule F ob_rest_is0 ((x y set) (bound c d set)) "pair x y ∈ ob_rest ↔ lc_left x"
			'(:steps (r "c = x ∧ d = y → (lc_left c ↔ lc_left x)" (by congr)) (k "pair x y ∈ relationClass c d (lc_left c) ↔ lc_left x" (!! ym_rel_class c d r)) k))
		(rule F ob_rest_is ((x y set)) "pair x y ∈ ob_rest ↔ lc_left x" '(!! ob_rest_is0 c d))
		(rule F ob_rest_in ((B class) (y set) (b "is_set B") (l "lc_left B")) "pair B y ∈ ob_rest"
			'(:steps
				(a "pair x y ∈ ob_rest ↔ lc_left x" ob_rest_is) (c "x = B → (lc_left x ↔ lc_left B)" (by congr)) (d "x = B → (pair x y ∈ ob_rest ↔ pair B y ∈ ob_rest)" (by congr))
				(k "x = B → pair B y ∈ ob_rest" (by taut a c d l)) (ax_mp b (!! yi_val0 x k))))
		(define (rest-at step name)
			(define n (cat "bln_" (symbol->string name)))
			`((,(string->symbol (cat "e" step)) ,(cat n " = " n) mEqId) (,(string->symbol (cat "l" step)) ,(cat "lc_left " n) (by taut (lc_left ,(string->symbol n)) ,(string->symbol (cat "e" step))))
				(,(string->symbol (cat "r" step)) ,(cat "pair " n " y ∈ ob_rest") (ob_rest_in ,(set-of-block name) ,(string->symbol (cat "l" step))))))
		(rule F ob_rest_rest0 ((bound y set)) "yj_rest ob_rest"
			`(:steps
				,@(rest-at "1" 'sink_float_1) ,@(rest-at "2" 'sink_float_2) ,@(rest-at "3" 'sink_float_compare) ,@(rest-at "4" 'sink_float_to) ,@(rest-at "5" 'sink_image)
				(a "pair bln_sink_float_1 y ∈ ob_rest ∧ pair bln_sink_float_2 y ∈ ob_rest ∧ pair bln_sink_float_compare y ∈ ob_rest ∧ pair bln_sink_float_to y ∈ ob_rest ∧ pair bln_sink_image y ∈ ob_rest" (by taut r1 r2 r3 r4 r5))
				(!! ax_gen y a)))
		(rule F ob_rest_rest () "yj_rest ob_rest" '(!! ob_rest_rest0 y))
		(rule F ob_rest_beyond0 ((bound q z set)) "ob_only_beyond ob_rest"
			'(:steps (a "pair q z ∈ ob_rest ↔ lc_left q" ob_rest_is) (b "pair q z ∈ ob_rest → ob_beyond q" (by taut a (lc_left q) (ob_beyond q))) (!! ax_gen q (!! ax_gen z b))))
		(rule F ob_rest_beyond () "ob_only_beyond ob_rest" '(!! ob_rest_beyond0 q z))

		# --The states of layer 1
		(define run (foldr (λ (x r) (cat " " (symbol->string x) r)) "" run-names))
		(define J1 "(yj_J1 A Source)")
		(define J2 "(yj_J2 A Count Opens Opens_end Out End)")
		(define R (cat "(yr_R L ob_rest" run ")"))
		(define to (both (both R J1) J2))
		(define S (cat "(ob_states L" run ")"))
		(define K "(ob_K A Out End)")
		(define classes (append run-names '(class)))
		(def F pub ob_states ((L A In Stop Blocks Count Opens Opens_end Out End Source class)) class to)
		(define layer (cat "lc_layer " S " L" run))
		(rule F ob_states_any (,(cons 'L classes) (x y set)) (cat "pair x y ∈ " to " → yr_any L" run " x y ∨ lc_left x")
			`(:steps
				(a ,(cat "pair x y ∈ " to " → pair x y ∈ " (both R J1) " ∧ pair x y ∈ " J2) (yk_out_both ym_pair_set)) (b ,(cat "pair x y ∈ " (both R J1) " → pair x y ∈ " R " ∧ pair x y ∈ " J1) (yk_out_both ym_pair_set))
				(r ,(cat "pair x y ∈ " R " ↔ yr_any L" run " x y ∨ pair x y ∈ ob_rest") yr_R_is) (l "pair x y ∈ ob_rest ↔ lc_left x" ob_rest_is) (by taut a b r l)))
		(rule F ob_layer0 (,(cons 'L classes) (bound x y set)) (cat "lc_layer " to " L" run)
			`(:steps
				(a ,(sub to (both R J1)) inter_sub_left) (b ,(sub (both R J1) J1) inter_sub_right) (j1 ,(sub to J1) (ax_mp (iani a b) sub_trans)) (j2 ,(sub to J2) inter_sub_right)
				(p ,(cat "pair x y ∈ " to " → yr_any L" run " x y ∨ lc_left x") ob_states_any) (iani (iani j1 j2) (!! ax_gen x (!! ax_gen y p)))))
		(rule F pub ob_layer (,(cons 'L classes)) layer `(:steps (a ,(cat "lc_layer " to " L" run) (!! ob_layer0 x y)) a))

		# --The program
		(define has `((,(append '(P L) classes)) (has "blb_has P") (links "yw_links P L ∧ yw_alone L") (rows "yj_rows L Source A")))
		(define has-with (λ (more) (append `((,@(append '(P L) more classes))) (cdr has))))
		(define keeps (cat "yk_part P L " (both S K) " " S " yk_all"))
		(rule F pub ob_layer_keeps ,(has-with '()) keeps
			`(:steps
				(a ,(cat "yk_safe P L " (both to K) " " to " yg_all") (ob_safe has links rows ob_rest_rest ob_rest_beyond)) (b ,(cat "yk_part P L " (both to K) " " to " yg_all") (ax_mp a yk_safe_part))
				(w ,(sub (both to K) (both to K)) sub_refl) (i ,(sub to to) sub_refl) (e "yg_all ⊆ yk_all" yk_sub_all)
				(m ,(cat (sub (both to K) (both to K)) " ∧ (" (sub to to) " ∧ yg_all ⊆ yk_all) → yk_part P L " (both to K) " " to " yg_all → yk_part P L " (both to K) " " to " yk_all") yk_part_more)
				(c ,(cat "yk_part P L " (both to K) " " to " yk_all") (by taut b w i e m)) c))
		(define U (cat "(yk_until P L " K " X N)"))
		(define T (cat "(ob_to P L " S " " K " X N)"))
		(rule F ob_there ((S N K class) (here "N ⊆ K")) (sub (both "S" "N") "K")
			`(:steps (a ,(sub (both "S" "N") "N") inter_sub_right) (ax_mp (iani a here) sub_trans)))
		(rule F pub ob_compiler (,@(has-with '(N X)) (here ,(sub "N" K)) (part ,(cat "yk_part P L " (both S "N") " " T " X"))) (cat "yi_program P L " (both S U) " (inter_class yg_all X)")
			`(:steps
				(k ,keeps (ob_layer_keeps has links rows)) (t ,(sub (both S "N") K) (ob_there here))
				(p ,(cat keeps " ∧ " (sub (both S "N") K) " → yk_part P L " (both S "N") " " T " X → yk_part P L " (both S "N") " " U " X") ob_to_part)
				(q ,(cat "yk_part P L " (both S "N") " " U " X") (by taut k t p part)) (i ,(sub K K) sub_refl)
				(r ,(cat "yi_program P L " (both to U) " (inter_class yg_all X)") (ob_program has links rows ob_rest_rest ob_rest_beyond i here q)) r))))
