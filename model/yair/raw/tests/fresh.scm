(define-library (model yair raw tests fresh)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model memory litmus graph) each-event ev lit ne related-proof)
		(prefix (only (model yair raw tests message) F) model/yair/raw/tests/message:)
		(only (model yair raw tests runs) labelled add-fits chain-cases))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tests/fresh"))
		(import-unit F model/yair/raw/tests/message:F)
		(def F pub raw_fresh_block () class #"raw_update_block u8 (yb_let u2 (linux_amd64_mmap u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz))")
		(def F pub raw_fresh_events () class
			#"put_node (put_node (put_node (put_node (put_node empty_class mz tid_init kind_write ym_space ord_rlx empty_class excl_no) u1 u1 kind_read ym_space ord_acq empty_class excl_yes) u2 u1 kind_write ym_space ord_rel (ym_window u1000 u1) excl_yes) u4 u1 kind_write (ym_octet u1000) ord_na mz excl_no) u8 u1 kind_read (ym_octet u1000) ord_na mz excl_no")
		(def F pub raw_fresh_po () class
			#"put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po (put_po raw_fresh_events mz u1) mz u2) mz u4) mz u8) u1 u2) u1 u4) u1 u8) u2 u4) u2 u8) u4 u8")
		(def F pub raw_fresh_graph () class
			#"put_addr (put_addr (put_rmw (put_mo (put_rf (put_rf raw_fresh_po mz u1) u4 u8) mz u2) u1 u2) u1 u4) u1 u8")
		(theorem F rf_space_no_octet ((A class)) #"¬ ym_space = ym_octet A"
			(proof
				(n #"¬ ym_octet A = ym_space" rg_octet_no_space)
				(c #"ym_space = ym_octet A → ym_octet A = ym_space" Teqcom)
				(by taut n c)))
		(theorem F rf_later ((p q r wff) (h #"p → r")) #"p → q → r" (proof (by taut h)))
		(theorem F rf_never ((p q wff) (h #"¬ p")) #"p → q" (proof (by taut h)))
		(theorem F rf_only ((a p q wff) (h #"a → ¬ p")) #"a → q → a ∧ ¬ p" (proof (by taut h)))
		(theorem F rf_other_place ((G A T K L O V X B T2 K2 L2 O2 V2 X2 class) (x y set) (q wff) (h1 #"le_event G A T K L O V X") (h2 #"le_event G B T2 K2 L2 O2 V2 X2") (n #"¬ L = L2"))
			#"x = A ∧ y = B → ex_loc G x = ex_loc G y → q"
			(proof (l #"y = B → x = A → ¬ ex_loc G x = ex_loc G y" (le_loc_ne h1 h2 n)) (by taut l)))
		# The graph, whose load of the call has the order LOADED
		(define (fresh-with loaded)
			`("raw_fresh_graph" "rfg"
				((0 0 w 1048576 4194304) (1 1 r 1048576 4194304 ,loaded x) (2 1 w 1048576 8388608 rel x) (4 1 w 2097152 0 na) (8 1 r 2097152 0 na))
				((0 1) (0 2) (0 4) (0 8) (1 2) (1 4) (1 8) (2 4) (2 8) (4 8))
				((0 1) (4 8))
				((0 2))
				((1 2))
				()
				((1 4) (1 8))
				()))
		(define fresh (fresh-with 'acq))
		# `litmus-graph` takes that each barrier synchronizes with each `acq` load, here with the one before it, which is a cycle. So `hb` comes
		# from the graph with a `rlx` load, and that no event synchronizes with another, `rfg_hb_sw`, is proved by hand
		(define (generated g)
			(let ((u (labelled F g
						'((1048576 "ym_space" . ym_pair_set) (2097152 "(ym_octet u1000)" . ym_pair_set)
							(4194304 "empty_class" . empty_is_set) (8388608 "(ym_window u1000 u1)" . ma_window_set))
						'((1048576 2097152 . rf_space_no_octet) (2097152 1048576 . rg_octet_no_space)))))
				(reverse (take (get u 'decls '()) (- (length (get u 'decls '())) (length (get F 'decls '())))))))
		(define (through name ds)
			(cond ((null? ds) (error "no declaration " name)) ((eq? (cadr (car ds)) name) (list (car ds))) (else (cons (car ds) (through name (cdr ds))))))
		(define (behind name ds) (drop ds (length (through name ds))))
		(define (add-decls u ds) (put u 'decls (append (reverse ds) (get u 'decls '()))))
		(define all-of (generated fresh))
		(define hb-of (through 'rfg_coherent (behind 'rfg_imm_wf (generated (fresh-with 'rlx)))))
		(define F (add-decls F (through 'rfg_imm_wf all-of)))
		(theorem F rf_from_write ((x y set)) #"related (ex_rf raw_fresh_graph) x y → ¬ x = u2"
			`(lg_all_eq rfg_f7 ,(chain-cases '((0 . 1) (4 . 8)) (λ (p) `(rr_last ,(ne fresh (car p) 2))))))
		(theorem F rf_from_place ((x y set)) #"related (ex_po raw_fresh_graph) x y → ex_loc raw_fresh_graph x = ex_loc raw_fresh_graph y → ¬ x = u2"
			`(lg_all_eq rfg_f6
				,(chain-cases '((0 . 1) (0 . 2) (0 . 4) (0 . 8) (1 . 2) (1 . 4) (1 . 8) (2 . 4) (2 . 8) (4 . 8))
					(λ (p)
						(if (= (car p) 2) `(rf_other_place ,(ev fresh 2) ,(ev fresh (cdr p)) rf_space_no_octet)
							`(rf_later (rr_last ,(ne fresh (car p) 2))))))))
		(theorem F rf_not_barrier ((x set)) #"x ∈ ex_E raw_fresh_graph → x ∈ raw_barrier raw_fresh_graph → x = u2 ∧ ¬ x ∈ imm_Frel raw_fresh_graph"
			(each-event fresh (λ (id) (if (= id 2) `(rf_only ,(lit fresh "Frel" 2)) `(rr_init_no ,(lit fresh "barrier" id))))))
		(theorem F rf_barrier ((x set)) #"x ∈ raw_barrier raw_fresh_graph → x = u2 ∧ ¬ x ∈ imm_Frel raw_fresh_graph"
			(proof
				(b #"x ∈ raw_barrier raw_fresh_graph ↔ x ∈ imm_Wrel raw_fresh_graph ∨ x ∈ imm_Frel raw_fresh_graph" in_raw_barrier)
				(m1 #"x ∈ imm_Wrel raw_fresh_graph ↔ x ∈ ex_W raw_fresh_graph ∧ at_least_rel (ex_ord raw_fresh_graph x)" in_imm_Wrel)
				(m2 #"x ∈ imm_Frel raw_fresh_graph ↔ x ∈ ex_F raw_fresh_graph ∧ at_least_rel (ex_ord raw_fresh_graph x)" in_imm_Frel)
				(m3 #"x ∈ ex_W raw_fresh_graph ↔ x ∈ ex_E raw_fresh_graph ∧ ex_kind raw_fresh_graph x = kind_write" in_ex_W)
				(m4 #"x ∈ ex_F raw_fresh_graph ↔ x ∈ ex_E raw_fresh_graph ∧ ex_kind raw_fresh_graph x = kind_fence" in_ex_F)
				(n #"x ∈ ex_E raw_fresh_graph → x ∈ raw_barrier raw_fresh_graph → x = u2 ∧ ¬ x ∈ imm_Frel raw_fresh_graph" rf_not_barrier)
				(by taut b m1 m2 m3 m4 n)))
		(theorem F rf_place ((x y set)) #"related (ex_po_loc raw_fresh_graph) x y → ¬ x = u2"
			(proof
				(m #"related (ex_po_loc raw_fresh_graph) x y ↔ related (ex_po raw_fresh_graph) x y ∧ related (ex_same_loc raw_fresh_graph) x y" related_ex_po_loc)
				(s #"related (ex_same_loc raw_fresh_graph) x y ↔ (x ∈ ex_access raw_fresh_graph ∧ y ∈ ex_access raw_fresh_graph) ∧ ex_loc raw_fresh_graph x = ex_loc raw_fresh_graph y" related_ex_same_loc)
				(p #"related (ex_po raw_fresh_graph) x y → ex_loc raw_fresh_graph x = ex_loc raw_fresh_graph y → ¬ x = u2" rf_from_place)
				(by taut m s p)))
		# From the store of the call no `rf` leaves, not even behind a later access of its location
		(theorem F rf_stays ((x y set)) #"related (optional (ex_po_loc raw_fresh_graph)) x y → x = u2 → y = u2"
			(proof
				(m #"related (optional (ex_po_loc raw_fresh_graph)) x y ↔ x = y ∨ related (ex_po_loc raw_fresh_graph) x y" related_optional)
				(p #"related (ex_po_loc raw_fresh_graph) x y → ¬ x = u2" rf_place)
				(t #"x = y → x = u2 → y = u2" Teqtr3)
				(by taut m p t)))
		(theorem F rf_no_step ((x y set)) #"related (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) x y → ¬ x = u2"
			(proof
				(m #"related (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) x y ↔ ∃ z (related (optional (ex_po_loc raw_fresh_graph)) x z ∧ related (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph)) z y)" (!! related_compose z))
				(m2 #"related (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph)) z y ↔ ∃ w (related (ex_rf raw_fresh_graph) z w ∧ related (ex_rmw raw_fresh_graph) w y)" (!! related_compose w))
				(r #"related (ex_rf raw_fresh_graph) z w → ¬ z = u2" rf_from_write)
				(r1 #"related (ex_rf raw_fresh_graph) z w ∧ related (ex_rmw raw_fresh_graph) w y → ¬ z = u2" (by taut r))
				(r2 #"∃ w (related (ex_rf raw_fresh_graph) z w ∧ related (ex_rmw raw_fresh_graph) w y) → ¬ z = u2" (!! eex w r1))
				(o #"related (optional (ex_po_loc raw_fresh_graph)) x z → x = u2 → z = u2" rf_stays)
				(k #"related (optional (ex_po_loc raw_fresh_graph)) x z ∧ related (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph)) z y → ¬ x = u2" (by taut m2 r2 o))
				(k1 #"∃ z (related (optional (ex_po_loc raw_fresh_graph)) x z ∧ related (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph)) z y) → ¬ x = u2" (!! eex z k))
				(by taut m k1)))
		(theorem F rf_sequence ((a z set)) #"related (imm_rs raw_fresh_graph) a z → a = u2 → z = u2"
			(proof
				(u #"related (imm_rs raw_fresh_graph) a z ↔ related (compose (identity_on (ex_W raw_fresh_graph)) (compose (ex_po_loc raw_fresh_graph) (identity_on (ex_W raw_fresh_graph)))) a z ∨ related (compose (identity_on (ex_W raw_fresh_graph)) (star (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))))) a z" related_union)
				(i1 #"related (compose (identity_on (ex_W raw_fresh_graph)) (compose (ex_po_loc raw_fresh_graph) (identity_on (ex_W raw_fresh_graph)))) a z ↔ a ∈ ex_W raw_fresh_graph ∧ related (compose (ex_po_loc raw_fresh_graph) (identity_on (ex_W raw_fresh_graph))) a z" related_identity_compose)
				(i2 #"related (compose (ex_po_loc raw_fresh_graph) (identity_on (ex_W raw_fresh_graph))) a z ↔ related (ex_po_loc raw_fresh_graph) a z ∧ z ∈ ex_W raw_fresh_graph" related_compose_identity)
				(p #"related (ex_po_loc raw_fresh_graph) a z → ¬ a = u2" rf_place)
				(i3 #"related (compose (identity_on (ex_W raw_fresh_graph)) (star (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))))) a z ↔ a ∈ ex_W raw_fresh_graph ∧ related (star (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph)))) a z" related_identity_compose)
				(s #"related (star (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph)))) a z ↔ reaches (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) a z" related_star)
				(n #"related (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) x y → ¬ x = u2" rf_no_step)
				(m1 #"x ∈ single_class u2 ↔ x = u2" in_single)
				(m2 #"a ∈ single_class u2 ↔ a = u2" in_single)
				(m3 #"z ∈ single_class u2 ↔ z = u2" in_single)
				(k #"x ∈ single_class u2 ∧ related (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) x y → y ∈ single_class u2" (by taut n m1))
				(k1 #"∀ x ∀ y (x ∈ single_class u2 ∧ related (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) x y → y ∈ single_class u2)" (!! ax_gen x (!! ax_gen y k)))
				(r #"a ∈ single_class u2 → ∀ x ∀ y (x ∈ single_class u2 ∧ related (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) x y → y ∈ single_class u2) → reaches (compose (optional (ex_po_loc raw_fresh_graph)) (compose (ex_rf raw_fresh_graph) (ex_rmw raw_fresh_graph))) a z → z ∈ single_class u2" (!! reaches_induction x y))
				(by taut u i1 i2 p i3 s m2 m3 k1 r)))
		(theorem F rf_release ((a z set)) #"related (imm_release raw_fresh_graph) a z → z = u2"
			(proof
				(r #"related (imm_release raw_fresh_graph) a z ↔ ∃ v (related (union_class (identity_on (imm_Wrel raw_fresh_graph)) (compose (identity_on (imm_Frel raw_fresh_graph)) (ex_po raw_fresh_graph))) a v ∧ related (imm_rs raw_fresh_graph) v z)" (!! related_compose v))
				(u #"related (union_class (identity_on (imm_Wrel raw_fresh_graph)) (compose (identity_on (imm_Frel raw_fresh_graph)) (ex_po raw_fresh_graph))) a v ↔ related (identity_on (imm_Wrel raw_fresh_graph)) a v ∨ related (compose (identity_on (imm_Frel raw_fresh_graph)) (ex_po raw_fresh_graph)) a v" related_union)
				(i1 #"related (identity_on (imm_Wrel raw_fresh_graph)) a v ↔ a ∈ imm_Wrel raw_fresh_graph ∧ a = v" related_identity_on)
				(i2 #"related (compose (identity_on (imm_Frel raw_fresh_graph)) (ex_po raw_fresh_graph)) a v ↔ a ∈ imm_Frel raw_fresh_graph ∧ related (ex_po raw_fresh_graph) a v" related_identity_compose)
				(b #"a ∈ raw_barrier raw_fresh_graph ↔ a ∈ imm_Wrel raw_fresh_graph ∨ a ∈ imm_Frel raw_fresh_graph" in_raw_barrier)
				(o #"a ∈ raw_barrier raw_fresh_graph → a = u2 ∧ ¬ a ∈ imm_Frel raw_fresh_graph" rf_barrier)
				(t #"a = v → a = u2 → v = u2" Teqtr3)
				(s #"related (imm_rs raw_fresh_graph) v z → v = u2 → z = u2" rf_sequence)
				(k #"related (union_class (identity_on (imm_Wrel raw_fresh_graph)) (compose (identity_on (imm_Frel raw_fresh_graph)) (ex_po raw_fresh_graph))) a v ∧ related (imm_rs raw_fresh_graph) v z → z = u2" (by taut u i1 i2 b o t s))
				(k1 #"∃ v (related (union_class (identity_on (imm_Wrel raw_fresh_graph)) (compose (identity_on (imm_Frel raw_fresh_graph)) (ex_po raw_fresh_graph))) a v ∧ related (imm_rs raw_fresh_graph) v z) → z = u2" (!! eex v k))
				(by taut r k1)))
		(theorem F rf_not_read ((z w set)) #"related (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) z w → ¬ z = u2"
			(proof
				(u #"related (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) z w ↔ related (imm_rfi raw_fresh_graph) z w ∨ related (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph)) z w" related_union)
				(i #"related (imm_rfi raw_fresh_graph) z w ↔ related (ex_rf raw_fresh_graph) z w ∧ related (ex_po raw_fresh_graph) z w" related_imm_internal)
				(m #"related (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph)) z w ↔ ∃ q (related (optional (ex_po_loc raw_fresh_graph)) z q ∧ related (imm_rfe raw_fresh_graph) q w)" (!! related_compose q))
				(e #"related (imm_rfe raw_fresh_graph) q w ↔ related (ex_rf raw_fresh_graph) q w ∧ ¬ related (ex_po raw_fresh_graph) q w" related_imm_external)
				(r1 #"related (ex_rf raw_fresh_graph) z w → ¬ z = u2" rf_from_write)
				(r2 #"related (ex_rf raw_fresh_graph) q w → ¬ q = u2" rf_from_write)
				(o #"related (optional (ex_po_loc raw_fresh_graph)) z q → z = u2 → q = u2" rf_stays)
				(k #"related (optional (ex_po_loc raw_fresh_graph)) z q ∧ related (imm_rfe raw_fresh_graph) q w → ¬ z = u2" (by taut e r2 o))
				(k1 #"∃ q (related (optional (ex_po_loc raw_fresh_graph)) z q ∧ related (imm_rfe raw_fresh_graph) q w) → ¬ z = u2" (!! eex q k))
				(by taut u i m r1 k1)))
		(theorem F rf_no_sw ((a b set)) #"¬ related (imm_sw raw_fresh_graph) a b"
			(proof
				(m #"related (imm_sw raw_fresh_graph) a b ↔ ∃ z (related (imm_release raw_fresh_graph) a z ∧ related (compose (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph))))) z b)" (!! related_compose z))
				(m2 #"related (compose (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph))))) z b ↔ ∃ w (related (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) z w ∧ related (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph)))) w b)" (!! related_compose w))
				(n #"related (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) z w → ¬ z = u2" rf_not_read)
				(n1 #"related (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) z w ∧ related (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph)))) w b → ¬ z = u2" (by taut n))
				(n2 #"∃ w (related (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) z w ∧ related (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph)))) w b) → ¬ z = u2" (!! eex w n1))
				(r #"related (imm_release raw_fresh_graph) a z → z = u2" rf_release)
				(k #"related (imm_release raw_fresh_graph) a z ∧ related (compose (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph))))) z b → ¬ T." (by taut m2 n2 r))
				(k1 #"∃ z (related (imm_release raw_fresh_graph) a z ∧ related (compose (union_class (imm_rfi raw_fresh_graph) (compose (optional (ex_po_loc raw_fresh_graph)) (imm_rfe raw_fresh_graph))) (union_class (identity_on (imm_Racq raw_fresh_graph)) (compose (ex_po raw_fresh_graph) (identity_on (imm_Facq raw_fresh_graph))))) z b) → ¬ T." (!! eex z k))
				(by taut m k1)))
		(define F
			(add-decls F
				(append
					(map (λ (d) (if (eq? (cadr d) 'rfg_hb_sw) (list (car d) (cadr d) (caddr d) (list-ref d 3) (cons '(rf_never rf_no_sw) (cdr (list-ref d 4)))) d)) hb-of)
					(through 'rfg_consistent (behind 'rfg_coherent all-of)))))
		(theorem F pub raw_fresh_wf () #"ym_wf (raw_prog raw_fresh_block) raw_threads empty_class" '(rr_no_mem raw_pr_set))
		# --The init write
		(theorem F rf_domain () #"ym_domain empty_class = empty_class"
			(proof
				(c #"b = a → (value_defined empty_class b ↔ value_defined empty_class a)" (by congr))
				(m #"a ∈ ym_domain empty_class ↔ value_defined empty_class a" (!! in_abs b c))
				(v #"value_defined empty_class a → pair a (value empty_class a) ∈ empty_class" value_result)
				(n #"¬ pair a (value empty_class a) ∈ empty_class" not_in_empty)
				(e #"¬ a ∈ empty_class" in_empty)
				(k #"T. → (a ∈ ym_domain empty_class ↔ a ∈ empty_class)" (by taut m v n e))
				(ax_mp tru (!! eq_of_mem a k))))
		(theorem F rf_first_space ((v set)) #"v = empty_class → rr_first empty_class ym_space v"
			(proof
				(e #"ym_space = ym_space" mEqId)
				(d #"ym_domain empty_class = empty_class" rf_domain)
				(t #"v = empty_class → ym_domain empty_class = empty_class → v = ym_domain empty_class" (exp (mEqTrd anl (opsSym anr))))
				(f #"v = empty_class → ∃ a (ym_space = ym_octet a ∧ (bytes_at empty_class a v ∨ (¬ value_defined empty_class a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (ym_space = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ empty_class → word_octet v i b)) ∨ (ym_space = ym_space ∧ v = ym_domain empty_class) ∨ (ym_space = ym_io ∧ v = mz)" (by taut e d t))
				f))
		(theorem F rf_init () #"ym_init raw_fresh_graph empty_class"
			`(!! rr_init x v
				,(each-event fresh (λ (id) (if (= id 0) `(!! rr_init_yes v ,(ev fresh 0) empty_is_set rf_first_space) `(rr_init_no ,(lit fresh "init" id)))))))
		# --What the call maps
		(theorem F rf_in_window () #"u1000 ∈ ym_window u1000 u1"
			(proof
				(e #"ym_window u1000 u1 = single_class u1000" raw_window_one)
				(m #"a ∈ single_class u1000 ↔ a = u1000" in_single)
				(c #"a = u1000 ∧ ym_window u1000 u1 = single_class u1000 → (u1000 ∈ ym_window u1000 u1 ↔ a ∈ single_class u1000)" (by congr))
				(k #"a = u1000 → u1000 ∈ ym_window u1000 u1" (by taut e m c))
				(ax_mp ma_set_page (!! eex a k))))
		(theorem F rf_maps ((x a set)) #"x = u2 → a = u1000 → ym_maps raw_fresh_graph a x"
			(proof
				(w #"x = u2 → x ∈ ex_W raw_fresh_graph" rfg_cW_2)
				(l #"x = u2 → ex_loc raw_fresh_graph x = ym_space" (rm_loc_is rfg_e2))
				(e #"le_event raw_fresh_graph u2 u1 kind_write ym_space ord_rel (ym_window u1000 u1) excl_yes" rfg_e2)
				(v #"x = u2 → ex_val raw_fresh_graph x = ex_val raw_fresh_graph u2" (by congr))
				(t #"ex_val raw_fresh_graph x = ex_val raw_fresh_graph u2 → ex_val raw_fresh_graph u2 = ym_window u1000 u1 → ex_val raw_fresh_graph x = ym_window u1000 u1" Teqtr)
				(c #"a = u1000 ∧ ex_val raw_fresh_graph x = ym_window u1000 u1 → (a ∈ ex_val raw_fresh_graph x ↔ u1000 ∈ ym_window u1000 u1)" (by congr))
				(n #"u1000 ∈ ym_window u1000 u1" rf_in_window)
				(by taut w l e v t c n (ym_maps raw_fresh_graph a x) (le_event raw_fresh_graph u2 u1 kind_write ym_space ord_rel (ym_window u1000 u1) excl_yes))))
		(theorem F rf_ever_defined0 ((a set)) #"a = u1000 → value_defined (ym_ever raw_fresh_graph empty_class) a"
			(proof
				(m #"pair a v ∈ ym_ever raw_fresh_graph empty_class ↔ pair a v ∈ empty_class ∨ (v = mz ∧ ¬ value_defined empty_class a ∧ ∃ x ym_maps raw_fresh_graph a x)" (!! ym_ever_at x))
				(n #"¬ pair a v ∈ empty_class" not_in_empty)
				(d #"value_defined empty_class a → pair a (value empty_class a) ∈ empty_class" value_result)
				(n2 #"¬ pair a (value empty_class a) ∈ empty_class" not_in_empty)
				(p0 #"x = u2 → a = u1000 → ym_maps raw_fresh_graph a x" rf_maps)
				(p #"a = u1000 → ∃ x ym_maps raw_fresh_graph a x" (!! rg_has x raw_set2 p0))
				(e #"v = b ↔ v =s b" mSetEq)
				(s1 #"v = mz → b = mz → v = b" rm_same)
				(s2 #"v = b → b = mz → v = mz" Teqtr)
				(k #"b = mz ∧ a = u1000 → (pair a v ∈ ym_ever raw_fresh_graph empty_class ↔ v =s b)" (by taut m n d n2 p e s1 s2))
				(k1 #"b = mz ∧ a = u1000 → ∀ v (pair a v ∈ ym_ever raw_fresh_graph empty_class ↔ v =s b)" (!! iald v k))
				(k2 #"b = mz ∧ a = u1000 → ∃ y ∀ v (pair a v ∈ ym_ever raw_fresh_graph empty_class ↔ v =s y)" (by exi k1 b))
				(r #"∃ y ∀ v (pair a v ∈ ym_ever raw_fresh_graph empty_class ↔ v =s y) → value_defined (ym_ever raw_fresh_graph empty_class) a" Lid)
				(k3 #"b = mz → a = u1000 → value_defined (ym_ever raw_fresh_graph empty_class) a" (by taut k2 r))
				(ax_mp raw_set0 (!! eex b k3))))
		(theorem F rf_mapped0 ((M P class) (a set) (hp #"pNat P") (h #"a = P → value_defined M a")) #"a = P → ym_mapped M P u1"
			(proof
				(z #"word_below u1 i → i = mz" raw_only_zero)
				(p1 #"i = mz → pAdd P i = pAdd P mz" (by congr))
				(p2 #"pAdd P mz = P" (Tadd02 hp))
				(p3 #"pAdd P i = pAdd P mz → pAdd P mz = P → pAdd P i = P" Teqtr)
				(p4 #"a = P → pAdd P i = P → pAdd P i = a" (exp (mEqTrd anr (opsSym anl))))
				(c #"pAdd P i = a → (value_defined M (pAdd P i) ↔ value_defined M a)" (by congr))
				(k #"a = P → (word_below u1 i → value_defined M (pAdd P i))" (by taut z p1 p2 p3 p4 c h))
				(!! iald i k)))
		(theorem F rf_mapped () #"ym_mapped (ym_ever raw_fresh_graph empty_class) u1000 u1" '(ax_mp ma_set_page (!! eex a (rf_mapped0 ma_nat_page rf_ever_defined0))))
		# --The thread
		(theorem F rf_access () #"ym_access u1000 u1 u1 ord_na"
			(proof
				(f #"pNat n → finiteNat n" lit_fin)
				(n1 #"n = u1000 → (pNat n ↔ pNat u1000)" (by congr))
				(n2 #"pNat u1000" (by lia))
				(m1 #"n = u1000 → pMul u1 n = pMul u1 u1000" (by congr))
				(m2 #"pMul u1 u1000 = u1000" (by lia))
				(m3 #"pMul u1 n = pMul u1 u1000 → pMul u1 u1000 = u1000 → pMul u1 n = u1000" Teqtr)
				(m4 #"pMul u1 n = u1000 → u1000 = pMul u1 n" Teqcom)
				(g #"n = u1000 → finiteNat n ∧ u1000 = pMul u1 n" (by taut f n1 n2 m1 m2 m3 m4))
				(g2 #"n = u1000 → ∃ m (finiteNat m ∧ u1000 = pMul u1 m)" (by exi g n))
				(g3 #"∃ m (finiteNat m ∧ u1000 = pMul u1 m)" (ax_mp ma_set_page (!! eex n g2)))
				(l #"¬ paLT word_mod64 (pAdd u1000 u1)" (by lia))
				(e #"u1 = u1" mEqId)
				(o #"ord_na = ord_na" mEqId)
				(s #"u1 = u1 → ym_size u1" (orld (orld orl)))
				(r #"(ym_size u1 ∧ ym_size u1) ∧ (¬ ord_na = ord_na → u1 = u1) ∧ ∃ m (finiteNat m ∧ u1000 = pMul u1 m) ∧ ¬ paLT word_mod64 (pAdd u1000 u1) → ym_access u1000 u1 u1 ord_na" Lid)
				(by taut g3 l e o s r)))
		(theorem F rf_zero_actions0 ((T Q D A C class) (y set) (hq #"pNat Q")) #"y = mz → ym_actions T Q u1 ord_na mz D A C (bytes_one (ym_action (ym_label T (ym_octet Q) ord_na mz) D A C)) u1"
			(proof
				(w #"y = mz → word_below word_mod8 y" ma_octet_zero0)
				(e #"word_below word_mod8 y → bytes_one (ym_action (ym_label T (ym_octet Q) ord_na y) D A C) = ym_octets T Q u1 ord_na y D A C" (raw_octets_one hq))
				(o #"ord_na = ord_na" mEqId)
				(i #"u1 = u1" mEqId)
				(r #"(ord_na = ord_na ∧ u1 = u1 ∧ bytes_one (ym_action (ym_label T (ym_octet Q) ord_na y) D A C) = ym_octets T Q u1 ord_na y D A C) ∨ (¬ ord_na = ord_na ∧ u1 = u1 ∧ bytes_one (ym_action (ym_label T (ym_octet Q) ord_na y) D A C) = bytes_one (ym_action (ym_label T (ym_word Q u1) ord_na y) D A C)) → ym_actions T Q u1 ord_na y D A C (bytes_one (ym_action (ym_label T (ym_octet Q) ord_na y) D A C)) u1" Lid)
				(c #"y = mz → (ym_actions T Q u1 ord_na y D A C (bytes_one (ym_action (ym_label T (ym_octet Q) ord_na y) D A C)) u1 ↔ ym_actions T Q u1 ord_na mz D A C (bytes_one (ym_action (ym_label T (ym_octet Q) ord_na mz) D A C)) u1)" (by congr))
				(by taut w e o i r c)))
		(theorem F rf_zero_actions ((T Q D A C class) (hq #"pNat Q")) #"ym_actions T Q u1 ord_na mz D A C (bytes_one (ym_action (ym_label T (ym_octet Q) ord_na mz) D A C)) u1"
			'(ax_mp raw_set0 (!! eex y (rf_zero_actions0 hq))))
		(def F local rf_read () class #"ym_action (ym_label kind_read (ym_octet u1000) ord_na mz) empty_class (single_class mz) empty_class")
		(def F local rf_actions () class #"adjoin_class raw_mmap_actions (pair (Tb1 u1) rf_read)")
		(def F local rf_names () class #"adjoin_class (raw_update_names u1000) (pair (Tb1 u1) (pr (yb_bv u8) mz))")
		(def F local rf_deps () class #"adjoin_class raw_update_deps (pair (Tb1 u1) (Tb1 u1))")
		(theorem F rf_is_names1 () #"is_set (raw_update_names u1000)" '(ax_mp rg_word_names_set ym_adjoin_set))
		(theorem F rf_is_deps1 () #"is_set raw_update_deps" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rf_is_actions1 () #"is_set raw_mmap_actions" '(ax_mp (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) ym_adjoin_set))
		(theorem F rf_is_names () #"is_set rf_names" '(ax_mp rf_is_names1 ym_adjoin_set))
		(theorem F rf_is_deps () #"is_set rf_deps" '(ax_mp rf_is_deps1 ym_adjoin_set))
		(theorem F rf_is_actions () #"is_set rf_actions" '(ax_mp rf_is_actions1 ym_adjoin_set))
		(theorem F rf_names_pairs () #"raw_pairs (raw_update_names u1000)" '(raw_pairs_adjoin raw_set2 raw_pr_set rg_word_pairs))
		(theorem F rf_names_new () #"raw_absent (raw_update_names u1000) (Tb1 u1)" '(raw_absent_adjoin (raw_absent_adjoin (raw_absent_adjoin raw_absent_none raw_ne03) raw_ne13) raw_ne23))
		(theorem F rf_deps_pairs () #"raw_pairs raw_update_deps" '(raw_pairs_adjoin raw_set2 raw_set0 raw_pairs_none))
		(theorem F rf_deps_new () #"raw_absent raw_update_deps (Tb1 u1)" '(raw_absent_adjoin raw_absent_none raw_ne23))
		(theorem F rf_actions_pairs () #"raw_pairs raw_mmap_actions"
			'(raw_pairs_adjoin raw_set2 ym_action_set (raw_pairs_adjoin raw_set1 ym_action_set (raw_pairs_adjoin raw_set0 ym_action_set raw_pairs_none))))
		(theorem F rf_at_address () #"yb_at (raw_update_names u1000) u2 (yb_bv u40) u1000"
			(proof (a #"pr u2 (pr (yb_bv u40) u1000) ∈ raw_update_names u1000" (raw_last ym_pair_set)) a))
		(theorem F rf_dep () #"ym_deps raw_update_deps u2 = single_class mz" '(ax_mp mEqId (at_deps_one raw_set2 raw_set0)))
		(theorem F rf_nat3 () #"pNat (Tb1 u1)" (proof (by lia)))
		(theorem F rf_ends ((P L B class)) #"pr B (pr mz raw_fresh_block) ∈ P → raw_here P L (ym_ever raw_fresh_graph empty_class) B rf_names rf_deps empty_class mz rf_actions u4 mz"
			(proof
				(a0 #"pr B (pr mz (yb_let mz (yb_const u40 u8) (yb_let u1 (yb_const u40 u1) (yb_let u2 (linux_amd64_mmap u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz))))) ∈ P → raw_here P L (ym_ever raw_fresh_graph empty_class) B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz))"
					(rg_at_names raw_pr_set raw_set8 raw_bits_address))
				(a #"pr B (pr mz raw_fresh_block) ∈ P → raw_here P L (ym_ever raw_fresh_graph empty_class) B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz))" a0)
				(b #"raw_here P L (ym_ever raw_fresh_graph empty_class) B (raw_word_names u8) empty_class empty_class mz empty_class mz (yb_let u2 (linux_amd64_mmap u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz)) → raw_here P L (ym_ever raw_fresh_graph empty_class) B (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz)" (ma_does_map raw_pr_set))
				(c0 #"raw_loads (ym_ever raw_fresh_graph empty_class) (raw_update_names u1000) raw_update_deps empty_class u2 u1 u1 ord_na u1000 mz (bytes_one rf_read) u1"
					(rr_loads rm_octet_width rf_at_address rf_access rf_mapped rm_na_load raw_bits_octet0 rf_dep (rf_zero_actions ma_nat_page)))
				(c #"raw_here P L (ym_ever raw_fresh_graph empty_class) B (raw_update_names u1000) raw_update_deps empty_class mz raw_mmap_actions (Tb1 u1) (yb_let (Tb1 u1) (ym_load u2 u1 u1 ord_na) mz) → raw_here P L (ym_ever raw_fresh_graph empty_class) B rf_names rf_deps empty_class mz rf_actions u4 mz"
					(rr_load rf_is_names1 rf_is_deps1 rf_is_actions1 raw_set0 raw_set3 raw_set2 raw_set1 raw_set1 raw_set0 ma_set_page raw_set0 ym_action_set rf_nat3 rr_add3 rm_octet_width rf_names_pairs rf_names_new rf_deps_pairs rf_deps_new rf_actions_pairs c0))
				(by taut a b c)))
		(define F (add-fits F fresh 'rf_fits 1 "rf_actions" '(1 2 4 8) '((4 . 0) (8 . 0))))
		(define four-set '(ax_mp (ax_mp (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) ym_adjoin_set) ym_adjoin_set))
		(theorem F rf_thread ((bound s set)) #"∃ s ym_thread_at (raw_prog raw_fresh_block) raw_layout (ym_ever raw_fresh_graph empty_class) raw_fresh_graph u1 mz s"
			`(!! rr_end s (ax_mp rg_prog_has rf_ends) rf_fits rf_is_names rf_is_deps empty_is_set raw_set0 rf_is_actions raw_set4 raw_set0 ,four-set))
		(theorem F pub raw_fresh_run () #"ym_runs (raw_prog raw_fresh_block) raw_layout raw_threads empty_class raw_fresh_graph"
			`(!! rr_runs t x b s rfg_consistent rf_init rfg_f15
				,(each-event fresh (λ (id) (if (= id 0) `(rr_thread_init ,(ev fresh 0)) `(!! rr_thread_has b ,(ev fresh id) raw_set0 (lg_last ym_pair_set)))))
				,(chain-cases '((1 . 0)) (λ (p) '(!! rr_thread s rg_ne10 (!! rf_thread s))))))
		# --The accesses of the octet are after the call that maps it
		(theorem F rf_touch_octet ((G A class) (x c set) (ha #"is_set A")) #"ex_loc G x = ym_octet A → ym_touches G c x → c = A"
			(proof
				(t1 #"ex_loc G x = ym_octet c → ex_loc G x = ym_octet A → ym_octet c = ym_octet A" Teqtr3)
				(i0 #"pair mz c = pair mz A → c = A" (rg_pair_right ha raw_set0 raw_set0))
				(i #"ym_octet c = ym_octet A → c = A" i0)
				(t2 #"ex_loc G x = ym_octet A → ex_loc G x = ym_word p k → ym_octet A = ym_word p k" Teqtr3)
				(n #"¬ ym_octet A = ym_word p k" (rm_apart ha set_is_set))
				(f #"ex_loc G x = ym_octet A → (ex_loc G x = ym_word p k ∧ c ∈ ym_window p k → c = A)" (by taut t2 n))
				(f1 #"ex_loc G x = ym_octet A → (∃ p ∃ k (ex_loc G x = ym_word p k ∧ c ∈ ym_window p k) → c = A)" (!! opsElim p (!! opsElim k f)))
				(d #"ym_touches G c x → ex_loc G x = ym_octet c ∨ ∃ p ∃ k (ex_loc G x = ym_word p k ∧ c ∈ ym_window p k)" Lid)
				(by taut t1 i f1 d)))
		(theorem F rf_touch_space ((G class) (x c set) (q wff)) #"ex_loc G x = ym_space → ym_touches G c x → q"
			(proof
				(t1 #"ex_loc G x = ym_octet c → ex_loc G x = ym_space → ym_octet c = ym_space" Teqtr3)
				(n1 #"¬ ym_octet c = ym_space" rg_octet_no_space)
				(t2 #"ex_loc G x = ym_word p k → ex_loc G x = ym_space → ym_word p k = ym_space" Teqtr3)
				(n2 #"¬ ym_word p k = ym_space" rm_word_no_space)
				(f #"ex_loc G x = ym_space → (ex_loc G x = ym_word p k ∧ c ∈ ym_window p k → q)" (by taut t2 n2))
				(f1 #"ex_loc G x = ym_space → (∃ p ∃ k (ex_loc G x = ym_word p k ∧ c ∈ ym_window p k) → q)" (!! opsElim p (!! opsElim k f)))
				(d #"ym_touches G c x → ex_loc G x = ym_octet c ∨ ∃ p ∃ k (ex_loc G x = ym_word p k ∧ c ∈ ym_window p k)" Lid)
				(by taut t1 n1 f1 d)))
		(theorem F rf_mo_end0 ((x y set)) #"x = mz ∧ y = u2 → ¬ x = u2"
			(proof (n #"x = mz → ¬ x = u2" (rg_differ raw_ne02)) (by taut n)))
		(theorem F rf_mo_end ((x y set)) #"related (ex_mo raw_fresh_graph) x y → ¬ x = u2"
			`(lg_all_eq rfg_f8 ,(chain-cases '((0 . 2)) (λ (p) 'rf_mo_end0))))
		(theorem F rf_live ((A class) (a c set) (bound m u set) (h #"related (ex_po raw_fresh_graph) u2 A")) #"a = A → c = u1000 → ym_live raw_fresh_graph empty_class c a"
			(proof
				(p #"m = u2 → c = u1000 → ym_maps raw_fresh_graph c m" rf_maps)
				(c1 #"m = u2 ∧ a = A → (related (ex_po raw_fresh_graph) m a ↔ related (ex_po raw_fresh_graph) u2 A)" (by congr))
				(b #"related (ex_po raw_fresh_graph) m a → related (imm_hb raw_fresh_graph) m a" imm_hb_po)
				(s #"related (imm_hb raw_fresh_graph) m a → related (raw_seen raw_fresh_graph) m a" raw_seen_hb)
				(o #"related (ex_mo raw_fresh_graph) m u → ¬ m = u2" rf_mo_end)
				(f #"m = u2 → (ym_unmaps raw_fresh_graph c u ∧ related (ex_mo raw_fresh_graph) m u → related (imm_hb raw_fresh_graph) a u)" (by taut o))
				(f1 #"m = u2 → ∀ u (ym_unmaps raw_fresh_graph c u ∧ related (ex_mo raw_fresh_graph) m u → related (imm_hb raw_fresh_graph) a u)" (!! iald u f))
				(k #"m = u2 → a = A ∧ c = u1000 → (ym_maps raw_fresh_graph c m ∧ related (raw_seen raw_fresh_graph) m a) ∧ ∀ u (ym_unmaps raw_fresh_graph c u ∧ related (ex_mo raw_fresh_graph) m u → related (imm_hb raw_fresh_graph) a u)" (by taut p c1 b s f1 h))
				(k1 #"a = A ∧ c = u1000 → ∃ m ((ym_maps raw_fresh_graph c m ∧ related (raw_seen raw_fresh_graph) m a) ∧ ∀ u (ym_unmaps raw_fresh_graph c u ∧ related (ex_mo raw_fresh_graph) m u → related (imm_hb raw_fresh_graph) a u))" (!! rg_has m raw_set2 k))
				(l #"(value_defined empty_class c ∧ ∀ u (ym_unmaps raw_fresh_graph c u → related (imm_hb raw_fresh_graph) a u)) ∨ ∃ m ((ym_maps raw_fresh_graph c m ∧ related (raw_seen raw_fresh_graph) m a) ∧ ∀ u (ym_unmaps raw_fresh_graph c u ∧ related (ex_mo raw_fresh_graph) m u → related (imm_hb raw_fresh_graph) a u)) → ym_live raw_fresh_graph empty_class c a" Lid)
				(by taut k1 l)))
		(theorem F rf_live_space ((A T K O V X class) (a c set) (he #"le_event raw_fresh_graph A T K ym_space O V X")) #"a = A → ym_touches raw_fresh_graph c a → ym_live raw_fresh_graph empty_class c a"
			(proof
				(l #"a = A → ex_loc raw_fresh_graph a = ym_space" (rm_loc_is he))
				(t #"ex_loc raw_fresh_graph a = ym_space → ym_touches raw_fresh_graph c a → ym_live raw_fresh_graph empty_class c a" rf_touch_space)
				(by taut l t)))
		(theorem F rf_live_octet ((A T K O V X class) (a c set) (he #"le_event raw_fresh_graph A T K (ym_octet u1000) O V X") (h #"related (ex_po raw_fresh_graph) u2 A"))
			#"a = A → ym_touches raw_fresh_graph c a → ym_live raw_fresh_graph empty_class c a"
			(proof
				(l #"a = A → ex_loc raw_fresh_graph a = ym_octet u1000" (rm_loc_is he))
				(t #"ex_loc raw_fresh_graph a = ym_octet u1000 → ym_touches raw_fresh_graph c a → c = u1000" (rf_touch_octet ma_set_page))
				(k #"a = A → c = u1000 → ym_live raw_fresh_graph empty_class c a" (!! rf_live m u h))
				(by taut l t k)))
		(theorem F rf_all_live ((a c set)) #"a ∈ ex_E raw_fresh_graph → ym_touches raw_fresh_graph c a → ym_live raw_fresh_graph empty_class c a"
			(each-event fresh (λ (id) (if (< id 4) `(rf_live_space ,(ev fresh id)) `(rf_live_octet ,(ev fresh id) ,(related-proof fresh 6 2 id))))))
		(theorem F pub raw_fresh_not_loose () #"¬ ym_loose raw_fresh_graph empty_class"
			(proof
				(s #"ex_access raw_fresh_graph ⊆ ex_E raw_fresh_graph → a ∈ ex_access raw_fresh_graph → a ∈ ex_E raw_fresh_graph" sub_mem)
				(e #"ex_access raw_fresh_graph ⊆ ex_E raw_fresh_graph" ex_access_sub)
				(l #"a ∈ ex_E raw_fresh_graph → ym_touches raw_fresh_graph c a → ym_live raw_fresh_graph empty_class c a" rf_all_live)
				(k #"raw_own raw_fresh_graph a ∧ ym_touches raw_fresh_graph c a → ym_live raw_fresh_graph empty_class c a" (by taut s e l (raw_own raw_fresh_graph a)))
				(ax_mp (!! ax_gen a (!! ax_gen c k)) (!! raw_live_not_loose a c))))))
