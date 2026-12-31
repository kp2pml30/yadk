(define-library (model yair raw carry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw sequential) F) model/yair/raw/sequential:)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:)
		(prefix (only (model endless) F) model/endless:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/carry"))
		(import-unit F model/yair/raw/sequential:F)
		(import-unit F model/yair/raw/bodies:F)
		(import-unit F model/endless:F)
		(theorem F yk_set_in ((C class) (t set)) #"t ∈ C ↔ t ec. C"
			'(ibii (!! eex aux1 @ sylc ax_8b (Lsyl (bi1i mSetEq) anl) anr) (!! put aux1 @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc ax_8b (Lsyl eqcom anl) anr))))
		(theorem F yk_refines_at ((T S class) (h set)) #"refines T S → h ∈ T → h ∈ S"
			(proof
				(a #"refines T S → ∀ g (g ec. T → g ec. S)" anr)
				(i #"refines T S → h ec. T → h ec. S" (by inst a h))
				(it #"h ∈ T ↔ h ec. T" yk_set_in)
				(is #"h ∈ S ↔ h ec. S" yk_set_in)
				(by taut i it is)))
		(def F yk_sure ((T class) (dummy h e set)) wff #"∀ h ¬ ∀ e pr e h ∈ T")
		(theorem F pub yk_sure_refines ((T S class)) #"refines T S → yk_sure S → yk_sure T"
			(proof
				(r #"refines T S → k ∈ T → k ∈ S" yk_refines_at)
				(c1 #"k = pr e h → (k ∈ T ↔ pr e h ∈ T)" (by congr))
				(c2 #"k = pr e h → (k ∈ S ↔ pr e h ∈ S)" (by congr))
				(v #"k = pr e h → refines T S → pr e h ∈ T → pr e h ∈ S" (by taut r c1 c2))
				(w #"refines T S → pr e h ∈ T → pr e h ∈ S" (ax_mp yq_pr_set (!! yi_val0 k v)))
				(al #"refines T S → (∀ e pr e h ∈ T) → ∀ e pr e h ∈ S" (!! alimd e w))
				(so #"yk_sure S → ¬ ∀ e pr e h ∈ S" (by inst (yk_sure S) h))
				(no #"refines T S ∧ yk_sure S → ¬ ∀ e pr e h ∈ T" (by taut al so))
				(all #"refines T S ∧ yk_sure S → ∀ h ¬ ∀ e pr e h ∈ T" (!! iald h no))
				(exp all)))
		# Undefined behaviour may go on with any event
		(theorem F yk_wild_step ((T class) (x y s h e k set))
			#"run_ub T s ∧ (x = pr s h ∧ (y = pr s k ∧ k = pr e h)) → iterEdge x y (run_step T)"
			(proof
				(same #"s = s" mEqId)
				(i #"run_ub T s ∧ (x = pr s h ∧ (y = pr s k ∧ k = pr e h)) → (x = pr s h ∧ y = pr s k) ∧ (pr s (pr e s) ∈ T ∧ (e = mz ∧ k = h ∨ ¬ e = mz ∧ k = pr e h) ∨ run_ub T s ∧ (s = s ∧ k = pr e h))" (by taut same))
				(o #"run_ub T s ∧ (x = pr s h ∧ (y = pr s k ∧ k = pr e h)) → ∃ s1 ∃ h1 ∃ e1 ∃ t1 ∃ k1 ((x = pr s1 h1 ∧ y = pr t1 k1) ∧ (pr s1 (pr e1 t1) ∈ T ∧ (e1 = mz ∧ k1 = h1 ∨ ¬ e1 = mz ∧ k1 = pr e1 h1) ∨ run_ub T s1 ∧ (t1 = s1 ∧ k1 = pr e1 h1)))" (by exi i s h e s k))
				(r #"iterEdge x y (run_step T) ↔ ∃ s1 ∃ h1 ∃ e1 ∃ t1 ∃ k1 ((x = pr s1 h1 ∧ y = pr t1 k1) ∧ (pr s1 (pr e1 t1) ∈ T ∧ (e1 = mz ∧ k1 = h1 ∨ ¬ e1 = mz ∧ k1 = pr e1 h1) ∨ run_ub T s1 ∧ (t1 = s1 ∧ k1 = pr e1 h1)))"
					(!! relationAt a b @ exp @ !! exeqd s1 @ !! exeqd h1 @ !! exeqd e1 @ !! exeqd t1 @ !! exeqd k1 @ aneq1d @ aneqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr))))
				(by taut o r)))
		(theorem F yk_wild_trace ((I T class) (a s h x e k set) (bound y n w m set))
			#"(((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s) ∧ (k = pr e h ∧ (w = pr s k ∧ zSucc n m)) → k ∈ traces I T"
			(proof
				(g #"run_ub T s ∧ (y = pr s h ∧ (w = pr s k ∧ k = pr e h)) → iterEdge y w (run_step T)" yk_wild_step)
				(f #"foldVal x (run_step T) n y → zSucc n m → iterEdge y w (run_step T) → foldVal x (run_step T) m w" foldSucc)
				(i #"(((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s) ∧ (k = pr e h ∧ (w = pr s k ∧ zSucc n m)) → (a ∈ I ∧ (x = pr a mz ∧ w = pr s k)) ∧ foldVal x (run_step T) m w" (by taut g f))
				(ia #"a ∈ I ↔ a ec. I" yk_set_in)
				(j #"(((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s) ∧ (k = pr e h ∧ (w = pr s k ∧ zSucc n m)) → (a ec. I ∧ (x = pr a mz ∧ w = pr s k)) ∧ foldVal x (run_step T) m w" (by taut i ia))
				(o #"(((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s) ∧ (k = pr e h ∧ (w = pr s k ∧ zSucc n m)) → ∃ a1 ∃ s1 ∃ x1 ∃ y1 ∃ n1 ((a1 ec. I ∧ (x1 = pr a1 mz ∧ y1 = pr s1 k)) ∧ foldVal x1 (run_step T) n1 y1)" (by exi j a s x w m))
				(r #"k ec. traces I T ↔ ∃ a1 ∃ s1 ∃ x1 ∃ y1 ∃ n1 ((a1 ec. I ∧ (x1 = pr a1 mz ∧ y1 = pr s1 k)) ∧ foldVal x1 (run_step T) n1 y1)" xTracesAt)
				(it #"k ∈ traces I T ↔ k ec. traces I T" yk_set_in)
				(by taut o r it)))
		(theorem F pub yk_sure_defined ((I T class) (a s h x set) (bound y n set))
			#"yk_sure (traces I T) → (a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y → ¬ run_ub T s"
			(proof
				(t #"(((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s) ∧ (k = pr e h ∧ (w = pr s k ∧ zSucc n m)) → k ∈ traces I T" yk_wild_trace)
				(t1 #"zSucc n m → w = pr s k → k = pr e h → ((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s → k ∈ traces I T" (by taut t))
				(t2 #"w = pr s k → k = pr e h → ((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s → k ∈ traces I T" (ax_mp successorExists (!! eex m t1)))
				(t3 #"k = pr e h → ((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s → k ∈ traces I T" (ax_mp yq_pr_set (!! yi_val0 w t2)))
				(c #"k = pr e h → (k ∈ traces I T ↔ pr e h ∈ traces I T)" (by congr))
				(t4 #"k = pr e h → ((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s → pr e h ∈ traces I T" (by taut t3 c))
				(t5 #"((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s → pr e h ∈ traces I T" (ax_mp yq_pr_set (!! yi_val0 k t4)))
				(al #"((a ∈ I ∧ (x = pr a mz ∧ y = pr s h)) ∧ foldVal x (run_step T) n y) ∧ run_ub T s → ∀ e pr e h ∈ traces I T" (!! iald e t5))
				(so #"yk_sure (traces I T) → ¬ ∀ e pr e h ∈ traces I T" (by inst (yk_sure (traces I T)) h))
				(by taut al so)))
		(def F yk_one ((R T class) (dummy g h set)) wff #"∀ g ∀ h ((g ∈ T ∧ g ∈ R) ∧ (h ∈ T ∧ h ∈ R) → g = h)")
		(theorem F pub yk_one_refines ((R T S class)) #"refines T S → yk_one R S → yk_one R T"
			(proof
				(a1 #"refines T S → g ∈ T → g ∈ S" yk_refines_at)
				(b1 #"refines T S → h ∈ T → h ∈ S" yk_refines_at)
				(o #"yk_one R S → (g ∈ S ∧ g ∈ R) ∧ (h ∈ S ∧ h ∈ R) → g = h" (by inst (yk_one R S) g h))
				(t #"refines T S ∧ yk_one R S → (g ∈ T ∧ g ∈ R) ∧ (h ∈ T ∧ h ∈ R) → g = h" (by taut a1 b1 o))
				(all #"refines T S ∧ yk_one R S → ∀ g ∀ h ((g ∈ T ∧ g ∈ R) ∧ (h ∈ T ∧ h ∈ R) → g = h)" (!! iald g (!! iald h t)))
				(exp all)))
		# --Runs that don't end
		(def F yk_silent ((I S class) (h set) (dummy a x y s n b c set)) wff
			#"∃ a ∃ x ∃ y ∃ s ∃ n ((((a ∈ I ∧ x = pr a mz) ∧ (y = pr s h ∧ foldVal x (run_step S) n y)) ∧ run_endless (relationClass b c (pr b (pr mz c) ∈ S)) s))")
		(def F yk_ends ((I T J S class) (dummy h set)) wff #"∀ h (yk_silent I T h → yk_silent J S h)")
		(theorem F yk_ends_at ((I T J S class) (h set)) #"yk_ends I T J S → yk_silent I T h → yk_silent J S h"
			(proof (by inst (yk_ends I T J S) h)))
		(theorem F pub yk_ends_silent ((I T J S class) (h set)) #"yk_ends I T J S → ¬ yk_silent J S h → ¬ yk_silent I T h"
			(proof
				(a1 #"yk_ends I T J S → yk_silent I T h → yk_silent J S h" yk_ends_at)
				(by taut a1)))
		(theorem F pub yk_ends_trans ((I T J S K R class)) #"yk_ends I T J S → yk_ends J S K R → yk_ends I T K R"
			(proof
				(a1 #"yk_ends I T J S → yk_silent I T h → yk_silent J S h" yk_ends_at)
				(b1 #"yk_ends J S K R → yk_silent J S h → yk_silent K R h" yk_ends_at)
				(t #"yk_ends I T J S ∧ yk_ends J S K R → yk_silent I T h → yk_silent K R h" (by taut a1 b1))
				(all #"yk_ends I T J S ∧ yk_ends J S K R → ∀ h (yk_silent I T h → yk_silent K R h)" (!! iald h t))
				(exp all)))
		# --The raw machine
		(def F yk_refines ((Q U N P T M class)) wff #"¬ ym_ub P T M → ¬ ym_ub Q U N ∧ refines (ym_traces Q U N) (ym_traces P T M)")
		(theorem F yk_refines_use ((Q U N P T M class)) #"yk_refines Q U N P T M → ¬ ym_ub P T M → ¬ ym_ub Q U N ∧ refines (ym_traces Q U N) (ym_traces P T M)" 'Lid)
		(theorem F pub yk_refines_id ((P T M class)) #"yk_refines P T M P T M"
			(proof
				(r #"refines (ym_traces P T M) (ym_traces P T M)" refines_id)
				(a #"¬ ym_ub P T M → ¬ ym_ub P T M ∧ refines (ym_traces P T M) (ym_traces P T M)" (by taut r))
				a))
		(theorem F pub yk_refines_trans ((Q U N P T M O V H class)) #"yk_refines Q U N P T M → yk_refines P T M O V H → yk_refines Q U N O V H"
			(proof
				(a1 #"yk_refines Q U N P T M → ¬ ym_ub P T M → ¬ ym_ub Q U N ∧ refines (ym_traces Q U N) (ym_traces P T M)" yk_refines_use)
				(b1 #"yk_refines P T M O V H → ¬ ym_ub O V H → ¬ ym_ub P T M ∧ refines (ym_traces P T M) (ym_traces O V H)" yk_refines_use)
				(r #"refines (ym_traces Q U N) (ym_traces P T M) → refines (ym_traces P T M) (ym_traces O V H) → refines (ym_traces Q U N) (ym_traces O V H)" refines_trans)
				(t #"yk_refines Q U N P T M → yk_refines P T M O V H → ¬ ym_ub O V H → ¬ ym_ub Q U N ∧ refines (ym_traces Q U N) (ym_traces O V H)" (by taut a1 b1 r))
				t))
		(theorem F pub yk_refines_one ((R Q U N P T M class)) #"yk_refines Q U N P T M → ¬ ym_ub P T M → yk_one R (ym_traces P T M) → yk_one R (ym_traces Q U N)"
			(proof
				(a1 #"yk_refines Q U N P T M → ¬ ym_ub P T M → ¬ ym_ub Q U N ∧ refines (ym_traces Q U N) (ym_traces P T M)" yk_refines_use)
				(o #"refines (ym_traces Q U N) (ym_traces P T M) → yk_one R (ym_traces P T M) → yk_one R (ym_traces Q U N)" yk_one_refines)
				(by taut a1 o)))
		(theorem F pub yk_refines_alone ((Q N P M class) (u c t b h set) (bound l s m set) (hn #"is_set N") (hm #"is_set M"))
			#"(ym_wf Q (adjoin_class empty_class (pair u c)) N ∧ ym_wf P (adjoin_class empty_class (pair t b)) M) ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yk_refines Q (adjoin_class empty_class (pair u c)) N P (adjoin_class empty_class (pair t b)) M → ∃ l ∃ s ∃ m (yb_layout Q l ∧ yq_at Q l c N s m h) → ∃ l ∃ s ∃ m (yb_layout P l ∧ yq_at P l b M s m h)"
			(proof
				(a1 #"yk_refines Q (adjoin_class empty_class (pair u c)) N P (adjoin_class empty_class (pair t b)) M → ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → ¬ ym_ub Q (adjoin_class empty_class (pair u c)) N ∧ refines (ym_traces Q (adjoin_class empty_class (pair u c)) N) (ym_traces P (adjoin_class empty_class (pair t b)) M)" yk_refines_use)
				(r #"refines (ym_traces Q (adjoin_class empty_class (pair u c)) N) (ym_traces P (adjoin_class empty_class (pair t b)) M) → h ∈ ym_traces Q (adjoin_class empty_class (pair u c)) N → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" yk_refines_at)
				(q #"ym_wf Q (adjoin_class empty_class (pair u c)) N → ¬ ym_ub Q (adjoin_class empty_class (pair u c)) N → (h ∈ ym_traces Q (adjoin_class empty_class (pair u c)) N ↔ ∃ l ∃ s ∃ m (yb_layout Q l ∧ yq_at Q l c N s m h))" (yq_trace_iff hn))
				(p #"ym_wf P (adjoin_class empty_class (pair t b)) M → ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → (h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M ↔ ∃ l ∃ s ∃ m (yb_layout P l ∧ yq_at P l b M s m h))" (yq_trace_iff hm))
				(by taut a1 r q p)))))
