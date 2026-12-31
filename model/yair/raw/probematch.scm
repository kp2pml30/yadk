(define-library (model yair raw probematch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probecut) F) model/yair/raw/probecut:)
		(prefix (only (model yair raw detpath) F) model/yair/raw/detpath:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probematch"))
		(import-unit F model/yair/raw/probecut:F)
		(import-unit F model/yair/raw/detpath:F)
		# The match at a cut uses the same memory and trace as the sequential execution
		(theorem F yc_match_inv ((P L B M G F class) (s w n m h set) (hm #"is_set M"))
			#"yq_target s w n → seq_of w n seq_univ → yq_at P L B M s m h → yq_match P L B M G F s n → yq_inv G F n m h"
			(proof
				(u #"yq_target s w n → seq_of w n seq_univ → yq_at P L B M s m h → yq_at P L B M s v r → m = v ∧ h = r" (yd_at_unique hm))
				(c #"m = v ∧ h = r → (yq_inv G F n m h ↔ yq_inv G F n v r)" (by congr))
				(p #"yq_target s w n ∧ seq_of w n seq_univ ∧ yq_at P L B M s m h → yq_at P L B M s v r ∧ yq_inv G F n v r → yq_inv G F n m h" (by taut u c))
				(exp (exp (!! opsElim v (!! opsElim r p))))))
		# Simulate the prefix against any graph whose action sequence includes it
		(theorem F yc_cut_match ((P M G W N F class) (l t b s w n m h set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_graph G M W N F → yq_included w W → yq_inv G F n m h"
			(proof
				(a #"yc_safe P l M t b → ym_wf P (adjoin_class empty_class (pair t b)) M" yc_safe_wf)
				(q #"yc_cut P l M b s w n → yq_target s w n" yc_cut_target)
				(d #"yc_cut P l M b s w n → seq_of w n seq_univ" yc_cut_seq)
				(z #"yq_graph G M W N F → ym_wf P (adjoin_class empty_class (pair t b)) M → yq_inv G F mz M mz" yq_inv_zero)
				(r #"yq_graph G M W N F → yq_inv G F mz M mz → ym_at P l (ym_ever g M) b s → yq_target s w n → yq_included w W → yq_match P l b M G F s n" (yq_simulate hm))
				(i #"yq_target s w n → seq_of w n seq_univ → yq_at P l b M s m h → yq_match P l b M G F s n → yq_inv G F n m h" (yc_match_inv hm))
				(p #"yc_safe P l M t b ∧ yc_cut P l M b s w n → ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b s ∧ yq_graph g M w n f → yq_at P l b M s m h → yq_graph G M W N F → yq_included w W → yq_inv G F n m h" (by taut a q d z r i))
				(e #"yc_safe P l M t b → yc_cut P l M b s w n → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b s ∧ yq_graph g M w n f)" (!! yc_cut_graph g f))
				(exp (Lmpd (imp e) (!! opsElim g (!! opsElim f p))))))
		(theorem F yc_traces_is ((P T M class) (h set) (bound l g set))
			#"h ∈ ym_traces P T M ↔ ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h)"
			(proof
				(c #"x = h → (∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g x) ↔ ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h))" (by congr))
				(!! in_abs x c)))
		(theorem F yc_trace_of ((P T M class) (l g h set))
			#"(yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h → h ∈ ym_traces P T M"
			(proof
				(a #"x = l → (yb_layout P x ↔ yb_layout P l)" (by congr))
				(b #"x = l ∧ y = g → (ym_runs P x T M y ↔ ym_runs P l T M g)" yc_runs_congr)
				(c #"y = g → (ym_trace y h ↔ ym_trace g h)" (by congr))
				(d #"(yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h ∧ x = l → y = g → (yb_layout P x ∧ ym_runs P x T M y) ∧ ym_trace y h" (by taut a b c))
				(r #"(yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h → x = l → ∃ y ((yb_layout P x ∧ ym_runs P x T M y) ∧ ym_trace y h)" (exp (Lmpd (La1i set_is_set) (!! eximd y d))))
				(e #"(yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h → ∃ x ∃ y ((yb_layout P x ∧ ym_runs P x T M y) ∧ ym_trace y h)" (Lmpd (La1i set_is_set) (!! eximd x r)))
				(sylibr (!! yc_traces_is x y) e)))
		(theorem F yc_cut_trace ((P M class) (l t b s w n m h set) (hm #"is_set M"))
			#"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M"
			(proof
				(a #"yc_safe P l M t b → yb_layout P l" yc_safe_layout)
				(i #"yq_included w w" yq_included_refl)
				(r #"yc_safe P l M t b → yc_cut P l M b s w n → yq_at P l b M s m h → yq_graph g M w n f → yq_included w w → yq_inv g f n m h" (yc_cut_match hm))
				(d #"yq_graph g M w n f → yq_inv g f n m h → ym_trace g h" yq_inv_end)
				(t1 #"(yb_layout P l ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g) ∧ ym_trace g h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" yc_trace_of)
				(p #"yc_safe P l M t b ∧ yc_cut P l M b s w n → ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b s ∧ yq_graph g M w n f → yq_at P l b M s m h → h ∈ ym_traces P (adjoin_class empty_class (pair t b)) M" (by taut a i r d t1))
				(e #"yc_safe P l M t b → yc_cut P l M b s w n → ∃ g ∃ f (ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ ym_at P l (ym_ever g M) b s ∧ yq_graph g M w n f)" (!! yc_cut_graph g f))
				(exp (Lmpd (imp e) (!! opsElim g (!! opsElim f p))))))
	))
