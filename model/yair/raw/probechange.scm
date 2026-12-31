(define-library (model yair raw probechange)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probeset) F) model/yair/raw/probeset:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probechange"))
		(import-unit F model/yair/raw/probeset:F)
		# Either the original list stays at the cut or the new reads of both targets agree on locations
		(def F local yc_alternate ((M W N class) (v k a set) (dummy z p set)) wff
			#"∃ z ∃ p (yq_target a z p ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k z p))")
		(theorem F yc_alternate_def ((M W N class) (v k a set) (bound z p set))
			#"yc_alternate M W N v k a ↔ ∃ z ∃ p (yq_target a z p ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k z p))" 'Lbiid)
		(theorem F yc_alternate_congr ((M W N T H class) (v k a set))
			#"W = T ∧ N = H → (yc_alternate M W N v k a ↔ yc_alternate M T H v k a)" (proof (by congr)))
		(theorem F yc_alternate_of ((M W N class) (v k a z p set))
			#"yq_target a z p ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k z p) → yc_alternate M W N v k a"
			(proof
				(h #"yq_target a z p ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k z p) → yq_target a z p ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k z p)" Lid)
				(by exi h z p)))
		(theorem F yc_alternate_quiet ((M W N G D C E K class) (u v k set) (hk #"is_set K"))
			#"yq_target u v k → u = ym_state G D C E W N K → yc_alternate M W N v k u"
			(proof
				(t #"yq_target u v k → u = ym_state G D C E W N K → W = v ∧ N = k" (yq_target_align hk))
				(c #"W = v ∧ N = k → v = W ∧ k = N" (iand (opsSym anl) (opsSym anr)))
				(a #"yq_target u v k ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k v k) → yc_alternate M W N v k u" yc_alternate_of)
				(by taut t c a)))
		(theorem F yc_target_shift ((M W N G D C E S J K Z P class) (u v k set) (hk #"is_set K"))
			#"yq_target u v k → u = ym_state G D C E S J K → yc_shift M W N S J Z P → yc_shift M W N v k Z P"
			(proof
				(t #"yq_target u v k → u = ym_state G D C E S J K → S = v ∧ J = k" (yq_target_align hk))
				(c #"S = v ∧ J = k → (yc_shift M W N S J Z P ↔ yc_shift M W N v k Z P)" (by congr))
				(by taut t c)))
		(theorem F yc_alternate_same ((M W N G D C E A I K R class) (u v k set) (hk #"is_set K"))
			#"yq_target u v k → seq_of W N seq_univ → u = ym_state G D C E (bytes_cat W N A) (pAdd N I) K → yc_block M W N A I A I R → yc_alternate M W N v k u"
			(proof
				(s #"seq_of W N seq_univ → yc_block M W N A I A I R → yc_shift M W N (bytes_cat W N A) (pAdd N I) (bytes_cat W N A) (pAdd N I)" yc_block_shift)
				(t #"yq_target u v k → u = ym_state G D C E (bytes_cat W N A) (pAdd N I) K → bytes_cat W N A = v ∧ pAdd N I = k" (yq_target_align hk))
				(c #"bytes_cat W N A = v ∧ pAdd N I = k → (yc_shift M W N (bytes_cat W N A) (pAdd N I) (bytes_cat W N A) (pAdd N I) ↔ yc_shift M W N v k v k)" (by congr))
				(a #"yq_target u v k ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k v k) → yc_alternate M W N v k u" yc_alternate_of)
				(by taut s t c a)))
		# Choose the new state after the list of actions and its length are sets
		(theorem F yc_alternate_pack ((M W N G D Z P class) (v k c e l set) (bound a set))
			#"is_set G ∧ is_set D → seq_of Z P seq_univ → yc_shift M W N v k Z P → ∃ a (a = ym_state G D c e Z P l ∧ yc_alternate M W N v k a)"
			(proof
				(t #"is_set G ∧ is_set D → a = ym_state G D c e z p l → yq_target a z p" yc_target_of)
				(b #"yq_target a z p ∧ ((v = W ∧ k = N) ∨ yc_shift M W N v k z p) → yc_alternate M W N v k a" yc_alternate_of)
				(i #"z = Z ∧ p = P → (a = ym_state G D c e z p l ↔ a = ym_state G D c e Z P l)" (by congr))
				(q #"z = Z ∧ p = P → (yc_shift M W N v k z p ↔ yc_shift M W N v k Z P)" (by congr))
				(h #"z = Z ∧ p = P → a = ym_state G D c e Z P l → is_set G ∧ is_set D → yc_shift M W N v k Z P → yc_alternate M W N v k a" (by taut t b i q))
				(r #"seq_of Z P seq_univ → a = ym_state G D c e Z P l → is_set G ∧ is_set D → yc_shift M W N v k Z P → yc_alternate M W N v k a" (Lsyl (!! yq_end_sets z p h) yc_seq_sets))
				(f #"(is_set G ∧ is_set D) ∧ seq_of Z P seq_univ ∧ yc_shift M W N v k Z P → a = ym_state G D c e Z P l → a = ym_state G D c e Z P l ∧ yc_alternate M W N v k a" (by taut r))
				(g #"(is_set G ∧ is_set D) ∧ seq_of Z P seq_univ ∧ yc_shift M W N v k Z P → ∃ a a = ym_state G D c e Z P l → ∃ a (a = ym_state G D c e Z P l ∧ yc_alternate M W N v k a)" (!! eximd a f))
				(s #"is_set (ym_state G D c e Z P l)" ym_pair_set)
				(exp (exp (Lmpd (La1i s) g)))))
		(theorem F yc_alternate_new ((M W N G D A I B J R V class) (u v k c e l g x set) (bound a set))
			#"yq_target u v k → seq_of W N seq_univ → u = ym_state G D c e (bytes_cat W N A) (pAdd N I) l → yc_block M W N A I B J R → ∃ a (a = ym_state (yb_set g x V) D c e (bytes_cat W N B) (pAdd N J) l ∧ yc_alternate M W N v k a)"
			(proof
				(y #"is_set (yb_set g x V)" (ax_mp set_is_set yc_set_update))
				(d #"yq_target u v k → u = ym_state G D c e (bytes_cat W N A) (pAdd N I) l → is_set D" (yc_target_deps set_is_set))
				(b #"yc_block M W N A I B J R → seq_of B J seq_univ" yc_block_seq_r)
				(q #"seq_of W N seq_univ → seq_of B J seq_univ → seq_of (bytes_cat W N B) (pAdd N J) seq_univ" seq_catSeq)
				(s #"seq_of W N seq_univ → yc_block M W N A I B J R → yc_shift M W N (bytes_cat W N A) (pAdd N I) (bytes_cat W N B) (pAdd N J)" yc_block_shift)
				(t #"yq_target u v k → u = ym_state G D c e (bytes_cat W N A) (pAdd N I) l → yc_shift M W N (bytes_cat W N A) (pAdd N I) (bytes_cat W N B) (pAdd N J) → yc_shift M W N v k (bytes_cat W N B) (pAdd N J)" (yc_target_shift set_is_set))
				(p #"is_set (yb_set g x V) ∧ is_set D → seq_of (bytes_cat W N B) (pAdd N J) seq_univ → yc_shift M W N v k (bytes_cat W N B) (pAdd N J) → ∃ a (a = ym_state (yb_set g x V) D c e (bytes_cat W N B) (pAdd N J) l ∧ yc_alternate M W N v k a)" (!! yc_alternate_pack a))
				(by taut y d b q s t p)))
	))
