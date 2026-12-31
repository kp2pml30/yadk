(define-library (model yair raw octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw perform) F) model/yair/raw/perform:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/octets"))
		(import-unit F model/yair/raw/perform:F)
		# Each octet has an action, whatever the value
		(def F local yq_octet_range ((S I T P K D A C class) (dummy j b set)) wff
			#"∀ j (word_below K j → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S)")
		(theorem F yq_octet_range_at ((S I T P K D A C class) (j set) (bound b set))
			#"yq_octet_range S I T P K D A C → word_below K j → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S"
			(proof
				(h #"yq_octet_range S I T P K D A C → ∀ i (word_below K i → ∃ b pair (pAdd I i) (ym_action (ym_label T (ym_octet (pAdd P i)) ord_na b) D A C) ∈ S)" Lid)
				(by inst h j)))
		(theorem F yq_octet_range_prefix ((S I T P K D A C class))
			#"pNat K → yq_octet_range S I T P (ms K) D A C → yq_octet_range S I T P K D A C"
			(proof
				(n #"word_below K j → pNat j" (word_belowNat Lid))
				(l #"pNat K → paLT K (ms K)" ordLtSuccSelf)
				(t #"pNat j → paLT j K → paLT K (ms K) → paLT j (ms K)" ordTrans)
				(w #"pNat K → word_below K j → word_below (ms K) j" (by taut n l t (word_below K j) (word_below (ms K) j)))
				(a #"yq_octet_range S I T P (ms K) D A C → word_below (ms K) j → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (!! yq_octet_range_at b))
				(h #"pNat K ∧ yq_octet_range S I T P (ms K) D A C → word_below K j → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (by taut w a))
				(exp (!! iald j h))))
		(theorem F yq_mapped_zero ((M P class)) #"ym_mapped M P mz"
			(proof
				(n #"word_below mz j → pNat j" (word_belowNat Lid))
				(l #"pNat j → ¬ paLT j mz" ordZeroLeast)
				(h #"word_below mz j → value_defined M (pAdd P j)" (by taut n l (word_below mz j)))
				(!! ax_gen j h)))
		(theorem F yq_mapped_succ ((M P K class)) #"pNat K → ym_mapped M P K → value_defined M (pAdd P K) → ym_mapped M P (ms K)"
			(proof
				(n #"word_below (ms K) j → pNat j" (word_belowNat Lid))
				(l #"pNat j ∧ pNat K → paLT j (ms K) → j = K ∨ paLT j K" (by lia :cert ((0 1))))
				(s #"pNat K → word_below (ms K) j → j = K ∨ word_below K j" (by taut n l (word_below (ms K) j) (word_below K j)))
				(c #"j = K → (value_defined M (pAdd P j) ↔ value_defined M (pAdd P K))" (by congr))
				(m #"ym_mapped M P K → word_below K j → value_defined M (pAdd P j)" yq_mapped_at)
				(h #"pNat K ∧ ym_mapped M P K ∧ value_defined M (pAdd P K) → word_below (ms K) j → value_defined M (pAdd P j)" (by taut s c m))
				(exp (exp (!! iald j h)))))
		# The last action needs an address mapped at its own cut, hence also at entry
		(theorem F yq_octet_after ((G M W N F S I J T P D A C class) (m h b set))
			#"yq_ready G M W N F S I m h → yq_same G F S I m h J → pNat J → pair J (ym_action (ym_label T (ym_octet P) ord_na b) D A C) ∈ S → T = kind_read ∨ T = kind_write → is_set P → value_defined m P ∧ yq_same G F S I m h (ms J)"
			(proof
				(r #"yq_ready G M W N F S I m h → yq_path G F S I m h J v u → pNat J → yq_ready G M W N F S J v u" yq_path_ready)
				(b1 #"is_set b" set_is_set)
				(a #"yq_ready G M W N F S J v u → pair J (ym_action (ym_label T (ym_octet P) ord_na b) D A C) ∈ S → T = kind_read ∨ T = kind_write → is_set P ∧ is_set b → value_defined v P ∧ yq_same G F S J v u (ms J)" yq_perform_octet)
				(d #"ym_domain v = ym_domain m → is_set P → value_defined v P → value_defined m P" yq_domain_defined_set)
				(s #"yq_path G F S I m h J v u → ym_domain v = ym_domain m → yq_same G F S J v u (ms J) → yq_same G F S I m h (ms J)" yq_same_after)
				(k #"yq_ready G M W N F S I m h → yq_path G F S I m h J v u ∧ ym_domain v = ym_domain m → pNat J → pair J (ym_action (ym_label T (ym_octet P) ord_na b) D A C) ∈ S → T = kind_read ∨ T = kind_write → is_set P → value_defined m P ∧ yq_same G F S I m h (ms J)" (by taut r b1 a d s))
				(!! yq_same_elim v u k)))
		(theorem F yq_octet_last ((G M W N F S I T D A C class) (m h p k set))
			#"yq_ready G M W N F S I m h → yq_octet_range S I T p (ms k) D A C → T = kind_read ∨ T = kind_write → pNat k → yq_same G F S I m h (pAdd I k) → value_defined m (pAdd p k) ∧ yq_same G F S I m h (pAdd I (ms k))"
			(proof
				(a #"yq_octet_range S I T p (ms k) D A C → word_below (ms k) k → ∃ b pair (pAdd I k) (ym_action (ym_label T (ym_octet (pAdd p k)) ord_na b) D A C) ∈ S" (!! yq_octet_range_at b))
				(l #"pNat k → word_below (ms k) k" (iand lit_fin ordLtSuccSelf))
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(j #"pNat I → pNat k → pNat (pAdd I k)" pAddNat)
				(t #"pNat k → is_set (pAdd p k)" (ax_mp set_is_set yq_add_set))
				(o #"yq_ready G M W N F S I m h → yq_same G F S I m h (pAdd I k) → pNat (pAdd I k) → pair (pAdd I k) (ym_action (ym_label T (ym_octet (pAdd p k)) ord_na b) D A C) ∈ S → T = kind_read ∨ T = kind_write → is_set (pAdd p k) → value_defined m (pAdd p k) ∧ yq_same G F S I m h (ms (pAdd I k))" yq_octet_after)
				(f #"pair (pAdd I k) (ym_action (ym_label T (ym_octet (pAdd p k)) ord_na b) D A C) ∈ S → yq_ready G M W N F S I m h → yq_same G F S I m h (pAdd I k) → T = kind_read ∨ T = kind_write → pNat k → value_defined m (pAdd p k) ∧ yq_same G F S I m h (ms (pAdd I k))" (by taut n j t o))
				(g #"∃ b pair (pAdd I k) (ym_action (ym_label T (ym_octet (pAdd p k)) ord_na b) D A C) ∈ S → yq_ready G M W N F S I m h → yq_same G F S I m h (pAdd I k) → T = kind_read ∨ T = kind_write → pNat k → value_defined m (pAdd p k) ∧ yq_same G F S I m h (ms (pAdd I k))" (!! eex b f))
				(e #"pNat I → pNat k → pAdd I (ms k) = ms (pAdd I k)" pAddS)
				(c #"pAdd I (ms k) = ms (pAdd I k) → (yq_same G F S I m h (pAdd I (ms k)) ↔ yq_same G F S I m h (ms (pAdd I k)))" (by congr))
				(by taut a l n g e c)))
		# Induct on the number of actions starting at I
		(theorem F yq_range_congr ((G F S I T P K J D A C U H class))
			#"K = J → ((yq_octet_range S I T P K D A C → ym_mapped U P K ∧ yq_same G F S I U H (pAdd I K)) ↔ (yq_octet_range S I T P J D A C → ym_mapped U P J ∧ yq_same G F S I U H (pAdd I J)))"
			(proof (by congr)))
		(theorem F yq_range_zero ((G M W N F S I T D A C class) (m h p set))
			#"yq_ready G M W N F S I m h ∧ (T = kind_read ∨ T = kind_write) → yq_octet_range S I T p mz D A C → ym_mapped m p mz ∧ yq_same G F S I m h (pAdd I mz)"
			(proof
				(z #"ym_mapped m p mz" yq_mapped_zero)
				(s #"yq_ready G M W N F S I m h → yq_same G F S I m h I" (Lsyl yq_same_empty yq_ready_inv))
				(e #"yq_ready G M W N F S I m h → pAdd I mz = I" (Dadd02 yq_ready_nat))
				(c #"pAdd I mz = I → (yq_same G F S I m h (pAdd I mz) ↔ yq_same G F S I m h I)" (by congr))
				(by taut z s e c)))
		(theorem F yq_range_succ ((G M W N F S I T D A C class) (m h p k set))
			#"yq_ready G M W N F S I m h ∧ (T = kind_read ∨ T = kind_write) ∧ pNat k → (yq_octet_range S I T p k D A C → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)) → yq_octet_range S I T p (ms k) D A C → ym_mapped m p (ms k) ∧ yq_same G F S I m h (pAdd I (ms k))"
			(proof
				(r #"pNat k → yq_octet_range S I T p (ms k) D A C → yq_octet_range S I T p k D A C" yq_octet_range_prefix)
				(l #"yq_ready G M W N F S I m h → yq_octet_range S I T p (ms k) D A C → T = kind_read ∨ T = kind_write → pNat k → yq_same G F S I m h (pAdd I k) → value_defined m (pAdd p k) ∧ yq_same G F S I m h (pAdd I (ms k))" yq_octet_last)
				(s #"pNat k → ym_mapped m p k → value_defined m (pAdd p k) → ym_mapped m p (ms k)" yq_mapped_succ)
				(by taut r l s)))
		(theorem F yq_perform_range ((G M W N F S I T D A C class) (m h p k set))
			#"yq_ready G M W N F S I m h → yq_octet_range S I T p k D A C → T = kind_read ∨ T = kind_write → pNat k → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)"
			(proof
				(r #"yq_ready G M W N F S I m h ∧ (T = kind_read ∨ T = kind_write) → pNat k → yq_octet_range S I T p k D A C → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)"
					(!! interpIndD x y yq_range_congr yq_range_congr yq_range_congr yq_range_congr yq_range_zero yq_range_succ))
				(by taut r)))
		# Both kinds of list supply an action at each relative index
		(theorem F yq_range_part ((bound j v b set) (H wff) (Q (wff j b)) (S I B U T P K D A C class)
				(s #"H → word_below K j → ∃ v bytes_at U j v")
				(a #"bytes_at U j v ↔ word_below K j ∧ ∃ b (Q ∧ v = ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C)"))
			#"pNat I → yq_part S I B → B = U → H → yq_octet_range S I T P K D A C"
			(proof
				(n #"word_below K j → pNat j" (word_belowNat Lid))
				(e #"B = U → (bytes_at B j v ↔ bytes_at U j v)" (by congr))
				(p #"pNat I ∧ pNat j → yq_part S I B → bytes_at B j v → pair (pAdd I j) v ∈ S" yq_part_pair)
				(c #"v = ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C → (pair (pAdd I j) v ∈ S ↔ pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S)" (by congr))
				(f #"pair (pAdd I j) v ∈ S → Q ∧ v = ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C → pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (by taut c))
				(g #"pair (pAdd I j) v ∈ S → ∃ b (Q ∧ v = ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (!! eximd b f))
				(k #"pNat I ∧ yq_part S I B ∧ B = U → bytes_at U j v → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (by taut a n e p g))
				(r #"pNat I ∧ yq_part S I B ∧ B = U → ∃ v bytes_at U j v → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (!! opsElim v k))
				(h #"pNat I ∧ yq_part S I B ∧ B = U ∧ H → word_below K j → ∃ b pair (pAdd I j) (ym_action (ym_label T (ym_octet (pAdd P j)) ord_na b) D A C) ∈ S" (by taut r s))
				(exp (exp (exp (!! iald j h))))))
		(theorem F yq_perform_filled ((G M W N F S I B T Z A C class) (m h p k set))
			#"yq_ready G M W N F S I m h → yq_part S I B → bytes_seq Z k ∧ B = ym_filled T p k Z A C → T = kind_read ∨ T = kind_write → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)"
			(proof
				(i #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(n #"bytes_seq Z k → pNat k" bytes_nat)
				(q #"pNat I → yq_part S I B → B = ym_filled T p k Z A C → bytes_seq Z k → yq_octet_range S I T p k empty_class A C" (!! yq_range_part j v b (!! ym_filled_some j v) (!! ym_filled_at b)))
				(r #"yq_ready G M W N F S I m h → yq_octet_range S I T p k empty_class A C → T = kind_read ∨ T = kind_write → pNat k → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)" yq_perform_range)
				(by taut i n q r)))
		(theorem F yq_perform_fill ((G M W N F S I B Z A C class) (m h p k set))
			#"yq_ready G M W N F S I m h → yq_part S I B → ym_fill p k Z A C B → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)"
			(proof
				(f #"ym_fill p k Z A C B → bytes_seq Z k ∧ B = ym_filled kind_write p k Z A C" Lid)
				(t #"kind_write = kind_write" mEqId)
				(r #"yq_ready G M W N F S I m h → yq_part S I B → bytes_seq Z k ∧ B = ym_filled kind_write p k Z A C → kind_write = kind_read ∨ kind_write = kind_write → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)" yq_perform_filled)
				(by taut f t r)))
		(theorem F yq_perform_take ((G M W N F S I B Z A C class) (m h p k set))
			#"yq_ready G M W N F S I m h → yq_part S I B → ym_take p k Z A C B → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)"
			(proof
				(f #"ym_take p k Z A C B → bytes_seq Z k ∧ B = ym_filled kind_read p k Z A C" Lid)
				(t #"kind_read = kind_read" mEqId)
				(r #"yq_ready G M W N F S I m h → yq_part S I B → bytes_seq Z k ∧ B = ym_filled kind_read p k Z A C → kind_read = kind_read ∨ kind_read = kind_write → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)" yq_perform_filled)
				(by taut f t r)))
		(theorem F yq_perform_octets ((G M W N F S I B T D A C class) (m h p k y set))
			#"yq_ready G M W N F S I m h → yq_part S I B → B = ym_octets T p k ord_na y D A C → T = kind_read ∨ T = kind_write → pNat k ∧ pNat y → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)"
			(proof
				(i #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(q #"pNat I → yq_part S I B → B = ym_octets T p k ord_na y D A C → pNat y → yq_octet_range S I T p k D A C" (!! yq_range_part j v b (!! ym_octets_some v) (!! ym_octets_at b)))
				(r #"yq_ready G M W N F S I m h → yq_octet_range S I T p k D A C → T = kind_read ∨ T = kind_write → pNat k → ym_mapped m p k ∧ yq_same G F S I m h (pAdd I k)" yq_perform_range)
				(by taut i q r)))
	))
