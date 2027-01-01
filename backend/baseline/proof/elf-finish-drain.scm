(define-library (backend baseline proof elf-finish-drain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof closed) list-proof)
		(only (backend baseline proof regs-calls) set-list)
		(prefix (only (backend baseline proof elf-finish-cursor) F) backend/baseline/proof/elf-finish-cursor:)
		(prefix (only (backend baseline proof elf-finish-until) F) backend/baseline/proof/elf-finish-until:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-drain"))
		(import-unit F backend/baseline/proof/elf-finish-cursor:F)
		(import-unit F backend/baseline/proof/elf-finish-until:F)

		(def F ef_buffer ((M B A Out N class)) wff
			#"(ef_ready M B Out N ∧ ya_area B Out N) ∧ (ya_area B A blc_size_arena ∧ ya_word B (pAdd A blf_out) u8 Out)")
		(def F local ef_draining ((M B H A Out N I T class)) wff
			#"ef_buffer M B A Out N ∧ ef_cursor (bytes_slice B Out N) N H I T")
		(theorem F ef_buffer_size ((M B A Out N class))
			#"ef_buffer M B A Out N → pNat N ∧ paLT N blc_most"
			'(iand (Lsyl anlr (Lsyl ya_area_size anlr)) (Lsyl anr (Lsyl anrl anll))))
		(theorem F ef_drain_bits ((M B H A Out N I T class))
			#"ef_draining M B H A Out N I T → yb_bits u40 I ∧ (yb_bits u40 A ∧ yb_bits u40 N)"
			(proof
				(n #"ef_draining M B H A Out N I T → yb_bits u40 N" (Lsyl ef_small_word (Lsyl ef_buffer_size anl)))
				(i #"ef_draining M B H A Out N I T → pNat I ∧ ¬ paLT N I" anrl)
				(iand (Lsyl yz_less_bits (iand (iand n (anld i)) (anrd i))) (iand (Lsyl yp_bits (Lsyl anrl anl)) n))))
		(theorem F ef_drain_area ((M B H A Out N I T class))
			#"ef_draining M B H A Out N I T → ya_area B (yw_add u40 Out I) (yw_sub u40 N I)"
			'(Lsyl anrl (Lsyl ef_request (iand (iand (Lsyl anlr anl) (anrd (Lsyl ef_buffer_size anl))) anrl))))

		# The walk tests the sign bit before testing for a zero write
		(theorem F ef_drain_reply ((M B H A Out N I T R class))
			#"(ef_draining M B H A Out N I T ∧ paLT I N) ∧ yi_result (yw_sub u40 N I) R → (¬ paLT R u8000000000000000 → linux_amd64_error R) ∧ (paLT R u8000000000000000 ∧ ¬ R = mz → ef_advance N I R)"
			'(Lsyl ef_reply (iand (iand (Lsyl ef_buffer_size (Lsyl anl anll)) (iand (Lsyl anl (Lsyl anrl anll)) anlr)) anr)))
		(theorem F ef_drain_zero ((M H A Out N class) (m i h r set))
			#"(((ef_draining M m H A Out N i h ∧ paLT i N) ∧ yi_result (yw_sub u40 N i) r) ∧ paLT r u8000000000000000) ∧ r = mz → pair u2 (pair m (ef_sent m Out N i r h)) ∈ ef_exits M H Out N"
			'(Lsyl ef_loop_failed (iand (Lsyl (iand anll anr) (Lsyl anll anll)) (iand (Lsyl anlr anll) (orld anr)))))
		(theorem F ef_drain_error ((M H A Out N class) (m i h r set))
			#"((ef_draining M m H A Out N i h ∧ paLT i N) ∧ yi_result (yw_sub u40 N i) r) ∧ ¬ paLT r u8000000000000000 → pair u2 (pair m (ef_sent m Out N i r h)) ∈ ef_exits M H Out N"
			'(Lsyl ef_loop_failed (iand (Lsyl (iand anll anr) (Lsyl anll anl)) (iand (Lsyl anlr anl) (orrd (Lmpd anr (anld (Lsyl ef_drain_reply anl))))))))
		(theorem F ef_drain_next ((M H A Out N class) (m i h r set))
			#"(((ef_draining M m H A Out N i h ∧ paLT i N) ∧ yi_result (yw_sub u40 N i) r) ∧ paLT r u8000000000000000) ∧ ¬ r = mz → pair bln_drain (pair (rl_3 (yw_add u40 i r) A N) (pair m (ef_sent m Out N i r h))) ∈ ef_loop m H A Out N"
			(proof
				(c #"ef_draining M m H A Out N i h → (ya_area m Out N ∧ paLT N blc_most) ∧ ef_cursor (bytes_slice m Out N) N H i h" (iand (iand (Lsyl anlr anl) (anrd (Lsyl ef_buffer_size anl))) anr))
				(Lsyl ef_loop_next (iand (Lsyl c (Lsyl anll anll)) (iand (La1i set_is_set) (Lmpd (iand anlr anr) (anrd (Lsyl ef_drain_reply anll))))))))
		(theorem F ef_drain_done ((M H A Out N class) (m i h set))
			#"ef_draining M m H A Out N i h ∧ ¬ paLT i N → pair mz (pair m h) ∈ ef_exits M H Out N"
			'(Lsyl ef_loop_done (iand (iand (Lsyl anll anll) anlr) anr)))

		(theorem F ef_drain_env ((I A N class) (Q wff)) #"Q → yi_env (rl_3 I A N)"
			`(yg_env ,(list-proof '(i a n))))
		(theorem F ef_drain_body ((P L M H A Out N class) (m i h set) (has #"blb_has P"))
			#"ef_draining M m H A Out N i h → yi_body P L (ef_loop m H A Out N) (ef_exits M H Out N) (rl_3 i A N) blb_drain m h"
			(proof
				(b #"ef_draining M m H A Out N i h → yb_bits u40 i ∧ (yb_bits u40 A ∧ yb_bits u40 N)" ef_drain_bits)
				(mem #"ef_draining M m H A Out N i h → yi_memory m" (Lsyl anll (Lsyl anll anl)))
				(p1 #"ef_draining M m H A Out N i h → yz_is (rl_3 i A N) u1 u40 i" (Lsyl rl_3_1 (anld b)))
				(p2 #"ef_draining M m H A Out N i h → yz_is (rl_3 i A N) u2 u40 A" (Lsyl rl_3_2 (Lsyl anrl b)))
				(p3 #"ef_draining M m H A Out N i h → yz_is (rl_3 i A N) (Tb1 u1) u40 N" (Lsyl rl_3_3 (Lsyl anrr b)))
				(w #"ef_draining M m H A Out N i h → ya_word m (pAdd A blf_out) u8 Out" (Lsyl anrr anl))
				(!! yw_drain r n has ef_drain_env mem p1 p2 (Lsyl anrl anl) p3 (yz_lift w) (yz_lift ef_drain_area) ef_drain_zero ef_drain_next ef_drain_error ef_drain_done)))

		# Match the actual environment and body of a block from the loop
		(theorem F ef_drain_types ((M H A Out N class) (m i h set))
			#"ef_draining M m H A Out N i h → yb_types (rl_3 i A N) = sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))"
			(proof
				(a #"ef_draining M m H A Out N i h → is_set A" (Lsyl yn_number (yz_nat (Lsyl anrl ef_drain_bits))))
				(n #"ef_draining M m H A Out N i h → is_set N" (Lsyl yn_number (yz_nat (Lsyl anrr ef_drain_bits))))
				(yg_types_from1 (yg_types_cons ym_pair_set (La1i set_is_set) (yg_types_cons ym_pair_set a (yg_types_cons ym_pair_set n (La1i yg_types_none)))))))
		(theorem F ef_drain_type_set () #"is_set (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))))"
			`(yz_set_from1 ,(set-list 3 'ym_pair_set)))
		(theorem F ef_drain_use ((P L M H A Out N class) (m i h q y v w t set) (has #"blb_has P") (links #"yw_links P L"))
			#"(ef_buffer M m A Out N ∧ (pr q (pr (yb_types y) t) ∈ P ∧ q = bln_drain)) → pair y (pair v w) = pair (rl_3 i A N) (pair m h) ∧ ef_cursor (bytes_slice m Out N) N H i h → yk_body P L (ef_loop m H A Out N) (ef_exits M H Out N) y t v w"
			(proof
				(u #"pair y (pair v w) = pair (rl_3 i A N) (pair m h) ∧ ef_draining M m H A Out N i h → yi_env P → q = bln_drain → pr q (pr (yb_types y) t) ∈ P → yi_body P L (ef_loop m H A Out N) (ef_exits M H Out N) y t v w"
					(yg_use (ax_mp has blb_at_drain) ef_drain_type_set ym_pair_set rl_3_set ef_drain_types (ef_drain_body has)))
				(e #"yi_env P" (ax_mp links yp_links))
				(exp (Lsyl yk_of_safe (Lmpd (Lsyl anrl anl) (Lmpd (Lsyl anrr anl) (sylc u (iand anrl (iand anll anrr)) (La1i e))))))))
		(theorem F ef_drain_at ((H A Out N class) (m q y v w set) (bound i h set))
			#"pair q (pair y (pair v w)) ∈ ef_loop m H A Out N → q = bln_drain ∧ ∃ i ∃ h (pair y (pair v w) = pair (rl_3 i A N) (pair m h) ∧ ef_cursor (bytes_slice m Out N) N H i h)"
			(proof
				(c #"z = pair y (pair v w) → (pair q z ∈ ef_loop m H A Out N ↔ pair q (pair y (pair v w)) ∈ ef_loop m H A Out N)" (by congr))
				(b #"z = pair y (pair v w) → (z = pair (rl_3 i A N) (pair m h) ↔ pair y (pair v w) = pair (rl_3 i A N) (pair m h))" (by congr))
				(d #"z = pair y (pair v w) → (∃ i ∃ h (z = pair (rl_3 i A N) (pair m h) ∧ ef_cursor (bytes_slice m Out N) N H i h) ↔ ∃ i ∃ h (pair y (pair v w) = pair (rl_3 i A N) (pair m h) ∧ ef_cursor (bytes_slice m Out N) N H i h))" (!! exeqd i (!! exeqd h (aneq1d b))))
				(k #"pair q (pair y (pair v w)) ∈ ef_loop m H A Out N ∧ z = pair y (pair v w) → q = bln_drain ∧ ∃ i ∃ h (z = pair (rl_3 i A N) (pair m h) ∧ ef_cursor (bytes_slice m Out N) N H i h)" (Lsyl (bi1i (!! ef_loop_at i h)) (mpbird (Lsyl c anr) anl)))
				(!! opsUse z (La1i ym_pair_set) (iand (anld k) (mpbid (Lsyl d anr) (anrd k))))))
		(theorem F ef_drain_block ((P L M H A Out N class) (m q y v w t set) (has #"blb_has P") (links #"yw_links P L"))
			#"ef_buffer M m A Out N → pr q (pr (yb_types y) t) ∈ P ∧ pair q (pair y (pair v w)) ∈ ef_loop m H A Out N → yk_body P L (ef_loop m H A Out N) (ef_exits M H Out N) y t v w"
			(proof
				(a #"pair q (pair y (pair v w)) ∈ ef_loop m H A Out N → q = bln_drain ∧ ∃ i ∃ h (pair y (pair v w) = pair (rl_3 i A N) (pair m h) ∧ ef_cursor (bytes_slice m Out N) N H i h)" (!! ef_drain_at i h))
				(exp (sylc (!! opsElim i (!! opsElim h (ef_drain_use has links))) (iand anl (iand anrl (Lsyl (anld a) anrr))) (Lsyl (anrd a) anrr)))))
		(theorem F pub ef_drain_closed ((P L M H A Out N class) (m set) (has #"blb_has P") (links #"yw_links P L"))
			#"ef_buffer M m A Out N → ef_loop m H A Out N ⊆ yk_until P L yk_all (ef_exits M H Out N) empty_class"
			'(Lsyl ef_part_until (!! yk_part_by q y v w t (ef_drain_block has links))))
		(theorem F pub ef_drain ((P L M H A Out N class) (m set) (has #"blb_has P") (links #"yw_links P L") (h #"is_set H"))
			#"ef_buffer M m A Out N → pair bln_drain (pair (rl_3 mz A N) (pair m H)) ∈ yk_until P L yk_all (ef_exits M H Out N) empty_class"
			'(sylc sub_mem (ef_drain_closed has links) (Lsyl ef_loop_zero (iand (anld ef_buffer_size) (La1i h)))))
	))
