(define-library (backend baseline proof elf-finish-until)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof regs-calls) word-bits)
		(prefix (only (backend baseline proof elf-finish-refusal) F) backend/baseline/proof/elf-finish-refusal:)
		(prefix (only (backend baseline proof elf-finish-exits) F) backend/baseline/proof/elf-finish-exits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-until"))
		(import-unit F backend/baseline/proof/elf-finish-refusal:F)
		(import-unit F backend/baseline/proof/elf-finish-exits:F)

		(theorem F pub ef_part_until ((P L W E class)) #"yk_part P L W W E → W ⊆ yk_until P L yk_all E empty_class"
			(proof
				(p #"yk_part P L yk_all yk_all yk_all" (!! ys_part_all x b a m h k y))
				(s #"W ⊆ yk_until P L yk_all E (union_class W empty_class)" (ax_mp (iani sub_union_left yk_until_end) sub_trans))
				(c #"yk_part P L W W E → yk_part P L (inter_class yk_all W) (yk_until P L yk_all E (union_class W empty_class)) E"
					(ax_mp (iani inter_sub_right (iani s sub_refl)) yk_part_more))
				(l #"W ⊆ inter_class yk_all (yk_until P L yk_all E (union_class W empty_class))" (ax_mp (iani yk_sub_all s) sub_inter))
				(Lsyl sub_trans (iand (La1i l) (Lsyl yk_until_by (iand (La1i (iani p yk_sub_all)) c))))))
		(theorem F pub ef_safe_until ((P L W E class)) #"yk_safe P L W W E → W ⊆ yk_until P L yk_all E empty_class"
			'(Lsyl ef_part_until yk_safe_part))

		(theorem F ef_refused_sub ((M H Out N class)) #"¬ paLT N blc_most → ys_refused ⊆ ef_exits M H Out N"
			(proof
				(o #"x ∈ ys_refused ↔ ∃ c ∃ z (zOp c z x ∧ c = u1)" (bitr set_mem (!! relationBit c z)))
				(e #"zOp c z x → pair c z = x" (opsSym (bi1i pair_op)))
				(k #"¬ paLT N blc_most → zOp c z x ∧ c = u1 → x ∈ ef_exits M H Out N"
					(exp (sylc mem_eq1 (Lsyl e anrl) (Lsyl ef_exit_refused (iand anl anrr)))))
				(!! yk_sub x (exp (sylc (!! opsElim c (!! opsElim z k)) anl (Lsyl (bi1i o) anr))))))
		(theorem F ef_refused_more ((P L M H Out N class))
			#"¬ paLT N blc_most → yk_until P L yk_all ys_refused empty_class ⊆ yk_until P L yk_all (ef_exits M H Out N) empty_class"
			'(Lsyl yk_until_more (iand (iand (La1i sub_refl) ef_refused_sub) (La1i sub_refl))))
		(theorem F ef_reason () #"yb_bits u40 (Tb1 u4)" (word-bits 9))
		(theorem F pub ef_refused_until ((P L M H N A In Stop Blocks Count Opens Opens_end Out End Source class)
				(has #"blb_has P") (links #"yw_links P L ∧ yw_alone L") (m #"is_set M") (h #"is_set H"))
			#"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source ∧ ¬ paLT N blc_most → pair bln_refused (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) (sxd_cons (pr (yb_bv u40) (Tb1 u4)) mz))) (pair M H)) ∈ yk_until P L yk_all (ef_exits M H Out N) empty_class"
			(proof
				(w #"ef_W L A In Stop Blocks Count Opens Opens_end Out End Source ⊆ yk_until P L yk_all ys_refused empty_class" (ax_mp (ef_refusal has links) ef_safe_until))
				(a #"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → pair bln_refused (pair (sxd_from1 (sxd_cons (pr (yb_bv u40) A) (sxd_cons (pr (yb_bv u40) (Tb1 u4)) mz))) (pair M H)) ∈ ef_W L A In Stop Blocks Count Opens Opens_end Out End Source"
					(ef_at_refused m h (iand anl (iand anrl (iand anrr (La1i ef_reason))))))
				(sylc sub_mem (Lsyl sub_trans (iand (La1i w) (Lsyl ef_refused_more anr))) (Lsyl a anl))))
	))
