(define-library (backend baseline proof elf-finish-patch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-gap)
		(prefix (only (backend baseline proof elf-finish-preserve) F) backend/baseline/proof/elf-finish-preserve:)
		(prefix (only (backend baseline proof elf-finish-room) F) backend/baseline/proof/elf-finish-room:)
		(prefix (only (backend baseline proof elf-finish-compiled) F) backend/baseline/proof/elf-finish-compiled:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-patch"))
		(import-unit F backend/baseline/proof/elf-finish-preserve:F)
		(import-unit F backend/baseline/proof/elf-finish-room:F)
		(import-unit F backend/baseline/proof/elf-finish-compiled:F)

		(define (size-get i w)
			`(yv_get_word m (ef_subarea a (La1i ,(bkM-nat i)) (La1i yz_nat8)
				(ef_field_fit ,(bkM-nat i) yz_nat8 ,(bkM-nat (- 178 i)) ,(bkM-gap i 8 186) (Lsyl anlr (Lsyl ya_area_size a)) l)) ,w))
		(theorem F ef_patch_gets ((M B Out N class))
			#"(ya_area B Out N ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ef_patch M B Out N → yw_get B (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) = N ∧ yw_get B (pAdd Out (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = N"
			`(:steps
				(m #"(ya_area B Out N ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ef_patch M B Out N → yi_memory B" anrl)
				(a #"(ya_area B Out N ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ef_patch M B Out N → ya_area B Out N" anll)
				(l #"(ya_area B Out N ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ef_patch M B Out N → ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))" anlr)
				(iand ,(size-get 152 '(Lsyl anl (Lsyl anrr anr))) ,(size-get 160 '(Lsyl anr (Lsyl anrr anr))))))
		(theorem F ef_patch_limit ((N class)) #"pNat N ∧ paLT N blc_most → ¬ paLT blc_most N"
			(proof (by lia :cert ((0 1)))))
		(theorem F pub ef_patch_ready ((M B Out N class))
			#"((yi_memory M ∧ ya_area M Out N) ∧ (¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) ∧ paLT N blc_most)) ∧ (ef_header M Out ∧ ef_patch M B Out N) → ef_ready M B Out N"
			(proof
				(a #"ya_area M Out N ∧ ef_patch M B Out N → ya_area B Out N" (ya_area_same (Lsyl anrl anr) anl))
				(u #"ya_area M Out N ∧ paLT N blc_most → ¬ paLT blc_most N" (Lsyl ef_patch_limit (iand (Lsyl anlr (Lsyl ya_area_size anl)) anr)))
				(h #"((yi_memory M ∧ ya_area M Out N) ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ (ef_header M Out ∧ ef_patch M B Out N) → ef_header B Out" ef_preserve)
				(b #"((yi_memory M ∧ ya_area M Out N) ∧ (¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) ∧ paLT N blc_most)) ∧ (ef_header M Out ∧ ef_patch M B Out N) → yi_memory B ∧ ya_area B Out N" (iand (Lsyl anl anrr) (Lsyl a (iand (Lsyl anr anll) anrr))))
				(iand anrr (iand anlr (iand (sylc ya_area_octets (anld b) (anrd b))
					(Lsyl ef_file (iand (iand b (iand (Lsyl anl anlr) (Lsyl u (iand (Lsyl anr anll) (Lsyl anr anlr)))))
						(iand (Lsyl h (iand (iand anll (Lsyl anl anlr)) anr)) (Lsyl ef_patch_gets (iand (iand (anrd b) (Lsyl anl anlr)) anrr))))))))))
		(theorem F ef_patch_buffer ((M B A Blocks Out End Pos class))
			#"((ef_layout M A Blocks Out End Pos ∧ ef_header M Out) ∧ paLT (yw_sub u40 Pos Out) blc_most) ∧ ef_patch M B Out (yw_sub u40 Pos Out) → ef_buffer M B A Out (yw_sub u40 Pos Out) ∧ ya_word B (pAdd A blf_pos) u8 Pos"
			(proof
				(r #"ef_layout M A Blocks Out End Pos → (yi_memory M ∧ ya_area M Out (yw_sub u40 Pos Out)) ∧ ¬ paLT (yw_sub u40 Pos Out) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))" (iand (iand (Lsyl anl anll) (anrd ef_room)) (Lsyl anlr ef_room)))
				(e #"((ef_layout M A Blocks Out End Pos ∧ ef_header M Out) ∧ paLT (yw_sub u40 Pos Out) blc_most) ∧ ef_patch M B Out (yw_sub u40 Pos Out) → ef_ready M B Out (yw_sub u40 Pos Out)" (Lsyl ef_patch_ready (iand (iand (Lsyl (anld r) (Lsyl anl anll)) (iand (Lsyl (anrd r) (Lsyl anl anll)) anlr)) (iand (Lsyl anr anll) anr))))
				(a #"((ef_layout M A Blocks Out End Pos ∧ ef_header M Out) ∧ paLT (yw_sub u40 Pos Out) blc_most) ∧ ef_patch M B Out (yw_sub u40 Pos Out) → (ya_area B Out (yw_sub u40 Pos Out) ∧ ya_area B A blc_size_arena) ∧ (ya_word B (pAdd A blf_pos) u8 Pos ∧ ya_word B (pAdd A blf_out) u8 Out)" (Lsyl ef_patch_arena (iand (Lsyl anl anll) anr)))
				(iand (iand (iand e (Lsyl anll a)) (iand (Lsyl anlr a) (Lsyl anrr a))) (Lsyl anrl a))))
		(theorem F pub ef_patched ((P L M H A Blocks Out End Pos class) (m set) (has #"blb_has P") (links #"yw_links P L") (h #"is_set H"))
			#"((ef_layout M A Blocks Out End Pos ∧ ef_header M Out) ∧ paLT (yw_sub u40 Pos Out) blc_most) ∧ ef_patch M m Out (yw_sub u40 Pos Out) → pair bln_compiled (pair (yp_1 A) (pair m H)) ∈ yk_until P L yk_all (ef_exits M H Out (yw_sub u40 Pos Out)) empty_class"
			'(Lsyl (ef_compiled has links h) ef_patch_buffer))
	))
