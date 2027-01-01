(define-library (backend baseline proof loop-end-sizes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-gap bkM-add)
		(prefix (only (backend baseline proof elf-finish-patch) F) backend/baseline/proof/elf-finish-patch:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-sizes"))
		(import-unit F backend/baseline/proof/elf-finish-patch:F)

		(define (lce_size_quad i offset get)
			`(mEqTrd (Lsyl ef_quad_offset (La1i ,offset))
				(ef_file_quad anrl anll (La1i ,(bkM-nat i))
					(ef_field_fit ,(bkM-nat i) yz_nat8 ,(bkM-nat (- 178 i)) ,(bkM-gap i 8 186)
						(Lsyl anlr (Lsyl ya_area_size anll)) anlr) ,get)))
		(theorem F pub lce_sizes ((M R H K class))
			#"(ya_area R H K ∧ ¬ paLT K blc_head_size) ∧ ef_patch M R H K → x_elfQuad (bytes_slice R H K) (pAdd x_elf78 u20) = K ∧ x_elfQuad (bytes_slice R H K) (pAdd x_elf78 (pAdd u20 u8)) = K"
			`(:steps
				(a #"pAdd x_elf78 u20 = blf_elf_code_size" ,(bkM-add 120 32))
				(b #"pAdd x_elf78 (pAdd u20 u8) = blf_elf_code_size_too"
					(mEqTr (ax_mp ,(bkM-add 32 8) Taddeq2) ,(bkM-add 120 40)))
				(g #"(ya_area R H K ∧ ¬ paLT K blc_head_size) ∧ ef_patch M R H K → yw_get R (pAdd H blf_elf_code_size) = K ∧ yw_get R (pAdd H blf_elf_code_size_too) = K" ef_patch_gets)
				(iand ,(lce_size_quad 152 'a '(anld g)) ,(lce_size_quad 160 'b '(anrd g)))))
	))
