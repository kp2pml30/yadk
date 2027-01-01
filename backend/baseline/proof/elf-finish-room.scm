(define-library (backend baseline proof elf-finish-room)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof elf-finish-layout) F) backend/baseline/proof/elf-finish-layout:)
		(prefix (only (backend baseline proof elf-finish-advance) F) backend/baseline/proof/elf-finish-advance:)
		(prefix (only (backend baseline proof elf-finish-exits) F) backend/baseline/proof/elf-finish-exits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-room"))
		(import-unit F backend/baseline/proof/elf-finish-layout:F)
		(import-unit F backend/baseline/proof/elf-finish-advance:F)
		(import-unit F backend/baseline/proof/elf-finish-exits:F)

		(theorem F ef_room_bound ((Out N Pos class))
			#"(pNat Out ∧ pNat N) ∧ (pAdd Out N = Pos ∧ ¬ paLT Pos (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))))) → ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))"
			(proof
				(c #"pAdd Out N = Pos → (¬ paLT (pAdd Out N) (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ↔ ¬ paLT Pos (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))))" (by congr))
				(l #"(pNat Out ∧ pNat N) ∧ ¬ paLT (pAdd Out N) (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) → ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))" (by lia :cert ((0 1))))
				(Lsyl l (iand anl (mpbird (Lsyl c anrl) anrr)))))
		(theorem F pub ef_room ((M A Blocks Out End Pos class))
			#"ef_layout M A Blocks Out End Pos → (pAdd Out (yw_sub u40 Pos Out) = Pos ∧ ¬ paLT (yw_sub u40 Pos Out) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) ∧ ya_area M Out (yw_sub u40 Pos Out)"
			(proof
				(o #"ef_layout M A Blocks Out End Pos → yb_bits u40 Out" (yz_word_bits (Lsyl anr anlr)))
				(p #"ef_layout M A Blocks Out End Pos → yb_bits u40 Pos" (yz_word_bits (Lsyl anl anlr)))
				(b #"ef_layout M A Blocks Out End Pos → ¬ paLT Pos (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))))" (Lsyl anl anrr))
				(l #"(pNat Out ∧ pNat Pos) ∧ ¬ paLT Pos (pAdd Out (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))) → ¬ paLT Pos Out" (by lia :cert ((0 1))))
				(d #"ef_layout M A Blocks Out End Pos → yb_bits u40 (yw_sub u40 Pos Out) ∧ pAdd Out (yw_sub u40 Pos Out) = Pos" (Lsyl ef_sub_exact (iand (iand p o) (Lsyl l (iand (iand (yz_nat o) (yz_nat p)) b)))))
				(n #"ef_layout M A Blocks Out End Pos → pNat (yw_sub u40 Pos Out)" (yz_nat (anld d)))
				(u #"ef_layout M A Blocks Out End Pos → ¬ paLT End (pAdd Out (yw_sub u40 Pos Out))" (mpbird (noteqd (Lsyl ordLtCongR (anrd d))) (Lsyl anr anrr)))
				(iand (iand (anrd d) (Lsyl ef_room_bound (iand (iand (yz_nat o) n) (iand (anrd d) b)))) (yv_piece_by n (Lsyl anl anrl) (yz_nat o) (Lsyl anrl anrl) u))))

		(theorem F ef_room_first ((M Out N class))
			#"ya_area M Out N ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) → ya_area M Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u2))))))"
			`(:steps
				(l #"(pNat Out ∧ pNat N) ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) → ¬ paLT (pAdd Out N) (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u2)))))))" (by lia :cert ((0 1))))
				(!! ys_area_part x y anl (Lsyl anll (Lsyl ya_area_size anl)) (La1i ,(bkM-nat 168)) (Lsyl ordIrrefl (Lsyl anll (Lsyl ya_area_size anl))) (Lsyl l (iand (Lsyl anl (Lsyl ya_area_size anl)) anr)))))
		(theorem F pub ef_patch_room ((M A Blocks Out End Pos class))
			#"ef_layout M A Blocks Out End Pos → ya_area M Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u2)))))) ∧ ya_apart (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) u10 A blc_size_arena"
			`(:steps
				(a #"ef_layout M A Blocks Out End Pos → pNat A" (Lsyl yp_base (Lsyl anr anll)))
				(o #"ef_layout M A Blocks Out End Pos → pNat Out" (yz_nat (yz_word_bits (Lsyl anr anlr))))
				(l #"(pNat A ∧ pNat Out) ∧ ¬ paLT Out (pAdd A blc_size_arena) → ¬ paLT (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) (pAdd A blc_size_arena)" (by lia :cert ((0 1))))
				(iand (Lsyl ef_room_first (iand (anrd ef_room) (Lsyl anlr ef_room))) (yv_apart_above ,(bkM-nat 16) ,(bkM-nat 234752) (ys_nat_add o (La1i ,(bkM-nat 152))) a (Lsyl l (iand (iand a o) (Lsyl anrr anrl)))))))

		# Each field ends before the first address of the patch
		(theorem F ef_room_word ((Q wff) (M B A Out K V N class) (n #"pNat K") (k #"¬ paLT blc_size_arena (pAdd K u8)")
				(a #"Q → pNat A") (o #"Q → pNat Out") (l #"Q → ¬ paLT Out (pAdd A blc_size_arena)")
				(p #"Q → ef_patch M B Out N") (w #"Q → ya_word M (pAdd A K) u8 V"))
			#"Q → ya_word B (pAdd A K) u8 V"
			`(:steps
				(d #"((pNat A ∧ pNat Out) ∧ pNat K) ∧ (¬ paLT blc_size_arena (pAdd K u8) ∧ ¬ paLT Out (pAdd A blc_size_arena)) → ¬ paLT (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) (pAdd (pAdd A K) u8)" (by lia :cert ((0 1) (1 1))))
				(j #"Q → ya_apart (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) u10 (pAdd A K) u8" (yv_apart_above ,(bkM-nat 16) yz_nat8 (ys_nat_add o (La1i ,(bkM-nat 152))) (ys_nat_add a (La1i n)) (Lsyl d (iand (iand (iand a o) (La1i n)) (iand (La1i k) l)))))
				(ya_word_same (Lsyl anrl p) (ya_out_and j ya_out_none) w)))
		(theorem F ef_room_pos () #"¬ paLT blc_size_arena (pAdd blf_pos u8)" (proof (l #"pNat mz → ¬ paLT blc_size_arena (pAdd blf_pos u8)" (by lia)) (ax_mp pZeroNat l)))
		(theorem F ef_room_out () #"¬ paLT blc_size_arena (pAdd blf_out u8)" (proof (l #"pNat mz → ¬ paLT blc_size_arena (pAdd blf_out u8)" (by lia)) (ax_mp pZeroNat l)))
		(theorem F pub ef_patch_arena ((M B A Blocks Out End Pos class))
			#"ef_layout M A Blocks Out End Pos ∧ ef_patch M B Out (yw_sub u40 Pos Out) → (ya_area B Out (yw_sub u40 Pos Out) ∧ ya_area B A blc_size_arena) ∧ (ya_word B (pAdd A blf_pos) u8 Pos ∧ ya_word B (pAdd A blf_out) u8 Out)"
			`(:steps
				(a #"ef_layout M A Blocks Out End Pos → ya_area M A blc_size_arena" (Lsyl anr anll))
				(o #"ef_layout M A Blocks Out End Pos → pNat Out" (yz_nat (yz_word_bits (Lsyl anr anlr))))
				(l #"ef_layout M A Blocks Out End Pos → ¬ paLT Out (pAdd A blc_size_arena)" (Lsyl anrr anrl))
				(s #"ef_layout M A Blocks Out End Pos ∧ ef_patch M B Out (yw_sub u40 Pos Out) → ya_same_but M B (union_class (ym_window (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) u10) empty_class)" (Lsyl anrl anr))
				(iand (iand (ya_area_same s (yz_lift (anrd ef_room))) (ya_area_same s (yz_lift a)))
					(iand (ef_room_word ,(bkM-nat 12672) ef_room_pos (Lsyl yp_base (yz_lift a)) (yz_lift o) (yz_lift l) anr (Lsyl anl (Lsyl anlr anl)))
						(ef_room_word ,(bkM-nat 12664) ef_room_out (Lsyl yp_base (yz_lift a)) (yz_lift o) (yz_lift l) anr (Lsyl anr (Lsyl anlr anl)))))))
	))
