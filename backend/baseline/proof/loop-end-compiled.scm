(define-library (backend baseline proof loop-end-compiled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-drain) F) backend/baseline/proof/loop-end-drain:)
		(prefix (only (backend baseline proof elf-finish-compiled) F) backend/baseline/proof/elf-finish-compiled:)
		(prefix (only (backend baseline proof elf-finish-room) F) backend/baseline/proof/elf-finish-room:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-compiled"))
		(import-unit F backend/baseline/proof/loop-end-drain:F)
		(import-unit F backend/baseline/proof/elf-finish-compiled:F)
		(import-unit F backend/baseline/proof/elf-finish-room:F)

		(theorem F pub lce_compiled ((Q wff) (Prog L M Tr A C H End Pos E J class) (m set)
				(has #"blb_has Prog") (links #"yw_links Prog L") (tr #"is_set Tr")
				(layout #"Q → ef_layout M A C H End Pos")
				(ready #"Q → ef_ready M m H (yw_sub u40 Pos H)")
				(exit #"Q → ef_exits M Tr H (yw_sub u40 Pos H) ⊆ E"))
			#"Q → yp_at bln_compiled (yp_1 A) m Tr ∈ yk_until Prog L (ob_K A H End) E J"
			(proof
				(p #"Q → (ya_area m H (yw_sub u40 Pos H) ∧ ya_area m A blc_size_arena) ∧ (ya_word m (pAdd A blf_pos) u8 Pos ∧ ya_word m (pAdd A blf_out) u8 H)"
					(Lsyl ef_patch_arena (iand layout (anld ready))))
				(a #"Q → ya_area m A blc_size_arena" (Lsyl anlr p))
				(b #"Q → ef_buffer M m A H (yw_sub u40 Pos H)" (iand (iand ready (Lsyl anll p)) (iand a (Lsyl anrr p))))
				(d #"Q → yp_at bln_drain (rl_3 mz A (yw_sub u40 Pos H)) m Tr ∈ yk_until Prog L (ob_K A H End) E J"
					(lce_drain has links tr b exit))
				(y #"Q → yi_body Prog L (yk_until Prog L (ob_K A H End) E J) E (yp_1 A) blb_compiled m Tr"
					(!! yw_compiled n has ef_one_env (Lsyl anll ready) (Lsyl yp_1_1 (Lsyl yp_bits a)) a (Lsyl anrl p) (Lsyl anrr p) d))
				(lce_one_block links set_is_set tr ef_compiled_label ym_pair_set lce_in_compiled (ax_mp has blb_at_compiled) y)))
	))
