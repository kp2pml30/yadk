(define-library (backend baseline proof elf-finish-compiled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof closed) list-proof set-of-block)
		(prefix (only (backend baseline proof elf-finish-drain) F) backend/baseline/proof/elf-finish-drain:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-compiled"))
		(import-unit F backend/baseline/proof/elf-finish-drain:F)

		# Compiled and sink_finish both take the arena as their only argument
		(theorem F ef_one_env ((Q wff) (A class)) #"Q → yi_env (yp_1 A)"
			`(yg_env ,(list-proof '(a))))
		(theorem F ef_one_block ((Q wff) (P L E B K M H A class) (links #"yw_links P L")
				(m #"is_set M") (h #"is_set H") (b #"is_set B") (k #"is_set K")
				(at #"pr B (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) K) ∈ P")
				(body #"Q → yi_body P L (yk_until P L yk_all E empty_class) E (yp_1 A) K M H"))
			#"Q → pair B (pair (yp_1 A) (pair M H)) ∈ yk_until P L yk_all E empty_class"
			(proof
				(i #"pair B (pair (yp_1 A) (pair M H)) ∈ yk_all" (ax_mp ym_pair_set (!! yi_val0 x (sylc mem_eq1 Lid (La1i yk_in_all)))))
				(u #"((yi_env P ∧ pr B (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) K) ∈ P) ∧ pair B (pair (yp_1 A) (pair M H)) ∈ yk_all) ∧ (yi_env (yp_1 A) ∧ yi_memory M → yk_body P L (yk_until P L yk_all E empty_class) E (yp_1 A) K M H) → pair B (pair (yp_1 A) (pair M H)) ∈ yk_until P L yk_all E empty_class"
					(ax_mp (iani m h) (yk_until_block b yp_1_set yp_1_types k)))
				(Lsyl u (iand (La1i (iani (iani (ax_mp links yp_links) at) i)) (a1d (Lsyl yk_of_safe body))))))

		(theorem F ef_compiled_label () #"is_set bln_compiled" (set-of-block 'compiled))
		(theorem F pub ef_compiled ((P L M H A Pos Out class) (m set) (has #"blb_has P") (links #"yw_links P L") (h #"is_set H"))
			#"ef_buffer M m A Out (yw_sub u40 Pos Out) ∧ ya_word m (pAdd A blf_pos) u8 Pos → pair bln_compiled (pair (yp_1 A) (pair m H)) ∈ yk_until P L yk_all (ef_exits M H Out (yw_sub u40 Pos Out)) empty_class"
			(proof
				(a #"ef_buffer M m A Out (yw_sub u40 Pos Out) ∧ ya_word m (pAdd A blf_pos) u8 Pos → ya_area m A blc_size_arena" (Lsyl anrl anl))
				(d #"ef_buffer M m A Out (yw_sub u40 Pos Out) ∧ ya_word m (pAdd A blf_pos) u8 Pos → pair bln_drain (pair (rl_3 mz A (yw_sub u40 Pos Out)) (pair m H)) ∈ yk_until P L yk_all (ef_exits M H Out (yw_sub u40 Pos Out)) empty_class" (Lsyl (ef_drain has links h) anl))
				(y #"ef_buffer M m A Out (yw_sub u40 Pos Out) ∧ ya_word m (pAdd A blf_pos) u8 Pos → yi_body P L (yk_until P L yk_all (ef_exits M H Out (yw_sub u40 Pos Out)) empty_class) (ef_exits M H Out (yw_sub u40 Pos Out)) (yp_1 A) blb_compiled m H"
					(!! yw_compiled n has ef_one_env (Lsyl anll (Lsyl anll anl)) (Lsyl yp_1_1 (Lsyl yp_bits a)) a anr (Lsyl anrr anl) d))
				(ef_one_block links set_is_set h ef_compiled_label ym_pair_set (ax_mp has blb_at_compiled) y)))
	))
