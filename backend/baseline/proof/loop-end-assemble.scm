(define-library (backend baseline proof loop-end-assemble)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-layout) F) backend/baseline/proof/loop-end-layout:)
		(prefix (only (backend baseline proof loop-end-fitting) F) backend/baseline/proof/loop-end-fitting:)
		(prefix (only (backend baseline proof loop-end-pc) F) backend/baseline/proof/loop-end-pc:)
		(prefix (only (backend baseline proof loop-end-entry) F) backend/baseline/proof/loop-end-entry:)
		(prefix (only (backend baseline proof loop-end-pack) F) backend/baseline/proof/loop-end-pack:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-assemble"))
		(import-unit F backend/baseline/proof/loop-end-layout:F)
		(import-unit F backend/baseline/proof/loop-end-fitting:F)
		(import-unit F backend/baseline/proof/loop-end-pc:F)
		(import-unit F backend/baseline/proof/loop-end-entry:F)
		(import-unit F backend/baseline/proof/loop-end-pack:F)

		# Name the layout independently of the label binder of lce_pack
		(theorem F lce_pack_layout ((W E Z class) (bound ls set))
			#"(elf_file E ∧ is_set (lc_layout ls Z)) ∧ lce_bundle W E (lc_layout ls Z) ls Z → rawFile W E"
			(proof
				(c #"l = lc_layout ls Z → (lce_bundle W E l ls Z ↔ lce_bundle W E (lc_layout ls Z) ls Z)"
					(Lsyl lce_bundle_eq (iand Lid (La1i mEqId))))
				(!! opsUse l anlr (Lsyl (!! lce_pack ls) (iand (iand (Lsyl anl anll) (La1i set_is_set)) (mpbird (Lsyl c anr) anlr))))))

		(def F local lce_shared ((M A H B C Z S E Ls class) (dummy b v set)) wff
			#"lc_file M A H B C Z S E Ls ∧ (is_set (lc_layout Ls Z) ∧ ∀ b ∀ v (pair b v ∈ lc_labels Ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v))")
		(theorem F pub lce_assemble ((Q wff) (O Y W T M A H B C U Z S V N D P I E class) (bound r ls b v set)
				(program #"Q → br_program O Y W (natv Z) T") (nat #"Q → sx_isNat Z")
				(m #"Q → yi_memory M") (st #"Q → ya_area M A blc_size_arena ∧ ll_state M A H B C (natv Z) S")
				(known #"Q → lc_known W M C Z D I mz") (short #"Q → paLT (x_addr I) elf_codeEnd")
				(all #"Q → ∀ r (pr r mz ∈ D ↔ word_below (natv Z) r)")
				(open #"Q → lc_open W M A H B C U Z S V D empty_class") (none #"Q → lc_waiting V N ∧ N = mz")
				(first #"Q → lc_first M A C D P I mz") (positive #"Q → paLT mz (natv Z)")
				(es #"Q → is_set E") (elf #"Q → elf_file E ∧ abp_kPro E elf_entry")
				(shared #"Q → ∃ ls (lc_file M A H B C Z S E ls ∧ (is_set (lc_layout ls Z) ∧ ∀ b ∀ v (pair b v ∈ lc_labels ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)))"))
			#"Q → rawFile W E"
			(proof
				(s #"Q → ∃ ls lce_shared M A H B C Z S E ls" shared)
				(a #"Q → (pr b mz ∈ D ↔ word_below (natv Z) b)" (by inst all b))
				(w #"Q ∧ lce_shared M A H B C Z S E ls → lc_file M A H B C Z S E ls ∧ (is_set (lc_layout ls Z) ∧ ∀ b ∀ v (pair b v ∈ lc_labels ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v))" anr)
				(f #"Q ∧ lce_shared M A H B C Z S E ls → lc_file M A H B C Z S E ls" (anld w))
				(t #"Q ∧ lce_shared M A H B C Z S E ls → is_set (lc_layout ls Z)" (Lsyl anrl w))
				(g #"Q ∧ lce_shared M A H B C Z S E ls → ∀ b ∀ v (pair b v ∈ lc_labels ls Z ↔ word_below (natv Z) b ∧ ll_set (ll_entry M C b) v)" (Lsyl anrr w))
				(layout #"Q ∧ lce_shared M A H B C Z S E ls → yb_layout W (lc_layout ls Z)"
					(!! lce_file_layout b v (anwl program) (anwl m) (anwl st) (anwl known) (anwl short) (anwl (!! iald b a)) g))
				(rows #"Q ∧ lce_shared M A H B C Z S E ls → rbe_rows W E (lc_layout ls Z) ls Z"
					(sylc (!! lce_fitting r ls program known all open none es) anl f))
				(pc #"Q ∧ lce_shared M A H B C Z S E ls → pr mz (pAdd elf_entry (Tb0 (Tb1 u2))) ∈ lc_layout ls Z"
					(!! lce_pc r b v (anwl first) (anwl positive) (anwl all) g))
				(en #"Q ∧ lce_shared M A H B C Z S E ls → rbe_entry W E (lc_layout ls Z)"
					(lce_entry layout rows (anwl positive) (anwl (anrd elf)) pc))
				(!! opsUse ls s (Lsyl (!! lce_pack_layout ls) (iand (iand (anwl (anld elf)) t)
					(iand (iand (iand layout (anwl nat)) (Lsyl lce_file_labels f)) (iand rows en)))))))
	))
