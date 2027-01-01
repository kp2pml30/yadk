(define-library (backend baseline proof elf-finish-reads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-log) F) backend/baseline/proof/elf-finish-log:)
		(prefix (only (backend baseline proof start-memory) F) backend/baseline/proof/start-memory:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-reads"))
		(import-unit F backend/baseline/proof/elf-finish-log:F)
		(import-unit F backend/baseline/proof/start-memory:F)

		# Keep the length and data together so both can be named after a read
		(def F local ef_read_state ((v set) (dummy n d h set)) wff
			#"∃ n ∃ d ∃ h (v = pr n (pr d h) ∧ (bytes_seq d n ∧ ef_out h mz))")
		(theorem F ef_read_eq ((N D H T B J class))
			#"(N = T ∧ D = B) ∧ H = J → (bytes_seq D N ∧ ef_out H mz ↔ bytes_seq B T ∧ ef_out J mz)"
			'(aneqd (bitrd (Lsyl xSeqC anlr) (Lsyl ioLenEq anll)) (Lsyl ef_out_eq (iand anr (La1i mEqId)))))
		(theorem F ef_read_put ((N D H class) (v n d h set))
			#"(((v = pr N (pr D H) ∧ (bytes_seq D N ∧ ef_out H mz)) ∧ n = N) ∧ d = D) ∧ h = H → ef_read_state v"
			(proof
				(c #"(n = N ∧ d = D) ∧ h = H → pr n (pr d h) = pr N (pr D H)" (sylc xPairEq anll (sylc xPairEq anlr anr)))
				(e #"(n = N ∧ d = D) ∧ h = H → (bytes_seq d n ∧ ef_out h mz ↔ bytes_seq D N ∧ ef_out H mz)" ef_read_eq)
				(t #"v = pr N (pr D H) ∧ pr n (pr d h) = pr N (pr D H) → v = pr n (pr d h)" (mEqTrd anl (opsSym anr)))
				(w #"(((v = pr N (pr D H) ∧ (bytes_seq D N ∧ ef_out H mz)) ∧ n = N) ∧ d = D) ∧ h = H → v = pr n (pr d h) ∧ (bytes_seq d n ∧ ef_out h mz)" (by taut c e t))
				(by exi w n d h)))
		(theorem F ef_read_in ((N D H class) (v set) (s #"is_set H"))
			#"v = pr N (pr D H) ∧ (bytes_seq D N ∧ ef_out H mz) → ef_read_state v"
			(proof
				(n #"bytes_seq D N → is_set N" (Lsyl yn_number bytes_nat))
				(d #"bytes_seq D N → is_set D" (!! bytes_materialize x))
				(!! opsUse i (Lsyl n anrl) (!! opsUse b (Lsyl d (Lsyl anrl anl)) (!! opsUse j (La1i s) ef_read_put)))))
		(theorem F ef_read_get ((N D class) (k v n d h set))
			#"(v = pr n (pr d h) ∧ (bytes_seq d n ∧ ef_out h mz)) ∧ v = pr N (pr D k) → bytes_seq D N ∧ ef_out k mz"
			(proof
				(t #"v = pr n (pr d h) ∧ v = pr N (pr D k) → pr N (pr D k) = pr n (pr d h)" (mEqTrd (opsSym anr) anl))
				(a #"pr N (pr D k) = pr n (pr d h) → N = n ∧ pr D k = pr d h" (ym_pair_sets ym_pair_set ym_pair_set))
				(b #"pr D k = pr d h → D = d ∧ k = h" (ym_pair_sets set_is_set set_is_set))
				(e #"(N = n ∧ D = d) ∧ k = h → (bytes_seq D N ∧ ef_out k mz ↔ bytes_seq d n ∧ ef_out h mz)" ef_read_eq)
				(by taut t a b e)))
		(theorem F ef_read_out ((N D class) (h v set))
			#"ef_read_state v ∧ v = pr N (pr D h) → bytes_seq D N ∧ ef_out h mz"
			'(imp (!! eex n (!! eex d (!! eex j (exp ef_read_get))))))

		(theorem F ef_read_next ((v w n d h k j e set))
			#"ef_read_state v → v = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ w = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))) → ef_read_state w"
			(proof
				(p #"ef_read_state v ∧ v = pr n (pr d h) → bytes_seq d n ∧ ef_out h mz" ef_read_out)
				(c #"bytes_seq d n → bytes_seq e j → bytes_seq (bytes_cat d n e) (pAdd n j)" bytes_catSeq)
				(r #"ef_out h mz → ef_out (pr (linux_amd64_readEvent mz k j e) h) mz"
					(Lsyl ef_out_read (iand (iand Lid (La1i ioSeqNil)) (La1i (iani (iani set_is_set set_is_set) set_is_set)))))
				(i #"w = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)) ∧ (bytes_seq (bytes_cat d n e) (pAdd n j) ∧ ef_out (pr (linux_amd64_readEvent mz k j e) h) mz) → ef_read_state w" (ef_read_in ym_pair_set))
				(by taut p c r i)))
		(def F local ef_read_states ((dummy v set)) class #"{v | ef_read_state v}")
		(theorem F ef_read_step ((v w set)) #"v ∈ ef_read_states ∧ related ys_read_step v w → w ∈ ef_read_states"
			(proof
				(m #"pair v w ∈ ys_read_step ↔ ∃ n ∃ d ∃ h ∃ k ∃ j ∃ e (v = pr n (pr d h) ∧ ((pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ paLT k j)) ∧ (bytes_seq e j ∧ w = pr (pAdd n j) (pr (bytes_cat d n e) (pr (linux_amd64_readEvent mz k j e) h)))))" (by member))
				(a #"v ∈ ef_read_states ↔ ef_read_state v" (by member))
				(b #"w ∈ ef_read_states ↔ ef_read_state w" (by member))
				(Lsyl (bi2i b) (sylc (!! opsElim n (!! opsElim d (!! opsElim h (!! opsElim k (!! opsElim j (!! opsElim e ef_read_next)))))) (Lsyl (bi1i a) anl) (Lsyl (bi1i m) anr)))))
		(theorem F ef_read_chain ((N D class) (h a b set))
			#"(a = pr mz (pr bytes_empty mz) ∧ b = pr N (pr D h)) ∧ reaches ys_read_step a b → pNat N ∧ ef_out h mz"
			(proof
				(z #"a = pr mz (pr bytes_empty mz) → ef_read_state a" (Lsyl (ef_read_in (xSetN pZeroNat)) (iand Lid (La1i (iani bytes_emptySeq ef_out_nil)))))
				(i #"a ∈ ef_read_states ↔ ef_read_state a" (by member))
				(o #"b ∈ ef_read_states ↔ ef_read_state b" (by member))
				(s #"∀ x ∀ y (x ∈ ef_read_states ∧ related ys_read_step x y → y ∈ ef_read_states)" (!! ax_gen x (!! ax_gen y ef_read_step)))
				(t #"a ∈ ef_read_states → reaches ys_read_step a b → b ∈ ef_read_states" (Lmpd (La1i s) (!! reaches_induction x y)))
				(r #"ef_read_state b ∧ b = pr N (pr D h) → bytes_seq D N ∧ ef_out h mz" ef_read_out)
				(n #"bytes_seq D N → pNat N" bytes_nat)
				(by taut z i o t r n)))
		(theorem F pub ef_reads ((N D class) (h set)) #"ys_reads mz N D h → pNat N ∧ ef_out h mz"
			'(!! eex a (!! eex b ef_read_chain)))
	))
