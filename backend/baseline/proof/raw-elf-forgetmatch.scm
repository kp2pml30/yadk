(define-library (backend baseline proof raw-elf-forgetmatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-forgetedge) F) backend/baseline/proof/raw-elf-forgetedge:)
		(prefix (only (logic bytes slice) F) logic/bytes/slice:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-forgetmatch"))
		(import-unit F backend/baseline/proof/raw-elf-forgetedge:F)
		(import-unit F logic/bytes/slice:F)

		(theorem F rbe_writeBackAt ((M P K class) (bound i b set))
			#"pNat P → (pair i b ∈ seq_write M P (bytes_slice M P K) K ↔ pair i b ∈ M)"
			(proof
				(wr #"pNat P → word_below K j → pAdd P j = i → (bytes_at (seq_write M P (bytes_slice M P K) K) i b ↔ bytes_at (bytes_slice M P K) j b)" seq_writeIn)
				(rd #"pAdd P j = i → (bytes_at (bytes_slice M P K) j b ↔ word_below K j ∧ bytes_at M i b)" bytes_sliceIndex)
				(at #"word_below K j ∧ pAdd P j = i → pNat P → (bytes_at (seq_write M P (bytes_slice M P K) K) i b ↔ bytes_at M i b)" (by taut wr rd))
				(inside #"seq_win P K i → pNat P → (bytes_at (seq_write M P (bytes_slice M P K) K) i b ↔ bytes_at M i b)" (!! eex j at))
				(outside #"¬ seq_win P K i → (bytes_at (seq_write M P (bytes_slice M P K) K) i b ↔ bytes_at M i b)" seq_writeOut)
				(left #"bytes_at (seq_write M P (bytes_slice M P K) K) i b ↔ pair i b ∈ seq_write M P (bytes_slice M P K) K" xEdge)
				(right #"bytes_at M i b ↔ pair i b ∈ M" xEdge)
				(by taut inside outside left right)))
		(theorem F pub rbe_writeBack ((M P K class)) #"yi_pairs M ∧ pNat P → seq_write M P (bytes_slice M P K) K = M"
			'(imp @ Lsyl (!! yi_pairs_eq i b (!! rbe_writeBackAt i b)) (iand (La1i yi_write_pairs) Lid)))

		(def F rbe_forgetEffect ((M C P K Z W class)) wff
			#"(Z = bytes_slice M P K ∧ seq_write M P Z K = M) ∧ ym_fill P K Z empty_class C W")
		(theorem F rbe_forgetRead ((M P K Z class))
			#"(yi_pairs M ∧ (pNat P ∧ mem_raw_readable M P K)) ∧ Z = bytes_slice M P K → bytes_seq Z K ∧ seq_write M P Z K = M"
			(proof
				(rd #"mem_raw_readable M P K → bytes_seq (bytes_slice M P K) K" Lid)
				(eq #"Z = bytes_slice M P K → (bytes_seq Z K ↔ bytes_seq (bytes_slice M P K) K)" (by congr))
				(wr #"Z = bytes_slice M P K → seq_write M P Z K = seq_write M P (bytes_slice M P K) K" (by congr))
				(self #"yi_pairs M ∧ pNat P → seq_write M P (bytes_slice M P K) K = M" rbe_writeBack)
				(iand (mpbird (Lsyl eq anr) (Lsyl rd (Lsyl anrr anl))) (mEqTrd (Lsyl wr anr) (Lsyl self (iand anll (Lsyl anrl anl)))))))
		(theorem F rbe_forgetSlice ((M P K class) (bound z set))
			#"mem_raw_readable M P K → ∃ z z = bytes_slice M P K"
			'(Lsyl (!! seq_materialize z) (bi1i seq_bytes)))
		(theorem F rbe_forgetFill ((M class) (c p k z set) (bound w set))
			#"(yi_pairs M ∧ (pNat p ∧ mem_raw_readable M p k)) ∧ z = bytes_slice M p k → ∃ w rbe_forgetEffect M c p k z w"
			'(Lmpd (Lsyl (!! yi_filled_set w) (Lsyl anl rbe_forgetRead)) @ !! eximd w @ exp
				@ iand (iand anlr (anwl (Lsyl anr rbe_forgetRead)))
				(Lsyl (bi2i yi_fill_is) (iand (anwl (Lsyl anl rbe_forgetRead)) anr))))
		(theorem F rbe_forgetPost ((W L M class) (s g d c e t n i a b j p k z w set) (bound u set))
			#"((s = ym_state g d c e t n i ∧ i = yb_do (ym_forget a b) j) ∧ rbe_forgetArgs M g a b p k) ∧ rbe_forgetEffect M c p k z w → ∃ u (related (ym_step W L M) s u ∧ (u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j ∧ rbe_forgetEffect M c p k z w))"
			(proof
				(fill #"rbe_forgetEffect M c p k z w → ym_fill p k z empty_class c w" anr)
				(make #"(rbe_forgetArgs M g a b p k ∧ ym_fill p k z empty_class c w) ∧ u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ym_forget_step M g d c e t n (ym_forget a b) j u" yi_forget_make)
				(lift #"(s = ym_state g d c e t n i ∧ i = yb_do (ym_forget a b) j) ∧ ym_forget_step M g d c e t n (ym_forget a b) j u → related (ym_step W L M) s u" rbe_liftForget)
				(post #"u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j → ((s = ym_state g d c e t n i ∧ i = yb_do (ym_forget a b) j) ∧ rbe_forgetArgs M g a b p k) ∧ rbe_forgetEffect M c p k z w → related (ym_step W L M) s u ∧ (u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j ∧ rbe_forgetEffect M c p k z w)" (by taut fill make lift))
				(!! yi_made u ym_pair_set post)))

		(theorem F pub rbe_matchForget ((W L M class) (s g d c e t n i a b j p k set) (bound z w u set))
			#"((s = ym_state g d c e t n i ∧ i = yb_do (ym_forget a b) j) ∧ rbe_forgetArgs M g a b p k) ∧ (yi_pairs M ∧ (pNat p ∧ mem_raw_readable M p k)) → ∃ z ∃ w ∃ u (related (ym_step W L M) s u ∧ (u = ym_state g d c e (bytes_cat t n w) (pAdd n k) j ∧ rbe_forgetEffect M c p k z w))"
			'(Lmpd (Lsyl (!! rbe_forgetSlice z) (Lsyl anrr anr)) @ !! eximd z @ exp
				@ Lmpd (Lsyl (!! rbe_forgetFill w) (iand anlr anr)) @ !! eximd w @ exp
				@ Lsyl (!! rbe_forgetPost u) (iand (Lsyl anll anl) anr)))
	))
