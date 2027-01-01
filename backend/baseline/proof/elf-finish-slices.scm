(define-library (backend baseline proof elf-finish-slices)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof elf-finish-log) F) backend/baseline/proof/elf-finish-log:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-slices"))
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/elf-finish-log:F)

		(theorem F ef_slice_inner ((M A N I K class) (i b set))
			#"(pNat A ∧ ((pNat I ∧ pNat K) ∧ (pNat N ∧ ¬ paLT N (pAdd I K)))) ∧ word_below K i → (pr (pAdd I i) b ∈ bytes_slice M A N ↔ pr (pAdd (pAdd A I) i) b ∈ M)"
			(proof
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(l #"((pNat I ∧ pNat K) ∧ (pNat N ∧ ¬ paLT N (pAdd I K))) ∧ (word_below K i ∧ j = pAdd I i) → paLT j N" (by lia :cert ((0 1) (1 1) (2 1))))
				(w #"finiteNat j ∧ paLT j N ↔ word_below N j" Lbiid)
				(c #"j = pAdd I i → (pr j b ∈ bytes_slice M A N ↔ pr (pAdd I i) b ∈ bytes_slice M A N)" (by congr))
				(m #"pNat A → (pr j b ∈ bytes_slice M A N ↔ word_below N j ∧ pr (pAdd A j) b ∈ M)" (!! yz_slice_at z))
				(e #"(pNat A ∧ pNat I) ∧ (pNat i ∧ j = pAdd I i) → pAdd A j = pAdd (pAdd A I) i" (by lia :cert ((0 1))))
				(d #"pAdd A j = pAdd (pAdd A I) i → (pr (pAdd A j) b ∈ M ↔ pr (pAdd (pAdd A I) i) b ∈ M)" (by congr))
				(q #"((pNat A ∧ ((pNat I ∧ pNat K) ∧ (pNat N ∧ ¬ paLT N (pAdd I K)))) ∧ word_below K i) ∧ (finiteNat j ∧ j = pAdd I i) → (pr (pAdd I i) b ∈ bytes_slice M A N ↔ pr (pAdd (pAdd A I) i) b ∈ M)" (by taut n l w c m e d))
				(!! opsUseNat j (sylc pAddNat (Lsyl anll anlr) (Lsyl n anr)) q)))
		(theorem F ef_slice_at_index ((M A N I K class) (i b set))
			#"pNat A ∧ ((pNat I ∧ pNat K) ∧ (pNat N ∧ ¬ paLT N (pAdd I K))) → (pr i b ∈ bytes_slice (bytes_slice M A N) I K ↔ pr i b ∈ bytes_slice M (pAdd A I) K)"
			(proof
				(t #"(pNat A ∧ ((pNat I ∧ pNat K) ∧ (pNat N ∧ ¬ paLT N (pAdd I K)))) ∧ word_below K i → (pr (pAdd I i) b ∈ bytes_slice M A N ↔ pr (pAdd (pAdd A I) i) b ∈ M)" ef_slice_inner)
				(l #"pNat I → (pr i b ∈ bytes_slice (bytes_slice M A N) I K ↔ word_below K i ∧ pr (pAdd I i) b ∈ bytes_slice M A N)" (!! yz_slice_at z))
				(r #"pNat (pAdd A I) → (pr i b ∈ bytes_slice M (pAdd A I) K ↔ word_below K i ∧ pr (pAdd (pAdd A I) i) b ∈ M)" (!! yz_slice_at z))
				(a #"pNat A → pNat I → pNat (pAdd A I)" pAddNat)
				(by taut t l r a)))
		(theorem F pub ef_slice_slice ((M A N I K class))
			#"pNat A ∧ ((pNat I ∧ pNat K) ∧ (pNat N ∧ ¬ paLT N (pAdd I K))) → bytes_slice (bytes_slice M A N) I K = bytes_slice M (pAdd A I) K"
			'(ax_mp (iani yf_slice_pairs yf_slice_pairs) (!! yi_pairs_eq i b ef_slice_at_index)))
		(theorem F pub ef_take_slice ((M A N K class))
			#"(pNat A ∧ pNat N) ∧ (pNat K ∧ ¬ paLT N K) → seq_take (bytes_slice M A N) K = bytes_slice M A K"
			(proof
				(c #"pAdd A mz = A → bytes_slice M (pAdd A mz) K = bytes_slice M A K" (by congr))
				(l #"pNat N ∧ (pNat K ∧ ¬ paLT N K) → ¬ paLT N (pAdd mz K)" (by lia :cert ((0 1))))
				(mEqTrd (Lsyl ef_slice_slice (iand anll (iand (iand (La1i pZeroNat) anrl) (iand anlr (Lsyl l (iand anlr anr)))))) (Lsyl c (Lsyl pAdd0 anll)))))

		(theorem F pub ef_take_zero ((X class)) #"seq_take X mz = mz"
			'(mpbir (!! df_cleq t) (!! ax_gen t (ibii (Lsyl ioTakeNil (iand Lid (La1i mEqId))) (ax_mp mNoBits absurd)))))
		(theorem F pub ef_take_all ((X N class)) #"bytes_seq X N → seq_take X N = X"
			(proof
				(n #"bytes_seq X N → pNat N" bytes_nat)
				(s #"bytes_seq X N → bytes_seq (seq_take X N) N"
					(mpbird (La1i seq_bytes) (Lmpd (Lsyl pAdd0 n) (Lmpd (La1i pZeroNat) (sylc seq_takeSeq (bi1i seq_bytes) n)))))
				(Lmpd (!! iald i (!! iald b (bitrd (La1i seq_takeAt) (ibid (La1i anr) (exp (iand (anld (sylc (!! bytes_bound i b) anl anr)) anr))))))
					(Lmpd Lid (Lsyl (!! bytes_ext i b) s)))))
	))
