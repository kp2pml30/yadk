(define-library (backend baseline proof raw-elf-window)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-raw) F) backend/baseline/proof/raw-elf-raw:)
		(prefix (only (model yair raw backing) F) model/yair/raw/backing:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-window"))
		(import-unit F backend/baseline/proof/raw-elf-raw:F)
		(import-unit F model/yair/raw/backing:F)

		(theorem F pub rbe_cleanMemory ((M class)) #"rbe_Clean M → yi_memory M" (with-dummies (a v) 'anl))
		(theorem F pub rbe_cleanAt ((M class) (a v set))
			#"rbe_Clean M → bytes_at M a v → word_below word_mod64 a ∧ word_below word_mod8 v"
			(proof
				(h #"rbe_Clean M → ∀ i ∀ b (bytes_at M i b → word_below word_mod64 i ∧ word_below word_mod8 b)" anr)
				(by inst h a v)))
		(theorem F rbe_sliceTotal ((M P K class) (i set) (bound b set))
			#"ym_mapped M P K ∧ pNat P → word_below K i → ∃ b bytes_at (bytes_slice M P K) i b"
			(proof
				(c #"j = pAdd P i → (value_defined M j ↔ value_defined M (pAdd P i))" (by congr))
				(d #"(ym_mapped M P K ∧ pNat P ∧ word_below K i) ∧ (finiteNat j ∧ j = pAdd P i) → ∃ b bytes_at M j b"
					(Lsyl (!! yq_defined_some b) (mpbird (Lsyl c anrr) (sylc yq_mapped_at an3l anlr))))
				(exp @ !! opsUseNat j (sylc pAddNat anlr (word_belowNat anr)) @ Lmpd d @ !! eximd b @ exp
					@ mpbird (Lsyl bytes_sliceIndex (opsSym (anwl anrr))) (iand anllr anr))))
		(theorem F rbe_sliceBound ((M P K class) (i b set))
			#"rbe_Clean M → bytes_at (bytes_slice M P K) i b → word_below K i ∧ word_below word_mod8 b"
			(let ((at '(Lsyl (bi1i (!! bytes_sliceAt j)) anr)))
				`(exp @ !! opsUse j (anrd ,at) @ iand (anwl (anld ,at)) (anrd (sylc rbe_cleanAt anll anrr)))))
		(theorem F rbe_sliceUnique ((M P K class) (i b c set))
			#"rbe_Clean M → bytes_at (bytes_slice M P K) i b → bytes_at (bytes_slice M P K) i c → b =s c"
			'(exp @ exp @ !! opsUse j (anrd (Lsyl (bi1i (!! bytes_sliceAt j)) anlr)) @ Lsyl (bi1i mSetEq)
				@ sylc yi_env_at (anrd (Lsyl rbe_cleanMemory an3l)) @ iand (Lsyl (bi1i xEdge) anrr)
				@ Lsyl (bi1i xEdge) (anrd (mpbid (Lsyl bytes_sliceIndex anrl) anlr))))
		(theorem F rbe_windowBytes ((M P K class))
			#"(rbe_Clean M ∧ ym_mapped M P K) ∧ (pNat P ∧ pNat K) → bytes_seq (bytes_slice M P K) K"
			(with-dummies (j) '(iand (iand (iand (iand anrr (La1i (!! ax_gen t bytes_cleanRel)))
				(!! iald i @ Lsyl (!! rbe_sliceTotal b) (iand anlr anrl)))
				(!! iald i @ !! iald b @ Lsyl rbe_sliceBound anll))
				(!! iald i @ !! iald b @ !! iald c @ Lsyl rbe_sliceUnique anll))))
		(theorem F pub rbe_window ((M P K class))
			#"(rbe_Clean M ∧ ym_mapped M P K) ∧ (pNat P ∧ pNat K) → mem_raw_readable M P K ∧ mem_raw_writable M P K"
			'(iand rbe_windowBytes rbe_windowBytes))
	))
