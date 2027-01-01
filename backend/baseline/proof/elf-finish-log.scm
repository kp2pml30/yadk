(define-library (backend baseline proof elf-finish-log)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model linux io-history) F) model/linux/io-history:)
		(prefix (only (model yair raw deps) F) model/yair/raw/deps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-log"))
		(import-unit F model/linux/io-history:F)
		(import-unit F model/yair/raw/deps:F)

		(def F ef_out ((H A class) (dummy h a set)) wff #"∃ h ∃ a ((h = H ∧ a = A) ∧ io_out h a)")
		(theorem F ef_out_intro ((H A class) (h a set)) #"(h = H ∧ a = A) ∧ io_out h a → ef_out H A"
			(proof (p #"(h = H ∧ a = A) ∧ io_out h a → (h = H ∧ a = A) ∧ io_out h a" Lid) (by exi p h a)))
		(theorem F pub ef_out_at ((h a set)) #"ef_out h a ↔ io_out h a"
			'(ibii (!! eex j (!! eex b (Lsyl ioLogEq (iand anr anl))))
				(Lsyl ef_out_intro (iand (La1i (iani mEqId mEqId)) Lid))))
		(theorem F pub ef_out_eq ((H A T B class)) #"H = T ∧ A = B → (ef_out H A ↔ ef_out T B)"
			'(!! exeqd h (!! exeqd a (aneq1d (aneqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 anr))))))
		(theorem F ef_out_unique ((H A B class) (h a j b set))
			#"((h = H ∧ a = A) ∧ io_out h a) ∧ ((j = H ∧ b = B) ∧ io_out j b) → A = B"
			(proof
				(t #"(j = H ∧ h = H) → j = h" (mEqTrd anl (opsSym anr)))
				(s #"io_out j b ∧ j = h → io_out h b" (Lsyl ioLogEq (iand anl (iand anr (La1i mEqId)))))
				(u #"io_out h a → io_out h b → a = b" io_logOne)
				(e #"(a = A ∧ a = b) ∧ b = B → A = B" (mEqTrd (mEqTrd (opsSym anll) anlr) anr))
				(by taut t s u e)))
		(theorem F pub ef_out_one ((H A B class)) #"ef_out H A ∧ ef_out H B → A = B"
			'(imp (!! eex h (!! eex a (!! opsElim j (!! opsElim b (exp ef_out_unique)))))))
		(theorem F pub ef_out_nil () #"ef_out mz mz"
			(proof
				(n #"is_set mz" (xSetN pZeroNat))
				(p #"z = mz → ef_out mz mz" (Lsyl ef_out_intro (iand (iand Lid Lid) (Lsyl ioLogNil (iand Lid Lid)))))
				(ax_mp n (!! eex z p))))

		# Name the history, event and new output only at the io_log boundary
		(theorem F ef_out_cons_at ((H A E B class) (h a e j b set))
			#"(((h = H ∧ a = A) ∧ io_out h a) ∧ (e = E ∧ j = pr E H)) ∧ (b = B ∧ B = io_cat A (io_octets u1 E)) → ef_out (pr E H) B"
			(proof
				(k #"(e = E ∧ h = H) ∧ j = pr E H → j = pr e h" (mEqTrd anr (opsSym (sylc xPairEq anll anlr))))
				(c #"a = A ∧ e = E → io_cat a (io_octets u1 e) = io_cat A (io_octets u1 E)" (Lsyl ioCatC (iand anl (Lsyl ioOctC anr))))
				(d #"(b = B ∧ B = io_cat A (io_octets u1 E)) ∧ io_cat a (io_octets u1 e) = io_cat A (io_octets u1 E) → b = io_cat a (io_octets u1 e)" (mEqTrd (mEqTrd anll anlr) (opsSym anr)))
				(l #"(io_out h a ∧ j = pr e h) ∧ b = io_cat a (io_octets u1 e) → io_out j b" ioLogCons)
				(i #"(j = pr E H ∧ b = B) ∧ io_out j b → ef_out (pr E H) B" ef_out_intro)
				(by taut k c d l i)))
		(theorem F ef_out_cons ((Q wff) (H A E B class) (o #"Q → ef_out H A") (e #"is_set E")
				(b #"Q → is_set B") (c #"Q → B = io_cat A (io_octets u1 E)")) #"Q → ef_out (pr E H) B"
			(proof
				(j #"is_set (pr E H)" ym_pair_set)
				(u #"(((Q ∧ ((h = H ∧ a = A) ∧ io_out h a)) ∧ v = E) ∧ k = pr E H) ∧ w = B → ef_out (pr E H) B"
					(Lsyl ef_out_cons_at (iand (iand (Lsyl anr (Lsyl anll anl)) (iand (Lsyl anlr anl) anlr)) (iand anr (Lsyl c (Lsyl anll anll))))))
				(Lmpd o (!! opsElim h (!! opsElim a (exp
					(!! opsUse v (La1i e) (!! opsUse k (La1i j) (!! opsUse w (Lsyl b (Lsyl anll anl)) u)))))))))
		(theorem F ef_out_keep ((H A E class) (e #"is_set E"))
			#"(ef_out H A ∧ x_seq A) ∧ io_octets u1 E = mz → ef_out (pr E H) A"
			'(ef_out_cons anll e (Lsyl (!! bytes_materialize a) anlr) (opsSym (Lsyl ioCatNil (iand anlr anr)))))
		(theorem F ef_read_empty ((K R D class))
			#"is_set K ∧ is_set R ∧ is_set D → io_octets u1 (linux_amd64_readEvent mz K R D) = mz"
			(proof
				(s #"is_set (linux_amd64_readEvent mz K R D)" ym_pair_set)
				(c #"(k = K ∧ r = R) ∧ d = D → linux_amd64_readEvent mz k r d = linux_amd64_readEvent mz K R D" (by congr))
				(p #"(((is_set K ∧ is_set R ∧ is_set D) ∧ k = K) ∧ r = R) ∧ d = D → io_octets u1 (linux_amd64_readEvent mz K R D) = mz"
					(!! opsUse v (La1i s)
						(mEqTrd (opsSym (Lsyl ioOctC anr)) (Lsyl ioReadOut (mEqTrd anr (opsSym (Lsyl c (iand (iand (Lsyl anlr anll) anllr) anlr))))))))
				(!! opsUse k anll (!! opsUse r (Lsyl anlr anl) (!! opsUse d (Lsyl anr anll) p)))))
		(theorem F pub ef_out_read ((H A K R D class))
			#"(ef_out H A ∧ x_seq A) ∧ (is_set K ∧ is_set R ∧ is_set D) → ef_out (pr (linux_amd64_readEvent mz K R D) H) A"
			'(Lsyl (ef_out_keep ym_pair_set) (iand anl (Lsyl ef_read_empty anr))))
		(theorem F pub ef_out_exit ((H A C class))
			#"ef_out H A ∧ x_seq A → ef_out (pr (linux_amd64_exitEvent C) H) A"
			(proof
				(s #"is_set (linux_amd64_exitEvent C)" ym_pair_set)
				(q #"e = linux_amd64_exitEvent C → io_octets u1 (linux_amd64_exitEvent C) = mz" (mEqTrd (opsSym ioOctC) ioExitNo))
				(Lsyl (ef_out_keep s) (iand Lid (La1i (ax_mp s (!! eex e q)))))))

		(theorem F ef_write_take ((B K R class))
			#"bytes_seq B K ∧ io_moved K R → io_octets u1 (linux_amd64_writeEvent u1 B R) = seq_take B R"
			(proof
				(s #"is_set (linux_amd64_writeEvent u1 B R)" ym_pair_set)
				(n #"bytes_seq B K ∧ io_moved K R → pNat R" (Lsyl ioLtNat (iand (La1i pZeroNat) (Lsyl anll anr))))
				(c #"b = B ∧ r = R → linux_amd64_writeEvent u1 b r = linux_amd64_writeEvent u1 B R" (by congr))
				(d #"r = R → (linux_amd64_error r ↔ linux_amd64_error R)" ioErrC)
				(q #"e = linux_amd64_writeEvent u1 B R ∧ (b = B ∧ r = R) → e = linux_amd64_writeEvent u1 b r" (mEqTrd anl (opsSym (Lsyl c anr))))
				(p #"(((bytes_seq B K ∧ io_moved K R) ∧ b = B) ∧ (finiteNat r ∧ r = R)) ∧ e = linux_amd64_writeEvent u1 B R → e = linux_amd64_writeEvent u1 b r ∧ ¬ linux_amd64_error r"
					(by taut q d (io_moved K R)))
				(!! opsUse b (Lsyl (!! bytes_materialize b) anl) (!! opsUseNat r (Lsyl n anl) (!! opsUse e (La1i s)
					(mEqTrd (opsSym (Lsyl ioOctC anr)) (mEqTrd (Lsyl ioWriteOut p) (Lsyl ioTakeC (iand (Lsyl anlr anl) (Lsyl anrr anl))))))))))
		(theorem F pub ef_out_write ((H A B K R class))
			#"(ef_out H A ∧ x_seq A) ∧ (bytes_seq B K ∧ io_moved K R) → ef_out (pr (linux_amd64_writeEvent u1 B R) H) (io_cat A (seq_take B R))"
			'(ef_out_cons anll ym_pair_set
				(Lsyl (!! bytes_materialize a) (sylc bytes_catSeq anlr (Lsyl ioTakeSeq anr)))
				(Lsyl ioCatC (iand (La1i mEqId) (opsSym (Lsyl ef_write_take anr))))))
	))
