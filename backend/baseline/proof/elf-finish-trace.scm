(define-library (backend baseline proof elf-finish-trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-prefix) F) backend/baseline/proof/elf-finish-prefix:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-trace"))
		(import-unit F backend/baseline/proof/elf-finish-prefix:F)

		(def F local ef_trace_state ((X N A class) (v set) (dummy i h set)) wff
			#"∃ i ∃ h (v = pr i h ∧ ((pNat i ∧ ¬ paLT N i) ∧ ef_out h (io_cat A (seq_take X i))))")
		(theorem F ef_trace_eq ((X N A I H J T class))
			#"I = J ∧ H = T → ((pNat I ∧ ¬ paLT N I) ∧ ef_out H (io_cat A (seq_take X I)) ↔ (pNat J ∧ ¬ paLT N J) ∧ ef_out T (io_cat A (seq_take X J)))"
			(proof
				(n #"I = J → (pNat I ∧ ¬ paLT N I ↔ pNat J ∧ ¬ paLT N J)" (by congr))
				(c #"I = J → io_cat A (seq_take X I) = io_cat A (seq_take X J)" (Lsyl ioCatC (iand (La1i mEqId) (Lsyl ioTakeC (iand (La1i mEqId) Lid)))))
				(aneqd (Lsyl n anl) (Lsyl ef_out_eq (iand anr (Lsyl c anl))))))
		(theorem F ef_trace_put ((X N A I H class) (v i h set))
			#"((v = pr I H ∧ ((pNat I ∧ ¬ paLT N I) ∧ ef_out H (io_cat A (seq_take X I)))) ∧ i = I) ∧ h = H → ef_trace_state X N A v"
			(proof
				(c #"i = I ∧ h = H → pr i h = pr I H" (sylc xPairEq anl anr))
				(e #"i = I ∧ h = H → ((pNat i ∧ ¬ paLT N i) ∧ ef_out h (io_cat A (seq_take X i)) ↔ (pNat I ∧ ¬ paLT N I) ∧ ef_out H (io_cat A (seq_take X I)))" ef_trace_eq)
				(w #"((v = pr I H ∧ ((pNat I ∧ ¬ paLT N I) ∧ ef_out H (io_cat A (seq_take X I)))) ∧ i = I) ∧ h = H → v = pr i h ∧ ((pNat i ∧ ¬ paLT N i) ∧ ef_out h (io_cat A (seq_take X i)))"
					(iand (mEqTrd (Lsyl anl anll) (opsSym (Lsyl c (iand anlr anr)))) (mpbird (Lsyl e (iand anlr anr)) (Lsyl anr anll))))
				(by exi w i h)))
		(theorem F ef_out_set ((H A class)) #"ef_out H A → is_set H"
			(proof
				(p #"(h = H ∧ a = A) ∧ io_out h a → h = H" anll)
				(q #"(h = H ∧ a = A) ∧ io_out h a → ∃ t t = H" (by exi p h))
				(!! eex h (!! eex a q))))
		(theorem F ef_trace_in ((X N A I H class) (v set))
			#"v = pr I H ∧ ((pNat I ∧ ¬ paLT N I) ∧ ef_out H (io_cat A (seq_take X I))) → ef_trace_state X N A v"
			'(!! opsUse i (Lsyl yn_number (Lsyl anll anr)) (!! opsUse h (Lsyl ef_out_set (Lsyl anrr anl)) ef_trace_put)))
		(theorem F ef_trace_get ((X N A I class) (t v i h set))
			#"(v = pr i h ∧ ((pNat i ∧ ¬ paLT N i) ∧ ef_out h (io_cat A (seq_take X i)))) ∧ v = pr I t → (pNat I ∧ ¬ paLT N I) ∧ ef_out t (io_cat A (seq_take X I))"
			(proof
				(p #"pr I t = pr i h → I = i ∧ t = h" (ym_pair_sets set_is_set set_is_set))
				(mpbird (Lsyl ef_trace_eq (Lsyl p (mEqTrd (opsSym anr) anll))) anlr)))
		(theorem F ef_trace_out ((X N A I class) (t v set))
			#"ef_trace_state X N A v ∧ v = pr I t → (pNat I ∧ ¬ paLT N I) ∧ ef_out t (io_cat A (seq_take X I))"
			'(imp (!! eex i (!! eex h (exp ef_trace_get)))))

		(theorem F ef_trace_next ((X N A class) (v w i h r set))
			#"(((bytes_seq X N ∧ paLT N blc_most) ∧ x_seq A) ∧ ef_trace_state X N A v) → ef_write_edge X N v w i h r → ef_trace_state X N A w"
			(proof
				(p #"ef_trace_state X N A v ∧ v = pr i h → ef_out h (io_cat A (seq_take X i))" (anrd ef_trace_out))
				(n #"bytes_seq X N → pNat N" bytes_nat)
				(l #"(pNat N ∧ paLT N blc_most) ∧ ef_advance N i r → pNat (pAdd i r) ∧ ¬ paLT N (pAdd i r)" (anld ef_advance_ok))
				(q #"((bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N i r) ∧ (x_seq A ∧ ef_out h (io_cat A (seq_take X i))) → ef_out (pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h) (io_cat A (seq_take X (pAdd i r)))" ef_prefix_out)
				(t #"w = pr (pAdd i r) (pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h) ∧ ((pNat (pAdd i r) ∧ ¬ paLT N (pAdd i r)) ∧ ef_out (pr (linux_amd64_writeEvent u1 (ef_suffix X N i) r) h) (io_cat A (seq_take X (pAdd i r)))) → ef_trace_state X N A w" ef_trace_in)
				(by taut p n l q t (ef_write_edge X N v w i h r))))
		(def F local ef_trace_states ((X N A class) (dummy v set)) class #"{v | ef_trace_state X N A v}")
		(theorem F ef_trace_step ((X N A class) (v w set))
			#"(bytes_seq X N ∧ paLT N blc_most) ∧ x_seq A → (v ∈ ef_trace_states X N A ∧ related (ef_steps X N) v w → w ∈ ef_trace_states X N A)"
			(proof
				(a #"v ∈ ef_trace_states X N A ↔ ef_trace_state X N A v" (by member))
				(b #"w ∈ ef_trace_states X N A ↔ ef_trace_state X N A w" (by member))
				(exp (Lsyl (bi2i b) (sylc (!! opsElim i (!! opsElim h (!! opsElim r ef_trace_next)))
					(iand anl (Lsyl (bi1i a) anrl)) (Lsyl (bi1i (!! ef_steps_at i h r)) anrr))))))
		(theorem F ef_trace_zero ((X N H A class) (a set))
			#"(pNat N ∧ (ef_out H A ∧ x_seq A)) ∧ a = pr mz H → ef_trace_state X N A a"
			(proof
				(l #"pNat N → ¬ paLT N mz" (by lia))
				(z #"x_seq A → io_cat A (seq_take X mz) = A" (Lsyl ioCatNil (iand Lid (La1i ef_take_zero))))
				(Lsyl ef_trace_in (iand anr (iand (iand (La1i pZeroNat) (Lsyl l anll)) (mpbird (Lsyl ef_out_eq (iand (La1i mEqId) (Lsyl z (Lsyl anrr anl)))) (Lsyl anrl anl)))))))
		(theorem F ef_trace_chain ((X N H A I class) (t a b set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ (ef_out H A ∧ x_seq A)) → (a = pr mz H ∧ b = pr I t) ∧ reaches (ef_steps X N) a b → (pNat I ∧ ¬ paLT N I) ∧ ef_out t (io_cat A (seq_take X I))"
			(proof
				(n #"bytes_seq X N → pNat N" bytes_nat)
				(z #"(pNat N ∧ (ef_out H A ∧ x_seq A)) ∧ a = pr mz H → ef_trace_state X N A a" ef_trace_zero)
				(i #"a ∈ ef_trace_states X N A ↔ ef_trace_state X N A a" (by member))
				(o #"b ∈ ef_trace_states X N A ↔ ef_trace_state X N A b" (by member))
				(s #"(bytes_seq X N ∧ paLT N blc_most) ∧ x_seq A → ∀ x ∀ y (x ∈ ef_trace_states X N A ∧ related (ef_steps X N) x y → y ∈ ef_trace_states X N A)" (!! iald x (!! iald y ef_trace_step)))
				(k #"a ∈ ef_trace_states X N A → ∀ x ∀ y (x ∈ ef_trace_states X N A ∧ related (ef_steps X N) x y → y ∈ ef_trace_states X N A) → reaches (ef_steps X N) a b → b ∈ ef_trace_states X N A" (!! reaches_induction x y))
				(r #"ef_trace_state X N A b ∧ b = pr I t → (pNat I ∧ ¬ paLT N I) ∧ ef_out t (io_cat A (seq_take X I))" ef_trace_out)
				(by taut n z i o s k r)))
		(theorem F pub ef_trace ((X N H A I class) (t set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ (ef_out H A ∧ x_seq A)) ∧ ef_writes X N H I t → (pNat I ∧ ¬ paLT N I) ∧ ef_out t (io_cat A (seq_take X I))"
			'(imp (!! opsElim a (!! opsElim b ef_trace_chain))))
		(theorem F pub ef_trace_all ((X N H A class) (t set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ (ef_out H A ∧ x_seq A)) ∧ ef_writes X N H N t → ef_out t (io_cat A X)"
			'(mpbid (Lsyl ef_out_eq (iand (La1i mEqId) (Lsyl ioCatC (iand (La1i mEqId) (Lsyl ef_take_all (Lsyl anll anl)))))) (anrd ef_trace)))
	))
