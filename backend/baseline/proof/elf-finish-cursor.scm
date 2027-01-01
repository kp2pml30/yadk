(define-library (backend baseline proof elf-finish-cursor)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-exits) F) backend/baseline/proof/elf-finish-exits:)
		(prefix (only (backend baseline proof elf-finish-request) F) backend/baseline/proof/elf-finish-request:)
		(prefix (only (backend baseline proof regs-calls) F) backend/baseline/proof/regs-calls:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-cursor"))
		(import-unit F backend/baseline/proof/elf-finish-exits:F)
		(import-unit F backend/baseline/proof/elf-finish-request:F)
		(import-unit F backend/baseline/proof/regs-calls:F)

		(def F ef_cursor ((X N H I T class)) wff #"(pNat I ∧ ¬ paLT N I) ∧ ef_writes X N H I T")
		(def F ef_loop ((B H A Out N class) (dummy q z i h set)) class
			#"relationClass q z (q = bln_drain ∧ ∃ i ∃ h (z = pair (rl_3 i A N) (pair B h) ∧ ef_cursor (bytes_slice B Out N) N H i h))")
		(def F ef_sent ((B Out N I R T class)) class
			#"pr (linux_amd64_writeEvent u1 (bytes_slice B (yw_add u40 Out I) (yw_sub u40 N I)) R) T")
		(theorem F pub ef_loop_at ((B H A Out N class) (q z set) (bound i h set))
			#"pair q z ∈ ef_loop B H A Out N ↔ q = bln_drain ∧ ∃ i ∃ h (z = pair (rl_3 i A N) (pair B h) ∧ ef_cursor (bytes_slice B Out N) N H i h)"
			(proof (by member)))
		(theorem F ef_loop_pair ((B H A Out N class) (i h q z set))
			#"(q = bln_drain ∧ z = pair (rl_3 i A N) (pair B h)) ∧ ef_cursor (bytes_slice B Out N) N H i h → pair bln_drain (pair (rl_3 i A N) (pair B h)) ∈ ef_loop B H A Out N"
			(proof
				(p #"(q = bln_drain ∧ z = pair (rl_3 i A N) (pair B h)) ∧ ef_cursor (bytes_slice B Out N) N H i h → z = pair (rl_3 i A N) (pair B h) ∧ ef_cursor (bytes_slice B Out N) N H i h" (iand anlr anr))
				(e #"(q = bln_drain ∧ z = pair (rl_3 i A N) (pair B h)) ∧ ef_cursor (bytes_slice B Out N) N H i h → ∃ j ∃ t (z = pair (rl_3 j A N) (pair B t) ∧ ef_cursor (bytes_slice B Out N) N H j t)" (by exi p i h))
				(sylc mem_eq1 (sylc pair_eq anll anlr) (Lsyl (bi2i (!! ef_loop_at j t)) (iand anll e)))))
		(theorem F ef_loop_put ((B H A Out N class) (i h set))
			#"ef_cursor (bytes_slice B Out N) N H i h → pair bln_drain (pair (rl_3 i A N) (pair B h)) ∈ ef_loop B H A Out N"
			'(!! opsUse q (La1i (xSetN yz_nat8)) (!! opsUse z (La1i ym_pair_set) (Lsyl ef_loop_pair (iand (iand anlr anr) anll)))))
		(theorem F ef_loop_in ((B H A Out N I T class))
			#"ef_cursor (bytes_slice B Out N) N H I T ∧ is_set T → pair bln_drain (pair (rl_3 I A N) (pair B T)) ∈ ef_loop B H A Out N"
			(proof
				(c #"i = I ∧ h = T → (ef_cursor (bytes_slice B Out N) N H i h ↔ ef_cursor (bytes_slice B Out N) N H I T)" (by congr))
				(e #"i = I ∧ h = T → pair bln_drain (pair (rl_3 i A N) (pair B h)) = pair bln_drain (pair (rl_3 I A N) (pair B T))" (by congr))
				(!! opsUse i (Lsyl yn_number (Lsyl anll anl)) (!! opsUse h (Lsyl anr anl)
					(sylc mem_eq1 (Lsyl e (iand anlr anr)) (Lsyl ef_loop_put (mpbird (Lsyl c (iand anlr anr)) (Lsyl anl anll))))))))
		(theorem F pub ef_loop_zero ((B H A Out N class))
			#"pNat N ∧ is_set H → pair bln_drain (pair (rl_3 mz A N) (pair B H)) ∈ ef_loop B H A Out N"
			(proof
				(l #"pNat N → ¬ paLT N mz" (by lia))
				(Lsyl ef_loop_in (iand (iand (iand (La1i pZeroNat) (Lsyl l anl)) (La1i ef_writes_none)) anr))))

		(theorem F ef_sent_is ((B Out N I R T class))
			#"(ya_area B Out N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → ef_sent B Out N I R T = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice B Out N) N I) R) T"
			(proof
				(c #"bytes_slice B (yw_add u40 Out I) (yw_sub u40 N I) = ef_suffix (bytes_slice B Out N) N I → pr (linux_amd64_writeEvent u1 (bytes_slice B (yw_add u40 Out I) (yw_sub u40 N I)) R) T = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice B Out N) N I) R) T" (by congr))
				(Lsyl c (Lsyl anrr ef_request))))
		(theorem F ef_cursor_more ((X N H I T R class))
			#"((pNat N ∧ paLT N blc_most) ∧ ef_cursor X N H I T) ∧ (is_set T ∧ ef_advance N I R) → ef_cursor X N H (yw_add u40 I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T)"
			(proof
				(a #"(pNat N ∧ paLT N blc_most) ∧ ef_advance N I R → (pNat (pAdd I R) ∧ ¬ paLT N (pAdd I R)) ∧ (yw_add u40 I R = pAdd I R ∧ io_moved (yw_sub u40 N I) R)" ef_advance_ok)
				(w #"(ef_writes X N H I T ∧ is_set T) ∧ ef_advance N I R → ef_writes X N H (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T)" ef_writes_more)
				(c #"yw_add u40 I R = pAdd I R → (ef_cursor X N H (yw_add u40 I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T) ↔ ef_cursor X N H (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T))" (by congr))
				(by taut a w c (ef_cursor X N H I T) (ef_cursor X N H (pAdd I R) (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) T)))))
		(theorem F pub ef_loop_next ((B H A Out N I R T class))
			#"((ya_area B Out N ∧ paLT N blc_most) ∧ ef_cursor (bytes_slice B Out N) N H I T) ∧ (is_set T ∧ ef_advance N I R) → pair bln_drain (pair (rl_3 (yw_add u40 I R) A N) (pair B (ef_sent B Out N I R T))) ∈ ef_loop B H A Out N"
			(proof
				(n #"ya_area B Out N → pNat N" (Lsyl anlr ya_area_size))
				(c #"ef_sent B Out N I R T = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice B Out N) N I) R) T → (ef_cursor (bytes_slice B Out N) N H (yw_add u40 I R) (ef_sent B Out N I R T) ↔ ef_cursor (bytes_slice B Out N) N H (yw_add u40 I R) (pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice B Out N) N I) R) T))" (by congr))
				(e #"(ya_area B Out N ∧ paLT N blc_most) ∧ ef_cursor (bytes_slice B Out N) N H I T → ef_sent B Out N I R T = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice B Out N) N I) R) T" (Lsyl ef_sent_is (iand anl anrl)))
				(Lsyl ef_loop_in (iand (mpbird (Lsyl c (Lsyl e anl)) (Lsyl ef_cursor_more (iand (iand (iand (Lsyl n (Lsyl anll anl)) (Lsyl anlr anl)) anlr) anr))) (La1i ym_pair_set)))))

		(theorem F pub ef_loop_done ((M H Out N class) (m i h set))
			#"(ef_ready M m Out N ∧ ef_cursor (bytes_slice m Out N) N H i h) ∧ ¬ paLT i N → pair mz (pair m h) ∈ ef_exits M H Out N"
			(proof
				(n #"ef_ready M m Out N → pNat N" (Lsyl bytes_nat (Lsyl anl anrr)))
				(e #"(pNat i ∧ pNat N) ∧ (¬ paLT i N ∧ ¬ paLT N i) → i = N" yz_point)
				(c #"i = N → (ef_writes (bytes_slice m Out N) N H i h ↔ ef_writes (bytes_slice m Out N) N H N h)" (by congr))
				(w #"ef_ready M m Out N ∧ ef_writes (bytes_slice m Out N) N H N h → pair mz (pair m h) ∈ ef_exits M H Out N" ef_exit_ok)
				(by taut n e c w (ef_cursor (bytes_slice m Out N) N H i h))))
		(theorem F pub ef_loop_failed ((M H Out N class) (m i h r set))
			#"((ef_ready M m Out N ∧ ya_area m Out N) ∧ ef_cursor (bytes_slice m Out N) N H i h) ∧ (paLT i N ∧ (r = mz ∨ linux_amd64_error r)) → pair u2 (pair m (ef_sent m Out N i r h)) ∈ ef_exits M H Out N"
			(proof
				(l #"ef_ready M m Out N → paLT N blc_most" (Lsyl anr anrl))
				(s #"(ya_area m Out N ∧ paLT N blc_most) ∧ (pNat i ∧ ¬ paLT N i) → ef_sent m Out N i r h = pr (linux_amd64_writeEvent u1 (ef_suffix (bytes_slice m Out N) N i) r) h" ef_sent_is)
				(Lsyl ef_exit_failed (iand (iand (Lsyl anll anl) (iand (Lsyl anr anlr) anrl))
					(iand anrr (Lsyl s (iand (iand (Lsyl anlr anl) (Lsyl l (Lsyl anll anl))) (Lsyl anl anlr))))))))
	))
