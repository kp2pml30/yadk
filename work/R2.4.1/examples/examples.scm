# Transpiled once from R2.4.1/examples/examples.mm1 at de1a375a8958; this is the source
(define-library (R2.4.1 examples examples)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.4.1 sys write) F) R2.4.1/sys/write:)
		(prefix (only (R2.4.1 sysmem examples) F) R2.4.1/sysmem/examples:)
		(prefix (only (R1.2.1 literals sample) F) R1.2.1/literals/sample:)
		(prefix (only (R2.4.1 examples numeric) F) R2.4.1/examples/numeric:))
	(export F)
	(begin
		(define F (unit "R2.4.1/examples/examples"))
		(import-unit F R2.4.1/sys/write:F)
		(import-unit F R2.4.1/sysmem/examples:F)
		(import-unit F R1.2.1/literals/sample:F)
		(import-unit F R2.4.1/examples/numeric:F)
		(def F sys_hdrRuns ((s h z n set) (dummy e set)) wff
			#"sys_request s h z n lit_hdr /\ paLT mz u1 /\ paLT u1 n /\ (E. e sys_write1 s h z n s lit_hdr n lit_hdr e) /\ (E. e sys_write1 s h z n s lit_hdr u1 (bytes_slice lit_hdr mz u1) e) /\ (E. e sys_write1 s h z n s lit_hdr mz bytes_empty e) /\ E. e sys_write1 s h z n s lit_hdr sys_eintr bytes_empty e")
		(theorem F hdrRunsD
			((G wff) (s h z n set) (two #"G -> n = u2") (rq #"G -> sys_request s h z n lit_hdr"))
			#"G -> sys_hdrRuns s h z n"
			(fresh
				'(iand
					(iand
						(iand
							(iand (iand (iand rq (La1i hdrLt01)) (Lsyl hdrPositiveShort two))
								(sylc (!! sys_returning e) rq (sylc sys_fullExact (Lsyl sys_requestSeq rq) (Lsyl hdrFits two))))
							(sylc (!! sys_returning e) rq
								(Lmpd (Lsyl hdrPositiveShort two) (Lmpd (La1i (gd1 pZeroNat)) (sylc sys_short (Lsyl sys_requestSeq rq) (Lsyl hdrFits two))))))
						(sylc (!! sys_returning e) rq
							(sylc sys_zeroExact (Lsyl sys_requestSeq rq) (Lsyl hdrFits two))))
					(sylc (!! sys_returning e) rq
						(sylc sys_errorEintr (Lsyl sys_requestSeq rq) (Lsyl hdrFits two))))))
		(theorem F hdrWorld ((h z n set) (bound s set))
			#"z = mz -> (finiteNat n /\ n = u2) -> E. s (z = mz /\ n = u2 /\ sys_hdrRuns s h z n)"
			'(exp @ Lmpd
				(Lmpd (mpbird (Lsyl sys_seqLen anrr) (La1i lit_hdr_seq))
					(sylc (!! sys_graphWorld s) anl (Lsyl hdrBelow anr))) @ !! eximd s @ exp @ iand
				(iand anll (Lsyl anr anlr)) (hdrRunsD (Lsyl anr anlr) anr)))
		(theorem F pub sys_hdrAdmissions ((h set) (bound z n s set))
			#"E. z E. n E. s (z = mz /\ n = u2 /\ sys_hdrRuns s h z n)"
			'(!! eximi z (Lsyl (mpi (gd0 (gd1 pZeroNat)) (!! eximd n (!! hdrWorld s))) anr) pZeroNat))))
