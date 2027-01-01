(define-library (backend baseline proof loop-end-stdout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-transport) F) backend/baseline/proof/loop-end-transport:)
		(prefix (only (backend baseline proof elf-finish-stdout) F) backend/baseline/proof/elf-finish-stdout:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-stdout"))
		(import-unit F backend/baseline/proof/loop-end-transport:F)
		(import-unit F backend/baseline/proof/elf-finish-stdout:F)

		(theorem F pub lce_stdout ((X N Tr class) (t set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ef_out Tr mz) ∧ ef_writes X N Tr N t → ef_out t X"
			(proof
				(o #"((bytes_seq X N ∧ paLT N blc_most) ∧ ef_out Tr mz) ∧ ef_writes X N Tr N t → ef_out t (io_cat mz X)"
					(Lsyl ef_trace_all (iand (iand anll (iand anlr (La1i ioSeqNil))) anr)))
				(mpbid (Lsyl ef_out_eq (iand (La1i mEqId) (Lsyl ioCatNilL (Lsyl anl anll)))) o)))
		(theorem F lce_file_eq ((W X Y class)) #"X = Y → (rawFile W X ↔ rawFile W Y)"
			(proof
				(f #"X = Y → (elf_file X ↔ elf_file Y)" (by congr))
				(a #"X = Y → (rbe_entry W X l ↔ rbe_entry W Y l)" (by congr))
				(r #"X = Y → (rbe_rows W X l ls z ↔ rbe_rows W Y l ls z)" (Lsyl lce_transport (iand Lid (iand (La1i mEqId) (La1i mEqId)))))
				(aneqd f (!! exeqd l (!! exeqd ls (!! exeqd z (aneq2d (aneqd r a))))))))
		(theorem F pub lce_out_file ((W X class) (t set) (bound e set))
			#"rawFile W X ∧ ef_out t X → ∃ e (rawFile W e ∧ io_out t e)"
			(proof
				(p #"rawFile W X → io_out t e ∧ e = X → rawFile W e ∧ io_out t e" (exp (iand (mpbird (Lsyl lce_file_eq anrr) anl) anrl)))
				(sylc (!! eximd e p) anl (Lsyl (!! ef_out_witness e) anr))))
	))
