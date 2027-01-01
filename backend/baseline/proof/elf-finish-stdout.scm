(define-library (backend baseline proof elf-finish-stdout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-trace) F) backend/baseline/proof/elf-finish-trace:)
		(prefix (only (backend baseline proof elf-finish-eof) F) backend/baseline/proof/elf-finish-eof:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-stdout"))
		(import-unit F backend/baseline/proof/elf-finish-trace:F)
		(import-unit F backend/baseline/proof/elf-finish-eof:F)

		(theorem F ef_out_witness ((B class) (t set) (bound b set)) #"ef_out t B → ∃ b (io_out t b ∧ b = B)"
			(proof
				(p #"(h = t ∧ a = B) ∧ io_out h a → io_out t a ∧ a = B" (iand (Lsyl ioLogEq (iand anr (iand anll (La1i mEqId)))) anlr))
				(q #"(h = t ∧ a = B) ∧ io_out h a → ∃ b (io_out t b ∧ b = B)" (by exi p a))
				(!! eex h (!! eex a q))))
		(theorem F pub ef_stdout_append ((X N class) (h a t set) (bound b set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ (io_out h a ∧ x_seq a)) ∧ ef_writes X N h N t → ∃ b (io_out t b ∧ b = io_cat a X)"
			'(Lsyl (!! ef_out_witness b) (Lsyl ef_trace_all (iand (iand anll (iand (Lsyl (bi2i ef_out_at) (Lsyl anrl anl)) (Lsyl anrr anl))) anr))))

		(theorem F ef_stdout_from ((M In K H X N class) (t set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ys_input mz M In K H) ∧ ef_writes X N H N t → ef_out t X ∧ ef_out (pr (linux_amd64_exitEvent mz) t) X"
			(proof
				(a #"ys_input mz M In K H → ef_out H mz" ef_input_out)
				(o #"((bytes_seq X N ∧ paLT N blc_most) ∧ (ef_out H mz ∧ x_seq mz)) ∧ ef_writes X N H N t → ef_out t (io_cat mz X)" ef_trace_all)
				(z #"x_seq mz" ioSeqNil)
				(c #"bytes_seq X N → io_cat mz X = X" ioCatNilL)
				(e #"io_cat mz X = X → (ef_out t (io_cat mz X) ↔ ef_out t X)" (Lsyl ef_out_eq (iand (La1i mEqId) Lid)))
				(s #"bytes_seq X N → x_seq X" x_seqView)
				(l #"ef_out t X ∧ x_seq X → ef_out (pr (linux_amd64_exitEvent mz) t) X" ef_out_exit)
				(by taut a o z c e s l)))
		(theorem F pub ef_stdout ((M In K H X N class) (t set) (bound b j d set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ys_input mz M In K H) ∧ ef_writes X N H N t → (∃ b (io_out t b ∧ b = X)) ∧ ∃ j ∃ d ((j = pr (linux_amd64_exitEvent mz) t ∧ d = X) ∧ io_out j d)"
			'(iand (Lsyl (!! ef_out_witness b) (anld ef_stdout_from)) (anrd ef_stdout_from)))
		(theorem F pub ef_stdout_one ((M In K H X N class) (t e set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ys_input mz M In K H) ∧ ef_writes X N H N t → io_out t e → e = X"
			'(exp (Lsyl ef_out_one (iand (Lsyl (bi2i ef_out_at) anr) (Lsyl (anld ef_stdout_from) anl)))))
		(theorem F pub ef_stdout_exit_one ((M In K H X N class) (t j e set))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ys_input mz M In K H) ∧ ef_writes X N H N t → j = pr (linux_amd64_exitEvent mz) t ∧ io_out j e → e = X"
			'(exp (Lsyl ef_out_one (iand (Lsyl ef_out_intro (iand (iand anrl (La1i mEqId)) anrr)) (Lsyl (anrd ef_stdout_from) anl)))))
	))
