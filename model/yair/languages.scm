# The languages between the passes of a compiler, as (bootstrap sx pipeline pass) has them: what the data of each does
(define-library (model yair languages)
	(import (owl toplevel) (only (bootstrap sx pipeline pass) language s))
	(export object bottom elf elf-regs)
	(begin
		(define object (language (λ (p) (s "yo_traces (yod_prog " p ")"))))
		(define bottom (language (λ (p) (s "yb_traces (sxd_prog " p ")"))))
		(define elf (language (λ (o) (s "elf_traces (sxd_bytes " o ")"))))
		# with the instructions of model/amd64/regs too
		(define elf-regs (language (λ (o) (s "elf_regTraces (sxd_bytes " o ")"))))))
