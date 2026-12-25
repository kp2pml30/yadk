# The numbers of elf_cells and elf_codeEnd of model/linux/elf, for proofs that compute with them
(define-library (backend amd64-bootstrap proof layout)
	(import (owl toplevel))
	(export elf-cells elf-code-end octets4)
	(begin
		(define elf-cells #x200000)
		(define elf-code-end #x80000000)
		# N in 4 octets, the low one first
		(define (octets4 n) (map (λ (i) (remainder (quotient n (expt 256 i)) 256)) '(0 1 2 3)))))
