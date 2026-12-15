# Read the files as consecutive MMU chunks; round-trip the frozen items and parse their proofs
(import (mm0 lex) (out mmu))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys))
			(chunks (foldr append '() (map (λ (f) (read-file-chunks fs f)) (cdr args))))
			(items atoms (mmu-read-chunks chunks empty-atoms)))
		(if (string? items)
			(begin (write-stderr sys items) 1)
			(let loop ((xs items) (atoms atoms))
				(cond
					((null? xs) (if (write-file fs (car args) (foldr append '() (map item-chunks items))) 0 1))
					((eq? (item-kind (car xs)) 'theorem)
						(lets ((p atoms (item-proof-sexps (car xs) atoms)))
							(if (equal? p (list '() (caar (list-ref (item-decl (car xs)) 3)))) (loop (cdr xs) atoms)
								(begin (write-stderr sys (if (string? p) p "wrong parsed proof")) 1))))
					(else (loop (cdr xs) atoms)))))))
