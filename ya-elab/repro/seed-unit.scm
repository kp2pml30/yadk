# Build a checksummed entry, including malformed values the real writer would not emit.
(import (owl toplevel) (ya sys) (ya fasl) (ya hash) (ya cache))
(define (main sys)
	(lets ((args (cdr (command-line sys))) (cache (make-cache (sys-fs sys) (car args))) (key (cadr args))
			(blob (fasl-encode (case (string->symbol (caddr args))
				((partial) '(() (pub (infixl an))))
				(else '(()))))))
		(if (cache-store cache key (list key (blake3 blob) blob)) 0 1)))
