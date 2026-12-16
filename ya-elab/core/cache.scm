# The result cache of units (core main). The key of a unit's entry covers what can change its result:
# - the run's options: the image and the binary (the VM, the C store, the compiler, ya-lisp's
#   libraries), the key of (core elab)'s library, so of all it imports, --store, --fuel, --param and
#   the format of the output
# - the key of the unit's library, which covers its source and those of its whole import closure
# - the keys of the units it imports, and the contents of the frozen files

(define-library (core cache)
	(import (owl toplevel) (ya sys) (ya hash) (ya cache) (only (ya fasl) fasl-encode fasl-decode-or)
		(only (mm0 lex) empty-atoms) (only (mm0 load) normalize-path load-file empty-cache) (only (mm0 env) env-files))
	(export unit-keys read-entry write-entry)
	(begin
		# of what (core main) has to do with a result: what a job runs a unit on, and what an entry holds
		(define results-version 1)

		(define (read-entry cache key)
			(let ((v (cache-lookup cache key #f)))
				(and (list? v) (= (length v) 3) (equal? key (car v))
					(list? (caddr v)) (all bytevector? (caddr v))
					(equal? (cadr v) (blake3 (caddr v))) (fasl-decode-or (caddr v) #f))))

		(define (write-entry cache key value)
			(let ((blob (fasl-encode value))) (cache-store cache key (list key (blake3 blob) blob))))

		(define (file-hash fs path)
			(let ((bytes (read-file-chunks fs path))) (and bytes (blake3 bytes))))

		(define (frozen-key fs base x)
			(define (at path) (normalize-path (string-append base "/" path)))
			(let ((mmu (file-hash fs (at (cadr x)))) (mm0 (caddr x)))
				(and mmu (if (not mm0) mmu
					(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms (at mm0))))
						(and (pair? loaded)
							(let ((ds (map (λ (p) (file-hash fs (symbol->string p))) (env-files (car loaded)))))
								(and (all bytevector? ds) (cons mmu ds)))))))))

		(define (unit-keys fs base table imports options)
			(define (visit memo i)
				(if (get memo i #f) memo
					(lets ((u (get table i #f)) (ds (imports u)) (memo (fold visit memo ds))
							(keys (map (λ (j) (get memo j 'unknown)) ds))
							(frozen (map (λ (x) (frozen-key fs base x)) (filter (λ (x) (eq? (car x) 'frozen)) (caddr u)))))
						(put memo i (if (and (cadr u) (all string? keys) (not (any not frozen)))
							(cache-key "elab/unit" results-version (list options (car u) (cadr u) keys frozen)) 'unknown)))))
			(ff-fold (λ (memo i _) (visit memo i)) empty table))))
