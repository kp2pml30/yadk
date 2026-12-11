(define-library (core cache)
	(import (owl toplevel) (ya sys) (ya hash) (ya cache)
		(only (mm0 lex) empty-atoms) (only (mm0 load) normalize-path load-file empty-cache) (only (mm0 env) env-files))
	(export unit-keys)
	(begin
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
							(cache-key "elab/unit" 1 (list options (car u) (cadr u) keys frozen)) 'unknown)))))
			(ff-fold (λ (memo i _) (visit memo i)) empty table))))
