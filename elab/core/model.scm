# The .mm0 a proof file proves, read (load-mm0), and kept in the result cache. The key of its entry
# has this library's, so an entry is of the code that reads it

(define-library (core model)
	(import (owl toplevel) (ya sys) (only (ya hash) blake3 hash32 image-hash) (only (ya fasl) fasl-encode) (only (ya cache) make-cache)
		(mm0 lex) (mm0 env) (mm0 load) (core text) (core entry) (only (core elab) flat-decls))
	(export load-mm0 directory-of)
	(begin
		(define (directory-of path)
			(let ((parts (split-char path #\/)))
				(if (null? (cdr parts)) "." (join "/" (reverse (cdr (reverse parts)))))))

		# p from the directory dir, both normalized, as ../ and names
		(define (relative-path dir p)
			(let loop ((ds (if (equal? dir ".") '() (split-char dir #\/))) (ps (split-char p #\/)))
				(if (and (pair? ds) (pair? (cdr ps)) (equal? (car ds) (car ps)))
					(loop (cdr ds) (cdr ps))
					(join "/" (append (map (λ (d) "..") ds) ps)))))

		# the declarations of the .mm0 at path and its imports, flat: (values DECLS #true), or
		# (values '() PROBLEM) as load-file has it. With a memo directory (the result cache's),
		# MEMO/mm0/KEY keeps them with the BLAKE3 of every file the load read, named from path's
		# directory, KEY of path's text: a load whose files are the same is not parsed again
		(define (load-mm0 fs memo build path)
			(lets ((dir (directory-of path))
					(bv (and memo (read-file-chunks fs path)))
					(entries (and bv (make-cache fs memo)))
					(key (and bv (string-append "mm0/" (hash32 (blake3 (fasl-encode (list "ya-elab mm0 3" (image-hash) build (blake3 bv))))))))
					(old (and key (read-entry entries key)))
					(hash-of (λ (rel) (let ((c (read-file-chunks fs (normalize-path (string-append dir "/" rel))))) (and c (blake3 c))))))
				(if (and (pair? old) (list? (car old)) (list? (cdr old))
						(all (λ (x) (and (pair? x) (string? (car x)) (cdr x) (equal? (hash-of (car x)) (cdr x)))) (car old))
						(all (λ (d) (and (list? d) (pair? d) (pair? (cdr d)) (or (memq (car d) '(input output)) (cached-step? (list 'pub d))))) (cdr old)))
					(values (cdr old) #t)
					(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms path)))
						(if (not (pair? loaded))
							(values '() loaded)
							(let ((decls (flat-decls loaded cache)))
								(if key
									(write-entry entries key
										(cons (map (λ (f) (let ((rel (relative-path dir (symbol->string f)))) (cons rel (hash-of rel)))) (env-files (car loaded))) decls)))
								(values decls #t)))))))))
