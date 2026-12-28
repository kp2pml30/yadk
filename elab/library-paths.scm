# library-paths.scm CACHE ENTRY... -- ROOT...: imported library paths, once each. What a source imports is kept in the result cache
# CACHE, unless that is empty, by the hash of the source
(import (core imports) (core text) (core entry) (ya sys) (ya cache) (only (ya hash) blake3))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys)))
			(roots (cdr (member "--" args)))
			(cache (and (not (equal? (car args) "")) (make-cache fs (car args))))
			# the key of the library that reads a source, as a change in it can change the result
			(reader (let ((x (assq source-imports (sys-export-keys sys 'source-imports)))) (and x (cdr x))))
			(imports-at
				(λ (path)
					(lets ((bytes (read-file fs path)) (key (and bytes cache reader (cache-key "elab/imports" 1 (list reader (blake3 bytes))))) (old (and key (read-entry cache key))))
						(cond
							((not bytes) #f)
							((pair? old) (car old))
							(else (let ((found (source-imports bytes))) (if key (write-entry cache key (list found))) found))))))
			(start (let loop ((as (cdr args))) (if (equal? (car as) "--") '() (append (or (imports-at (car as)) (error "cannot read" (car as))) (loop (cdr as)))))))
		(let loop ((todo start) (seen empty))
			(if (null? todo) 0
				(lets ((name (caar todo)) (path (string-append (join "/" name) ".scm")) (key (string->symbol path)))
					(if (or (get seen key #f) (member (car name) '("core" "mm0" "out"))) (loop (cdr todo) seen)
						(begin
							(write-stdout sys (string-append path "\n"))
							(let ((found (let read ((rs roots)) (and (pair? rs) (or (imports-at (string-append (car rs) "/" path)) (read (cdr rs)))))))
								(loop (if found (append found (cdr todo)) (cdr todo)) (put seen key #t))))))))))
