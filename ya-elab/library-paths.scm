# library-paths.scm CACHE ENTRY... -- ROOT...: imported library paths, once each
(import (core imports) (core text) (ya sys) (ya cache))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))) (cache (car args))
			(roots (cdr (member "--" args)))
			(imports (if (equal? cache "") source-imports (make-cached (make-cache fs cache) "prepare/imports" 1 source-imports)))
			(read-at (λ (path) (read-file-string fs path)))
			(start (let loop ((as (cdr args))) (if (equal? (car as) "--") '() (append (imports (read-at (car as))) (loop (cdr as)))))))
		(let loop ((todo start) (seen empty))
			(if (null? todo) 0
				(lets ((name (caar todo)) (path (string-append (join "/" name) ".scm")) (key (string->symbol path)))
					(if (or (get seen key #f) (member (car name) '("core" "mm0" "out"))) (loop (cdr todo) seen)
						(begin
							(write-stdout sys (string-append path "\n"))
							(let ((text (let read ((rs roots))
								(and (pair? rs) (or (read-at (string-append (car rs) "/" path)) (read (cdr rs)))))))
								(loop (if text (append (imports text) (cdr todo)) (cdr todo)) (put seen key #t))))))))))
