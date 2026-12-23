# Files and imports. Each file is parsed once per run: the cache maps a normalized path (a symbol)
# to loading, an mm0-error, or (ENV . DECLS). An import merges the imported environment: its
# files in order, each file's declarations added again unless already present, as mm0-rs does

(define-library (mm0 load)
	(import (owl toplevel) (mm0 error) (mm0 lex) (mm0 pieces) (mm0 env) (mm0 parse) (mm0 print))
	(export
		empty-cache load-file load-bytes load-pieces print-file
		normalize-path resolve-import directory-of split-path)
	(begin
		(define empty-cache empty)

		(define (split-path s)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(cond
					((null? cs) (reverse (cons (list->string (reverse cur)) out)))
					((eq? (car cs) #\/) (loop (cdr cs) '() (cons (list->string (reverse cur)) out)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		(define (join-path parts)
			(if (null? parts)
				"."
				(fold (lambda (acc p) (string-append acc "/" p)) (car parts) (cdr parts))))

		# Lexically: . and empty parts dropped, .. cancels a preceding name
		(define (normalize-path s)
			(let* ((absolute (and (> (string-length s) 0) (eq? (string-ref s 0) #\/)))
					(parts
						(reverse
							(fold
								(lambda (acc p)
									(cond
										((or (equal? p "") (equal? p ".")) acc)
										((and (equal? p "..") (pair? acc) (not (equal? (car acc) ".."))) (cdr acc))
										(else (cons p acc))))
								'() (split-path s))))
					(joined (join-path parts)))
				(if absolute (string-append "/" joined) joined)))

		(define (directory-of path)
			(let ((parts (split-path path)))
				(if (null? (cdr parts)) "." (join-path (reverse (cdr (reverse parts)))))))

		(define (resolve-import from target)
			(if (and (> (string-length target) 0) (eq? (string-ref target 0) #\/))
				(normalize-path target)
				(normalize-path (string-append (directory-of from) "/" target))))

		(define (cache-key path) (string->symbol path))

		# Adds the files of imported that env lacks; env or fault
		(define (merge env imported cache)
			(fold
				(lambda (env f)
					(cond
						((fault? env) env)
						((env-has-file? env f) env)
						(else
							(let ((r (fold (lambda (env d) (if (fault? env) env (env-add env d))) env (cdr (get cache f #f)))))
								(if (fault? r) r (env-add-file r f))))))
				env (env-files imported)))

		# Parses the pieces of the file path; imports go through load-file and the cache
		(define (load-pieces load-file fs cache atoms path pieces)
			(let next ((pieces pieces) (before '()) (env env-empty) (fresh #t) (decls '()) (cache cache) (atoms atoms))
				(lets ((bv (car pieces)) (toks atoms (lex bv atoms)))
					(let loop ((toks toks) (env env) (fresh fresh) (decls decls) (cache cache) (atoms atoms))
						(define (stop f) (values (locate f path bv (reverse before)) cache atoms))
						(let ((start (tok-offset (car toks))) (r (parse-statement env atoms bv toks)))
							(cond
								((fault? r) (stop r))
								((not (car r))
									(if (null? (cdr pieces))
										(values (cons env (reverse decls)) cache atoms)
										(next (cdr pieces) (cons bv before) env fresh decls cache atoms)))
								(else
									(let ((d (car r)) (rest (cadr r)) (atoms (caddr r)))
										(if (eq? (decl-kind d) 'import)
											(let ((target (resolve-import path (decl-name d))))
												(lets ((imp cache atoms (load-file fs cache atoms target)))
													(cond
														((eq? imp 'cycle) (stop (make-fault 'import start #f (string-append "import cycle through " target))))
														((eq? imp 'unreadable) (stop (make-fault 'import start #f (string-append "cannot read " target))))
														((mm0-error? imp) (values imp cache atoms))
														(else
															(let ((env (if fresh (car imp) (merge env (car imp) cache))))
																(if (fault? env)
																	(stop (fault-at env start))
																	(loop rest env #f (cons d decls) cache atoms)))))))
											(let ((env (env-add env d)))
												(if (fault? env)
													(stop (fault-at env start))
													(loop rest env #f (cons d decls) cache atoms))))))))))))

		# fs cache atoms path -> (values R cache atoms), R one of (ENV . DECLS), an mm0-error in the
		# file or its imports, cycle (path is being loaded), unreadable
		(define (load-file fs cache atoms path)
			(let* ((path (normalize-path path)) (key (cache-key path)) (old (get cache key #f)))
				(cond
					((eq? old 'loading) (values 'cycle cache atoms))
					(old (values old cache atoms))
					(else
						(let ((pieces (read-mm0-pieces fs path)))
							(cond
								((not pieces) (values 'unreadable (put cache key 'unreadable) atoms))
								((string? pieces) (values (make-mm0-error 'io path 1 1 #f pieces) cache atoms))
								(else
									(lets ((r cache atoms (load-pieces load-file fs (put cache key 'loading) atoms path pieces))
											(r (if (mm0-error? r) r (cons (env-add-file (car r) key) (cdr r)))))
										(values r (put cache key r) atoms)))))))))

		(define (load-bytes fs cache atoms path bv) (load-pieces load-file fs cache atoms path (list bv)))

		# The declarations of a loaded file as text, each printed in the environment it was parsed in
		(define (print-file cache path decls)
			(let loop ((ds decls) (env env-empty) (fresh #t) (out '()))
				(if (null? ds)
					(string-concatenate (reverse out))
					(let* ((d (car ds)) (text (print-decl env d)))
						(if (eq? (decl-kind d) 'import)
							(let ((imp (get cache (cache-key (resolve-import path (decl-name d))) #f)))
								(loop (cdr ds) (if fresh (car imp) (merge env (car imp) cache)) #f (cons text out)))
							(loop (cdr ds) (env-add env d) #f (cons text out)))))))))
