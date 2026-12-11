#| doc
Parallel Map

`(par-map f xs)` is `(map f xs)`, computed on worker threads: f is written once as a fasl image of a
worker closure, each element of xs is fasl-encoded, and each worker thread boots its own VM from
that image (c/par.c), decodes an element, applies f and returns the encoded result. Only bytes
cross threads. Elements and results are encoded as `fasl-encode` does, so procedures and userdata
among them fail.

`$YA_LISP_JOBS` threads, the core count when unset; with 1, and in a job, it runs `map` itself. An
error in a job is an error of the caller, that of the lowest index failing; a job has no effects
but writing to stdout and stderr, others fail it.
|#

(define-library (ya par)

	(export
		par-map) # f (x ...) → (y ...), as map

	(import
		(owl core)
		(owl list)
		(owl math)
		(owl string)
		(owl render)
		(owl symbol)
		(owl syscall)
		(only (owl intern) make-interner interner-intern)
		(only (owl eval env) verbose-vm-error empty-env)
		(prefix (only (owl fasl) fasl-encode objects-below) image-)
		(ya fasl))

	(begin

		# the index of the declared C function, see c/ext.h
		(define (declared name)
			(let loop ((i 1))
				(let ((d (ext 0 i #f #f)))
					(cond
						((not d) (error "no declared function" name))
						((string=? (car d) name) i)
						(else (loop (+ i 1)))))))

		(define syscall-set-names 7)

		# thunk under its own runtime, symbols interned in interner → (values ok? value interner),
		# value the error's (message . irritants) unless ok?
		(define (try interner thunk)
			(let loop ((next thunk) (interner interner))
				(lets ((op a b c (run next)))
					(cond
						((eq? op 2) (values #true a interner))
						((eq? op syscall-intern)
							(lets ((interner value (interner-intern interner b)))
								(loop (λ () (a value)) interner)))
						((eq? op syscall-set-names) (loop (λ () (a b)) interner))
						((eq? op syscall-error) (values #false (cons b c) interner))
						((eq? op 3) (values #false (list (str (verbose-vm-error empty-env a b c))) interner))
						(else (values #false (list "bad system call" op b c) interner))))))

		(define (message-string e)
			(fold (λ (s x) (string-append s " " (str* x))) (str (car e)) (cdr e)))

		# a worker's loop: jobs until none is left
		(define (worker interner f)
			(let ((take (declared "par-take")) (put (declared "par-put")))
				(let loop ((interner interner))
					(let ((blob (ext take #f #f #f)))
						(if blob
							(lets ((ok value interner (try interner (λ () (fasl-encode (f (fasl-decode blob)))))))
								(if ok
									(ext put #true value #f)
									(lets ((ok blob interner (try interner (λ () (fasl-encode value)))))
										(ext put #false (if ok blob (fasl-encode (list (message-string value)))) #f)))
								(loop interner))
							0)))))

		# a fasl image of a closure running f's jobs, with an interner of the symbols it holds
		(define (worker-image f)
			(let ((entry (λ (symbols) (λ (args) (worker (make-interner symbols #n) f)))))
				(image-fasl-encode (entry (keep symbol? (image-objects-below entry))))))

		(define (par-map f xs)
			(if (or (null? xs) (< (ext (declared "par-jobs") #f #f #f) 2))
				(map f xs)
				(let ((res (ext (declared "par-run") (worker-image f) (map fasl-encode xs) #f)))
					(cond
						((car res) (map fasl-decode (cdr res)))
						((string? (cddr res)) (error (string-append (cddr res) ", job") (cadr res)))
						(else
							(let ((e (fasl-decode (cddr res))))
								(syscall syscall-error (car e) (cdr e))))))))))
