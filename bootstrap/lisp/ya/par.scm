#| doc
Parallel Map

`(par-map f xs)` is `(map f xs)`, computed on worker threads: f is written once as a fasl image of a
worker closure, each element of xs is fasl-encoded, and each worker thread boots its own VM from
that image (c/par.c), decodes an element, applies f and returns the encoded result. Only bytes
cross threads. Elements and results are encoded as `fasl-encode` does, so procedures and userdata
among them fail.

`$YA_LISP_JOBS` threads, one per CPU the process may use when unset; with 1, and in a job, a worker VM runs on the calling thread. An
error in a job is an error of the caller, that of the lowest index failing; a job has no effects
but writing to stdout and stderr, others fail it. `(par-try f xs)` is the list of `((f x))` for each x, `#false` for
one whose job had an error.

`(par-dag f nodes)`, nodes `((KEY DEP ...) ...)`, KEYs distinct under `equal?` and DEPs among them,
is the list of `(f KEY DEP-RESULTS)` in the order of nodes, DEP-RESULTS the results of the node's
DEPs in their order. The nodes are jobs on the threads of 1 worker image, in the order of their
levels, a node's level 1 above its deepest dependency; a job starts once its dependencies' results
are there, which go to it as the bytes their jobs gave. With 1 job or 1 node the worker needs no extra thread.
An error is that of the lowest failing node in that order; a cycle, an unknown dependency or a key
twice is an error. `(par-dag f nodes share)` gives a node's dependents `(share RESULT)` in place of
its result, computed in its job, so that they take less than the caller keeps. With `(par-dag f nodes
share fs save)`, share `#false` for none, a job whose `(save KEY RESULT)` is `(PATH BYTEVECTOR ...)`, not
`#false`, writes that file as `write-file-atomic` does, before its dependents start.
|#

(define-library (ya par)

	(export
		par-map  # f (x ...) → (y ...), as map
		par-try  # f (x ...) → ((y) | #false ...), #false after an error
		par-digest # f → 32-byte bytevector, a hash of the code and data of f
		par-dag  # f ((key dep ...) ...) [share [fs save]] → ((f key dep-results) ...)
		par-jobs) # sys → the threads a par-map uses, 1 in a job

	(import
		(owl core)
		(owl list)
		(owl ff)
		(owl equal)
		(only (owl list-extra) iota list-ref length)
		(owl math)
		(owl string)
		(owl render)
		(owl symbol)
		(owl syscall)
		(only (owl intern) make-interner interner-intern)
		(only (owl eval env) verbose-vm-error empty-env)
		(only (ya sys) sys? fs?) (ya fasl))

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
			(let loop ((next thunk) (interner interner) (frames #n))
				(lets ((op a b c frames (run-with-cleanups next frames)))
					(cond
						((eq? op 2) (values #true a interner))
						((eq? op syscall-intern)
							(lets ((interner value (interner-intern interner b)))
								(loop (λ () (a value)) interner frames)))
						((eq? op syscall-set-names) (loop (λ () (a b)) interner frames))
						((eq? op syscall-error) (values #false (cons b c) interner))
						((eq? op 3) (values #false (list (str (verbose-vm-error empty-env a b c))) interner))
						(else (values #false (list "bad system call" op b c) interner))))))

		(define (message-string e)
			(fold (λ (s x) (string-append s " " (str* x))) (str (car e)) (cdr e)))

		# a worker's loop: jobs until none is left, a job's argument from what par-take gives by decode,
		# its result's (share result) for its dependents, if share; with try? the result is (RESULT), or
		# #false after an error
		(define (worker interner f decode share try?)
			(let ((take (declared "par-take")) (put (declared "par-put")))
				(let loop ((interner interner))
					(let ((blob (ext take #f #f #f)))
						(if blob
							(lets ((ok value interner
										(try interner
											(λ ()
												(lets ((y (f (decode blob))) (y (if try? (list y) y)))
													(cons (fasl-encode y) (and share (fasl-encode (share y)))))))))
								(cond
									(ok (ext put #true (car value) (cdr value)))
									(try? (ext put #true (fasl-encode #f) #f))
									(else
										(lets ((ok blob interner (try interner (λ () (fasl-encode value)))))
											(ext put #false (if ok blob (fasl-encode (list (message-string value)))) #f))))
								(loop interner))
							0)))))

		# a fasl image of a closure running f's jobs, with an interner of the symbols it holds, as
		# (owl fasl) writes images, in C (c/par.c)
		(define (worker-image f decode share try?)
			(let ((entry (λ (symbols) (λ (args) (worker (make-interner symbols #n) f decode share try?)))))
				(ext (declared "image-encode") (entry (ext (declared "image-symbols") entry #f #f)) #f #f)))

		(define (par-jobs sys)
			(if (sys? sys) (ext (declared "par-jobs") #f #f #f) (error "par-jobs: not sys" sys)))

		# the results of the jobs of blobs on the threads of image, decoded; deps as par-run takes them
		(define (par-call image blobs deps)
			(let ((res (ext (declared "par-run") image blobs deps)))
				(cond
					((car res) (map fasl-decode (cdr res)))
					((string? (cddr res)) (error (string-append (cddr res) ", job") (cadr res)))
					(else
						(let ((e (fasl-decode (cddr res))))
							(syscall syscall-error (car e) (cdr e)))))))

		(define (map-jobs f xs try?)
			(if (null? xs)
				'()
				(par-call (worker-image f fasl-decode #f try?) (map fasl-encode xs) #f)))

		(define (par-map f xs) (map-jobs f xs #f))

		(define (par-try f xs) (map-jobs f xs #t))

		# of all that f's result depends on but its argument, for the key of a cached result: the same for code
		# compiled by this process and the same code loaded, unless f reaches an ff of 2 symbols or more, whose
		# order is that of their addresses
		(define (par-digest f) (ext (declared "image-digest") f #f #f))

		(define (index-of key keyed)
			(let ((x (find (λ (k) (equal? (car k) key)) keyed)))
				(if x (cdr x) (error "par-dag: an unknown dependency" key))))

		# (PATH BYTEVECTOR ...) written from a job; a path with a NUL would name a prefix of itself
		(define (save-file file)
			(and (not (memq 0 (string->list (car file))))
				(ext (declared "par-save") (c-string (car file)) (cdr file) #f)))

		(define (par-dag f nodes . options)
			(lets ((share fs save
						(cond
							((null? options) (values #f #f #f))
							((null? (cdr options)) (values (car options) #f #f))
							(else (values (car options) (cadr options) (caddr options)))))
					(_ (if (and save (not (fs? fs))) (error "par-dag: not an fs value:" fs)))
					(run
						(λ (x)
							(lets ((y (f (car x) (cdr x))) (file (and save (save (car x) y))))
								(if file (save-file file))
								y)))
					(n (length nodes))
					(node (fold (λ (ff k) (put ff (cdr k) (car k))) empty (zip cons nodes (iota 0 1 n))))
					(keyed (zip cons (map car nodes) (iota 0 1 n)))
					(deps
						(fold
							(λ (ff k)
								(if (not (eq? (index-of (car k) keyed) (cdr k))) (error "par-dag: a key twice" (car k)))
								(put ff (cdr k) (map (λ (d) (index-of d keyed)) (cdr (get node (cdr k) #f)))))
							empty keyed))
					# node → its level, by depth-first search; a node on the path again is a cycle
					(levels
						(fold
							(λ (levels i)
								(let visit ((i i) (levels levels) (path empty))
									(cond
										((get levels i #f) levels)
										((get path i #f) (error "par-dag: a cycle through" (car (get node i #f))))
										(else
											(let ((levels (fold (λ (levels j) (visit j levels (put path i #t))) levels (get deps i '()))))
												(put levels i (fold (λ (l j) (max l (+ 1 (get levels j 0)))) 0 (get deps i '()))))))))
							empty (iota 0 1 n)))
					(top (fold (λ (m i) (max m (get levels i 0))) 0 (iota 0 1 n)))
					# the nodes by level, so that a node's dependencies come before it
					(order (foldr append '() (map (λ (l) (filter (λ (i) (= (get levels i 0) l)) (iota 0 1 n))) (iota 0 1 (+ top 1)))))
					(results
						(if (null? order)
							empty
							(lets ((pos (fold (λ (ff ip) (put ff (car ip) (cdr ip))) empty (zip cons order (iota 0 1 n))))
									(ys (par-call
											(worker-image run (λ (blobs) (cons (fasl-decode (car blobs)) (map fasl-decode (cdr blobs))))
												share #f)
											(map (λ (i) (fasl-encode (car (get node i #f)))) order)
											(map (λ (i) (map (λ (j) (get pos j #f)) (get deps i '()))) order))))
								(fold (λ (rs iy) (put rs (car iy) (cdr iy))) empty (zip cons order ys))))))
				(map (λ (i) (get results i #f)) (iota 0 1 n))))))
