# The text of a program of `define-sx` with its deps, each once and before those that use it, as it stands in the sources,
# comments too. Untrusted: a theorem is about the joined text
#   (sx-join FS DIRS FILE NAME)  the octets of the forms of NAME, which FILE defines; a library that FILE imports is looked for
#                                below DIRS, and a dep in FILE and in what it imports
#   (sx-join-main FS DIRS FILE NAME F)  the same with a function `main` that is F, from the octets of the input to 'ok of the
#                                output's

(define-library (frontend sx text join)
	(import (owl toplevel) (ya sys))
	(export sx-join sx-join-main)
	(begin
		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define (prefix? a l) (or (null? a) (and (pair? l) (eq? (car a) (car l)) (prefix? (cdr a) (cdr l)))))

		# what is behind the first `(define-sx NAME `, or #false
		(define (behind-head name l)
			(let ((head (string->list (string-append "(define-sx " (symbol->string name) " "))))
				(let loop ((l l)) (cond ((null? l) #false) ((prefix? head l) (list-tail l (length head))) (else (loop (cdr l)))))))
		# L up to the `)` that closes what is open at its start, and what is behind that
		(define (closing l)
			(let loop ((l l) (depth 0) (note #false) (out '()))
				(let ((c (car l)))
					(cond
						(note (loop (cdr l) depth (not (eq? c 10)) (cons c out)))
						((and (eq? c 35) (memv (cadr l) '(10 32))) (loop (cdr l) depth #true (cons c out)))
						((eq? c 40) (loop (cdr l) (+ depth 1) #false (cons c out)))
						((and (eq? c 41) (= depth 0)) (values (reverse out) (cdr l)))
						(else (loop (cdr l) (if (eq? c 41) (- depth 1) depth) #false (cons c out)))))))

		(define (library spec) (if (memq (car spec) '(only prefix except rename)) (library (cadr spec)) spec))
		(define (imports data)
			(append-map
				(λ (d)
					(cond
						((not (pair? d)) '()) ((eq? (car d) 'import) (map library (cdr d)))
						((eq? (car d) 'define-library) (imports (cddr d))) (else '())))
				data))
		(define (path lib)
			(string-append (foldr (λ (x r) (string-append (if (symbol? x) (symbol->string x) (str x)) (if (string=? r "") "" "/") r)) "" lib) ".scm"))

		(define (sx-join fs dirs file name)
			(define (octets file) (let ((b (read-file fs file))) (and b (bytevector->list b))))
			(define (files-of file)
				(let ((data (read-ll (read-file-string fs file))))
					(if (not data) (error "sx-join: cannot read" file))
					(cons file (append-map (λ (lib) (map (λ (d) (string-append d "/" (path lib))) dirs)) (imports (force-ll data))))))
			# DONE has the names joined already, OUT their texts, the last one first
			(define (add name files done out)
				(if (memq name done) (values done out)
					(let loop ((files files))
						(if (null? files) (error "sx-join: no define-sx of" name))
						(lets ((l (octets (car files))) (l (and l (behind-head name l))))
							(if (not l) (loop (cdr files))
								(lets ((deps l (closing (cdr l))) (text _ (closing l)) (mine (files-of (car files)))
										(done out
											(let each ((ds (car (read (string-append "((" (list->string deps) "))")))) (done done) (out out))
												(if (null? ds) (values done out) (lets ((done out (add (car ds) mine done out))) (each (cdr ds) done out))))))
									(values (cons name done)
										(cons (append (string->list (string-append "# " (symbol->string name) "\n")) text (list 10)) out))))))))
			(lets ((_ out (add name (list file) '() '()))) (foldr append '() (reverse out))))

		(define (sx-join-main fs dirs file name f)
			(append (sx-join fs dirs file name)
				(string->list (string-append "(define-fn (main (input (List Nat))) Out (" (symbol->string f) " input))\n"))))))
