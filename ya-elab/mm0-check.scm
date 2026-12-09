# ya-lisp ya-elab/mm0-check.scm [--roundtrip] [--mmb-dir DIR] FILE ...
# Parses each .mm0 file with its imports and prints 1 line per file: ok with declaration counts,
# or the first error. --roundtrip prints each file back, parses the text and compares the
# declaration lists. --mmb-dir compares the sort, term and theorem names in scope with those of
# DIR/FILE.mmb as compiled by mm0-rs. Exit status 1 when any file fails

(import (mm0 error) (mm0 lex) (mm0 env) (mm0 load) (mm0 mmb))

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map show parts)) "\n")))

(define (options args)
	(let loop ((args args) (roundtrip #f) (mmb-dir #f))
		(cond
			((null? args) (values roundtrip mmb-dir '()))
			((equal? (car args) "--roundtrip") (loop (cdr args) #t mmb-dir))
			((and (equal? (car args) "--mmb-dir") (pair? (cdr args))) (loop (cddr args) roundtrip (cadr args)))
			(else (values roundtrip mmb-dir args)))))

# The first position where 2 lists differ, as a short text, or #false
(define (first-difference as bs)
	(let loop ((as as) (bs bs) (i 0))
		(cond
			((and (null? as) (null? bs)) #f)
			((null? as) (string-append "#" (show i) ": only in mm0-rs: " (show (car bs))))
			((null? bs) (string-append "#" (show i) ": only here: " (show (car as))))
			((equal? (car as) (car bs)) (loop (cdr as) (cdr bs) (+ i 1)))
			(else (string-append "#" (show i) ": " (show (car as)) " here, " (show (car bs)) " in mm0-rs")))))

(define (roundtrip-problem fs cache atoms path decls)
	(let* ((text (print-file cache path decls))
			(bv (list->bytevector (string->bytes text))))
		(lets ((r cache atoms (load-bytes fs cache atoms path bv)))
			(values
				(cond
					((mm0-error? r) (string-append "the printed text does not parse: " (format-error r)))
					((first-difference (cdr r) decls) => (lambda (d) (string-append "declarations differ at " d)))
					(else #f))
				atoms))))

(define (mmb-problem fs dir path env)
	(let ((bv (read-file fs (string-append dir "/" path ".mmb"))))
		(if (not bv)
			(string-append "cannot read " dir "/" path ".mmb")
			(let ((theirs (mmb-names bv)))
				(if (string? theirs)
					theirs
					(let loop ((kinds '("sorts" "terms" "theorems")) (ours (env-names env)) (theirs theirs))
						(cond
							((null? kinds) #f)
							((first-difference (car ours) (car theirs))
								=> (lambda (d) (string-append (car kinds) " differ at " d)))
							(else (loop (cdr kinds) (cdr ours) (cdr theirs))))))))))

(define (main sys)
	(let ((fs (sys-fs sys)))
		(lets ((roundtrip mmb-dir files (options (cdr (command-line sys)))))
			(if (null? files)
				(begin
					(write-stderr sys "usage: mm0-check.scm [--roundtrip] [--mmb-dir DIR] FILE ...\n")
					2)
				(let loop ((todo files) (cache empty-cache) (atoms empty-atoms) (failed 0) (decls 0))
					(if (null? todo)
						(begin
							(say sys "files " (length files) "; failed " failed "; declarations " decls)
							(if (= failed 0) 0 1))
						(let ((path (normalize-path (car todo))))
							(lets ((r cache atoms (load-file fs cache atoms path))
									(bad (lambda (line atoms)
										(say sys line)
										(loop (cdr todo) cache atoms (+ failed 1) decls))))
								(cond
									((eq? r 'unreadable) (bad (string-append path ":1:1: error[io]: cannot read the file") atoms))
									((mm0-error? r) (bad (format-error r) atoms))
									(else
										(lets ((problem atoms (if roundtrip (roundtrip-problem fs cache atoms path (cdr r)) (values #f atoms)))
												(problem (or problem (and mmb-dir (mmb-problem fs mmb-dir path (car r))))))
											(if problem
												(bad (string-append path ": " problem) atoms)
												(let ((names (env-names (car r))))
													(say sys path ": ok, " (length (cdr r)) " statements; in scope "
														(length (car names)) " sorts, " (length (cadr names)) " terms, " (length (caddr names)) " theorems")
													(loop (cdr todo) cache atoms failed (+ decls (length (cdr r)))))))))))))))))
