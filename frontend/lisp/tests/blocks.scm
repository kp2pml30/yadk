# ya-elab -I . -I elab frontend/lisp/tests/blocks.scm [--write]: whether ../runtime/linux_amd64.yair and wasip1.yair are what the .myair files there give, and
# ../lower/run.scm and run-wasip1.scm the blocks of the frozen runtime.yair and runtime-wasip1.yair as data of SX, or writes them
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) expand-program blocks-of strip)
	(only (frontend myair print) print-blocks) (only (bootstrap sx lang sx) nat->number)
	(only (frontend lisp lower wasip1) wasip1-calls)
	(only (frontend lisp tests runtime) runtime-of))

(define width 138)
(define (words s)
	(let loop ((cs (reverse (string->list s))) (w '()) (out '()))
		(cond
			((null? cs) (cons (list->string w) out))
			((eq? (car cs) #\space) (loop (cdr cs) '() (cons (list->string w) out)))
			(else (loop (cdr cs) (cons (car cs) w) out)))))
# S in lines, broken at spaces, all but the first one behind INDENT
(define (wrap s indent)
	(let loop ((ws (words s)) (line "") (out ""))
		(cond
			((null? ws) (str out line "\n"))
			((equal? line "") (loop (cdr ws) (car ws) out))
			((> (+ (string-length line) (string-length (car ws)) 1) width) (loop (cdr ws) (str indent (car ws)) (str out line "\n")))
			(else (loop (cdr ws) (str line " " (car ws)) out)))))

# data of SX with its numbers as literals
(define (literals x)
	(cond ((or (eq? x 'Z) (and (pair? x) (memq (car x) '(B0 B1)))) (nat->number x)) ((pair? x) (cons (car x) (map literals (cdr x)))) (else x)))
# SUFFIX of the names of the library and what is in it, WHAT the blocks are
(define (run-text suffix what data)
	(str "# Written by frontend/lisp/tests/blocks.scm: " what " as data of SX\n"
		"(define-library (frontend lisp lower run" suffix ")\n\t(import (owl toplevel) (bootstrap sx lang sx) (model yair object syntax))\n"
		"\t(export lisp-run" suffix " lz-run" suffix ")\n\t(begin\n\t\t(define-sx lisp-run" suffix " (sx-yair-object)\n"
		"\t\t\t(define-fn (lz-run" suffix ") (List OBlock) '\n"
		(let loop ((x (literals data)) (n 0) (out ""))
			(if (eq? x 'Nil) (str out "Nil" (make-string n #\))) (loop (caddr x) (+ n 1) (str out (wrap (str "(Cons " (cadr x)) "  ")))))
		"))))\n"))
# the text of the runtime that lives on, with the calls of PLATFORM
(define (expanded fs platform)
	(let ((ds (foldr
				(λ (n r) (let ((f (str n ".myair"))) (append (read-datums f (string->bytes (read-file-string fs f))) r)))
				'()
				(append (map (λ (n) (str "libs/yair/" n)) '("bigint/digits" "hash/fnv1a" "yart/copy/copy" "yart/files/layout"))
					(append (map (λ (n) (str "frontend/lisp/runtime/" n)) '("runtime" "bigint" "bits"))
						(append (map (λ (n) (str "libs/yair/yart/files/" n)) (list platform "files"))
							'("frontend/lisp/runtime/files" "libs/yair/symbols/symbols" "frontend/lisp/runtime/symbols" "frontend/lisp/runtime/program")))))))
		(str "# Written by frontend/lisp/tests/blocks.scm from the .myair files here and in libs/yair\n"
			(foldr (λ (d r) (if (and (eq? (car (strip d)) 'dialect) (not (equal? (strip d) '(dialect span)))) (str (strip d) "\n" r) r)) "" ds) (print-blocks (blocks-of (expand-program ds))))))
(define (main sys)
	(let* ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)) (frozen (λ (name) (runtime-of (read-file-string fs (str "frontend/lisp/lower/" name ".yair"))))))
		(let loop
			((files
					(append (map (λ (p) (cons (str "frontend/lisp/runtime/" p ".yair") (expanded fs p))) '("linux_amd64" "wasip1"))
						(list (cons "frontend/lisp/lower/run.scm" (run-text "" "the blocks of runtime.yair" (frozen "runtime")))
							(cons "frontend/lisp/lower/run-wasip1.scm" (run-text "-wasip1" "the blocks of runtime-wasip1.yair" (wasip1-calls (frozen "runtime-wasip1"))))))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "lisp runtime: " bad " files differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string fs (car (car files)) (cdr (car files))) (loop (cdr files) bad))
				((equal? (cdr (car files)) (read-file-string fs (car (car files)))) (loop (cdr files) bad))
				(else (write-stderr sys (str (car (car files)) ": not what it is made from gives\n")) (loop (cdr files) (+ bad 1)))))))
