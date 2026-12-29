# ya-elab -I . -I elab frontend/lisp/tests/blocks.scm [--write]: whether ../lower/runtime.yair is what the .myair files next to it give, and
# ../lower/run.scm its blocks as data of SX, or writes them. For WASIp1 wasip1.myair takes the place of linux.myair, and the data goes to
# ../lower/run-wasip1.scm
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) expand-program blocks-of strip)
	(only (frontend myair print) print-blocks) (only (bootstrap sx lang sx) nat->number)
	(only (frontend lisp lower wasip1) wasip1-calls)
	(only (frontend lisp tests runtime) runtime runtime-of))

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
# the text of runtime.yair with the calls of PLATFORM
(define (expanded fs platform)
	(let ((ds (foldr
				(λ (n r) (let ((f (str n ".myair"))) (append (read-datums f (string->bytes (read-file-string fs f))) r)))
				'() (append '("libs/yair/bigint/digits" "libs/yair/hash/fnv1a") (map (λ (n) (str "frontend/lisp/lower/" n)) '("runtime" "bigint" "bits" "files"))
					'("libs/yair/symbols/symbols") (map (λ (n) (str "frontend/lisp/lower/" n)) (list "symbols" platform "program"))))))
		(str "# Written by frontend/lisp/tests/blocks.scm from the .myair files here and in libs/yair\n"
			(foldr (λ (d r) (if (and (eq? (car (strip d)) 'dialect) (not (equal? (strip d) '(dialect span)))) (str (strip d) "\n" r) r)) "" ds) (print-blocks (blocks-of (expand-program ds))))))
(define yair "frontend/lisp/lower/runtime.yair")
(define (main sys)
	(let* ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)) (text (expanded fs "linux"))
			(data (begin (if write? (write-file-string fs yair text)) (runtime fs)))
			(wasip1 (wasip1-calls (runtime-of (expanded fs "wasip1")))))
		(let loop ((files (list (cons yair text)
					(cons "frontend/lisp/lower/run.scm" (run-text "" "the blocks of runtime.yair" data))
					(cons "frontend/lisp/lower/runtime-wasip1.yair" (expanded fs "wasip1-files"))
					(cons "frontend/lisp/lower/run-wasip1.scm"
						(run-text "-wasip1" "the blocks of runtime.yair with the calls of WASIp1" wasip1)))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "lisp runtime as terms: " bad " differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string fs (car (car files)) (cdr (car files))) (loop (cdr files) bad))
				((equal? (cdr (car files)) (read-file-string fs (car (car files)))) (loop (cdr files) bad))
				(else (write-stderr sys (str (car (car files)) ": not what the .myair files give\n")) (loop (cdr files) (+ bad 1)))))))
