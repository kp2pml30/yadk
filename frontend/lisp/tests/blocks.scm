# ya-elab -I . -I elab frontend/lisp/tests/blocks.scm [--write]: whether the proofs have the blocks of runtime.yair as they are, in
# ../lower/proof/code.scm on the host and in ../lower/proof/blocks.mm0 as terms, or writes both
(import (owl toplevel) (ya sys) (only (core form) def-text) (only (frontend sx baseline run) yo-host)
	(only (frontend lisp lower proof blocks) runtime-statements) (only (frontend lisp tests runtime) runtime))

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

(define (code-text blocks)
	(str "# Written by frontend/lisp/tests/blocks.scm: the blocks of runtime.yair but the last one, each (TYPES BODY)\n"
		"(define-library (frontend lisp lower proof code)\n\t(import (owl toplevel))\n\t(export runtime-code)\n\t(begin\n\t\t(define runtime-code '(\n"
		(fold (λ (out b) (str out (wrap (str b) "  "))) "" blocks)
		"))))\n"))
(define (def-line d)
	(let ((value (list-ref d 3)))
		(if (null? (cadr d)) (str "def " (car d) ": class = $ " (substring value 1 (- (string-length value) 1)) " $;") (apply def-text d))))
(define (mm0-text blocks)
	(str "import \"../../../sx/baseline/proof/blocks.mm0\";\n"
		"--| Written by `frontend/lisp/tests/blocks.scm`: `lzb_N` is the body of the block `N` of `../runtime.yair`, for all but the last one,\n"
		"--| and `P` has these blocks with their types: by `lz_hasLinux` those that read and write, `get` and `put`, by `lz_hasRuntime` the others\n"
		(fold (λ (out d) (str out (wrap (def-line d) "  "))) "" (runtime-statements blocks))))
(define (main sys)
	(let* ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)) (all (yo-host (runtime fs)))
			(blocks (map cdr (take all (- (length all) 1)))))
		(let loop ((files (list (cons "frontend/lisp/lower/proof/code.scm" code-text) (cons "frontend/lisp/lower/proof/blocks.mm0" mm0-text))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "lisp runtime as terms: " bad " differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string fs (car (car files)) ((cdr (car files)) blocks)) (loop (cdr files) bad))
				((equal? ((cdr (car files)) blocks) (read-file-string fs (car (car files)))) (loop (cdr files) bad))
				(else (write-stderr sys (str (car (car files)) ": not what runtime.yair gives\n")) (loop (cdr files) (+ bad 1)))))))
