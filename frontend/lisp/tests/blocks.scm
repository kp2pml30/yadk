# ya-elab -I . -I elab frontend/lisp/tests/blocks.scm [--write]: whether the proofs have the blocks of runtime.yair as they are, in
# ../lower/proof/code.scm on the host, in ../lower/proof/blocks.mm0 as terms and in ../lower/run.scm as data of SX, for WASIp1 in
# ../lower/run-wasip1.scm, or writes them. First the same for runtime.yair itself, which comes from the .myair files next to it
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) expand-program blocks-of strip)
	(only (frontend myair print) print-blocks) (only (bootstrap sx lang sx) nat->number) (only (core form) def-text) (only (frontend sx baseline run) yo-host)
	(only (frontend lisp lower proof blocks) runtime-statements) (only (frontend lisp lower wasip1) wasip1-calls)
	(only (frontend lisp tests runtime) runtime))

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
		"--| and `P` has these blocks with their types: by `lz_hasLinux` those that read and write, `get` and `put`, by `lz_hasRuntime` the others.\n"
		"--| There are `lz_runtimeBlocks` of them, `lz_runtimeLen` as a number of SX. The start of the program has that number, its entry follows\n"
		(fold (λ (out d) (str out (wrap (def-line d) "  "))) "" (runtime-statements blocks))))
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
# the text of runtime.yair
(define (expanded fs)
	(let ((ds (foldr
				(λ (n r) (let ((f (str "frontend/lisp/lower/" n ".myair"))) (append (read-datums f (string->bytes (read-file-string fs f))) r)))
				'() '("runtime" "bigint" "bits" "program"))))
		(str "# Written by frontend/lisp/tests/blocks.scm from runtime.myair, bigint.myair, bits.myair and program.myair\n"
			(foldr (λ (d r) (if (eq? (car (strip d)) 'dialect) (str (strip d) "\n" r) r)) "" ds) (print-blocks (blocks-of (expand-program ds))))))
(define yair "frontend/lisp/lower/runtime.yair")
(define (main sys)
	(let* ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)) (text (expanded fs))
			(data (begin (if write? (write-file-string fs yair text)) (runtime fs))) (all (yo-host data))
			(blocks (map cdr (take all (- (length all) 1)))))
		(let loop ((files (list (cons yair text)
					(cons "frontend/lisp/lower/proof/code.scm" (code-text blocks))
					(cons "frontend/lisp/lower/proof/blocks.mm0" (mm0-text blocks))
					(cons "frontend/lisp/lower/run.scm" (run-text "" "the blocks of runtime.yair" data))
					(cons "frontend/lisp/lower/run-wasip1.scm"
						(run-text "-wasip1" "the blocks of runtime.yair with the calls of WASIp1" (wasip1-calls data))))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "lisp runtime as terms: " bad " differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string fs (car (car files)) (cdr (car files))) (loop (cdr files) bad))
				((equal? (cdr (car files)) (read-file-string fs (car (car files)))) (loop (cdr files) bad))
				(else (write-stderr sys (str (car (car files)) ": not what the .myair files give\n")) (loop (cdr files) (+ bad 1)))))))
