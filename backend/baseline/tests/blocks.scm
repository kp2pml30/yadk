# ya-elab -I . -I elab backend/baseline/tests/blocks.scm TEXT [--write]: whether the proofs have the blocks of the compiler as they are in TEXT,
# the expansion of its macros, in ../proof/code.scm on the host and in ../proof/blocks.mm0 as terms, or writes them
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend yair text program) yr-program)
	(only (frontend yair text check) yk-program) (only (frontend sx baseline run) yo-host) (only (frontend lisp tests runtime) nats)
	(only (backend baseline proof blocks) baseline-statements))

# the blocks that there are proofs about
(define wanted '("next-record"))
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

(define (name-number s) (fold (λ (n c) (+ c (* 256 n))) 0 (string->bytes s)))
# the names of the blocks of a text, as numbers in their order
(define (blocks-of d)
	(if (eq? d 'dNil) '()
		(let ((l (cadr d)) (r (blocks-of (caddr d))))
			(if (= (nat->number (cadr (cadr l))) (name-number "block")) (cons (nat->number (cadr (cadr (caddr l)))) r) r))))
(define (index-of x xs) (let loop ((i 0) (xs xs)) (cond ((null? xs) (error "blocks: no such block" x)) ((= x (car xs)) i) (else (loop (+ i 1) (cdr xs))))))
# (NAME NUMBER TYPES BODY) of each wanted block
(define (blocks text)
	(let* ((d (rd-text (nats (string->bytes text)))) (names (blocks-of (cadr d))) (p (yr-program (cadr d))))
		(if (not (eq? (car p) 'yIs)) (error "blocks: the text is refused:" p))
		(if (not (eq? (yk-program (cadr p)) 'ykOk)) (error "blocks: a type in the text" 0))
		(let ((all (yo-host (cadr p))))
			(map (λ (w) (let ((i (index-of (name-number w) names))) (cons w (cons i (cdr (list-ref all i)))))) wanted))))

(define (code-text bs)
	(str "# Written by backend/baseline/tests/blocks.scm: blocks of the compiler, its macros expanded, each (NAME NUMBER TYPES BODY)\n"
		"(define-library (backend baseline proof code)\n\t(import (owl toplevel))\n\t(export baseline-code)\n\t(begin\n\t\t(define baseline-code '(\n"
		(fold (λ (out b) (str out (wrap (str "(\"" (car b) "\" " (cadr b) " " (caddr b) " " (cadddr b) ")") "  "))) "" bs)
		"))))\n"))
(define (mm0-text bs)
	(str "import \"../../../frontend/sx/baseline/proof/blocks.mm0\";\n"
		"--| Written by `backend/baseline/tests/blocks.scm`: the bodies of blocks of the compiler, its macros expanded\n"
		(fold (λ (out d) (str out (wrap (str "def " (car d) ": class = $ " (cadr d) " $;") "  "))) "" (baseline-statements bs))))

(define (main sys)
	(let* ((args (cdr (command-line sys))) (fs (sys-fs sys)) (write? (member "--write" args)) (bs (blocks (read-file-string fs (car args)))))
		(let loop ((files (list (cons "backend/baseline/proof/code.scm" (code-text bs)) (cons "backend/baseline/proof/blocks.mm0" (mm0-text bs)))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "baseline as terms: " bad " differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string fs (car (car files)) (cdr (car files))) (loop (cdr files) bad))
				((equal? (cdr (car files)) (read-file-string fs (car (car files)))) (loop (cdr files) bad))
				(else (write-stderr sys (str (car (car files)) ": not what the text gives\n")) (loop (cdr files) (+ bad 1)))))))
main
