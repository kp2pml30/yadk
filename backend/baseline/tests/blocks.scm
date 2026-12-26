# ya-elab -I . -I elab backend/baseline/tests/blocks.scm TEXT FILE.. [--write]: whether the proofs have the blocks of the compiler as they are in TEXT,
# the expansion of its FILEs, and the numbers in these, in ../proof/code.scm on the host, in ../proof/blocks.mm0 as terms, and its table `used` in ../proof/used.mm0, or writes them
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (core form) def-text assert-text) (only (frontend sx text read) rd-text)
	(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program) (only (frontend sx baseline run) yo-host)
	(only (frontend lisp tests runtime) nats) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip) (only (backend baseline proof blocks) baseline-statements)
	(only (backend baseline proof used) used-statements))

(define width 138)
(define (words s)
	(let loop ((cs (reverse (string->list s))) (w '()) (out '()))
		(cond
			((null? cs) (cons (list->string w) out))
			((eq? (car cs) #\space) (loop (cdr cs) '() (cons (list->string w) out)))
			(else (loop (cdr cs) (cons (car cs) w) out)))))
# the lines of S, broken at spaces, all but the first one behind INDENT
(define (wrap s indent)
	(let loop ((ws (words s)) (line "") (size 0) (out '()))
		(cond
			((null? ws) (reverse (cons "\n" (cons line out))))
			((= size 0) (loop (cdr ws) (car ws) (string-length (car ws)) out))
			((> (+ size (string-length (car ws)) 1) width)
				(loop (cdr ws) (str indent (car ws)) (+ (string-length indent) (string-length (car ws))) (cons "\n" (cons line out))))
			(else (loop (cdr ws) (str line " " (car ws)) (+ size 1 (string-length (car ws))) out)))))
(define (joined parts) (list->string (foldr (λ (s r) (append (string->list s) r)) '() parts)))

(define (name-of n) (let loop ((n n) (cs '())) (if (= n 0) (bytes->string cs) (loop (quotient n 256) (cons (modulo n 256) cs)))))
(define (name-number s) (fold (λ (n c) (+ c (* 256 n))) 0 (string->bytes s)))
# the names of the blocks of a text in their order
(define (blocks-of d)
	(if (eq? d 'dNil) '()
		(let ((l (cadr d)) (r (blocks-of (caddr d))))
			(if (= (nat->number (cadr (cadr l))) (name-number "block")) (cons (name-of (nat->number (cadr (cadr (caddr l))))) r) r))))
# (NAME NUMBER TYPES BODY) of each block
(define (blocks text)
	(let* ((d (rd-text (nats (string->bytes text)))) (names (blocks-of (cadr d))) (p (yr-program (cadr d))))
		(if (not (eq? (car p) 'yIs)) (error "blocks: the text is refused:" p))
		(if (not (eq? (yk-program (cadr p)) 'ykOk)) (error "blocks: a type in the text" 0))
		(zip (λ (name ib) (cons name (cons (car ib) (cdr (cdr ib))))) names
			(let loop ((i 0) (bs (yo-host (cadr p)))) (if (null? bs) '() (cons (cons i (car bs)) (loop (+ i 1) (cdr bs))))))))

# -- The numbers of the source DS: each `define`, each field and size of a struct, and the rows as (TABLE NUMBER BLOCK)

(define (named tag ds) (filter (λ (d) (and (pair? d) (eq? (car d) tag))) ds))
(define (octets-of v f) (if (pair? f) (v (cadr f)) 8))
(define (table-of ds x) (find (λ (t) (eq? (cadr t) x)) (named 'code-table ds)))
(define (rows-of ds v) (foldr append '() (map (λ (t) (map (λ (r) (list (cadr t) (v (car r)) (cadr r))) (cddr t))) (named 'code-table ds))))
(define (value-in ds)
	(define (of tag x) (let ((l (filter (λ (d) (eq? (cadr d) x)) (named tag ds)))) (if (null? l) (error "blocks: not there:" x) (cddr (last l #false)))))
	(define (v x)
		(cond
			((number? x) x)
			((symbol? x) (v (car (of 'define x))))
			((eq? (car x) '+) (fold + 0 (map v (cdr x))))
			((eq? (car x) '*) (fold * 1 (map v (cdr x))))
			((eq? (car x) '-) (- (v (cadr x)) (v (caddr x))))
			((eq? (car x) '<<) (* (v (cadr x)) (expt 2 (v (caddr x)))))
			((and (eq? (car x) 'size) (table-of ds (cadr x))) => (λ (t) (length (cddr t))))
			((eq? (car x) 'size) (fold (λ (n f) (+ n (octets-of v f))) 0 (of 'struct (cadr x))))
			(else (error "blocks: no number:" x))))
	v)
# an op without a `define` is named after its block, where that is its alone
(define (nameless-of ds)
	(define rows (cddr (table-of ds 'rows)))
	(define (name-of r) (let ((cs (string->list (str (cadr r))))) (str "op-" (list->string (cdr (memq #\- cs))))))
	(define taken (map (λ (d) (str (cadr d))) (named 'define ds)))
	(map (λ (r) (cons (str "blc_" (name-of r)) (car r)))
		(filter (λ (r) (and (number? (car r)) (null? (cdr (filter (λ (q) (eq? (cadr q) (cadr r))) rows))) (not (member (name-of r) taken)))) rows)))
(define (numbers-of ds)
	(let ((v (value-in ds)))
		(append
			(map (λ (d) (cons (str "blc_" (cadr d)) (v (cadr d)))) (named 'define ds))
			(nameless-of ds)
			(foldr append '()
				(map (λ (s)
					(cons (cons (str "blc_size_" (cadr s)) (v (list 'size (cadr s))))
						(let loop ((fs (cddr s)) (at 0))
							(if (null? fs) '()
								(cons (cons (str "blf_" (if (eq? (cadr s) 'arena) "" (str (cadr s) "_")) (if (pair? (car fs)) (caar fs) (car fs))) at)
									(loop (cdr fs) (+ at (octets-of v (car fs)))))))))
					(named 'struct ds))))))

(define (table name items)
	(cons (str "\t\t(define " name " '(\n") (append (wrap (foldr (λ (x r) (if (equal? r "") x (str x " " r))) "" items) "") (list "))\n"))))
(define (code-text numbers rows bs)
	(joined (cons "# Written by backend/baseline/tests/blocks.scm: the numbers of the source of the compiler, each (NAME . NUMBER), the rows of its\n"
		(cons "# tables, each (TABLE NUMBER . BLOCK), and its blocks, the macros expanded, each (NAME NUMBER TYPES BODY)\n"
			(cons "(define-library (backend baseline proof code)\n\t(import (owl toplevel))\n\t(export baseline-numbers baseline-rows baseline-code)\n\t(begin\n"
				(append (table "baseline-numbers" (map (λ (n) (str "(\"" (car n) "\" . " (cdr n) ")")) numbers))
					(append (table "baseline-rows" (map (λ (r) (str "(\"" (car r) "\" " (cadr r) " . \"" (caddr r) "\")")) rows))
						(cons "\t\t(define baseline-code '(\n"
							(foldr append '("))))\n") (map (λ (b) (wrap (str "(\"" (car b) "\" " (cadr b) " " (caddr b) " " (cadddr b) ")") "  ")) bs))))))))))
(define (statement d)
	(if (eq? (car d) 'def) (def-text (string->symbol (cadr d)) (caddr d) (cadddr d) (list-ref d 4)) (assert-text "theorem" (cadr d) (caddr d) (list-ref d 4))))
(define (mm0-text numbers rows bs)
	(joined (cons "import \"../../../frontend/sx/baseline/proof/blocks.mm0\";\n"
		(cons "--| Written by `backend/baseline/tests/blocks.scm`: the number and the body of each block of the compiler, its macros expanded, and that `P` has all\n"
			(foldr append '() (map (λ (d) (wrap (statement d) "  ")) (baseline-statements numbers (map (λ (r) (cons (str (car r)) (cons (cadr r) (str (caddr r))))) rows) bs)))))))

(define (used-text numbers bs)
	(joined (cons "import \"../../../frontend/sx/baseline/proof/blocks.mm0\";\n"
		(cons "--| Written by `backend/baseline/tests/blocks.scm`: a record of the op `K` uses the fields `D`, as the compiler has it in the table `used`. A record names no other op\n"
			(foldr append '() (map (λ (d) (wrap (statement d) "  ")) (used-statements numbers bs)))))))

(define (main sys)
	(let* ((args (cdr (command-line sys))) (fs (sys-fs sys)) (write? (member "--write" args)) (files (filter (λ (a) (not (equal? a "--write"))) args))
			(bs (blocks (read-file-string fs (car files)))))
		(define ds (foldr append '() (map (λ (f) (map strip (read-datums f (string->bytes (read-file-string fs f))))) (cdr files))))
		(define numbers (numbers-of ds))
		(define rows (rows-of ds (value-in ds)))
		(let loop
			((files (list (cons "backend/baseline/proof/code.scm" (code-text numbers rows bs))
					(cons "backend/baseline/proof/blocks.mm0" (mm0-text numbers rows bs))
					(cons "backend/baseline/proof/used.mm0" (used-text numbers bs)))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "baseline as terms: " (length bs) " blocks, " bad " files differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string fs (car (car files)) (cdr (car files))) (loop (cdr files) bad))
				((equal? (cdr (car files)) (read-file-string fs (car (car files)))) (loop (cdr files) bad))
				(else (write-stderr sys (str (car (car files)) ": not what the text gives\n")) (loop (cdr files) (+ bad 1)))))))
main
