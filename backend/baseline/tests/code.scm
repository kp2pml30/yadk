# Whether ../proof/code.scm and ../proof/code.mm0 are the compiler as terms, or with --write writes them. TEXT is the compiler as YAIR text, NOTES what
# `frontend/myair/main.scm --notes` says of its source
# Usage: ya-elab -I . -I elab backend/baseline/tests/code.scm [--write] TEXT NOTES
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend yair text program) yr-program)
	(only (frontend yair text check) yk-program) (only (frontend yair text bottom) yt-bottom) (only (frontend sx baseline run) yo-host)
	(only (frontend sx source eval) from-list) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip)
	(only (backend baseline proof terms) code-statements statement-text))

(define width 160)
# the text S in lines that are broken at spaces, all but the first one behind INDENT, in front of the lines R
(define (wrapped s indent r)
	(define (words cs w out)
		(cond
			((null? cs) (reverse (cons (list->string (reverse w)) out)))
			((eq? (car cs) #\space) (words (cdr cs) '() (cons (list->string (reverse w)) out)))
			(else (words (cdr cs) (cons (car cs) w) out))))
	(let loop ((ws (words (string->list s) '() '())) (line '()) (size 0) (out '()))
		(define (ended) (cons "\n" (append line out)))
		(cond
			((null? ws) (append (reverse (ended)) r))
			((null? line) (loop (cdr ws) (list (car ws)) (string-length (car ws)) out))
			((> (+ size (string-length (car ws)) 1) width)
				(loop (cdr ws) (list (car ws) indent) (+ (string-length indent) (string-length (car ws))) (ended)))
			(else (loop (cdr ws) (ilist (car ws) " " line) (+ size 1 (string-length (car ws))) out)))))
(define (joined parts) (list->string (foldr (λ (s r) (foldr cons r (string->list s))) '() parts)))

(define (name-of n) (let loop ((n n) (cs '())) (if (= n 0) (bytes->string cs) (loop (quotient n 256) (cons (modulo n 256) cs)))))
(define (name-in d) (name-of (nat->number (cadr d))))
# the names of the blocks in the datums D of a text, in their order
(define (block-names d)
	(if (eq? d 'dNil) '()
		(let ((form (cadr d)))
			(if (equal? (name-in (cadr form)) "block") (cons (name-in (cadr (caddr form))) (block-names (caddr d))) (block-names (caddr d))))))
# (NAME NUMBER TYPES BODY) of each block
(define (blocks text)
	(lets ((d (rd-text (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil (string->bytes text)))) (d (if (eq? d 'None) (error "code: not a text of datums" 0) (cadr d)))
			(p (yr-program d)) (p (if (eq? (car p) 'yIs) (cadr p) (error "code: the text is refused:" (cadr p))))
			(_ (if (not (eq? (yk-program p) 'ykOk)) (error "code: the types are wrong:" (yk-program p))))
			(bs (yt-bottom p)) (bs (if (eq? bs 'None) (error "code: a program with objects" 0) (map yo-host (from-list (cadr bs))))))
		(zip (λ (name ib) (list name (car ib) (caddr ib) (cadddr ib))) (block-names d) (zip cons (iota 0 1 (length bs)) bs))))

(define (kind-of k notes) (map cdr (filter (λ (n) (eq? (car n) k)) notes)))
# the numbers of the source
(define (numbers-of notes)
	(append (map (λ (n) (cons (str "blc_" (car n)) (cadr n))) (kind-of 'define notes))
		(foldr append '()
			(map (λ (s)
					(cons (cons (str "blc_size_" (car s)) (cadr s))
						(map (λ (f) (cons (str "blf_" (if (eq? (car s) 'arena) "" (str (car s) "_")) (car f)) (cadr f))) (cddr s))))
				(kind-of 'struct notes)))))
# the tables, `rows` as `row`, with the names of their blocks
(define (tables-of notes)
	(map (λ (t) (cons (let ((s (str (car t)))) (substring s 0 (- (string-length s) 1))) (map str (cdr t)))) (kind-of 'code-table notes)))

# X as the Lisp reads it
(define (quoted x)
	(joined
		(let go ((x x) (r '()))
			(cond
				((string? x) (ilist "\"" x "\"" r))
				((pair? x)
					(cons "("
						(go (car x)
							(let loop ((x (cdr x)))
								(cond ((null? x) (cons ")" r)) ((pair? x) (cons " " (go (car x) (loop (cdr x))))) (else (cons " . " (go x (cons ")" r)))))))))
				(else (cons (str x) r))))))
(define (host-text numbers tables bs)
	(define (table name xs r) (cons (str "\t\t(define " name " '(\n") (foldr (λ (x r) (wrapped (quoted x) "  " r)) (cons "))\n" r) xs)))
	(joined
		(ilist "# Written by backend/baseline/tests/code.scm: the numbers of the source of the compiler, each (NAME . NUMBER), its tables, each (NAME BLOCK ...), and its\n"
			"# blocks, the macros expanded, each (NAME NUMBER TYPES BODY)\n"
			"(define-library (backend baseline proof code)\n\t(import (owl toplevel)\n\t\t(core file)\n\t\t(only (backend baseline proof terms) code-statements with-statements)\n"
			"\t\t(prefix (only (model yair raw thread) F) model/yair/raw/thread:)\n"
			"\t\t(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:))\n"
			"\t(export F compiler-numbers compiler-tables compiler-blocks)\n\t(begin\n"
			(table "compiler-numbers" numbers
				(table "compiler-tables" tables
					(table "compiler-blocks" bs
						(list "\t\t(define F (unit \"backend/baseline/proof/code\"))\n\t\t(import-unit F model/yair/raw/thread:F)\n"
							"\t\t(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)\n"
							"\t\t(define F (with-statements F (code-statements compiler-numbers compiler-tables compiler-blocks)))))\n")))))))
(define (mm0-text ds)
	(joined
		(ilist "import \"../../../model/yair/raw/thread.mm0\";\nimport \"../../amd64-bootstrap/proof/sx/dec.mm0\";\n\n"
			"--| Written by `../tests/code.scm`: the numbers of the source of the compiler, and the number and the body of each of its blocks, the macros expanded.\n"
			"--| `blb_has P` says that the program `P` has them all, and `blb_row K B` that the table `rows` has the block `B` for the op `K`\n"
			(foldr (λ (d r) (wrapped (statement-text d) "  " r)) '() ds))))

(define (check-names ds)
	(fold (λ (seen d) (let ((s (string->symbol (cadr d)))) (if (get seen s #false) (error "code: 2 statements are named" s) (put seen s #true)))) empty ds))
(define (main sys)
	(lets ((args (cdr (command-line sys))) (write? (equal? (car args) "--write"))
			(texts (map (λ (f) (read-file-string (sys-fs sys) f)) (if write? (cdr args) args))) (notes (map strip (read-datums "NOTES" (string->bytes (cadr texts)))))
			(numbers (numbers-of notes)) (tables (tables-of notes)) (bs (blocks (car texts))) (ds (code-statements numbers tables bs)) (_ (check-names ds)))
		(let loop
			((files (list (cons "backend/baseline/proof/code.scm" (host-text numbers tables bs)) (cons "backend/baseline/proof/code.mm0" (mm0-text ds)))) (bad 0))
			(cond
				((null? files) (write-stdout sys (str "code: " (length bs) " blocks, " bad " files differ\n")) (if (= bad 0) 0 1))
				(write? (write-file-string (sys-fs sys) (caar files) (cdar files)) (loop (cdr files) bad))
				((equal? (cdar files) (read-file-string (sys-fs sys) (caar files))) (loop (cdr files) bad))
				(else (write-stderr sys (str (caar files) ": not what the source gives\n")) (loop (cdr files) (+ bad 1)))))))
main
