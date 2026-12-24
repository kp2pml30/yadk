# read.mm0, by (frontend lisp source reader), against the reader of ya-lisp: on FILES, and on COUNT random texts from SEED. Where the
# grammar gives datums, ya-lisp has to give the same; it may take more only in files and among
# random texts with touching tokens, fractions, `#n`, vectors or a dot behind an open parenthesis
#   read-diff.scm SEED COUNT FILE ...
(import (owl toplevel) (only (frontend lisp source reader) read-text text->chars) (only (owl sexp) read-ll))

# the tuple of a datum of ya-lisp
(define (tuple d)
	(define (tail d) (if (pair? d) (ilist 2 (tuple (car d)) (tail (cdr d))) (tuple d)))
	(cond
		((null? d) '(0 . 0))
		((boolean? d) (if d '(7 . 0) '(1 . 0)))
		((integer? d) (if (< d 0) (cons 9 (- -1 d)) (cons 8 d)))
		((symbol? d) (cons 10 (text->chars (symbol->string d))))
		((string? d) (ilist 11 (cons 10 (text->chars "utf8")) 4 'seq (string->bytes d)))
		((bytevector? d) (ilist 4 'seq (bytevector->list d)))
		((pair? d) (tail d))
		(else (list 'other d))))
(define (theirs octets) (let ((l (read-ll (bytes->string octets)))) (and l (tuple (force-ll l)))))
(define (against octets)
	(let ((a (read-text octets)) (b (theirs octets)))
		(cond ((equal? a b) 'same) (a 'wrong) (else 'more))))

(define tokens
	'("a" "b1" "->x" "..." ".a" "+" "-" "+a" "-1" "+2" "0" "007" "12/8" "-3/9" "340282366920938463463374607431768211456" "#x1F" "#x-a" "#t" "#false" "#n" "#\\a" "#\\(" "#\\space" "#\\#"
		"\"\"" "\"a b\"" "\"\\x41;\\n\"" "\"a\\ \n b\"" "#\"\\\"" "|a b|" "||" "|\\|x|" "λ" "'" "`" "," ",@a" "(" ")" "(" ")" "(" ")" "#(" "." "()" "# x\n" "#\n" "# x" "#| a # | b |#" "{" "#" "\\" "\"" "|" "/" "1" ";"))
(define gaps '("" "" " " "\n" "\r" "\t" "  "))
(define (mix s k) (modulo (+ (* (+ s k 1) 6364136223846793005) 1442695040888963407) 18446744073709551616))
# without what ya-lisp alone takes, but for touching tokens
(define plain (remove (λ (t) (mem string=? '("12/8" "-3/9" "#n" "#(") t)) tokens))
(define (random s tokens gaps)
	(define (pick k l) (list-ref l (modulo (quotient (mix s k) 4294967296) (length l))))
	(string->bytes (fold (λ (t i) (str t (pick (* 2 i) tokens) (pick (+ 1 (* 2 i)) gaps))) "" (iota 0 1 (+ 1 (modulo s 9))))))

(define (main sys)
	# `mix` adds its arguments, so that seeds side by side would have the same texts
	(lets ((args (cdr (command-line sys))) (seed (mix (string->number (car args) 10) 0)) (count (string->number (cadr args) 10)) (fs (sys-fs sys)))
		(define wrong
			(fold
				(λ (n f)
					(let ((r (against (string->bytes (or (read-file-string fs f) (error "cannot read" f))))))
						(if (not (eq? r 'same)) (debug-print f ": " r))
						(if (eq? r 'wrong) (+ n 1) n)))
				0 (cddr args)))
		(let loop ((i 0) (wrong wrong) (more 0) (read 0))
			(if (= i count)
				(begin
					(debug-print (str (length (cddr args)) " files and " count " random texts: " wrong " wrong; of the random ones " read " have datums, and ya-lisp takes " more " besides"))
					(if (= wrong 0) 0 1))
				(lets
					((s (mix seed i)) (plain? (even? i)) (octets (if plain? (random s plain '(" " "\n" "\r")) (random s tokens gaps))) (r (against octets))
						(bad? (or (eq? r 'wrong) (and plain? (eq? r 'more)))))
					(if bad? (debug-print r ": " (bytes->string octets)))
					(loop (+ i 1) (if bad? (+ wrong 1) wrong) (if (eq? r 'more) (+ more 1) more) (if (read-text octets) (+ read 1) read)))))))
