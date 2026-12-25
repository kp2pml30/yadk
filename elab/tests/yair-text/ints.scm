# The ops of `int` that only words of 32 and 64 bits have, 1 result a row: the rows as 1 program that exits with 0, or with the number
# of the first row that is wrong, through the reader, the check of types and eval.scm
# Usage: ya-elab -I . THIS [OUT]: with OUT the program becomes that file

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx text read) (frontend yair text program) (frontend yair text check)
	(elab tests yair-text eval))

# (OP WIDTH A B RESULT): a number stands for the word that it is modulo 2^WIDTH, `least` for -2^(WIDTH - 1), `none` for no result. A
# is the constant of int_ashr and int_sext, whose result has 64 bits
(define rows
	'(
		(int_and 32 #xf0f0ff00 #xff00f0f0 #xf000f000) (int_and 32 -1 least least) (int_and 32 -1 0 0)
		(int_and 64 #xf0f0ff00aaaaaaaa #xff00f0f0cccccccc #xf000f00088888888) (int_and 64 -1 least least)
		(int_or 32 #xf0f0ff00 #xff00f0f0 #xfff0fff0) (int_or 32 least 1 #x80000001) (int_or 32 0 0 0)
		(int_or 64 #xf0f0ff00aaaaaaaa #xff00f0f0cccccccc #xfff0fff0eeeeeeee) (int_or 64 least -1 -1)
		(int_xor 32 #xf0f0ff00 #xff00f0f0 #x0ff00ff0) (int_xor 32 -1 5 -6) (int_xor 32 least -1 #x7fffffff) (int_xor 32 -1 -1 0)
		(int_xor 64 #xf0f0ff00aaaaaaaa #xff00f0f0cccccccc #x0ff00ff066666666) (int_xor 64 -1 5 -6)
		# counts 0, w - 1, w, w + 1, and all ones, which is w - 1
		(int_shlBy 32 #xc0000005 0 #xc0000005) (int_shlBy 32 #xc0000005 1 #x8000000a) (int_shlBy 32 3 31 least)
		(int_shlBy 32 5 32 5) (int_shlBy 32 5 33 10) (int_shlBy 32 5 64 5) (int_shlBy 32 3 -1 least)
		(int_shlBy 64 5 32 #x500000000) (int_shlBy 64 3 63 least) (int_shlBy 64 5 64 5) (int_shlBy 64 5 65 10) (int_shlBy 64 3 -1 least)
		(int_lshrBy 32 -1 0 -1) (int_lshrBy 32 #x80000006 1 #x40000003) (int_lshrBy 32 -1 31 1)
		(int_lshrBy 32 -6 32 -6) (int_lshrBy 32 -6 33 #x7ffffffd) (int_lshrBy 32 -1 -1 1)
		(int_lshrBy 64 -1 32 #xffffffff) (int_lshrBy 64 -1 63 1) (int_lshrBy 64 -6 64 -6) (int_lshrBy 64 -6 65 #x7ffffffffffffffd)
		(int_ashrBy 32 -7 0 -7) (int_ashrBy 32 -7 1 -4) (int_ashrBy 32 7 1 3) (int_ashrBy 32 least 31 -1) (int_ashrBy 32 #x7fffffff 31 0)
		(int_ashrBy 32 -7 32 -7) (int_ashrBy 32 -7 33 -4) (int_ashrBy 32 least 30 -2) (int_ashrBy 32 least -1 -1)
		(int_ashrBy 64 -7 1 -4) (int_ashrBy 64 least 32 #xffffffff80000000) (int_ashrBy 64 least 63 -1) (int_ashrBy 64 -7 64 -7)
		(int_ashrBy 64 -7 65 -4) (int_ashrBy 64 #x80000000 1 #x40000000)
		# from the width on only the sign is left
		(int_ashr 32 0 -7 -7) (int_ashr 32 1 -7 -4) (int_ashr 32 1 7 3) (int_ashr 32 31 least -1) (int_ashr 32 32 least -1) (int_ashr 32 33 -7 -1)
		(int_ashr 32 32 #x7fffffff 0) (int_ashr 32 1000 -1 -1) (int_ashr 32 1000 7 0)
		(int_ashr 64 3 -64 -8) (int_ashr 64 63 least -1) (int_ashr 64 64 least -1) (int_ashr 64 65 -7 -1) (int_ashr 64 64 #x7fffffffffffffff 0)
		(int_lts 32 -1 0 1) (int_lts 32 0 -1 0) (int_lts 32 least #x7fffffff 1) (int_lts 32 #x7fffffff least 0) (int_lts 32 -2 -1 1)
		(int_lts 32 -1 -2 0) (int_lts 32 least least 0) (int_lts 32 3 4 1) (int_lts 32 4 3 0)
		(int_lts 64 -1 0 1) (int_lts 64 0 -1 0) (int_lts 64 least -1 1) (int_lts 64 5 5 0) (int_lts 64 #x80000000 0 0)
		(int_sext 32 64 0 0) (int_sext 32 64 #x7fffffff #x7fffffff) (int_sext 32 64 least #xffffffff80000000) (int_sext 32 64 -1 -1)
		# all 4 signs, then what is 0, the least number, and the 2 obligations
		(int_divs 32 7 2 3) (int_divs 32 -7 2 -3) (int_divs 32 7 -2 -3) (int_divs 32 -7 -2 3) (int_divs 32 -1 2 0) (int_divs 32 0 -5 0)
		(int_divs 32 least 1 least) (int_divs 32 least 2 #xc0000000) (int_divs 32 least least 1) (int_divs 32 5 least 0)
		(int_divs 32 #x80000001 -1 #x7fffffff) (int_divs 32 5 0 none) (int_divs 32 least 0 none) (int_divs 32 least -1 none)
		(int_divs 64 -7 2 -3) (int_divs 64 least 2 #xc000000000000000) (int_divs 64 least least 1) (int_divs 64 #xffffffff80000000 -1 #x80000000)
		(int_divs 64 0 0 none) (int_divs 64 least -1 none)
		(int_rems 32 7 2 1) (int_rems 32 -7 2 -1) (int_rems 32 7 -2 1) (int_rems 32 -7 -2 -1) (int_rems 32 -6 2 0) (int_rems 32 5 least 5)
		(int_rems 32 least 3 -2) (int_rems 32 least least 0) (int_rems 32 -5 -1 0) (int_rems 32 5 0 none) (int_rems 32 least -1 none)
		(int_rems 64 -7 2 -1) (int_rems 64 least 10 -8) (int_rems 64 5 least 5) (int_rems 64 0 0 none) (int_rems 64 least -1 none)))

(define (word n x) (if (eq? x 'least) (expt 2 (- n 1)) (modulo x (expt 2 n))))
(define dialects '((dialect int) (dialect linux_amd64)))
(define (constant? op) (memq op '(int_ashr int_sext)))
# the items that set `z` and the width of it
(define (items row)
	(let ((op (car row)) (n (cadr row)) (a (caddr row)) (b (cadddr row)))
		(append
			(if (constant? op) '() (list (list 'let 'x (list 'const n (word n a)))))
			(list (list 'let 'y (list 'const n (word n b)))
				(list 'let 'z (list op (if (constant? op) a 'x) 'y))))))
(define (width row) (case (car row) ((int_lts) 1) ((int_sext) 64) (else (cadr row))))
(define (name k) (string->symbol (string-append "row" (number->string k 10))))
(define exits (λ (k) (list (list 'let 'n (list 'const 64 k)) '(linux_amd64_exit n))))
# row K, then the rest
(define (blocks rows k)
	(if (null? rows) (list (append (list 'block (name k) '()) (exits 0)))
		(cons
			(append (list 'block (name k) '()) (items (car rows))
				(list (list 'let 'want (list 'const (width (car rows)) (word (width (car rows)) (list-ref (car rows) 4))))
					'(let ok (int_eq z want)) (list 'branch 'ok (list (list 'jump (name (+ k 1)) '())) (exits k))))
			(blocks (cdr rows) (+ k 1)))))
(define (text forms) (foldr (λ (f r) (string-append (list->string (render f '())) "\n" r)) "" forms))

(define (sx-list l) (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil l))
(define (typed? forms)
	(let ((d (rd-text (sx-list (string->bytes (text forms))))))
		(and (pair? d) (let ((p (yr-program (cadr d)))) (and (eq? (car p) 'yIs) (eq? (yk-program (cadr p)) 'ykOk))))))

(define (main sys)
	(define none? (λ (r) (eq? (list-ref r 4) 'none)))
	(define all (append dialects (blocks (remove none? rows) 1)))
	(lets ((bad (yair-status all 100000)))
		(if (not (typed? all)) (error "ints: the program is refused:" (text all)))
		(if (not (eq? bad 0)) (error "ints: wrong, not the result of the row:" (if bad (list-ref (remove none? rows) (- bad 1)) bad)))
		(for-each
			(λ (r)
				(let ((forms (append dialects (list (append '(block a ()) (items r) (exits 0))))))
					(if (not (typed? forms)) (error "ints: refused:" r))
					(if (yair-status forms 100) (error "ints: a result where there is none:" r))))
			(filter none? rows))
		(if (pair? (cdr (command-line sys))) (write-file-string (sys-fs sys) (cadr (command-line sys)) (text all)))
		(write-stdout sys (string-append "yair-text ints: " (number->string (length rows) 10) " rows, 0 wrong\n"))
		0))
