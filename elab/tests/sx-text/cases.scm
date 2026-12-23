# The reader of texts (frontend/sx/text) on small texts: what the program does by the meaning of its source
# (frontend/sx/source/eval.scm), and which step refuses a bad one
# Usage: ya-elab -I . THIS

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx source eval) (frontend sx baseline stack) (frontend sx text read)
	(frontend sx text program))

(define (sx-list l) (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil l))
(define types #"
(define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))   # as in nat.scm
(define-type (List t) (or ('Cons t (List t)) 'Nil))
(define-type Out (or ('ok (List Nat)) 'err ('pair Nat Nat)))
(define-type Tree (or 'Leaf ('Node Tree Nat Tree)))
")
# the main function with the body E
(define (main-of e) (string-append types "(define-fn (main (l (List Nat))) Out " e ")"))
(define (body-list e) (main-of (string-append "`(ok (Cons ," e " Nil))")))

# the step that refuses TEXT, else the octets for the input IN, `err`, or `none` for no result
(define (outcome text in)
	(let ((d (rd-text (sx-list (string->bytes text)))))
		(if (eq? d 'None) 'datums
			(let ((p (ex-program (cadr d))))
				(cond
					((eq? p 'None) 'program)
					((eq? (sk-compile (cadr p)) 'None) 'compiler)
					(else
						(let ((v (sx-source-run (cadr p) (value-of-octets in))))
							(cond ((not v) 'none) ((= (car v) 5) (octets-of-value (cadr v))) (else 'err)))))))))

(define good
	(list
		(list (main-of "`(ok ,l)") '(1 2) '(1 2))
		(list (main-of "'err") '() 'err)
		# comments: at the end of the text without a line's end, behind a name, with parentheses, quotes and octets above 127
		(list (string-append (main-of "`(ok # (((\n,l# ' é ;\n)") "# end") '(7) '(7))
		(list (string-append "#\n#\n" (main-of "`(ok ,l)") " #") '(7) '(7))
		(list (body-list "(let* ((x 1) (y x) (x 2)) (match y (1 x) (_ 9)))") '() '(2))
		(list (body-list "(let* ((x 1) (x `(B0 ,x)) (x `(B1 ,x))) x)") '() '(5))
		(list (body-list "(let ((x 3)) (match l (('Cons x _) x) ('Nil x)))") '(8) '(8))
		(list (body-list "(let ((x 3)) (match l (('Cons x _) x) ('Nil x)))") '() '(3))
		# what is bound in a value or an arm is not bound behind it
		(list (body-list "(let* ((x 3) (y (let ((x 4)) x))) x)") '() '(3))
		(list (body-list "(let ((x 3)) (match (match l (('Cons x _) x) ('Nil 6)) (_ x)))") '(8) '(3))
		(list (body-list "(let ((a 3) (b 4)) (match a (3 b) (_ a)))") '() '(4))
		(list (body-list "(let () 5)") '() '(5))
		(list (body-list "(if 'True 1 2)") '() '(1))
		(list (body-list "(if 'False 1 2)") '() '(2))
		(list (body-list "#xfF") '() '(255))
		(list (body-list "'#x10") '() '(16))
		(list (body-list "010") '() '(10))
		(list (body-list "0") '() '(0))
		# numerals in patterns, quoted or not
		(list (body-list "(match l (('Cons 0 _) 1) (('Cons '12 _) 2) ('(Cons 13 Nil) 3) (_ 4))") '(12 1) '(2))
		(list (body-list "(match l (('Cons 0 _) 1) (('Cons '12 _) 2) ('(Cons 13 Nil) 3) (_ 4))") '(0) '(1))
		(list (body-list "(match l (('Cons 0 _) 1) (('Cons '12 _) 2) ('(Cons 13 Nil) 3) (_ 4))") '(13) '(3))
		(list (body-list "(match l (('Cons 0 _) 1) (('Cons '12 _) 2) ('(Cons 13 Nil) 3) (_ 4))") '(13 13) '(4))
		# `or` below the top, 2 of them, and 1 in another: the first arm that fits, not the first row of a later one
		(list (body-list "(match l (('Cons (or 1 2) ('Cons (or 3 4) _)) 10) (('Cons _ _) 11) ('Nil 12))") '(2 3) '(10))
		(list (body-list "(match l (('Cons (or 1 2) ('Cons (or 3 4) _)) 10) (('Cons _ _) 11) ('Nil 12))") '(1 4) '(10))
		(list (body-list "(match l (('Cons (or 1 2) ('Cons (or 3 4) _)) 10) (('Cons _ _) 11) ('Nil 12))") '(1 5) '(11))
		(list (body-list "(match l (('Cons (or 1 (or 2 3)) ('Cons x _)) x) ((or ('Cons x 'Nil) ('Cons _ ('Cons _ ('Cons x _)))) x) (_ 0))") '(3 8 9) '(8))
		(list (body-list "(match l (('Cons (or 1 (or 2 3)) ('Cons x _)) x) ((or ('Cons x 'Nil) ('Cons _ ('Cons _ ('Cons x _)))) x) (_ 0))") '(4 8 9) '(9))
		(list (body-list "(match l (('Cons (or 1 (or 2 3)) ('Cons x _)) x) ((or ('Cons x 'Nil) ('Cons _ ('Cons _ ('Cons x _)))) x) (_ 0))") '(1) '(1))
		# the alternatives bind in another order
		(list (body-list "(match `(pair 1 2) ((or ('pair 2 x) ('pair x 2)) x) (_ 0))") '() '(1))
		# a quasiquote in an expression in a quasiquote
		(list (main-of "`(ok (Cons 1 ,(match l ('Nil `(Cons ,(match l ('Nil '(B1 (B1 Z))) (_ 1)) Nil)) (_ l))))") '() '(1 3))
		(list (body-list "(match `(Node ,(match l (_ 'Leaf)) 4 (Node Leaf 5 Leaf)) (('Node 'Leaf a ('Node _ b _)) b) (_ 0))") '() '(5))
		# used before it is defined, itself, and a function without arguments
		(list (string-append (body-list "(last l (zero))")
			"(define-fn (last (l (List Nat)) (x Nat)) Nat (match l ('Nil x) (('Cons y r) (last r y))))(define-fn(zero)Nat 0)") '(4 5 6) '(6))
		# a constructor before its type, and one in 2 types
		(list (string-append (body-list "(match 'Late ('Late 1))") "(define-type A (or 'Late 'Both)) (define-type B (or 'Both ('Nil2 A)))") '() '(1))
		# without a result: no row fits
		(list (body-list "(match l ('Nil 1))") '(1) 'none)
		(list (body-list "(match 'Leaf)") '() 'none)))
(define bad
	(list
		(cons "(" 'datums) (cons ")" 'datums) (cons "(a))" 'datums) (cons "(a" 'datums) (cons "'" 'datums) (cons "(')" 'datums)
		(cons "(a . b)" 'datums) (cons "\"a\"" 'datums) (cons "#t" 'datums) (cons "#|a|#" 'datums) (cons "`(a ,@b)" 'datums) (cons "-1" 'datums)
		(cons "12a" 'datums) (cons "1.5" 'datums) (cons "#x" 'datums) (cons "#x1g" 'datums) (cons "#d10" 'datums) (cons "; a" 'datums)
		(cons "#\ta" 'datums) (cons "é" 'datums) (cons "[a]" 'datums) (cons "(-> a b)" 'datums)
		(cons "" 'program) (cons "# nothing" 'program) (cons types 'program) (cons "a" 'program) (cons "(define-fn (main (l X)) X)" 'program)
		(cons "(define-fn (main) X 1)" 'program) (cons "(define-fn (main (a X) (b X)) X a)" 'program) (cons "(define-fn (main a) X a)" 'program)
		(cons "(define-fn (main (a X)) X a b)" 'program) (cons "(define x 1)" 'program) (cons "(define-type X 'Z)" 'program)
		(cons "(define-type X (or a)) (define-fn (main (a X)) X a)" 'program)
		(cons (string-append (main-of "'err") "(define-fn (main (l X)) Out 'err)") 'program)
		(cons (string-append (main-of "'err") "(define-fn (match (l X)) Out 'err)") 'program)
		(cons (string-append (main-of "'err") "(define-type T (or ('Leaf Nat)))") 'program)
		(cons (string-append (main-of "'err") "(define-type T (or 'Cons))") 'program)
		(cons (main-of "(f l)") 'program) (cons (main-of "(main l l)") 'program) (cons (main-of "(main)") 'program) (cons (main-of "(l l)") 'program)
		(cons (main-of "'None") 'program) (cons (main-of "'(ok)") 'program) (cons (main-of "`(ok ,l ,l)") 'program) (cons (main-of "'ok") 'program)
		(cons (main-of "'(err)") 'program) (cons (main-of "'(ok ,l)") 'program) (cons (main-of "`(ok (unquote l l))") 'program)
		(cons (main-of "`(ok `(Cons 1 Nil))") 'program) (cons (main-of "()") 'program) (cons (main-of "(quote)") 'program)
		(cons (main-of "('ok l)") 'program) (cons (main-of "(sx-equal? l l)") 'program) (cons (main-of "(if l l)") 'program)
		(cons (main-of "(match l (('Cons a) 'err))") 'program) (cons (main-of "(match l ((Cons a b) 'err))") 'program)
		(cons (main-of "(match l ((or) 'err))") 'program) (cons (main-of "(match l ((or 'Nil 'Nope) 'err))") 'program)
		(cons (main-of "(match l (_ 'err 'err))") 'program) (cons (main-of "(match l (`(Cons ,a Nil) 'err))") 'program)
		(cons (main-of "(let ((x l) (y x)) 'err)") 'program) (cons (main-of "(let ((x l) (x 2)) 'err)") 'program) (cons (main-of "(let (x) 'err)") 'program) (cons (main-of "(let ((x)) 'err)") 'program)
		(cons (main-of "(let ((x l)) 'err 'err)") 'program)
		# a parameter, a name of a `let` and of a pattern that is a function's, here `main` and one defined later, or a form's
		(cons (string-append (main-of "(h l)") "(define-fn (h (g X)) Out (g g)) (define-fn (g (l X)) Out 'err)") 'program)
		(cons (string-append (main-of "(h l)") "(define-fn (h (main X)) Out 'err)") 'program)
		(cons (string-append (main-of "(h l)") "(define-fn (h (if X)) Out 'err)") 'program)
		(cons (string-append (main-of "(h l)") "(define-fn (h (_ X)) Out 'err)") 'program)
		(cons (string-append (main-of "(let ((g l)) 'err)") "(define-fn (g (l X)) Out 'err)") 'program)
		(cons (main-of "(let ((match l)) 'err)") 'program) (cons (main-of "(let* ((x l) (main x)) 'err)") 'program)
		(cons (main-of "(let* ((_ l)) 'err)") 'program)
		(cons (string-append (main-of "(match l (g 'err))") "(define-fn (g (l X)) Out 'err)") 'program)
		(cons (main-of "(match l (('Cons quote _) 'err) (_ 'err))") 'program) (cons (main-of "(match l ((or 'Nil main) 'err))") 'program)
		# variables are not looked up before the compiler
		(cons (main-of "x") 'compiler) (cons (main-of "main") 'compiler) (cons (main-of "_") 'compiler)
		(cons (main-of "(match l ((or 'Nil ('Cons a _)) `(ok (Cons ,a Nil))))") 'compiler)
		(cons (main-of "(match (let ((x l)) x) (_ `(ok ,x)))") 'compiler)))

(define (main sys)
	(define (check text in want)
		(let ((got (outcome text in))) (if (not (equal? got want)) (error "sx-text: " (list text 'on in 'wants want 'gets got)))))
	(for-each (λ (c) (check (car c) (cadr c) (caddr c))) good)
	(for-each (λ (c) (check (car c) '() (cdr c))) bad)
	(write-stdout sys (string-append "cases: OK, " (str (length good)) " and " (str (length bad)) " refused\n"))
	0)
