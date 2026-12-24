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
		# constructors with the names of types, that of a field and their own
		(list (string-append (body-list "(match '(Nat A) (('Nat 'A) 1) (_ 2))") "(define-type A (or 'A ('Nat A) ('C Nat)))") '() '(1))
		# a parameter and a `let` with the name of a constructor
		(list (string-append (body-list "(let ((Leaf 1)) (f Leaf))") "(define-fn (f (Node Nat)) Nat (nat-inc Node))(define-fn (nat-inc (x Nat)) Nat `(B0 ,x))") '() '(2))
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
		(cons (main-of "(match (let ((x l)) x) (_ `(ok ,x)))") 'compiler)))

# what the reader refuses as the checker of SX does, by its key there, or by `more` where that one takes it
(define checked
	(list
		# alternatives that bind different variables, where an outer one has the name and where a row has it by another `or`
		(cons (body-list "(let ((x 3)) (match l ((or ('Cons x _) 'Nil) x)))") 'or-pattern)
		(cons (body-list "(match l ((or ('Cons x _) 'Nil) 1))") 'or-pattern)
		(cons (body-list "(match l ((or 'Nil ('Cons x _)) 1))") 'or-pattern)
		(cons (body-list "(match l ((or ('Cons x _) ('Cons _ ('Cons y _))) 1) (_ 2))") 'or-pattern)
		(cons (body-list "(match l (('Cons (or 1 a) (or 'Nil ('Cons a _))) 1) (_ 2))") 'or-pattern)
		# a variable twice
		(cons (body-list "(match '(pair 1 2) (('pair x x) x))") 'duplicate)
		(cons (body-list "(match l (('Cons x ('Cons _ ('Cons x _))) x) (_ 1))") 'duplicate)
		(cons (body-list "(match l ((or ('Cons x ('Cons x _)) ('Cons x _)) x) (_ 1))") 'duplicate)
		(cons (string-append (body-list "(f 1 2)") "(define-fn (f (x Nat) (x Nat)) Nat x)") 'duplicate)
		(cons (string-append (body-list "(f 1 2 3)") "(define-fn (f (x Nat) (y Nat) (x Nat)) Nat x)") 'duplicate)
		# a constructor's name for a variable, also of a type that is behind
		(cons (body-list "(match l (Nil 1) (_ 2))") 'shadow)
		(cons (string-append (body-list "(match 'Late (Late 1))") "(define-type L (or 'Late 'Later))") 'shadow)
		(cons (body-list "(match l (('Cons Leaf _) 1) (_ 2))") 'more)
		# a type twice, with parameters or not, and a constructor twice in 1 type
		(cons (string-append (main-of "'err") "(define-type Tree (or 'Stone))") 'duplicate)
		(cons (string-append (main-of "'err") "(define-type (Tree t) (or 'Stone))") 'duplicate)
		(cons (string-append (main-of "'err") "(define-type (List t) (or 'Stone))") 'duplicate)
		(cons (string-append (main-of "'err") "(define-type A (or 'a 'a))") 'overlap)
		(cons (string-append (main-of "'err") "(define-type A (or ('a Nat) 'b ('a Out)))") 'overlap)
		# a pattern of a number that no number is
		(cons (body-list "(match l (('Cons ('B0 'Z) _) 1) (_ 2))") 'unreachable)
		(cons (body-list "(match l (('Cons '(B1 (B0 Z)) _) 1) (_ 2))") 'unreachable)
		(cons (body-list "(match l (('Cons ('B0 (or 1 0)) _) 1) (_ 2))") 'more)))

# a text with 1 reason to be refused, the step that does it, the text without that reason and its octet
(define twins
	(let ((f (λ (call . forms) (foldr string-append "" (cons (body-list call) forms)))) (h "(define-fn (h (x Nat)) Nat x)"))
		(list
			# the type of a function parameter
			(list (f "(f 1 2)" "(define-fn (f (g (-> Nat Nat)) (x Nat)) Nat x)") 'datums
				(f "(f 1 2)" "(define-fn (f (g (Fn Nat Nat)) (x Nat)) Nat x)") 2)
			# a call of a parameter
			(list (f "(f 1 2)" h "(define-fn (f (g Nat) (x Nat)) Nat (g x))") 'program
				(f "(f 1 2)" h "(define-fn (f (g Nat) (x Nat)) Nat (h x))") 2)
			(list (f "(f 1)" "(define-fn (f (x Nat)) Nat (if (sx-equal? x 1) 5 6))") 'program
				(f "(f 1)" "(define-fn (f (x Nat)) Nat (if (sx-equal? x 1) 5 6))" "(define-fn (sx-equal? (a Nat) (b Nat)) Bool 'True)") 5)
			# a variable of a pattern with the name of a constructor
			(list (f "(match 4 (('B0 s) s) (_ 9))" "(define-type Code (or 'c ('s Code)))") 'program
				(f "(match 4 (('B0 t) t) (_ 9))" "(define-type Code (or 'c ('s Code)))") 2))))

(define (main sys)
	(define (check text in want)
		(let ((got (outcome text in))) (if (not (equal? got want)) (error "sx-text: " (list text 'on in 'wants want 'gets got)))))
	(for-each (λ (c) (check (car c) (cadr c) (caddr c))) good)
	(for-each (λ (c) (check (car c) '() (cdr c))) bad)
	(for-each (λ (c) (check (car c) '() (cadr c)) (check (caddr c) '() (list (cadddr c)))) twins)
	(for-each
		(λ (c)
			(check (car c) '() 'program)
			(lets ((p (sx-check '() (force-ll (read-ll (car c))))) (key (if (sx-refused? p) (sx-refusal-key p) 'more)))
				(if (not (eq? key (cdr c))) (error "sx-text: the checker of SX: " (list (car c) 'wants (cdr c) 'gets key)))))
		checked)
	(write-stdout sys (string-append "cases: OK, " (str (+ (length good) (length twins))) " and " (str (+ (length bad) (length checked) (length twins))) " refused\n"))
	0)
