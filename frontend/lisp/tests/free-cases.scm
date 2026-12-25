# Small programs with all the ends that a free strategy allows, by hand, for free.scm: (ENDS INPUT MAIN DEFINITION ...). The 1st of ENDS
# is that of the eager run. `A.` is a program that writes A and ends well, `!` an error of pure code, `#` one of `fail`, `~` a run
# that never ends, `<ab` what was read. INPUT is what the reads give
(define-library (frontend lisp tests free-cases)
	(import (owl toplevel))
	(export cases rewrites)
	(begin
		(define a '(typed 'op '(write #u8(65))))
		(define b '(typed 'op '(write #u8(66))))
		(define done '(typed 'pure 0))
		(define loop '(letrec ((loop (lambda () (loop)))) (loop)))
		(define (writes e) (list 'typed ''op (list 'cons ''write (list 'cons e ''()))))
		(define (then m n) (list 'typed ''bind (list 'cons m (list 'lambda '(_) n))))
		# A if E gives true, else B
		(define (test e) (list 'if e a b))

		# (NAME `right` or `wrong` (BEFORE AFTER) ...): rewrites of an optimizer, with all choices of parts that give a value, fail or
		# never end. A wrong one has to show in some of its programs
		(define (bind xs e as) (cons (list 'lambda xs e) as))
		(define (each l f) (foldr append '() (map f l)))
		(define values '(0 (car 5) (loop)))
		(define acts (list b '(car 5) '(loop)))
		(define tests '(#t #f (null? (car 5)) (loop)))
		(define (looped p) (map (λ (e) (list 'letrec '((loop (lambda () (loop)))) e)) p))
		(define rewrites
			(list
				(ilist 'dropped 'right (each values (λ (v) (map (λ (e) (looped (list (bind '(u) e (list v)) e))) acts))))
				(ilist 'moved 'right
					(each values (λ (v) (each tests (λ (t) (each acts (λ (c) (map (λ (e) (looped (list (bind '(u) (list 'if t e c) (list v)) (list 'if t (bind '(u) e (list v)) c))))
						(list a (test '(= u 0)))))))))))
				(ilist 'exchanged 'right
					(each values (λ (v) (each values (λ (w) (map (λ (e) (looped (list (bind '(u w) e (list v w)) (bind '(w u) e (list w v)))))
						(list a (test '(= u 0)) (test '(= w 0)) (test '(= u w)))))))))
				(ilist 'forced 'right (map (λ (v) (looped (list (bind '(u) a (list v)) (bind '(u) (list 'begin 'u a) (list v))))) values))
				(ilist 'speculated 'wrong (each tests (λ (t) (map (λ (c) (looped (list (list 'if t c a) (bind '(u) (list 'if t 'u a) (list c))))) acts))))))

		(define cases
			(list
				# an argument that is not used, used, used twice
				(list '("A.") '() (list '(lambda (x) x) a))
				(list '("A.") '() (list (list 'lambda '(x) a) '(cons 1 2)))
				(list '("!" "A.") '() (list (list 'lambda '(x) a) '(car 5)))
				(list '("~" "A.") '() (list (list 'lambda '(x) a) loop))
				(list '("~" "!") '() (list '(lambda (x y) (car y)) loop '(car 5)))
				(list '("!" "~") '() (list '(lambda (x y) (car y)) '(car 5) loop))
				(list '("AA.") '() (list (list 'lambda '(x) (then 'x 'x)) a))
				(list '("A.") '() (test '((lambda (x) (= (+ x x) 4)) (+ 1 1))))
				(list '("A.") '() (test '((lambda (x y) (eq? (car x) (car y))) (cons 'a 1) (cons 'a 2))))
				# `#if`, `#seq`, an operator
				(list '("B.") '() (test '((lambda (x) x) (null? 1))))
				(list '("A.") '() (test '((lambda (x) (if x #f #t)) (pair? 1))))
				(list '("A.") '() (list 'if '(null? '()) a '(car 5)))
				(list '("A.") '() (test '(if (pair? 5) (car 5) #t)))
				(list '("!") '() (list 'begin '(car 5) a))
				(list '("!") '() (list (list 'lambda '(x) (list 'begin 'x a)) '(car 5)))
				(list '("!" "A.") '() (list 'begin '(cons (car 5) 1) a))
				(list '("!") '() (list 'begin '((lambda (p) (car p)) (cons (car 5) 1)) a))
				(list '("!" "A.") '() (list 'begin '((lambda (p) (cdr p)) (cons (car 5) 1)) a))
				(list '("A.") '() (list '((lambda (x) x) (lambda (y) y)) a))
				(list '("!") '() '((car 5) (cdr 5)))
				# makers and what looks at their parts
				(list '("A.") '() (test '(pair? (cons (cons 1 2) 3))))
				(list '("!" "A.") '() (test '(pair? (cons (car 5) 3))))
				(list '("!" "A.") '() (test '(typed? (typed 'a (car 5)))))
				(list '("!") '() (test '(typed? (typed (car '(1)) 5))))
				(list '("A.") '() (test '(eq? (type-name (typed (car '(b)) (cdr '(1)))) 'b)))
				(list '("A.") '() (test '(null? (inner (typed 'a (cdr '(1)))))))
				(list '("B.") '() (test '((lambda (p) (eq? p p)) (cons 1 2))))
				(list '("B.") '() (test '(eq? (lambda (x) x) (lambda (x) x))))
				(list '("A.") '() (test '(eq? (cdr '(1)) '())))
				(list '("B.") '() (test '((lambda (x) (eq? x x)) (+ 536870911 1))))
				(list '("A.") '() (test '((lambda (f) (= (f 1) (f 1))) ((lambda (n) (lambda (x) (+ x n))) (+ 1 1)))))
				# octets and texts, forced as deep as they are looked at
				(list '("AB.") '() (writes '(list->bytevector (cons (+ 64 1) (cons (+ 65 1) '())))))
				(list '("A.") '() (writes '((lambda (l) (list->bytevector (cons 65 l))) (cdr '(1)))))
				(list '("!") '() (writes '(list->bytevector (cons (car 5) '()))))
				(list '("!") '() '(error (typed 'utf8 (list->bytevector (cons 65 '())))))
				(list '("#") '() (list 'typed ''op '(cons 'fail (cons (typed 'utf8 (list->bytevector '(65))) '()))))
				(list '("!" "#") '() (list (list 'lambda '(x) '(typed 'op '(fail "no"))) '(car 5)))
				(list '("A.") '() (test '(= (bytevector-u8-ref #u8(7 9) (- 2 1)) 9)))
				# `apply`, a list of all other arguments, more than 1 value
				(list '("A.") '() (test '(= (apply + (cons 1 (cons (+ 1 1) '()))) 3)))
				(list '("A.") '() (test '(= (apply (lambda (x . r) x) (cons 1 (cdr '(1)))) 1)))
				(list '("!" "A.") '() (test '(= (apply (lambda (x . r) x) (cons 1 (cons (car 5) '()))) 1)))
				(list '("!") '() (test '(= (apply (lambda (x . r) x) (cons 1 (car 5))) 1)))
				(list '("A.") '() (test '((lambda r (pair? r)) (car '(1)))))
				(list '("A.") '() (test '(call-with-values (lambda () (values (car '(1)) 2)) (lambda (x y) (= y 2)))))
				(list '("!" "A.") '() (test '(call-with-values (lambda () (values (car 5) 2)) (lambda (x y) (= y 2)))))
				(list '("!" "A.") '() (list (list 'lambda '(x) a) '(values 1 2)))
				(list '("!") '() '((lambda (x) x) (values 1 2)))
				(list '("!" "A.") '() (test '(call-with-values (lambda () ((lambda (x) x) (values 1 2))) (lambda (x y) (= y 2)))))
				# the runner: nothing of an action that is not needed, and errors behind events
				(list '("!" "A.") '() (then '(typed 'pure (car 5)) a))
				(list '("!" ".") '() '(typed 'pure (car 5)))
				(list '("A!") '() (then a '(car 5)))
				(list '("!" "A!") '() (list (list 'lambda '(x) (then a 'x)) '(car 5)))
				(list '("!" "A.") '() (list (list 'lambda '(x) (then a (list 'if '(null? '()) done 'x))) '(car 5)))
				(list '("!" "A!") '() (list 'typed ''bind (list 'cons a '(car 5))))
				(list '("AB.") '() (then a (then (then done b) done)))
				(list '("A#") '() (then a '(typed 'op '(fail "no"))))
				(list '("~" "A~") '() (list (list 'lambda '(x) (then a 'x)) loop))
				(list '("A~") '() (then a loop))
				(list '("A.") '() (list 'typed '(car '(op)) (list 'cons '(car '(write)) (list 'cons '(car '(#u8(65))) ''()))))
				(list '("!") '() (list 'typed ''op '(cons 'write (cons #u8(65) (car 5)))))
				# reads
				(list '("<abab.") '((97 98)) (list 'typed ''bind (list 'cons '(typed 'op '(read 9)) (list 'lambda '(r) (writes '(car (cdr r)))))))
				(list '("<ab<cA.") '((97 98) (99)) (then '(typed 'op '(read 9)) (then '(typed 'op '(read 9)) a)))
				(list '("<!B.") '(failed) (list 'typed ''bind (list 'cons '(typed 'op '(read 9)) (list 'lambda '(r) (test '(eq? (car r) 'Ok))))))
				# a definition is an argument; recursion; `equal?` of the library, which stops at the 1st difference
				(list '("!" "A.") '() a '(define x (car 5)))
				(list '("A.") '() (test '(= (sum 1) 1)) '(define (sum n) (if (= n 0) 0 (+ n (sum (- n 1))))))
				(list '("A.") '() (test '(= (sum 1 0) 1)) '(define (sum n a) (if (= n 0) a (sum (- n 1) (+ n a)))))
				(list '("A.") '() (test '(equal? (cons 1 2) (cons 1 2))))
				(list '("B.") '() (test '(equal? (cons 1 car) (cons 2 car))))
				(list '("!") '() (test '(equal? (cons 1 car) (cons 1 car))))))))
