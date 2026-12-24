# The order of numbers of both signs, small, big and at the borders between them, against their places in an ascending list
(import (prefix (only (owl math integer) < > <= >= =) i))

# computed on each call, so equal numbers of 2 calls share no memory
(define (sizes)
	(append '(1 2)
		(foldr append '() (map (λ (n) (let ((p (expt 2 n))) (list (- p 1) p (+ p 1)))) '(24 25 48 72)))))
(define (integers) (append (reverse (map (λ (n) (- 0 n)) (sizes))) (cons 0 (sizes))))
(define (numbers) (foldr (λ (n r) (cons n (cons (+ n 1/2) r))) '() (integers)))

(define (check name ok? a b) (if (not ok?) (print "wrong: " name " " a " " b)))
(define (places l) (zip cons (iota 0 1 (length l)) l))
(define (check-pairs ops xs ys)
	(for-each
		(λ (x)
			(for-each
				(λ (y)
					(lets ((i a x) (j b y))
						(for-each (λ (op) (check (car op) (eq? ((cadr op) a b) ((caddr op) i j)) a b)) ops)))
				(places ys)))
		(places xs)))

# the places are small numbers, for which `lesser?` and `eq?` are the VM's
(define (above i j) (lesser? j i))
(define (up-to i j) (not (lesser? j i)))
(define (from i j) (not (lesser? i j)))
(check-pairs (list (list "<" < lesser?) (list ">" > above) (list "<=" <= up-to) (list ">=" >= from) (list "=" = eq?)) (numbers) (numbers))
(check-pairs (list (list "i<" i< lesser?) (list "i>" i> above) (list "i<=" i<= up-to) (list "i>=" i>= from) (list "i=" i= eq?))
	(integers) (integers))
(check-pairs
	(list (list "min" (λ (a b) (= (min a b) a)) up-to) (list "max" (λ (a b) (= (max a b) a)) from)
		(list "subtraction" (λ (a b) (negative? (- a b))) lesser?))
	(numbers) (numbers))

(print (equal? (sort < (reverse (numbers))) (numbers)))
# equal numbers stay in their order
(define twice (append (map (λ (n) (cons n 'first)) (integers)) (map (λ (n) (cons n 'second)) (integers))))
(print
	(equal? (sort (λ (a b) (< (car a) (car b))) twice)
		(foldr (λ (n r) (cons (cons n 'first) (cons (cons n 'second) r))) '() (integers))))
