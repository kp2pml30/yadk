# The export's refusals, over the environment of work/SX/export/base.mm0.
# ya-elab -I work -I ya-elab ya-elab/tests/sx-export/unit.scm prints each failure and a summary

(import (owl toplevel) (ya sys)
	(mm0 env) (mm0 lex) (mm0 load)
	(SX lisp sx) (SX lisp nat)
	(only (SX export export) sx-export-items))

(define (contains? s part)
	(let ((n (string-length s)) (k (string-length part)))
		(let loop ((i 0)) (and (<= (+ i k) n) (or (equal? (substring s i (+ i k)) part) (loop (+ i 1)))))))

(define bool-nat '((define-type Bool (or 'True 'False)) (define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))))

# NAME DEPS FORMS PART: the export of the program refused with a message holding PART
(define cases
	(list
		(list "recursion waits for C" '() (append bool-nat '((define-fn (f (x Nat)) Nat (match x ('Z x) (('B0 n) (f n)) (('B1 n) x)))))
			"recursive function f")
		(list "mutual recursion" '()
			(append bool-nat '((define-fn (f (x Nat)) Nat (g x)) (define-fn (g (x Nat)) Nat (f x))))
			"mutual recursion")
		(list "a name in the environment" '() (append bool-nat '((define-fn (iterEdge (x Nat)) Nat x)))
			"iterEdge exists with another declaration")
		(list "an MM0 keyword" '() (append bool-nat '((define-fn (max (x Nat)) Nat x)))
			"keyword or of a variable")
		(list "a binder's name" '() (append bool-nat '((define-fn (X2 (x Nat)) Nat x)))
			"keyword or of a variable")
		(list "a helper named as a function" '() (append bool-nat '((define-fn (fn-1 (x Nat)) Nat x) (define-fn (fn (x Nat)) Nat (match (fn-1 x) (_ x)))))
			"generated twice: fn_1")
		(list "group of other parameters" '() (append bool-nat '((define-type (A t) (or 'A0 ('A1 t B))) (define-type B (or 'B9 ('B2 (A Nat))))))
			"of 1 recursive group with other parameters")
		(list "2 instances of 1 type in a group" '() (append bool-nat '((define-type (L t) (or 'N ('C t (L t)))) (define-type R (or ('R (L R) (L (L R)))))))
			"in 2 types of the recursive group")
		(list "non-uniform recursion" '() (append bool-nat '((define-type (P t) (or 'P0 ('P1 (P Nat))))))
			"recursion at other parameters")
		(list "3 recursive args" '() (append bool-nat '((define-type Tri (or 'L3 ('N3 Tri Tri Tri)))))
			"recurs more than twice")
		(list "9 args" '() (append bool-nat '((define-type W (or ('w9 Nat Nat Nat Nat Nat Nat Nat Nat Nat)))))
			"more than 8 arguments")
		(list "a dep not exported" (list sx-nat) '((define-fn (f (x Nat)) Nat x))
			"of a dep is not exported")))

(define (main sys)
	(lets ((r c a (load-file (sys-fs sys) empty-cache empty-atoms "work/SX/export/base.mm0")) (env (car r)))
		(let loop ((cs cases) (failed 0))
			(if (null? cs)
				(begin
					(write-stdout sys (string-append "sx-export: " (number->string (length cases) 10) " refusals, " (number->string failed 10) " failed\n"))
					(if (= failed 0) 0 1))
				(lets ((name (list-ref (car cs) 0)) (deps (list-ref (car cs) 1)) (forms (list-ref (car cs) 2)) (part (list-ref (car cs) 3))
						(p (sx-check deps forms))
						(r (if (sx-refused? p) (list 'checker p) (sx-export-items env p)))
						(ok (and (string? r) (contains? r part))))
					(if (not ok) (write-stdout sys (string-append "FAIL " name ": " (str r) "\n")))
					(loop (cdr cs) (if ok failed (+ failed 1))))))))
