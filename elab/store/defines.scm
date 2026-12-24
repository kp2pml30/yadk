# ya-lisp elab/store/defines.scm c|reference SEED
# Random definitions, closed heads, checkpoints, rollbacks and commits on 1 store, each printed, until the
# store refuses a definition, which ends the program, or 60 steps are done. A run on each store prints the
# same, the refusal included

(import (ya store) (ya store reference))

(define (say sys . parts)
	(write-stdout sys (foldr (λ (x s) (string-append (str x) s)) "\n" parts)))

(define (next r) (remainder (+ (* r 1103515245) 12345) 2147483648))

# r n → i r', i below n
(define (pick r n) (values (remainder (quotient r 65536) n) (next r)))

# bodies mention the first heads only, so many definitions share a mention and most are taken
(define heads 64)
(define mentioned 16)

# a random body of at most depth d; 1 in 400 leaves is a metavariable, which no definition may have
(define (body S st r d)
	(lets ((k r (pick r (if (eq? d 0) 400 800))))
		(cond
			((eq? k 0) (lets ((t st ((store-fresh S) st))) (values t st r)))
			((< k 200) (lets ((t st ((store-formal S) st (remainder k 3)))) (values t st r)))
			((< k 400) (lets ((h r (pick r mentioned)) (t st ((store-app S) st h '()))) (values t st r)))
			(else
				(lets ((h r (pick r mentioned)) (a st r (body S st r (- d 1))) (b st r (body S st r (- d 1)))
						(t st ((store-app S) st h (list a b))))
					(values t st r))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (S (if (equal? (car args) "c") c-store reference-store)))
		(let loop ((n 60) (r (next (string->number (cadr args) 10))) (st ((store-new S))) (marks '()))
			(if (eq? n 0)
				(begin (say sys "done") 0)
				(lets ((op r (pick r 10)) (h r (pick r heads)))
					(cond
						((< op 4)
							(lets ((t st r (body S st r 2)))
								(say sys "define " h)
								(loop (- n 1) r ((store-define S) st h t) marks)))
						((eq? op 4)
							(say sys "close " h)
							(loop (- n 1) r ((store-close S) st h) marks))
						((< op 7)
							(say sys "checkpoint")
							(lets ((k st ((store-checkpoint S) st))) (loop (- n 1) r st (cons k marks))))
						((null? marks) (loop (- n 1) r st marks))
						(else
							(lets ((i r (pick r (length marks))) (ks (drop marks i)))
								(say sys (if (eq? op 9) "commit " "rollback ") i)
								(loop (- n 1) r ((if (eq? op 9) (store-commit S) (store-rollback S)) st (car ks)) (cdr ks))))))))))
