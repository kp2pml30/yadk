# ya-lisp ya-elab/store/agree.scm ENV FROM TO c|ref|both
# Runs goals FROM to TO - 1 of ENV (gen.py's output) on the C store, the reference store or both.
# With both, each goal's result on the 2 stores must be equal: the injected failures with their
# terms, the counters, and the solution of every metavariable as a DAG. Prints the totals; from
# goal 0 to 3 or 120 they are checked against the prototype's (owl/prototype/measure.py). Exit
# status 1 on a difference

(import (ya store) (ya store reference) (bench))

(define (say sys . parts)
	(write-stdout sys (foldr (λ (x s) (string-append (str x) s)) "\n" parts)))

# the prototype's (walk nodes, value sum, metavariables, unfolds, expanded nodes, free metavariables)
(define prototype-totals
	'((3 169200 10024795114570929782 253232 38 3823365 0)
		(120 9907088 125110480498724142601 14826223 1873 212869352 0)))

(define (add-up totals r)
	(lets ((v (list-ref r 0)) (nodes (list-ref r 1)) (s0 (list-ref r 3)) (s1 (list-ref r 4))
				(recs (list-ref r 5)) (roots (list-ref r 6)) (expanded (list-ref r 7)))
		(zip + totals
			(list nodes v (length roots) (- (cadr s1) (cadr s0)) expanded
				(length (filter (λ (rec) (eq? (car rec) 'meta)) recs))))))

# → totals and the number of goals the stores disagree on
(define (run sys stores env goals from)
	(let loop ((goals goals) (states (map (λ (S) (lets ((ctx st (setup S env))) (cons ctx st))) stores))
					(totals '(0 0 0 0 0 0)) (bad 0) (i from))
		(if (null? goals)
			(values totals bad)
			(lets ((runs (zip (λ (S cs) (lets ((r st (run-goal S (car cs) (cdr cs) (car goals)))) (cons r (cons (car cs) st))))
								stores states))
						(r (caar runs))
						(same (all (λ (x) (equal? (car x) r)) (cdr runs))))
				(if (not same)
					(say sys "goal " i " (" (car (car goals)) "): the stores disagree"))
				(loop (cdr goals) (map cdr runs) (add-up totals r) (if same bad (+ bad 1)) (+ i 1))))))

(define stores-by-name
	'(("c" c) ("ref" ref) ("both" c ref)))

(define (natural s)
	(let ((n (string->number s 10)))
		(and (integer? n) (<= 0 n) n)))

(define (main sys)
	(lets ((args (cdr (command-line sys)))
				(from (and (= (length args) 4) (natural (cadr args))))
				(to (and from (natural (caddr args))))
				(names (and to (<= from to) (assoc (cadddr args) stores-by-name))))
		(if (not names)
			(begin (say sys "usage: agree.scm ENV FROM TO c|ref|both") 2)
			(lets ((env (read (read-file-string (sys-fs sys) (car args))))
						(stores (map (λ (s) (if (eq? s 'c) c-store reference-store)) (cdr names)))
						(goals (take (drop (caddr env) from) (- to from)))
						(totals bad (run sys stores env goals from))
						(expected (and (eq? from 0) (assoc to prototype-totals))))
				(say sys "store " (car names) ": goals " from " to " to ", nodes " (list-ref totals 0)
					" valsum " (list-ref totals 1) " metas " (list-ref totals 2) " unfolds " (list-ref totals 3)
					" expanded " (list-ref totals 4) " free " (list-ref totals 5))
				(if (> (length stores) 1)
					(say sys "agree: goals " from " to " to ", the stores disagree on " bad))
				(cond
					((and expected (not (equal? (cdr expected) totals)))
						(say sys "totals differ from the prototype's: " (cdr expected))
						1)
					((> bad 0) 1)
					(else 0))))))
