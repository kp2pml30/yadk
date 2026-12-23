# par-dag, run by par.sh with YA_LISP_JOBS 1, 2 and 8: MODE selects the case
(import (ya sys) (ya par) (ya fasl))

(define k (expt 3 80))

# a node's result from its key and its dependencies' results
(define (f key rs)
	(list key (fold + (* k (length rs)) (map cadr rs)) (map car rs)))

# what a node's dependents get with a share: its key and how many results it got
(define (share r) (list (car r) (length (caddr r))))

# f on every node by a memoized walk from each node in turn, as sequential evaluation does, its
# dependents given (share result)
(define (sequential nodes . sh)
	(define (eval key done)
		(let ((old (assoc key done)))
			(if old
				(values (cdr old) done)
				(let loop ((ds (cdr (assoc key nodes))) (rs '()) (done done))
					(if (null? ds)
						(let ((r (f key (reverse rs)))) (values r (cons (cons key r) done)))
						(lets ((r done (eval (car ds) done))) (loop (cdr ds) (cons (if (pair? sh) ((car sh) r) r) rs) done)))))))
	(let loop ((ns nodes) (out '()) (done '()))
		(if (null? ns)
			(reverse out)
			(lets ((r done (eval (car (car ns)) done))) (loop (cdr ns) (cons r out) done)))))

# a diamond, listed sink first
(define diamond '((d b c) (b a) (c a) (a)))

# a chain of 30, from its end
(define chain (map (λ (i) (if (= i 0) (list 0) (list i (- i 1)))) (iota 29 -1 -1)))

# 40 independent nodes, then 1 on all of them, keys strings and lists
(define wide
	(append
		(map (λ (i) (list (list "w" i))) (iota 0 1 40))
		(list (cons "all" (map (λ (i) (list "w" i)) (iota 0 1 40))))))

(define (check nodes)
	(let ((rs (par-dag f nodes)))
		(if (equal? rs (sequential nodes))
			(debug-print rs)
			(error "par-dag is not sequential evaluation:" rs))))

(define (check-shared nodes)
	(let ((rs (par-dag f nodes share)))
		(if (and (equal? rs (sequential nodes share)) (not (equal? rs (sequential nodes))))
			(debug-print rs)
			(error "par-dag with a share is not sequential evaluation:" rs))))

# each node but a writes its result to a file, read back and deleted here
(define (check-saved fs)
	(define (path key) (string-append "par-dag-" (symbol->string key) ".tmp"))
	(let ((rs (par-dag f diamond #f fs (λ (key r) (and (not (eq? key 'a)) (cons (path key) (fasl-encode r)))))))
		(for-each
			(λ (r)
				(lets ((p (path (car r))) (bytes (read-file-chunks fs p)))
					(delete-file fs p)
					(if (not (equal? (and bytes (fasl-decode bytes)) (if (eq? (car r) 'a) #f r))) (error "par-dag saved something else:" (car r)))))
			rs)
		(if (equal? rs (sequential diamond)) (debug-print rs) (error "par-dag with a save is not sequential evaluation:" rs))))

(define (main sys)
	(let ((mode (cadr (command-line sys))))
		(cond
			((equal? mode "diamond") (check diamond))
			((equal? mode "chain") (check chain))
			((equal? mode "wide") (check wide))
			((equal? mode "all") (check (append diamond (map (λ (n) (map (λ (k) (list 'c k)) n)) chain) wide)))
			((equal? mode "shared") (check-shared (append diamond wide)))
			((equal? mode "share-error") # an error in a share is its node's
				(par-dag f diamond (λ (r) (if (eq? (car r) 'b) (error "share failed:" (car r)) (share r)))))
			((equal? mode "saved") (check-saved (sys-fs sys)))
			((equal? mode "save-fs") (par-dag f diamond #f 'fs (λ (key r) #f)))
			((equal? mode "empty") (debug-print (par-dag f #n)))
			((equal? mode "cycle") (par-dag f '((a b) (b c) (c a) (d))))
			((equal? mode "unknown") (par-dag f '((a) (b a z))))
			((equal? mode "twice") (par-dag f '((a) (b a) (a))))
			((equal? mode "error") # the lowest failing node by level wins
				(par-dag (λ (key rs) (if (member key '(("w" 7) ("w" 3) "all")) (error "node failed:" key) (f key rs))) wide)))
		0))
