# The output of ../lower/lower.scm on the machine of YAIR with objects against the pushed blocks on that of the dialect: the programs
# of programs.scm, and random ones. A run may give up instead, with a start of the output
#   lower.scm SEED COUNT
(import (owl toplevel) (ya sys) (only (frontend lisp push text) lps-text) (only (frontend lisp source eval) calm put-of)
	(only (bootstrap sx lang sx) number->nat) (only (frontend lisp lower lower) lz-lower lz-small) (only (frontend sx baseline run) yo-run)
	(only (frontend lisp tests runtime) nats runtime) (only (frontend lisp tests by-hand) plenty replaced said starts?)
	(only (frontend lisp tests push) pusher run-pushed) (frontend lisp tests programs))

(define fuel 3000000)
# what the events wrote to the stream F
(define (output f events)
	(foldr
		(λ (e l)
			(case (car e)
				((2) (if (= f 1) (append (cdr (cddr e)) l) l))
				((6) (let ((p (put-of e))) (if (= f (car p)) (append (cdr p) l) l)))
				(else l)))
		'() (reverse events)))
# (STATUS OUT ERR) of a run of the dialect; ERR is #f where the message is free, and the whole is #f without an end
(define (expected p)
	(let ((out (output 1 (cadr p))) (err (output 2 (cadr p))))
		(case (caar p)
			((fuel) #false)
			((ended)
				(let ((e (car (cadr p))))
					(case (car e) ((1) (list 1 out (append err (said (cddr e))))) ((7) (list (cdr e) out err)) (else (list 0 out err)))))
			((error) (list 1 out #false))
			(else (error "lower: the pushed program is stuck:" p)))))
(define (gave-up? got want) (and (= (car got) 2) (starts? (cadr got) (cadr want))))
(define (same? got want)
	(let ((err (get (caddr got) 'err '())))
		(and (= (car got) (car want)) (equal? (cadr got) (cadr want))
			(if (caddr want) (equal? err (caddr want)) (starts? (string->bytes "error: ") err)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (seed (string->number (car args) 10)) (count (string->number (cadr args) 10)) (fs (sys-fs sys))
			(pushed (pusher fs)) (run (runtime fs)))
		(define (lowered source)
			(let ((q (lps-text (nats (string->bytes source)))))
				(if (eq? q 'None) (error "lower: not pushed:" source) (let ((r (lz-lower run (cadr q)))) (if (eq? r 'None) 'refused (cadr r))))))
		(define (meant source world) (expected (run-pushed (pushed (string->bytes source)) world fuel)))
		(define (wrong source got want) (error "lower: differs:" (list source 'gets (list (car got) (bytes->string (cadr got)) (bytes->string (get (caddr got) 'err '()))) 'wants want)))
		# `refused`, `endless`, `gave-up` or `ended`
		(define (try p source world in chunk fail)
			(if (symbol? p) p
				(let ((want (meant source world)))
					(if (not want) 'endless
						(let ((got (yo-run p in chunk plenty fail))) (cond ((same? got want) 'ended) ((gave-up? got want) 'gave-up) (else (wrong source got want))))))))
		(define (calmly source) (try (lowered source) source calm '() 4096 0))
		(define (tally results) (map (λ (k) (cons k (length (filter (λ (r) (eq? r k)) results)))) '(ended gave-up refused endless)))
		(define (must k source r) (if (not (eq? r k)) (error "lower: not" (list k r source))))
		# each of these has 1 end
		(for-each (λ (c) (must (car c) (cadr c) (calmly (cadr c)))) ends)
		(for-each
			(λ (c)
				(apply
					(λ (k world in chunk fail source)
						(let ((p (lowered source)))
							(must k source (try p source world in chunk fail))
							(must k source (try (replaced 65536 24 p) source world in chunk fail))))
					c))
			outside)
		# no memory for each object in turn, and no answer from each call
		(for-each
			(λ (source)
				(lets ((p (lowered source)) (want (meant source calm)) (new (get (caddr (yo-run p '() 4096 plenty 0)) 'new 0)))
					(for-each
						(λ (room)
							(let ((got (yo-run p '() 4096 room 0)))
								(if (not (if (< room new) (gave-up? got want) (same? got want))) (wrong source got (list 'room room want)))))
						(iota 0 1 (+ new 1)))
					(let ((got (yo-run p '() 4096 plenty 1))) (if (not (equal? (list (car got) (cadr got)) '(2 ()))) (wrong source got 'no-buffer)))))
			swept)
		# the bound of sizes, as no program here can reach it
		(for-each (λ (c) (if (not (eq? (lz-small (number->nat (car c))) (cdr c))) (error "lower: the bound:" (car c))))
			'((0 . True) (134217727 . True) (134217728 . False)))
		# 2 blocks with 1 number: the dialect tells them apart by their types
		(let ((q (cadr (lps-text (nats (string->bytes "(define main ((#lambda (x) (typed (#quote pure) x)) (#quote ())))"))))))
			(if (eq? (lz-lower run q) 'None) (error "lower: refused:" q))
			(if (not (eq? (lz-lower run `(Cons (lbRest ,(number->nat 1) Nil (ltReturn ,(number->nat 2) ,(number->nat 0))) ,q)) 'None)) (error "lower: 2 blocks with 1 number:" q)))
		(debug-print "lower: " (length ends) " with 1 end, " (length outside) " with the world, " (length swept) " swept: OK")
		(debug-print "lower: random " (tally (map (λ (i) (calmly (random-program seed i))) (iota 0 1 count))))
		0))
