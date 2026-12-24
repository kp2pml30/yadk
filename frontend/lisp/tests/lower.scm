# The output of ../lower/lower.scm on the machine of YAIR with objects against the pushed blocks on that of the dialect: the programs
# of cases.scm that are pushed, those below, and random ones. A run may give up instead, with a start of the output
#   lower.scm SEED COUNT
(import (owl toplevel) (ya sys) (only (bootstrap sx lang sx) nat->number number->nat) (only (frontend lisp push push) lps-text) (only (frontend lisp source eval) calm)
	(only (frontend lisp lower lower) lz-lower) (only (frontend sx baseline run) yo-run) (only (frontend lisp tests runtime) nats runtime)
	(only (frontend lisp tests push) pusher run-pushed) (frontend lisp tests programs) (frontend lisp tests cases))

(define fuel 3000000)
(define plenty (expt 2 40))
# the program with a buffer of N octets, which has to hold the 23 of `complain`, in place of 65536
(define (with-buffer n x)
	(cond
		((not (pair? x)) x)
		((and (eq? (car x) 'bConst) (= (nat->number (caddr x)) 65536)) (list 'bConst (cadr x) (number->nat n)))
		(else (cons (with-buffer n (car x)) (with-buffer n (cdr x))))))
(define (starts? a b) (or (null? a) (and (pair? b) (= (car a) (car b)) (starts? (cdr a) (cdr b)))))
(define (output events) (foldr (λ (e l) (if (and (pair? e) (= (car e) 2)) (append (cddr e) l) l)) '() (reverse events)))
# (STATUS OUT ERR) of a run of the dialect; ERR is #f where the message is free, and the whole is #f without an end
(define (expected p)
	(let ((out (output (cadr p))))
		(case (caar p)
			((fuel) #false)
			((ended)
				(let ((e (car (cadr p))))
					(case (car e)
						((0) (list 0 out '()))
						((6) (list 1 out '()))
						(else (list 1 out (append (string->bytes "error: ") (cdr e) '(10)))))))
			((error values) (list 1 out #false))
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
			(let ((q (lps-text (nats (string->bytes source))))) (if (eq? q 'None) 'unpushed (let ((r (lz-lower run (cadr q)))) (if (eq? r 'None) 'refused (cadr r))))))
		(define (wrong source got want) (error "lower: differs:" (list source 'gets (list (car got) (bytes->string (cadr got)) (bytes->string (get (caddr got) 'err '()))) 'wants want)))
		# `unpushed`, `refused`, `endless`, `gave-up`, `ended`, or `open`: it differs where `eq?` may answer either way
		(define (try source world in chunk fail) (try-with (lowered source) source world in chunk fail))
		(define (try-with p source world in chunk fail)
			(if (symbol? p) p
				(let* ((dialect (run-pushed (pushed (string->bytes source)) world fuel)) (want (expected dialect)))
					(if (not want) 'endless
						(let ((got (yo-run p in chunk plenty fail)))
							(cond ((same? got want) 'ended) ((gave-up? got want) 'gave-up) ((caddr dialect) 'open) (else (wrong source got want))))))))
		(define (calmly source) (try source calm '() 4096 0))
		(define (tally results) (map (λ (k) (cons k (length (filter (λ (r) (eq? r k)) results)))) '(ended gave-up open unpushed refused endless)))
		(define (must k source r) (if (not (eq? r k)) (error "lower: not" (list k r source))))
		# each of these has 1 end
		(for-each (λ (c) (must (car c) (cadr c) (calmly (cadr c)))) ends)
		(for-each
			(λ (c) (apply (λ (k world in chunk fail source) (must k source (try source world in chunk fail))
					(must k source (try-with (with-buffer 24 (lowered source)) source world in chunk fail))) c))
			outside)
		# no memory for each object in turn, and no answer from each call
		(for-each
			(λ (source)
				(lets ((p (lowered source)) (want (expected (run-pushed (pushed (string->bytes source)) calm fuel))) (new (get (caddr (yo-run p '() 4096 plenty 0)) 'new 0)))
					(for-each
						(λ (room)
							(let ((got (yo-run p '() 4096 room 0)))
								(if (not (if (< room new) (gave-up? got want) (same? got want))) (wrong source got (list 'room room want)))))
						(iota 0 1 (+ new 1)))
					(let ((got (yo-run p '() 4096 plenty 1))) (if (not (equal? (list (car got) (cadr got)) '(2 ()))) (wrong source got 'no-buffer)))))
			swept)
		(for-each (λ (source) (must 'refused source (lowered source))) refusals)
		(debug-print "lower: " (length ends) " with 1 end, " (length outside) " with the world, " (length swept) " swept, " (length refusals) " refused: OK")
		(debug-print "lower: random " (tally (map (λ (i) (calmly (random-program seed i))) (iota 0 1 count))))
		(debug-print "lower: by hand " (tally (map calmly (sources))))
		0))
