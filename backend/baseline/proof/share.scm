# Terms whose equal parts are 1 object: the proofs of blocks have 10 to 20 times as many nodes without that, in memory and in the cache of libraries
(define-library (backend baseline proof share)
	(import (owl toplevel))
	(export shared)
	(begin
		(define most-recent 12)
		# (values NODE ID ATOMS PAIRS RECENT NEXT): PAIRS has (ID . NODE) by the IDs of the 2 fields. What can't be a key gets an ID of its own.
		# RECENT has (X ID . NODE) of the last conjunctions, as those of contexts are large, and the same object at each step under them
		(define (share x atoms pairs recent next)
			(cond
				((pair? x)
					(let ((seen (and (eq? (car x) 'wa) (find (λ (r) (eq? (car r) x)) recent))))
						(if seen (values (cddr seen) (cadr seen) atoms pairs recent next)
							(lets
								((a i atoms pairs recent next (share (car x) atoms pairs recent next)) (d j atoms pairs recent next (share (cdr x) atoms pairs recent next))
									(row (get pairs i empty)) (old (get row j #false)) (now (or old (cons next (cons a d))))
									(recent (if (eq? (car x) 'wa) (cons (cons x now) (if (= (length recent) most-recent) (take recent (- most-recent 1)) recent)) recent)))
								(if old (values (cdr now) (car now) atoms pairs recent next)
									(values (cdr now) next atoms (put pairs i (put row j now)) recent (+ next 1)))))))
				((or (symbol? x) (null? x))
					(let ((old (get atoms x #false)))
						(if old (values x old atoms pairs recent next) (values x next (put atoms x next) pairs recent (+ next 1)))))
				(else (values x next atoms pairs recent (+ next 1)))))
		(define (shared x) (lets ((x id atoms pairs recent next (share x empty empty '() 1))) x))))
