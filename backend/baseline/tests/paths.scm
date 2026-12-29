# What modules find at these paths where the host gives them more than 1 directory, or none; see wasm.sh
(define (reason r)
	(cond ((eq? r 'none) "none") ((eq? r 'denied) "denied") ((eq? r 'kind) "kind") ((eq? r 'io) "io") (else "another")))
(define (tell name)
	(do
		(<- r (read-text name))
		(print name ": " (if (eq? (car r) 'Ok) (cadr r) (reason (cadr r))))))
(define (all names) (if (null? names) (pure 0) (do (tell (car names)) (all (cdr names)))))
(define main
	(do
		(all '("f" "/f" "./f" ".//./f" "one/f" "/one/f" "one//f" "one/./f" "one/two/f" "one/twofold/f" "one/two" "onefold/f" "one" "../f" "one/../f" "one/two/../f" "/" "." "" ".f"))
		(<- d (open-file 4 "one"))
		(if (eq? (car d) 'Err) (print "no directory: " (reason (cadr d)))
			(do
				(<- r (open 0 (cadr d) (inner "f")))
				(<- o (get (cadr r) 9))
				(print "f from one: " (bytes->string (bytevector->list (cadr o))))
				(<- a (open 0 (cadr d) (inner "/one/two/f")))
				(<- o (get (cadr a) 9))
				(print "/one/two/f from one: " (bytes->string (bytevector->list (cadr o))))
				(<- w (open 3 (cadr d) (inner "new")))
				(<- n (put (cadr w) 0 (inner "made")))
				(<- c (close (cadr w)))
				(tell "one/new")))))
