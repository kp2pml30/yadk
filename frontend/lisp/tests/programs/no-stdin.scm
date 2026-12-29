# What 1 `get` on stdin and 1 `open` give, for ../files.sh, which closes stdin
(define (show r)
	(if (eq? (car r) 'Ok) "Ok"
		(let ((x (car (cdr r)))) (cond ((eq? x 'kind) "kind") ((eq? x 'io) "io") ((eq? x 'none) "none") (else "other")))))
(define main
	(do (<- a (get 0 10)) (print "get: " (show a)) (<- b (open 0 0 (inner "nothing"))) (print "open: " (show b)) (exit 7)))
