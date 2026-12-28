# Started without stdin, stdout and stderr, for ../files.sh: a file that is opened then is none of them, so what goes to stdout isn't in it
(define main
	(do (<- a (open 1 0 (inner "kept"))) (<- _ (put 1 0 (inner "lost"))) (<- _ (put (cadr a) 0 (inner "mine"))) (close (cadr a))))
