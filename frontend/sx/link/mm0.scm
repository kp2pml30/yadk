# ya-elab -I . -I elab frontend/sx/link/mm0.scm [--write]: the .mm0 of each unit of links against what its generators print, or
# written
(import (owl toplevel) (ya sys) (only (bootstrap sx export mm0) items-mm0) (only (bootstrap sx export export) sx-export) (only (cmd sx cat) cat)
	(only (frontend sx link gen) sx-link) (only (frontend sx link pilot cat) link-cat)
	(only (frontend sx link pilot nat) link-nat) (only (frontend sx link pilot read) link-read)
	(only (frontend sx link pilot stack) link-stack stack-deps)
	(only (bootstrap sx-compiler src sx verified) sx-top-verified)
	(only (bootstrap sx-compiler link gen) link-verified verified-main verified-link))

(define units
	(list (list "frontend/sx/link/pilot/cat.mm0" (sx-export link-cat "cat_" '()) (sx-link 'cat_prog link-cat "cat_" '() cat))
		(list "frontend/sx/link/pilot/nat.mm0" (sx-export link-nat "nat_" '()) (sx-link 'nat_prog link-nat "nat_"))
		(list "frontend/sx/link/pilot/read.mm0" (sx-export link-read "read_" '()) (sx-link 'read_prog link-read "read_"))
		(list "frontend/sx/link/pilot/stack.mm0" (sx-export link-stack "stack_" stack-deps) (sx-link 'stack_prog link-stack "stack_" stack-deps))
		# the units between these have no public statements
		(list "bootstrap/sx-compiler/link/base.mm0" verified-main (verified-link 'base))
		(list "bootstrap/sx-compiler/link/main.mm0" (verified-link sx-top-verified) (verified-link link-verified) (verified-link 'main))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-link mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (items-mm0 sys (car (car us)) (map (λ (g) (λ (env) (g env #f))) (cdr (car us))))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from its generators\n")) (loop (cdr us) (+ bad 1)))))))))
