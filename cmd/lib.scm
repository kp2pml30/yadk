# Libs, as link/bundle.scm has them. Untrusted: what a lib proves is for mm0-c to say, cmd/lib-check.sh
# Usage: ya-elab -I . cmd/lib.scm pack MMB MM0 YAIR LIB
#        ya-elab -I . cmd/lib.scm part mm0|yair LIB OUT

(import (owl toplevel) (ya sys) (link bundle))

(define tags '(("mm0" . "MM0 ") ("yair" . "YAIR")))

(define (main sys)
	(let ((fs (sys-fs sys)) (args (cdr (command-line sys))))
		(define (refuse . words) (write-stderr sys (string-append (foldr string-append "" words) "\n")) 1)
		(define (save out x name)
			(cond
				((string? x) (refuse name ": " x))
				((write-file-atomic fs out x) 0)
				(else (refuse out ": can't be written"))))
		(define (with paths k)
			(let ((files (map (λ (p) (read-file-chunks fs p)) paths)))
				(let loop ((ps paths) (xs files))
					(cond ((null? ps) (apply k files)) ((car xs) (loop (cdr ps) (cdr xs))) (else (refuse (car ps) ": can't be read"))))))
		(cond
			((and (= (length args) 5) (equal? (car args) "pack"))
				(with (list (list-ref args 1) (list-ref args 2) (list-ref args 3))
					(λ (mmb mm0 yair) (save (list-ref args 4) (bundle-pack mmb (list (cons "MM0 " mm0) (cons "YAIR" yair))) (cadr args)))))
			((and (= (length args) 4) (equal? (car args) "part") (assoc (cadr args) tags))
				=> (λ (tag) (with (list (caddr args)) (λ (lib) (save (cadddr args) (bundle-part lib (cdr tag)) (caddr args))))))
			(else (refuse "usage: pack MMB MM0 YAIR LIB | part mm0|yair LIB OUT")))))
