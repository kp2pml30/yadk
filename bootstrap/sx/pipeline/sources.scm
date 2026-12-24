# ya-elab -I . bootstrap/sx/pipeline/sources.scm [--write]: the source of each compiler's `main` against what its passes say, or
# written. The .mm0 of its exports come after it
(import (owl toplevel) (ya sys) (bootstrap sx pipeline write) (only (bootstrap sx-compiler passes) sx-verified)
	(only (bootstrap yair-compiler passes) yair-compiler))

(define sources
	(list (list "bootstrap/sx-compiler/src/sx/verified.scm" "bootstrap/sx-compiler/passes.scm" sx-verified)
		(list "bootstrap/yair-compiler/main.scm" "bootstrap/yair-compiler/passes.scm" yair-compiler)))

(define (main sys)
	(lets ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys))
			(differs? (λ (x)
				(let ((text (compiler-source (caddr x) (cadr x) "bootstrap/sx/pipeline/sources.scm --write")))
					(cond
						((equal? text (read-file-string fs (car x))) #false)
						(write? (write-file-string fs (car x) text) #false)
						(else (write-stderr sys (string-append (car x) ": differs from " (cadr x) "\n")) #true)))))
			(bad (length (filter differs? sources))))
		(write-stdout sys (string-append "compiler sources: " (number->string bad 10) " differ\n"))
		(if (= bad 0) 0 1)))
