# ya-elab -I work -I ya-elab ya-elab/tests/sx-bridge/mm0.scm [--write]: the .mm0 of the bridge's generated units
# against their items, or written
(import (owl toplevel) (ya sys)
	(mm0 error) (mm0 lex) (mm0 env) (mm0 load) (mm0 print)
	(SX export mm0)
	(only (SX bridge nat prog) sx-cc-base-nat sx-bk-lohi)
	(only (SX bridge nat eqs) sxn-cases))

(define (lines s)
	(let loop ((cs (string->list s)) (line '()) (out '()))
		(cond
			((null? cs) (reverse (if (null? line) out (cons (list->string (reverse line)) out))))
			((eqv? (car cs) 10) (loop (cdr cs) '() (cons (list->string (reverse line)) out)))
			(else (loop (cdr cs) (cons (car cs) line) out)))))
(define (import-line? l) (and (> (string-length l) 7) (equal? (substring l 0 7) "import ")))
(define (say sys . parts) (write-stderr sys (string-append (string-concatenate parts) "\n")))

# the imports of PATH, then the public statements of the items GENS make (each (λ (env) item)), all in the imports' env
(define (items-mm0 sys path gens)
	(let ((text (read-file-string (sys-fs sys) path)))
		(if (not text)
			(begin (say sys path ": cannot read") #f)
			(lets ((head (string-concatenate (map (λ (l) (string-append l "\n")) (filter import-line? (lines text)))))
					(r cache atoms (load-bytes (sys-fs sys) empty-cache empty-atoms path (list->bytevector (string->bytes head)))))
				(if (mm0-error? r)
					(begin (say sys path ": " (format-error r)) #f)
					(let ((env0 (car r)))
						(let add ((is (map (λ (g) (g env0)) gens)) (env env0) (out (list head)))
							(if (null? is)
								(string-concatenate (reverse out))
								(let* ((d (cadr (car is))) (env2 (env-add env d)))
									(if (fault? env2)
										(begin (say sys path ": " (fault-message env2)) #f)
										(add (cdr is) env2 (if (eq? (car (car is)) 'pub) (cons (print-decl env d) out) out))))))))))))

(define units
	(list
		(cons "work/SX/bridge/nat/base.mm0" (λ (sys p) (sx-export-mm0 sys p (list (list sx-cc-base-nat)))))
		(cons "work/SX/bridge/nat/case.mm0" (λ (sys p) (items-mm0 sys p sxn-cases)))
		(cons "work/SX/bridge/nat/lohi.mm0" (λ (sys p) (sx-export-mm0 sys p (list (list sx-bk-lohi)))))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-bridge mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text ((cdr (car us)) sys (car (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the items\n")) (loop (cdr us) (+ bad 1)))))))))
