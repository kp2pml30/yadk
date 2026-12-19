# ya-elab -I work -I ya-elab work/SX/cmd/mm0.scm [--write]: the .mm0 of each export unit of the
# commands against the one the export prints, or written
(import (owl toplevel) (ya sys)
	(SX export mm0)
	(only (SX lisp nat) sx-nat)
	(only (SX lisp sqrt) sx-sqrt)
	(only (SX cc base) sx-cc-base)
	(only (SX cc yair) sx-cc-yair)
	(only (SX cc x86) sx-cc-x86)
	(only (SX cc wr) sx-cc-wr)
	(only (SX cc bk emit) sx-cc-bk-emit)
	(only (SX cc bk layout) sx-cc-bk-layout)
	(only (SX cc bk image) sx-cc-bk-image)
	(only (SX cc fe wasm) sx-fe-wasm)
	(only (SX cc fe tmpl) sx-fe-tmpl)
	(only (SX cc fe front) sx-fe-front)
	(only (SX cc fe walk) sx-fe-walk)
	(only (SX cc top data) sx-top-data)
	(only (SX cc top compile) sx-top-compile))

# (PATH EXPORT ...), an EXPORT the arguments of sx-export
(define units
	(list
		(list "work/SX/cmd/pilot/nat.mm0" (list sx-nat))
		(list "work/SX/cmd/pilot/sqrt.mm0" (list sx-sqrt))
		(cons "work/SX/cmd/cc/top.mm0"
			(map (λ (p) (list p))
				(list sx-cc-base sx-cc-yair sx-cc-x86 sx-cc-wr sx-cc-bk-emit sx-cc-bk-layout sx-cc-bk-image
					sx-fe-wasm sx-fe-tmpl sx-fe-front sx-fe-walk sx-top-data sx-top-compile)))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx cmd mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
