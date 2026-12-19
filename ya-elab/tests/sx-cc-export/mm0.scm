# ya-elab -I work -I ya-elab ya-elab/tests/sx-cc-export/mm0.scm [--write]: each export unit of the SX compiler
# (work/SX/cc/export) against the .mm0 the export prints, or written
(import (owl toplevel) (ya sys)
	(SX export mm0)
	(only (SX cc export slice) sx-cc-slice)
	(only (SX lisp nat) sx-nat)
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
	(only (SX cc fe walk) sx-fe-walk))

(define yair-c (list (cons sx-cc-yair "c_")))
(define fe-c (list (cons sx-cc-yair "c_") (cons sx-fe-wasm "c_") (cons sx-fe-tmpl "c_") (cons sx-fe-front "c_")))

# (PATH EXPORT ...), an EXPORT the arguments of sx-export, dep-first
(define units
	(list
		(list "work/SX/cc/export/nat.mm0" (sx-cc-slice sx-nat))
		(list "work/SX/cc/export/base.mm0" (sx-cc-slice sx-cc-base))
		(list "work/SX/cc/export/yair.mm0" (sx-cc-slice sx-cc-yair "c_"))
		(list "work/SX/cc/export/x86.mm0" (sx-cc-slice sx-cc-x86))
		(list "work/SX/cc/export/wr.mm0" (sx-cc-slice sx-cc-wr))
		(list "work/SX/cc/export/bk/emit.mm0" (sx-cc-slice sx-cc-bk-emit))
		(list "work/SX/cc/export/bk/layout.mm0" (sx-cc-slice sx-cc-bk-layout "" yair-c))
		(list "work/SX/cc/export/bk/image.mm0" (sx-cc-slice sx-cc-bk-image "" yair-c))
		(list "work/SX/cc/export/fe/wasm.mm0" (sx-cc-slice sx-fe-wasm "c_"))
		(list "work/SX/cc/export/fe/tmpl.mm0" (sx-cc-slice sx-fe-tmpl "c_" fe-c))
		(list "work/SX/cc/export/fe/front.mm0" (sx-cc-slice sx-fe-front "c_" (list (cons sx-cc-yair "c_") (cons sx-fe-wasm "c_") (cons sx-fe-tmpl "c_"))))
		(list "work/SX/cc/export/fe/walk.mm0" (sx-cc-slice sx-fe-walk "c_" fe-c '(code-size r34-iter)))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-cc-export mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
