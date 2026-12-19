# ya-elab -I work -I ya-elab ya-elab/tests/sx-cc-export/rec.scm [--write]: the export units of the SX compiler
# with recursion (work/SX/cc/export/rec) against the .mm0 the export prints, or written
(import (owl toplevel) (ya sys)
	(SX export mm0)
	(only (SX lisp nat) sx-nat)
	(only (SX cc base) sx-cc-base)
	(only (SX cc yair) sx-cc-yair)
	(only (SX cc x86) sx-cc-x86)
	(only (SX cc wr) sx-cc-wr)
	(only (SX cc bk emit) sx-cc-bk-emit)
	(only (SX cc bk layout) sx-cc-bk-layout)
	(only (SX cc bk image) sx-cc-bk-image))

(define yair-c (list (cons sx-cc-yair "c_")))

# (PATH EXPORT ...), an EXPORT the arguments of sx-export, dep-first
(define units
	(list
		(list "work/SX/cc/export/rec/nat.mm0" (list sx-nat "" '() 'best))
		(list "work/SX/cc/export/rec/base.mm0" (list sx-cc-base "" '() 'best))
		(list "work/SX/cc/export/rec/yair.mm0" (list sx-cc-yair "c_" '() 'best))
		(list "work/SX/cc/export/rec/x86.mm0" (list sx-cc-x86 "" '() 'best))
		(list "work/SX/cc/export/rec/wr.mm0" (list sx-cc-wr "" '() 'best))
		(list "work/SX/cc/export/rec/bk/emit.mm0" (list sx-cc-bk-emit "" '() 'best))
		(list "work/SX/cc/export/rec/bk/layout.mm0" (list sx-cc-bk-layout "" yair-c 'best))
		(list "work/SX/cc/export/rec/bk/image.mm0" (list sx-cc-bk-image "" yair-c 'best))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-cc-export rec mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
