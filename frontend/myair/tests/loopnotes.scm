# Usage: loopnotes.scm LOOP FILE ... (M-YAIR sources in expansion order)
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums)
	(only (frontend myair expand) expand-program notes-of blocks-of block-name block-params)
	(only (frontend myair loop) loop-note))

(define (main sys)
	(define (read f) (read-datums f (string->bytes (read-file-string (sys-fs sys) f))))
	(lets ((args (cdr (command-line sys))) (out (expand-program (foldr (λ (f r) (append (read f) r)) '() (cdr args))))
			(note (loop-note (string->symbol (car args)) (notes-of out) (map (λ (b) (cons (block-name b) (block-params b))) (blocks-of out)))))
		(if (write-stdout sys (str "# Written by frontend/myair/tests/loopnotes.scm\n(define-library (frontend lisp reader proof loopnotes)\n"
			"\t(import (owl toplevel))\n\t(export loop-intent)\n\t(begin\n\t\t(define loop-intent '" note ")))\n")) 0 1)))
