# The programs `elves` of programs.scm, or those of the files, as modules of WASM: DIR/N.wasm, through ../lower/lower.scm, the
# lowering of objects and the backend
# Usage: lower-wasm.scm DIR [FILE ...]
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend lisp push text) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (backend object lower) ol-program-in) (only (backend wasm image) bw-image) (only (frontend lisp tests runtime) nats runtime)
	(only (frontend lisp tests programs) elves))

# the calls of WASIp1 for those of Linux
(define (wasip1 t)
	(cond
		((pair? t) (cons (wasip1 (car t)) (wasip1 (cdr t))))
		((eq? t 'bRead) 'bFdRead)
		((eq? t 'bWrite) 'bFdWrite)
		(else t)))

(define (main sys)
	(let* ((args (cdr (command-line sys))) (dir (car args)) (fs (sys-fs sys)))
		(define (made what x) (if (eq? x 'None) (error "lower-wasm: refused by" what) (cadr x)))
		(define run (wasip1 (runtime fs)))
		(define sources (if (null? (cdr args)) elves (map (λ (f) (read-file-string fs f)) (cdr args))))
		(for-each
			(λ (c)
				(let* ((blocks (made "the pushing" (lps-text (nats (string->bytes (cdr c)))))) (low (made "the pass" (lz-lower run blocks)))
						# 2 MiB of the 4 GiB are left for the module and the buffer of the runtime
						(m (made "the backend" (bw-image (made "the lowering of objects" (ol-program-in (number->nat #xFFE00000) low))))))
					(let loop ((l m) (out '()))
						(if (eq? l 'Nil) (write-file fs (str dir "/" (car c) ".wasm") (reverse out)) (loop (caddr l) (cons (nat->number (cadr l)) out))))))
			(zip cons (iota 0 1 (length sources)) sources))
		0))
