# Modules without their data section, in place: model/wasm/wasm32 has none, and no module of the compiler needs it to be valid
# Usage: ya-elab -I . without-data.scm FILE ...
(import (owl toplevel) (ya sys))

# the unsigned number at the start of L, what follows it
(define (unsigned l)
	(let loop ((l l) (shift 0) (n 0))
		(let ((n (+ n (* (modulo (car l) 128) (expt 2 shift)))))
			(if (< (car l) 128) (values n (cdr l)) (loop (cdr l) (+ shift 7) n)))))
# the sections L but 11
(define (kept l)
	(if (null? l) '()
		(lets ((n rest (unsigned (cdr l))) (size (+ n (- (length l) (length rest)))) (more (kept (list-tail l size))))
			(if (= (car l) 11) more (append (take l size) more)))))

(define (main sys)
	(for-each
		(λ (f)
			(let ((l (bytevector->list (read-file (sys-fs sys) f))))
				(write-file (sys-fs sys) f (append (take l 8) (kept (list-tail l 8))))))
		(cdr (command-line sys)))
	0)
