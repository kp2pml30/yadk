# The YAIR text IN as a module for WASIp1. Usage: wasm.scm IN OUT
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list) (only (frontend sx text read) rd-text)
	(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program)
	(only (bootstrap yair-compiler bottom) yc-lower) (only (backend wasm image) bw-image))

(define (nats l) (foldr (λ (c l) (list 'Cons (number->nat c) l)) 'Nil l))
(define (made what x) (if (eq? x 'None) (error "wasm: refused by" what) (cadr x)))
(define (wasip1 t)
	(cond ((pair? t) (cons (wasip1 (car t)) (wasip1 (cdr t)))) ((eq? t 'bRead) 'bFdRead) ((eq? t 'bWrite) 'bFdWrite) (else t)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys))
			(p (yr-program (made "the reader" (rd-text (nats (string->bytes (read-file-string fs (car args)))))))))
		(if (not (eq? (car p) 'yIs)) (error "wasm: no program" (car p)))
		(let ((c (yk-program (cadr p)))) (if (not (eq? c 'ykOk)) (error "wasm: a type" c)))
		(write-file fs (cadr args) (map nat->number (from-list (made "the backend" (bw-image (wasip1 (made "the lowering" (yc-lower (cadr p)))))))))
		0))
