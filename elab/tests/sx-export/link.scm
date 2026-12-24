# Writes the ELF of `ma_elfHalts` (example/link/elf.mm0) to FILE
# Usage: ya-elab -I . THIS FILE
(import (owl toplevel) (ya sys) (only (bootstrap sx lang sx) nat->number) (only (backend object lower) ol-program)
	(only (backend amd64-baseline image) bl-image) (only (example link source) prog))
# a class of constructors `sx_C` as SX data
(define (data t)
	(let ((c (string->symbol (list->string (cdddr (string->list (symbol->string (car t))))))))
		(if (null? (cdr t)) c (cons c (map data (cdr t))))))
(define (octets l) (if (eq? l 'Nil) '() (cons (nat->number (cadr l)) (octets (caddr l)))))
(define (main sys)
	(write-file (sys-fs sys) (cadr (command-line sys)) (octets (cadr (bl-image (cadr (ol-program (data prog)))))))
	0)
