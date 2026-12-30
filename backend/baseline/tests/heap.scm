# The collector of ../../../libs/yair/yart/heap in records of rank 1 or 2
(define-library (backend baseline tests heap)
	(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list) (only (frontend sx text read) rd-text)
		(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program) (only (bootstrap yair-compiler bottom) yc-lower)
		(backend baseline tests records))
	(export heap-records with-heap)
	(begin
		(define (made what x) (if (eq? x 'None) (error "heap: refused by" what) (cadr x)))
		# the records of the collector with the text in PATH, whose 1st block is left out: it stands for the program
		(define (heap-records fs path)
			(let ((text (read-file-string fs path)))
				(if (not text) (error "heap: cannot read" path))
				(let ((p (yr-program (made "the reader" (rd-text (foldr (λ (c l) (list 'Cons (number->nat c) l)) 'Nil (string->bytes text)))))))
					(if (not (eq? (car p) 'yIs)) (error "heap: no program" p))
					(let ((c (yk-program (cadr p)))) (if (not (eq? c 'ykOk)) (error "heap: a type" c)))
					(lets ((all (split-records (list-tail (numbers (records-of (made "the lowering" (yc-lower (cadr p))))) 8)))
							(blocks (filter (λ (r) (= (car r) 0)) all)))
						# the program finds these by their numbers
						(if (not (equal? (map caddr (take blocks 20)) (append '(0 1 5) (iota 6 1 23)))) (error "heap: heap-start, heap-collect and heap-keep-0 to 16 have to be the blocks from 1 on of" path))
						(let loop ((rs (cdr all)))
							(if (= (car (car rs)) 0) rs (loop (cdr rs))))))))
		# the program L, octets, with the records HEAP behind its own
		(define (with-heap heap l)
			(lets ((h (numbers (take l 64))) (blocks (cadr h)))
				(define (moved r)
					(if (memv (car r) '(0 2 20)) (append (take r 4) (cons (+ (list-ref r 4) (- blocks 1)) (list-tail r 5))) r))
				(words (list 1 (+ blocks (length (filter (λ (r) (= (car r) 0)) heap))) (list-ref h 2) (list-ref h 3) blocks (list-ref h 5) 0 0)
					(append (list-tail l 64) (foldr words '() (map moved heap))))))))
