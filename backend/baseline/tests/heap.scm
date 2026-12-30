# The collector of ../../../libs/yair/yart/heap_v01 in records of rank 1 or 2
(define-library (backend baseline tests heap)
	(import (owl toplevel) (ya sys) (only (bootstrap yair-compiler bottom) yc-lower) (only (backend baseline tests seal) read-with-seals) (backend baseline tests records))
	(export heap-records with-heap)
	(begin
		# the records of the collector with the text in PATH, whose 1st block is left out: it stands for the program
		(define (heap-records fs path)
			(let ((text (read-file-string fs path)))
				(if (not text) (error "heap: cannot read" path))
				(let ((p (yc-lower (read-with-seals path text))))
					(if (eq? p 'None) (error "heap: refused by the lowering" path))
					(lets ((all (split-records (list-tail (numbers (records-of (cadr p))) 8)))
							(blocks (filter (λ (r) (= (car r) 0)) all)))
						# the program finds these by their numbers
						(if (not (equal? (map caddr (take blocks 21)) (append '(0 2 4 5) (iota 5 1 22)))) (error "heap: heap-start, heap-make, heap-make-plain and heap-keep-0 to 16 have to be the blocks from 1 on of" path))
						(let loop ((rs (cdr all)))
							(if (= (car (car rs)) 0) rs (loop (cdr rs))))))))
		# the program L, octets, with the records HEAP behind its own
		(define (with-heap heap l)
			(lets ((h (numbers (take l 64))) (blocks (cadr h)))
				(define (moved r)
					(if (memv (car r) '(0 2 20)) (append (take r 4) (cons (+ (list-ref r 4) (- blocks 1)) (list-tail r 5))) r))
				(words (list 1 (+ blocks (length (filter (λ (r) (= (car r) 0)) heap))) (list-ref h 2) (list-ref h 3) blocks (list-ref h 5) 0 0)
					(append (list-tail l 64) (foldr words '() (map moved heap))))))))
