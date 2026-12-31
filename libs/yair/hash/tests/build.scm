# The YAIR text IN for the ways to run it
# Usage: build.scm records IN OUT   records for backend/baseline
#        build.scm model IN OUT SCRIPT    the output of 1 run of IN by the machine of model/yair/object, where a step whose obligation is
#                                   false is an error
#        build.scm memory IN OUT SCRIPT   such a run for each ref_new that has no memory, all of which have to exit with 3; OUT gets their number
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend yair text program) yr-program)
	(only (frontend sx baseline run) yo-run) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip)
	(only (backend baseline tests records) object-records-of) (only (backend baseline tests seal) read-with-seals))

(define (nats l) (foldr (λ (c l) (list 'Cons (number->nat c) l)) 'Nil l))
(define (made what x) (if (eq? x 'None) (error "build: refused by" what) (cadr x)))
(define (program text)
	(let ((p (yr-program (made "the reader" (rd-text (nats (string->bytes text)))))))
		(if (eq? (car p) 'yIs) (cadr p) (error "build: no program" (car p)))))
# the machine counts the octets of a span from the first one of its object on
(define (from-the-first t)
	(cond
		((not (pair? t)) t)
		((eq? (car t) 'any-octets-start) '(const 64 0))
		((eq? (car t) 'span-read-octets) (cons 'any-read-octets (cdr t)))
		((eq? (car t) 'span-write-octets) (cons 'any-write-octets (cdr t)))
		(else (cons (from-the-first (car t)) (from-the-first (cdr t))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (what (string->symbol (car args))) (in (cadr args)) (out (caddr args))
			(text (read-file-string fs in)))
		(define (text-of-the-model)
			(foldr (λ (d r) (string-append (str (from-the-first (strip d))) "\n" r)) "" (read-datums in (string->bytes text))))
		(define (run room) (yo-run (program (text-of-the-model)) (bytevector->list (read-file fs (cadddr args))) 100000 room 0))
		(case what
			((records) (write-file fs out (object-records-of (read-with-seals in text))))
			((model)
				(let ((r (run (expt 2 32))))
					(if (not (= (car r) 0)) (error "build: the exit" (car r)))
					(write-file fs out (cadr r))))
			((memory)
				(let loop ((room 0))
					(case (car (run room))
						((3) (loop (+ room 1)))
						((0) (write-file fs out (string->bytes (str room "\n"))))
						(else (error "build: another exit without the object" (+ room 1))))))
			(else (error "build: no such way" what)))
		0))
