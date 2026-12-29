# The YAIR text IN for the ways to run it. No backend has `any-num-octets` yet, so all but `model` get a text in which each object has its count
# of octets in 8 more in front of them. That is for tests: it is not checked that a count + 8 is a word, and `(ref_empty)` has no count
# Usage: build.scm text IN OUT      that text, for cmd/yc.scm
#        build.scm records IN OUT   records for backend/baseline
#        build.scm wasm IN OUT      a module for WASIp1, with 1 GiB for objects
#        build.scm model IN OUT SCRIPT    the output of 1 run of IN by the machine of model/yair/object, where a step whose obligation is
#                                   false is an error
#        build.scm memory IN OUT SCRIPT   such a run for each ref_new that has no memory, all of which have to exit with 3; OUT gets their number
(import (owl toplevel) (owl ff) (ya sys) (bootstrap sx lang sx) (only (frontend sx source eval) from-list) (only (frontend sx text read) rd-text)
	(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program) (only (frontend sx baseline run) yo-run)
	(only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip) (only (backend object lower) ol-program-in)
	(only (backend wasm image) bw-image) (only (backend baseline tests records) object-records-of))

# -- The counts

(define (new-name s k) (string->symbol (str s "-" k)))
# ITEMS, K names were made before them
(define (counted items k)
	(if (null? items) '()
		(lets ((i (car items)) (let? (eq? (car i) 'let)) (op (if let? (caddr i) i)) (c (new-name "count" k)) (p (new-name "at" k)))
			(define (shifted at) (list (list 'let c '(const 64 8)) (list 'let p (list 'int_add at c))))
			(define (go new) (append new (counted (cdr items) (+ k 1))))
			(define (item op) (if let? (list 'let (cadr i) op) op))
			(case (car op)
				((any-num-octets) (go (list (list 'let c '(const 64 0)) (item (list 'any-read-octets 64 (cadr op) c)))))
				((any-read-octets) (go (append (shifted (cadddr op)) (list (item (list (car op) (cadr op) (caddr op) p))))))
				((any-write-octets) (go (append (shifted (cadddr op)) (list (list (car op) (cadr op) (caddr op) p (list-ref op 4))))))
				((branch) (list (list 'branch (cadr op) (counted (caddr op) (+ k 1)) (counted (cadddr op) (+ k 1)))))
				((ref_new)
					(let ((ok (cadddr op)))
						(append (shifted (caddr op))
							(list (list 'ref_new (cadr op) p (list (new-name "counted" (car ok)) (cons (caddr op) (cadr ok))) (list-ref op 4))))))
				(else (cons i (counted (cdr items) k)))))))
(define (targets items)
	(foldr
		(λ (i r)
			(case (car i)
				((branch) (append (targets (caddr i)) (append (targets (cadddr i)) r)))
				((ref_new) (cons (car (cadddr i)) r))
				(else r)))
		'() items))
(define (counted-program ds)
	(lets ((blocks (filter (λ (d) (eq? (car d) 'block)) ds)) (others (filter (λ (d) (not (eq? (car d) 'block))) ds))
			(named (foldr (λ (b r) (append (targets (cdddr b)) r)) '() blocks)))
		(append others
			(append (map (λ (b) (cons 'block (cons (cadr b) (cons (caddr b) (counted (cdddr b) 0))))) blocks)
				(map
					(λ (b)
						(let ((ps (caddr b)))
							(list 'block (new-name "counted" (cadr b)) (cons (car ps) (cons '(count (bv 64)) (cdr ps)))
								'(let zero (const 64 0)) (list 'any-write-octets 64 (car (car ps)) 'zero 'count)
								(list 'jump (cadr b) (map car ps)))))
					(filter (λ (b) (memq (cadr b) named)) blocks))))))

# -- The rest

(define (nats l) (foldr (λ (c l) (list 'Cons (number->nat c) l)) 'Nil l))
(define (made what x) (if (eq? x 'None) (error "build: refused by" what) (cadr x)))
(define (program text)
	(let ((p (yr-program (made "the reader" (rd-text (nats (string->bytes text)))))))
		(if (eq? (car p) 'yIs) (cadr p) (error "build: no program" (car p)))))
(define (checked p) (let ((c (yk-program p))) (if (eq? c 'ykOk) p (error "build: a type" c))))
(define (wasip1 t)
	(cond ((pair? t) (cons (wasip1 (car t)) (wasip1 (cdr t)))) ((eq? t 'bRead) 'bFdRead) ((eq? t 'bWrite) 'bFdWrite) (else t)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (what (string->symbol (car args))) (in (cadr args)) (out (caddr args))
			(text (read-file-string fs in)))
		(define (counted-text)
			(foldr (λ (d r) (string-append (str d) "\n" r)) "" (counted-program (map strip (read-datums in (string->bytes text))))))
		(define (run room) (yo-run (program text) (bytevector->list (read-file fs (cadddr args))) 100000 room 0))
		(case what
			((text) (write-file fs out (string->bytes (counted-text))))
			((records) (write-file fs out (object-records-of (checked (program (counted-text))))))
			((wasm)
				(let ((low (made "the lowering of objects" (ol-program-in (number->nat #x40000000) (wasip1 (checked (program (counted-text))))))))
					(write-file fs out (map nat->number (from-list (made "the backend" (bw-image low)))))))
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
