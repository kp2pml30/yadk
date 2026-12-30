# The dialect wasip1 of M-YAIR, `wasip1_F` for the functions of the host and `wasm_grow` for memory, which the reader of YAIR in SX doesn't know. While that checks
# the types, a call is written with words that it knows, and is what it was again in the data. A call has up to 9 operands there, and 4 with `ask`, so
# those with more take several of them
(define-library (backend baseline tests host)
	(import (owl toplevel) (bootstrap sx lang sx) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip))
	(export wasip1-text wasip1-data)
	(begin
		# with the number of the import and how many operands it has
		(define calls
			'((wasip1_fd_read 0 4) (wasip1_fd_write 1 4) (wasip1_path_open 3 9) (wasip1_fd_close 4 1) (wasip1_fd_sync 5 1) (wasip1_fd_seek 6 4)
				(wasip1_fd_prestat_get 7 2) (wasip1_fd_prestat_dir_name 8 3) (wasip1_fd_fdstat_get 9 2) (wasip1_fd_filestat_get 10 2)
				(wasip1_fd_readdir 11 5) (wasip1_path_create_directory 12 3) (wasip1_path_remove_directory 13 3) (wasip1_path_unlink_file 14 3) (wasip1_path_rename 15 6)))
		(define linux '(linux_amd64 linux_amd64_read linux_amd64_write linux_amd64_mmap linux_amd64_ask linux_amd64_list linux_amd64_exit))
		(define others '((wasm_grow . linux_amd64_mmap) (wasip1_proc_exit . linux_amd64_exit)))
		(define (ask name number l) (list 'let name (cons 'linux_amd64_ask (cons number (take (append l (list (car l) (car l) (car l))) 4)))))
		(define (part name i) (string->symbol (str name "+host" i)))
		# the items that XS are
		(define (known xs)
			(define (of x)
				(let ((call (and (pair? x) (eq? (car x) 'let) (pair? (caddr x)) (assq (car (caddr x)) calls))))
					(cond
						((memq x linux) (error "host: a call of Linux in a program for WASIp1:" x))
						((not (pair? x)) (list x))
						((equal? x '(dialect wasip1)) '((dialect linux_amd64)))
						((not call) (list (let ((o (assq (car x) others))) (if o (cons (cdr o) (cdr x)) (known x)))))
						(else
							# the first ones go 4 at a time, and the last one names what they are
							(let loop ((l (cdr (caddr x))) (i 1) (parts '()))
								(if (> (length l) 4)
									(cons (ask (part (cadr x) i) (+ 99 i) (take l 4)) (loop (list-tail l 4) (+ i 1) (cons (part (cadr x) i) parts)))
									(list (ask (cadr x) (cadr call) (append l parts)))))))))
			(foldr (λ (x r) (append (of x) r)) '() xs))
		# the TEXT of a program, named NAME, for that reader
		(define (wasip1-text name text) (bytes->string (foldr (λ (d r) (render d (cons #\newline r))) '() (known (map strip (read-datums name (string->bytes text)))))))

		(define (ask? t) (and (pair? t) (eq? (car t) 'oLet) (pair? (caddr t)) (eq? (car (caddr t)) 'oB) (pair? (cadr (caddr t))) (eq? (car (cadr (caddr t))) 'bAsk)))
		(define (nats l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
		# its blocks as data, with `(bHost NUMBER OPERANDS)`
		(define (wasip1-data t)
			(let walk ((t t) (front '()))
				(cond
					((ask? t)
						(lets ((f (cadr (caddr t))) (n (nat->number (cadr f))) (l (cddr f)) (rest (cadddr t)))
							(if (>= n 100) (walk rest (append front l))
								(let ((count (caddr (car (filter (λ (c) (= (cadr c) n)) calls)))))
									(list 'oLet (cadr t) (list 'oB (list 'bHost (cadr f) (nats (append front (take l (- count (length front))))))) (walk rest '()))))))
					((pair? t) (cons (walk (car t) '()) (walk (cdr t) '())))
					(else t))))))
