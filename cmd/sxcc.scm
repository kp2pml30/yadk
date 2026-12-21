# The SX compiler as a command (cmd/sxcc.sh), untrusted: (sxcc sys PROGRAM F) with arguments OUT K [YAIR] writes the ELF
# that exits 0 if F, a function of PROGRAM without parameters, gives 'True, 1 if 'False, and faults when its tables of 2^K
# cells are full. YAIR gets the backend's input as cmd/yair.scm reads it, for cmd/yaircc.sh
# Exit 0 written; 1 not written, the reason on stderr; 2 bad usage

(define-library (cmd sxcc)
	(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx read) (bootstrap sx-compiler src sx compile))
	(export sxcc)
	(begin
		(define (octets l)
			(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
		(define (irl l) (if (eq? l 'nil) '() (cons (cadr l) (irl (caddr l)))))
		(define (idx i) (let loop ((i i) (n 0)) (if (eq? i 'cz) n (loop (cadr i) (+ n 1)))))
		(define (name prefix n) (string->symbol (string-append prefix (number->string n 10))))
		(define (position x l) (let loop ((l l) (i 0)) (if (eq? (cdr (car l)) x) i (loop (cdr l) (+ i 1)))))
		(define tables '(arena returns))

		(define (type t)
			(case (car t)
				((tWord) (list 'bv (cdr (assq (cadr t) '((w1 . 1) (w8 . 8) (w64 . 64))))))
				((tCode) (cons 'code (reverse (map type (irl (cadr t))))))
				(else (error "sxcc: a type of no parameter" t))))

		# the module of blocks L and data D as text forms
		(define (yair-forms l d)
			(define blocks (irl l))
			(define numbers (zip (λ (b i) (cons (cadr b) (name "b" i))) blocks (iota 0 1 (length blocks))))
			(define (block-name v) (cdr (assoc v numbers)))
			(define (items t n)
				(define (at i) (name "v" (- n 1 (idx i))))
				(define args (if (memq (car t) '(op eff)) (map at (irl (caddr t))) '()))
				(case (car t)
					((op)
						(let ((f (cadr t)))
							(cons
								(list 'let (name "v" n)
									(cond
										((symbol? f) (cons (cdr (assq f '((fEq64 . int_eq) (fAdd64 . int_add) (fSub64 . int_sub) (fLtU64 . int_ltu)))) args))
										((eq? (car f) 'fConst1) (list 'const 1 (nat->number (cadr f))))
										((eq? (car f) 'fConst64) (list 'const 64 (nat->number (cadr f))))
										((eq? (car f) 'fAddr) (list 'addr (block-name (cadr f))))
										((eq? (car f) 'fTable) (list 'handle (list-ref tables (idx (cadr f)))))
										((eq? (car f) 'fGet) (cons 'table-get args))
										(else (error "sxcc: an operation not of the lowering" f))))
								(items (cadddr t) (+ n 1)))))
					((eff) (cons (cons 'table-set args) (items (cadddr t) n)))
					((br) (list (list 'branch (at (cadr t)) (items (caddr t) n) (items (cadddr t) n))))
					((jmp) (list (list 'jump-indirect (at (cadr t)) (map at (irl (caddr t))))))
					(else (list (list 'exit (at (cadr t)))))))
			(define (value v) (if (eq? (car v) 'wordV) (nat->number (cadr v)) (block-name (cadr v))))
			(let ((old (cadr d)))
				(append
					(list '(dialect int) (list 'cells-log2 (nat->number (cadr old))))
					(zip
						(λ (t x)
							(lets ((vs (map value (irl (cadddr t)))) (fill (last vs #false)))
								(let loop ((init (reverse vs)))
									(if (and (pair? init) (eqv? (car init) fill)) (loop (cdr init))
										(list 'table x 64 (type (caddr t)) (cons 'init (reverse init)) (list 'fill fill))))))
						(irl (cadddr old)) tables)
					(list (cons 'entry (reverse (map value (irl (caddr old))))))
					(map
						(λ (b)
							(lets ((ts (reverse (map type (irl (caddr b))))) (n (length ts)) (x (block-name (cadr b))))
								(append
									(list 'block x (list 'value (list 'vCode (list 'CCons (list 'C32 (position x numbers)) 'CNil)))
										(zip (λ (t i) (list (name "v" i) t)) ts (iota 0 1 n)))
									(items (cadddr b) n))))
						blocks))))

		(define (sxcc sys program f)
			(define (fail code msg) (write-stderr sys (string-append "sxcc: " msg "\n")) code)
			(let* ((args (cdr (command-line sys))) (k (and (>= (length args) 2) (string->number (cadr args) 10))))
				(if (not (and (memv (length args) '(2 3)) (integer? k) (<= 0 k) (< k 20)))
					(fail 2 "arguments OUT K [YAIR], K below 20")
					(lets ((p (sx-prog program f)) (r (sxc-compile p (number->nat k))))
						(cond
							((equal? r '(refused tooSmall)) (fail 1 "the constants or the return points need more than 2^K cells"))
							((equal? r '(refused tooWide)) (fail 1 "a block needs more than 64 values at once"))
							((eq? r 'tooLarge) (fail 1 "the image does not fit below 2^31"))
							((not (write-file (sys-fs sys) (car args) (octets (cadr r)))) (fail 1 (string-append "cannot write " (car args))))
							((null? (cddr args)) 0)
							((write-file-string (sys-fs sys) (caddr args)
									(let ((low (sxc-lower p (number->nat k))))
										(foldr string-append "" (map (λ (x) (string-append (str x) "\n")) (yair-forms (cadr low) (caddr low))))))
								0)
							(else (fail 1 (string-append "cannot write " (caddr args)))))))))))
