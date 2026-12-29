# The raw program (Y1.1) of a checked one (docs/spec/yair/core.yamd), as text: without ghosts, `pre`, formulas and the names of
# theorems. `have` goes, and `assume` too: without it a run that had UB there has none. Untrusted: what is compiled is the
# text that this writes. A form that is not one of those below, to the last operand, is refused
# Usage: ya-elab -I . cmd/yair-erase.scm TEXT OUT

(import (owl toplevel) (ya sys))

(define (refuse why what) (error (string-append "yair-erase: " why ":") what))

# -- The text. A name is a symbol, a numeral a number and a formula a string; ya-lisp's own reader has more kinds of each

(define blanks '(#\space #\tab #\newline #\return))
(define (within c from to) (and (<= from c) (<= c to)))
(define (digit? c) (within c #\0 #\9))
(define (hex? c) (or (digit? c) (within c #\a #\f) (within c #\A #\F)))
(define (letter? c) (or (within c #\a #\z) (within c #\A #\Z) (eq? c #\_)))
(define (inner? c) (or (letter? c) (digit? c) (memq c (string->list "*+->?"))))
(define (atom l)
	(let ((s (list->string l)))
		(cond
			((and (letter? (car l)) (every inner? l)) (string->symbol s))
			((every digit? l) (string->number s 10))
			((and (> (length l) 2) (eq? (car l) #\#) (eq? (cadr l) #\x) (every hex? (cddr l))) (string->number (list->string (cddr l)) 16))
			(else (refuse "not a name or a number" s)))))
# (until END? L OUT): what is before the first octet of the kind END?, and the rest
(define (until end? l out)
	(if (or (null? l) (end? (car l))) (values (reverse out) l) (until end? (cdr l) (cons (car l) out))))
(define (atom-end? c) (or (memq c blanks) (memq c '(#\( #\) #\#))))
# the datums up to the `)` of a list that is open, or to the end of the text, and what is behind them
(define (datums l open? out)
	(cond
		((null? l) (if open? (refuse "a list without its end, after" (reverse out)) (values (reverse out) '())))
		((memq (car l) blanks) (datums (cdr l) open? out))
		((eq? (car l) #\() (lets ((d r (datums (cdr l) #true '()))) (datums r open? (cons d out))))
		((eq? (car l) #\)) (if open? (values (reverse out) (cdr l)) (refuse "a `)` without its list, after" (reverse out))))
		((and (eq? (car l) #\#) (or (null? (cdr l)) (memq (cadr l) '(#\space #\newline #\return))))
			(lets ((_ r (until (λ (c) (memq c '(#\newline #\return))) l '()))) (datums r open? out)))
		((and (eq? (car l) #\#) (eq? (cadr l) #\"))
			(lets ((f r (until (λ (c) (eq? c #\")) (cddr l) '())))
				(if (null? r) (refuse "a formula without its end" (list->string f)) (datums (cdr r) open? (cons (list->string f) out)))))
		(else (lets ((a r (until atom-end? (cdr l) (list (car l))))) (datums r open? (cons (atom a) out))))))

# -- The forms

(define (list-of? ok?) (λ (d) (and (list? d) (every ok? d))))
(define (type? d)
	(or (eq? d 'any)
		(and (pair? d) (list? d)
			(case (car d)
				((bv) (and (= (length d) 2) (number? (cadr d))))
				((code) (every type? (cdr d)))
				(else #false)))))
(define (parameter? d) (and (list? d) (= (length d) 2) (symbol? (car d)) (type? (cadr d))))
(define ghost? (λ (d) (and (list? d) (= (length d) 2) (every symbol? d))))
(define (is? kind d)
	(case kind
		((name thm) (symbol? d))
		((number) (number? d))
		((formula) (string? d))
		((type) (and (type? d) (pair? d) (eq? (car d) 'code)))
		((names ghosts) ((list-of? symbol?) d))
		((parameters) ((list-of? parameter?) d))
		((items) (list? d))))
(define (shape? kinds l)
	(cond
		((null? kinds) (null? l))
		((not (pair? l)) #false)
		((pair? (car kinds)) (and (shape? (car kinds) (car l)) (shape? (cdr kinds) (cdr l))))
		(else (and (is? (car kinds) (car l)) (shape? (cdr kinds) (cdr l))))))

# what is behind the word of each form, with a list where it has one of fixed parts. A `thm` and `ghosts` are not in the raw text
(define ops
	'(
		(const number number) (addr name)
		(int_add name name) (int_sub name name) (int_eq name name) (int_ltu name name)
		(int_zext number name) (int_trunc number name) (int_shl number name) (int_lshr number name)
		(int_mul name name) (int_divu name name thm) (int_remu name name thm)
		(int_and name name) (int_or name name) (int_xor name name) (int_shlBy name name) (int_lshrBy name name) (int_ashrBy name name)
		(int_ashr number name) (int_lts name name) (int_sext number name) (int_divs name name thm) (int_rems name name thm)
		(mem_raw_load name number name thm) (mem_raw_store name number name name thm) (mem_raw_forget name name thm)
		(code_ptr_word name) (code_ptr_code type name thm)
		(linux_amd64_read name name name thm) (linux_amd64_write name name name thm) (linux_amd64_mmap name)
		(linux_amd64_ask number name name name name thm)
		(linux_amd64_list name name name thm)
		(to-any name) (cast type name thm) (any-get-kind name) (any-eq name name thm)
		(any-num-slots name thm) (any-num-octets name thm) (any-read-slot name name thm) (any-write-slot name name name thm)
		(any-read-octets number name name thm) (any-write-octets number name name name thm) (ref_empty) (ref_kind)))
(define ends
	'(
		(jump name names ghosts thm) (jump-indirect name names thm) (linux_amd64_exit name)
		(ref_new name name (name names ghosts thm) (name names ghosts thm))
		(ref_newOpaque name name (name names ghosts thm) (name names ghosts thm))))
(define (kept kinds l)
	(cond
		((null? kinds) '())
		((memq (car kinds) '(thm ghosts)) (kept (cdr kinds) (cdr l)))
		(else (cons (if (pair? (car kinds)) (kept (car kinds) (car l)) (car l)) (kept (cdr kinds) (cdr l))))))
(define (raw table f)
	(let ((kinds (and (pair? f) (assq (car f) table))))
		(if (and kinds (shape? (cdr kinds) (cdr f))) (cons (car f) (kept (cdr kinds) (cdr f)))
			(refuse "not a form that may stand here, or not its operands" f))))
(define (form? word kinds f) (and (pair? f) (eq? (car f) word) (shape? kinds (cdr f))))
(define (items l)
	(cond
		((null? l) (refuse "a body without its end" l))
		((or (form? 'have '(formula thm) (car l)) (form? 'assume '(formula) (car l))) (items (cdr l)))
		((form? 'let '(name items) (car l)) (cons (list 'let (cadr (car l)) (raw ops (caddr (car l)))) (items (cdr l))))
		((pair? (cdr l)) (cons (raw ops (car l)) (items (cdr l))))
		((form? 'branch '(name items items) (car l))
			(list (list 'branch (cadr (car l)) (items (caddr (car l))) (items (cadddr (car l))))))
		(else (list (raw ends (car l))))))
(define (block f)
	(if
		(and (> (length f) 5) (shape? '(name parameters) (take (cdr f) 2)) (form? 'pre '(formula) (list-ref f 4))
			(pair? (list-ref f 3)) (eq? (car (list-ref f 3)) 'ghost) ((list-of? ghost?) (cdr (list-ref f 3))))
		(append (take f 3) (items (drop f 5)))
		(refuse "not (block NAME PARAMETERS (ghost ...) (pre FORMULA) ITEM ...)" f)))
(define (form f)
	(cond ((form? 'dialect '(name) f) f) ((and (pair? f) (eq? (car f) 'block)) (block f)) (else (refuse "not a dialect or a block" f))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (forms _ (datums (string->list (read-file-string fs (car args))) #false '())))
		(write-file-string fs (cadr args) (foldr (λ (f r) (string-append (list->string (render (form f) '())) "\n" r)) "" forms))
		0))
