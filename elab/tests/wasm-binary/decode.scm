# model/wasm/wasm32/binary.mm0 as a program, to test it: `wasm-module` gives the text of the module that the octets are, for
# `wasm-tools parse`, or #false if they are none
# A reader follows the definition of its name: it takes octets, a list, and gives `(ITEM . THE REST)`, or #false

(define-library (wasm-binary decode)
	(import (owl toplevel))
	(export wasm-module)
	(begin
(define-syntax reads
	(syntax-rules ()
		((_ () body) body)
		((_ ((x p e) . more) body) (let ((r e)) (and r (let ((x (car r)) (p (cdr r))) (reads more body)))))))

(define (byte o) (and (pair? o) o))
(define (the b o) (and (pair? o) (= (car o) b) o))

# -- LEB128

(define (leb-last signed n b)
	(cond
		((>= b 128) #false)
		((not signed) (and (< b (expt 2 n)) b))
		((< b 64) (and (< b (expt 2 (- n 1))) b))
		(else (and (>= (+ b (expt 2 (- n 1))) 128) (- (+ (expt 2 n) b) 128)))))
(define (leb signed n o)
	(reads ((b q (byte o)))
		(let ((x (leb-last signed n b)))
			(cond
				(x (cons x q))
				((and (>= b 128) (> n 7)) (reads ((m p (leb signed (- n 7) q))) (cons (- (+ (* 128 m) b) 128) p)))
				(else #false)))))
(define (u32 o) (leb #false 32 o))

# -- Lists and sections

(define (times n item o)
	(if (= n 0)
		(cons '() o)
		(reads ((a q (item o)) (l p (times (- n 1) item q))) (cons (cons a l) p))))
(define (list-of item) (λ (o) (reads ((n q (u32 o))) (times n item q))))
(define (sized item)
	(λ (o) (reads ((n q (u32 o)) (x p (item q))) (and (= (+ n (length p)) (length q)) (cons x p)))))
(define (section n item o) (reads ((_ q (the n o))) ((sized item) q)))
(define (name o) ((list-of (λ (o) (reads ((x p (byte o))) (and (< x 128) (cons x p))))) o))
(define (valtype o)
	(reads ((b p (byte o))) (cond ((= b #x7f) (cons "i32" p)) ((= b #x7e) (cons "i64" p)) (else #false))))
(define (functype o)
	(reads ((_ q (the #x60 o)) (a r ((list-of valtype) q)) (b p ((list-of valtype) r))) (cons (cons a b) p)))

# -- Instructions, in the order of the numbers `w32_op`

(define (get-word b table) (let ((e (assv b table))) (and e (cdr e))))
(define relops '("eq" "ne" "lt_s" "lt_u" "gt_s" "gt_u" "le_s" "le_u" "ge_s" "ge_u"))
(define binops '("add" "sub" "mul" "div_s" "div_u" "rem_s" "rem_u" "and" "or" "xor" "shl" "shr_s" "shr_u" "rotl" "rotr"))
(define (plain b)
	(define (among from type ops)
		(and (<= from b) (< (- b from) (length ops)) (string-append type "." (list-ref ops (- b from)))))
	(or (get-word b '((#x00 . "unreachable") (#xa7 . "i32.wrap_i64") (#xad . "i64.extend_i32_u") (#x45 . "i32.eqz") (#x50 . "i64.eqz")))
		(among #x46 "i32" relops) (among #x51 "i64" relops) (among #x6a "i32" binops) (among #x7c "i64" binops)))
(define (indexed b x)
	(let ((w (get-word b '((#x20 . "local.get ") (#x21 . "local.set ") (#x10 . "call ") (#x12 . "return_call ")))))
		(cond (w (string-append w (number->string x 10))) ((and (= b #x40) (= x 0)) "memory.grow") (else #false))))
(define accesses
	'((#x28 . "i32.load") (#x29 . "i64.load") (#x31 . "i64.load8_u") (#x36 . "i32.store") (#x37 . "i64.store") (#x3c . "i64.store8")))
(define (instr o)
	(define (num x) (number->string x 10))
	(reads ((b q (byte o)))
		(cond
			((plain b) => (λ (i) (cons i q)))
			((= b #x41) (reads ((x p (leb #true 32 q))) (cons (string-append "i32.const " (num x)) p)))
			((= b #x42) (reads ((x p (leb #true 64 q))) (cons (string-append "i64.const " (num x)) p)))
			((= b #x13)
				(reads ((x r (u32 q)) (t p (u32 r))) (and (= t 0) (cons (string-append "return_call_indirect (type " (num x) ")") p))))
			((get-word b accesses) =>
				(λ (w)
					(reads ((a r (u32 q)) (x p (u32 r)))
						(and (< a 64) (cons (string-append w " offset=" (num x) " align=" (num (expt 2 a))) p)))))
			(else (reads ((x p (u32 q))) (let ((i (indexed b x))) (and i (cons i p))))))))
(define (code z o)
	(reads ((b q (byte o)))
		(cond
			((= b z) (cons '() q))
			((= b #x04)
				(reads ((_ r (the #x40 q)) (a s (code #x05 r)) (b t (code #x0b s)) (d p (code z t)))
					(cons (append '("if") a '("else") b '("end") d) p)))
			(else (reads ((a q (instr o)) (d p (code z q))) (cons (cons a d) p))))))
(define (expr o) (code #x0b o))

# -- The items of the sections

(define (import o)
	(reads ((m q (name o)) (n r (name q)) (_ s (the 0 r)) (j p (u32 s))) (cons (list m n j) p)))
(define (table o) (reads ((_ q (the #x70 o)) (_ r (the 0 q)) (n p (leb #false 64 r))) (cons n p)))
(define (mem o) (reads ((_ q (the 0 o)) (n p (leb #false 64 q))) (cons n p)))
(define (export o) (reads ((n q (name o)) (k r (byte q)) (j p (u32 r))) (and (< k 4) (cons (list n k j) p))))
(define (offset e)
	(let ((cs (and (= (length e) 1) (string->list (car e)))))
		(and cs (> (length cs) 10) (string=? (list->string (take cs 10)) "i32.const ") (car e))))
(define (elem o)
	(reads ((flag q (u32 o)) (e r (expr q)) (l p ((list-of u32) r))) (and (= flag 0) (offset e) (cons (cons (offset e) l) p))))
(define (repeat n s)
	(if (= n 0) "" (let ((h (repeat (quotient n 2) s))) (string-append h h (if (= (remainder n 2) 1) s "")))))
(define (locals o)
	(reads ((n q (u32 o)) (t p (valtype q))) (cons (string-append "(local" (repeat n (string-append " " t)) ")") p)))
(define (func o) (reads ((l q ((list-of locals) o)) (c p (expr q))) (cons (cons l c) p)))

# -- The text of a module

(define (together l) (list->string (foldr (λ (s r) (append (string->list s) r)) '() l)))
(define (join parts) (together (map (λ (x) (string-append " " (if (number? x) (number->string x 10) x))) parts)))
(define (quoted octets)
	(define (digit n) (list-ref '("0" "1" "2" "3" "4" "5" "6" "7" "8" "9" "a" "b" "c" "d" "e" "f") n))
	(string-append "\"" (fold (λ (s x) (string-append s "\\" (digit (quotient x 16)) (digit (remainder x 16)))) "" octets) "\""))
(define (text types imports ts n l exports elems codes)
	(define (each f xs) (together (map f xs)))
	(string-append "(module\n"
		(each (λ (y) (string-append "(type (func (param" (join (car y)) ") (result" (join (cdr y)) ")))\n")) types)
		(each (λ (m) (string-append "(import " (quoted (car m)) " " (quoted (cadr m)) " (func (type" (join (cddr m)) ")))\n")) imports)
		"(table" (join (list n)) " funcref)\n(memory" (join (list l)) ")\n"
		(each
			(λ (x) (string-append "(export " (quoted (car x)) " (" (list-ref '("func" "table" "memory" "global") (cadr x)) (join (cddr x)) "))\n"))
			exports)
		(each (λ (e) (string-append "(elem (" (car e) ") func" (join (cdr e)) ")\n")) elems)
		(each (λ (tc) (string-append "(func (type" (join (list (car tc))) ")" (join (cadr tc)) (join (cddr tc)) ")\n")) (zip cons ts codes))
		")\n"))

# -- `wb_module`

(define preamble '(0 #x61 #x73 #x6d 1 0 0 0))
(define (wasm-module o)
	(define (one l) (and (= (length l) 1) (car l)))
	(and (>= (length o) 8) (equal? (take o 8) preamble)
		(reads (
				(y a (section 1 (list-of functype) (drop o 8)))
				(m b (section 2 (list-of import) a))
				(t d (section 3 (list-of u32) b))
				(n f (section 4 (list-of table) d))
				(l g (section 5 (list-of mem) f))
				(x h (section 7 (list-of export) g))
				(e j (section 9 (list-of elem) h))
				(c p (section 10 (list-of (sized func)) j)))
			(and (null? p) (= (length t) (length c)) (one n) (one l) (text y m t (one n) (one l) x e c)))))))
