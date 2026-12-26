# A 2nd reading of YAIR's text: random programs of well-typed blocks, printed with other names each time and spaces and comments
# anywhere, every other one with objects. The reader must give each one back, the check of types, the lowering and the backend
# must take it. The printer knows the spelling of each op by itself
# Usage: ya-elab -I . THIS COUNT SEED [DIR]: with DIR the programs have only ops of the core and `int`, and those that end, by
# eval.scm, become DIR/N.yair and DIR/N.status

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend sx text read) (frontend yair text program) (frontend yair text check)
	(only (bootstrap yair-compiler bottom) yc-lower) (backend amd64-baseline image) (elab tests yair-text eval))

(define (str n) (number->string n 10))
(define (sx-list l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))
(define (nats l) (sx-list (map number->nat l)))

# (rnd S N) is a number below N and the next state
(define (rnd s n) (let ((t (modulo (+ (* s 6364136223846793005) 1442695040888963407) 18446744073709551616))) (values t (modulo (quotient t 4294967296) n))))
(define (pick s l) (lets ((s i (rnd s (length l)))) (values s (list-ref l i))))

# KINDS of ops: only those of the core and `int` that need no object, all those of the bottom, those with objects
(define pure 11)
(define bottom 20)
(define objects 30)

# -- Types: a width, `any`, or `(code TYPE ...)`

(define widths '(1 1 7 8 8 32 63 64 64 64 64))
(define (types s n depth kinds)
	(if (= n 0) (values s '())
		(lets ((s k (rnd s 5)) (s m (rnd s 3))
				(s t
					(if (or (> k 0) (= depth 0)) (pick s (if (= kinds objects) (append '(any any any any) widths) widths))
						(lets ((s ts (types s m (- depth 1) kinds))) (values s (cons 'code ts)))))
				(s r (types s (- n 1) depth kinds)))
			(values s (cons t r)))))
(define (sx-types ts bv code)
	(sx-list
		(map (λ (t) (cond ((number? t) (list bv (number->nat t))) ((pair? t) (list code (sx-types (cdr t) bv code))) (else 'oAny))) ts)))
(define (object-types ts) (sx-types ts 'oBv 'oCodeOf))
(define (block-name b) (string->symbol (string-append "b" (str b))))
(define (type-text t) (cond ((number? t) (list 'bv t)) ((pair? t) (cons 'code (map type-text (cdr t)))) (else t)))

# -- Bodies. The scope E is ((POSITION TYPE NAME) ...). A step gives the program as SX data and its text as a datum

(define (of-type e t) (filter (λ (b) (equal? (cadr b) t)) e))
(define (words e) (filter (λ (b) (number? (cadr b))) e))
(define position (λ (b) (number->nat (car b))))
# a name that nothing in scope has, sometimes the name of an op, of a form or of a block
(define (fresh s e)
	(lets ((s k (rnd s 8))
			(s x
				(if (= k 0) (pick s '(let const int_add jump branch block b0 b1 dialect mem_raw_load a->b*+? x-1 X_ _))
					(lets ((s n (rnd s 1000000))) (values s (string->symbol (string-append (if (< k 4) "v" "a-long-name_") (str n))))))))
		(if (memq x (map caddr e)) (fresh s e) (values s x))))

# an op on objects, as `an-op`, by K from 20 on
(define (object-op s k e)
	(lets ((anys (of-type e 'any)) (s i (pick s (of-type e 64))) (s one (rnd s 2)) (bytes (if (= one 0) 1 8)) (n (* 8 bytes)) (v (of-type e n)))
		(define (empty) (values s 'oEmpty '(ref_empty) 'any))
		(cond
			((= k 20) (values s '(bConst (B0 (B0 (B0 (B0 (B0 (B0 (B1 Z))))))) (B1 (B1 (B1 Z)))) '(ref_kind) 64))
			((= k 21)
				(let ((l (filter (λ (b) (not (number? (cadr b)))) e)))
					(if (null? l) (empty) (lets ((s x (pick s l))) (values s (list 'oToAny (position x)) (list 'to-any (caddr x)) 'any)))))
			((or (null? anys) (= k 22)) (empty))
			(else
				(lets ((s x (pick s anys)) (s y (pick s anys)))
					(cond
						((= k 23)
							(lets ((s m (rnd s 3)) (s ts (types s m 1 objects)))
								(values s (list 'oCast (object-types ts) (position x)) (list 'cast (type-text (cons 'code ts)) (caddr x)) (cons 'code ts))))
						((= k 24) (values s (list 'oSame (position x) (position y)) (list 'any-eq (caddr x) (caddr y)) 1))
						((= k 25) (values s (list 'oGet (position x) (position i)) (list 'any-read-slot (caddr x) (caddr i)) 'any))
						((= k 26) (values s (list 'oSet (position x) (position i) (position y)) (list 'any-write-slot (caddr x) (caddr i) (caddr y)) #false))
						((or (= k 27) (null? v))
							(values s (list 'oLoad (number->nat bytes) (position x) (position i)) (list 'any-read-octets n (caddr x) (caddr i)) n))
						(else
							(lets ((s w (pick s v)))
								(values s (list 'oStore (number->nat bytes) (position x) (position i) (position w))
									(list 'any-write-octets n (caddr x) (caddr i) (caddr w)) #false)))))))))

# (values S OP TEXT TYPE), the type #false for none
(define (an-op s e heads kinds)
	(lets ((s k (rnd s kinds)) (s w (rnd s (length (words e)))) (y (list-ref (words e) w)) (n (cadr y)) (s z (pick s (of-type e n)))
			(ptrs (of-type e 64)) (codes (filter (λ (b) (pair? (cadr b))) e)) (s m (rnd s (if (memv n '(32 64)) 16 5))) (s c (rnd s 70)))
		(define (two con name t)
			(values s
				(append (list con) (if (memq con '(bAdd bSub bMul bShlBy bLshrBy bAshrBy bLts bDivs bRems)) (list (number->nat n)) '())
					(list (position y) (position z)))
				(list name (caddr y) (caddr z)) t))
		(define (constant)
			# the lowering takes no constant of 64 bits above 2^61 - 3 as the index of a slot
			(lets ((s n (pick s widths)) (s v (rnd s 65536)) (s big (rnd s 3)) (top (expt 2 (if (= kinds objects) (min n 60) n)))
					(v (if (= big 0) (- top 1) (modulo v top))))
				(values s (list 'bConst (number->nat n) (number->nat v)) (list 'const n v) n)))
		(cond
			((or (null? ptrs) (< k 2) (and (= kinds objects) (memv k '(11 12)))) (constant))
			((>= k 20) (object-op s k e))
			((< k 4)
				(cond ((= m 0) (two 'bAdd 'int_add n)) ((= m 1) (two 'bSub 'int_sub n)) ((= m 2) (two 'bMul 'int_mul n))
					((= m 3) (two 'bDivu 'int_divu n)) ((= m 4) (two 'bRemu 'int_remu n)) ((= m 5) (two 'bAnd 'int_and n)) ((= m 6) (two 'bOr 'int_or n))
					((= m 7) (two 'bXor 'int_xor n)) ((= m 8) (two 'bShlBy 'int_shlBy n)) ((= m 9) (two 'bLshrBy 'int_lshrBy n))
					((= m 10) (two 'bAshrBy 'int_ashrBy n)) ((= m 11) (two 'bLts 'int_lts 1)) ((= m 12) (two 'bDivs 'int_divs n))
					((= m 13) (two 'bRems 'int_rems n))
					((or (= m 14) (= n 64)) (values s (list 'bAshr (number->nat n) (number->nat c) (position y)) (list 'int_ashr c (caddr y)) n))
					(else (values s (list 'bSext (number->nat 64) (position y)) (list 'int_sext 64 (caddr y)) 64))))
			((= k 4) (two 'bEq 'int_eq 1)) ((= k 5) (two 'bLtu 'int_ltu 1))
			((= k 6) (lets ((s m (rnd s (- 65 n))) (m (+ n m))) (values s (list 'bZext (number->nat m) (position y)) (list 'int_zext m (caddr y)) m)))
			((= k 7) (lets ((s m (rnd s n)) (m (+ m 1))) (values s (list 'bTrunc (number->nat m) (position y)) (list 'int_trunc m (caddr y)) m)))
			((= k 8) (lets ((s c (rnd s 70))) (values s (list 'bShl (number->nat n) (number->nat c) (position y)) (list 'int_shl c (caddr y)) n)))
			((= k 9) (lets ((s c (rnd s 70))) (values s (list 'bLshr (number->nat c) (position y)) (list 'int_lshr c (caddr y)) n)))
			((= k 10) (lets ((s b (rnd s (length heads)))) (values s (list 'oAddr (number->nat b)) (list 'addr (block-name b)) (cons 'code (list-ref heads b)))))
			((and (= k 11) (pair? codes)) (lets ((s c (pick s codes))) (values s (list 'bWord (position c)) (list 'code_ptr_word (caddr c)) 64)))
			(else
				(lets ((s p (pick s ptrs)) (s q (pick s ptrs)) (s r (pick s ptrs)) (s one (rnd s 2)) (bytes (if (= one 0) 1 8)) (v (of-type e (* 8 bytes))))
					(define (three con name) (values s (list con (position p) (position q) (position r)) (list name (caddr p) (caddr q) (caddr r)) 64))
					(cond
						((= k 12)
							(lets ((s n (rnd s 3)) (s ts (types s n 1 kinds)))
								(values s (list 'bCode (sx-types ts 'bBv 'bCodeOf) (position p)) (list 'code_ptr_code (type-text (cons 'code ts)) (caddr p)) (cons 'code ts))))
						((= k 13) (values s (list 'bLoad (position p) (number->nat bytes)) (list 'mem_raw_load (caddr p) bytes 'na) (* 8 bytes)))
						((and (< k 16) (pair? v))
							(lets ((s x (pick s v))) (values s (list 'bStore (position p) (number->nat bytes) (position x)) (list 'mem_raw_store (caddr p) bytes (caddr x) 'na) #false)))
						((= k 16) (values s (list 'bForget (position p) (position q)) (list 'mem_raw_forget (caddr p) (caddr q)) #false))
						((= k 17) (if (= one 0) (three 'bRead 'linux_amd64_read) (three 'bList 'linux_amd64_list)))
						((and (= k 18) (= one 0)) (three 'bWrite 'linux_amd64_write))
						((= k 18)
							(values s (list 'bAsk (number->nat c) (position p) (position q) (position r) (position p))
								(list 'linux_amd64_ask c (caddr p) (caddr q) (caddr r) (caddr p)) 64))
						((= k 19) (values s (list 'bMmap (position p)) (list 'linux_amd64_mmap (caddr p)) 64))
						(else (constant))))))))

# a name in scope for each of TS, or #false
(define (arguments s ts e)
	(if (null? ts) (values s '())
		(let ((l (of-type e (car ts))))
			(if (null? l) (values s #false)
				(lets ((s x (pick s l)) (s r (arguments s (cdr ts) e))) (values s (and r (cons x r))))))))

# the items that exit with a digest of all words in scope: 31 times that of the ones before plus the word, its octets added up
(define (digest e)
	(define (d i) (string->symbol (string-append "d" (str i))))
	(let loop ((l (words e)) (k 0) (out '((let d0 (const 64 0)))))
		(if (null? l)
			(append (reverse out)
				(let fold ((k k) (shifts '(32 16 8)))
					(if (null? shifts) (list (list 'linux_amd64_exit (d k)))
						(cons (list 'let (d (+ k 1)) (list 'int_lshr (car shifts) (d k)))
							(cons (list 'let (d (+ k 2)) (list 'int_add (d k) (d (+ k 1)))) (fold (+ k 2) (cdr shifts)))))))
			(loop (cdr l) (+ k 4)
				(cons (list 'let (d (+ k 4)) (list 'int_add (d (+ k 3)) (d (+ k 1))))
					(cons (list 'let (d (+ k 3)) (list 'int_sub (d (+ k 2)) (d k)))
						(cons (list 'let (d (+ k 2)) (list 'int_shl 5 (d k))) (cons (list 'let (d (+ k 1)) (list 'int_zext 64 (caddr (car l)))) out))))))))

(define (sx-op f) (if (and (pair? f) (memq (car f) '(bConst bAdd bSub bEq bLtu bZext bTrunc bShl bLshr bMul bDivu bRemu bAnd bOr bXor bShlBy bLshrBy bAshrBy bAshr bLts bSext bDivs bRems bWord bCode bLoad bStore bForget bRead bWrite bMmap bAsk bList))) (list 'oB f) f))
# (values S B XS) for a block that takes names in scope behind the types FIRST, B #false if the one that S picks does not
(define (a-target s first heads e)
	(lets ((s b (rnd s (length heads))) (ts (list-ref heads b)) (k (length first)))
		(if (and (>= (length ts) k) (equal? (take ts k) first))
			(lets ((s xs (arguments s (drop ts k) e))) (values s (and xs b) xs))
			(values s #false #false))))
(define (sx-names xs) (sx-list (map position xs)))

# (values S TERM ITEMS): SIZE more items, the next position I. With the kinds `pure` the text of an exit is that of `digest` and
# TERM is not for use
(define (a-body s e i size heads kinds)
	(lets ((s k (rnd s 6)) (bits (of-type e 1)))
		(cond
			((and (= k 0) (pair? bits) (> size 0))
				(lets ((s c (pick s bits)) (half (quotient size 2)) (s t text (a-body s e i half heads kinds)) (s u text2 (a-body s e i half heads kinds)))
					(values s (list 'oBranch (position c) t u) (list (list 'branch (caddr c) text text2)))))
			((or (> size 0) (null? (of-type e 64)))
				(lets ((s f text t (if (null? (words e)) (values s '(bConst (B0 (B0 (B0 (B0 (B0 (B0 (B1 Z))))))) Z) '(const 64 0) 64) (an-op s e heads kinds))))
					(if t
						(lets ((s x (fresh s e)) (s k rest (a-body s (cons (list i t x) e) (+ i 1) (- size 1) heads kinds)))
							(values s (list 'oLet (number->nat i) (sx-op f) k) (cons (list 'let x text) rest)))
						(lets ((s k rest (a-body s e i (- size 1) heads kinds))) (values s (list 'oDo (sx-op f) k) (cons text rest))))))
			(else
				(lets ((s b xs (a-target s '() heads e)) (s v (pick s (of-type e 64)))
						(codes (filter (λ (b) (pair? (cadr b))) e)) (s j (if (null? codes) (values s #false) (pick s codes)))
						(s ys (if j (arguments s (cdr (cadr j)) e) (values s #false)))
						(s h as (if (= kinds objects) (a-target s '(any) heads e) (values s #false #false))) (s w (pick s (of-type e 64))))
					(cond
						((and h b)
							(values s (list 'oNew (position v) (position w) (number->nat h) (sx-names as) (number->nat b) (sx-names xs))
								(list (list 'ref_new (caddr v) (caddr w) (list (block-name h) (map caddr as)) (list (block-name b) (map caddr xs))))))
						((and ys (< k 4)) (values s (list 'oJumpInd (position j) (sx-names ys)) (list (list 'jump-indirect (caddr j) (map caddr ys)))))
						(b (values s (list 'oJump (number->nat b) (sx-names xs)) (list (list 'jump (block-name b) (map caddr xs)))))
						(else (values s (list 'oExit (position v)) (if (= kinds pure) (digest e) (list (list 'linux_amd64_exit (caddr v))))))))))))

(define (scope s ts i e)
	(if (null? ts) (values s e) (lets ((s x (fresh s e))) (scope s (cdr ts) (+ i 1) (cons (list i (car ts) x) e)))))
# (values S BLOCKS TEXTS)
(define (blocks s l heads kinds)
	(if (= l (length heads)) (values s '() '())
		(lets ((ts (list-ref heads l)) (s e (scope s ts 1 '())) (s size (rnd s 25)) (s t items (a-body s e (+ (length ts) 1) size heads kinds))
				(s bs texts (blocks s (+ l 1) heads kinds)))
			(values s (cons (list 'oBlock (object-types ts) t) bs)
				(cons (cons 'block (cons (block-name l) (cons (map (λ (b) (list (caddr b) (type-text (cadr b)))) (reverse e)) items))) texts)))))
(define (some-heads s n kinds)
	(if (= n 0) (values s '()) (lets ((s k (rnd s 5)) (s ts (types s k 2 kinds)) (s r (some-heads s (- n 1) kinds))) (values s (cons ts r)))))
# the dialects among the forms, at any place
(define (mix s ds forms)
	(cond
		((null? ds) (values s forms))
		(else (lets ((s i (rnd s (+ (length forms) 1)))) (mix s (cdr ds) (append (take forms i) (cons (list 'dialect (car ds)) (drop forms i))))))))
(define (a-program s kinds)
	(lets ((s n (rnd s 6)) (s heads (some-heads s n kinds)) (s bs texts (blocks s 0 (cons '() heads) kinds))
			(s forms (mix s (cons (if (= kinds objects) 'ref 'code_ptr) '(int mem_raw linux_amd64)) texts)))
		(values s (sx-list bs) forms)))

# -- The text of a datum, with some blanks between its parts

(define (hex n) (string-append "#x" (number->string n 16)))
(define (blank s must)
	(lets ((s k (rnd s 12)))
		(values s
			(cond ((= k 0) "\n") ((= k 1) " # (a ' comment)\n") ((= k 2) "\t  ") ((or must (< k 6)) " ") (else "")))))
(define (put s d out)
	(cond
		((number? d) (lets ((s k (rnd s 3))) (values s (cons (if (= k 0) (hex d) (str d)) out))))
		((symbol? d) (values s (cons (symbol->string d) out)))
		(else
			(let loop ((s s) (d d) (out (cons "(" out)) (first #true))
				(if (null? d) (lets ((s b (blank s #false))) (values s (cons ")" (cons b out))))
					(lets ((s b (blank s (not first))) (s out (put s (car d) (cons b out)))) (loop s (cdr d) out #false)))))))
(define (text s forms)
	(let loop ((s s) (forms forms) (out '()))
		(if (null? forms) (values s (list->string (fold (λ (r t) (append (string->list t) r)) '() out)))
			(lets ((s out (put s (car forms) out)) (s b (blank s #false))) (loop s (cdr forms) (cons b out))))))

# the programs as data against their texts, all octets of which it gives
(define (check n s octets)
	(if (= n 0) octets
		(lets ((s p forms (a-program s (if (even? n) objects bottom))) (s out (text s forms)) (d (rd-text (nats (string->bytes out)))))
			(define (fail why) (error (string-append "yair-text random: " why) out))
			(if (eq? d 'None) (fail "not datums")
				(let ((r (yr-program (cadr d))))
					(cond
						((not (equal? r (list 'yIs p))) (fail (string-append "another program: " (list->string (render r '())) "\nand not " (list->string (render p '())))))
						((not (eq? (yk-program p) 'ykOk)) (fail (string-append "the check refuses it: " (list->string (render (yk-program p) '())))))
						(else
							(let ((b (yc-lower p)))
								(cond
									((eq? b 'None) (fail "the lowering refuses it"))
									((eq? (bl-image (cadr b)) 'None) (fail "the backend refuses it"))
									(else (check (- n 1) s (+ octets (string-length out)))))))))))))
# writes those that end, and gives how many they are
(define (write-runs fs dir n s runs)
	(if (= n 0) runs
		(lets ((s _ forms (a-program s pure)) (s out (text s forms)) (status (yair-status forms 10000)))
			(define (write end what) (write-file-string fs (string-append dir "/" (str n) end) what))
			(if status (begin (write ".yair" out) (write ".status" (string-append (str status) "\n"))))
			(write-runs fs dir (- n 1) s (if status (+ runs 1) runs)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (n (string->number (car args) 10)) (s (string->number (cadr args) 10)))
		(write-stdout sys
			(string-append "yair-text random: OK, " (car args) " programs, "
				(if (null? (cddr args)) (string-append (str (check n s 0)) " octets\n")
					(string-append (str (write-runs (sys-fs sys) (caddr args) n s 0)) " to run\n"))))
		0))
