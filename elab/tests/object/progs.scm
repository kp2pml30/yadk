# The lowering of YAIR with objects (backend/object/lower.scm) against an interpreter. Writes DIR/NAME.elf and what it has to
# write DIR/NAME.want, and prints `NAME EXIT` or `NAME refused` for elab/tests/object.sh. Without DIR prints the octets of
# the ELF per op instead
# Usage: ya-elab -I . -I elab/tests THIS [DIR]

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (backend amd64-baseline image)
	(backend object lower) (object run))

# a program of the interpreter as SX data: what starts with a constructor of operands is one, the others are lists
(define (sx x)
	(cond ((integer? x) (number->nat x)) ((null? x) 'Nil) ((symbol? x) x)
		((and (symbol? (car x)) (not (eq? (car x) 'oAny))) (cons (car x) (map sx (cdr x))))
		(else (foldr (λ (a r) (list 'Cons (sx a) r)) 'Nil x))))
(define (octets l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
# or the pass that refuses it
(define (elf blocks)
	(let ((r (ol-program (sx blocks))))
		(if (eq? r 'None) 'refused (let ((e (bl-image (cadr r)))) (if (eq? e 'None) 'no-elf (octets (cadr e)))))))

(define word '(oBv 64))
# the lets and ops OPS, `(X OP)` or `(OP)`, then END
(define (body ops end) (foldr (λ (o k) (if (null? (cdr o)) (list 'oDo (car o) k) (list 'oLet (car o) (cadr o) k))) end ops))
(define (block types ops end) (list 'oBlock types (body ops end)))
(define (const x c) (list x `(oB (bConst 64 ,c))))
(define full (block '() (list (const 1 99)) '(oExit 1)))
# writes the words at the names NS and exits with the 1st; nothing else uses the names 200 to 204
(define (show ns)
	(body
		(append
			(list (const 200 (* 8 (length ns))) '(201 (oB (bMmap 200))) (const 202 1))
			(foldr append '()
				(zip (λ (n i) (list (const 203 (* 8 i)) '(203 (oB (bAdd 64 201 203))) `((oB (bStore 203 8 ,n))))) ns (iota 0 1 (length ns))))
			'((204 (oB (bWrite 202 201 200)))))
		(list 'oExit (car ns))))

(define cases
	(list
		# the program of backend/object/proof/example.mm0
		(list 'code-in-slot
			(block '() (list (const 1 1) (const 2 8)) '(oNew 1 2 1 () 2 ()))
			(block '(oAny)
				(list '(2 (oAddr 3)) '(3 (oToAny 2)) (const 4 0) '((oSet 1 4 3)) (const 5 42) '((oStore 8 1 4 5)) '(6 (oGet 1 4))
					'(7 (oCast (oAny) 6)))
				'(oJumpInd 7 (1)))
			full
			(block '(oAny) (list (const 2 0) '(3 (oLoad 8 1 2))) '(oExit 3)))
		# neither slots nor octets give the empty object, by constants and by numbers not known
		(list 'nothing
			(block '() (list (const 1 0) (const 2 0)) '(oNew 1 2 1 (1 2) 3 ()))
			(block `(oAny ,word ,word) (list '(4 oEmpty) '(5 (oSame 1 4)) '(6 (oB (bZext 64 5)))) '(oNew 2 3 2 (4 6) 3 ()))
			(block `(oAny oAny ,word) (list '(4 (oSame 1 2)) '(5 (oB (bZext 64 4))) '(6 (oB (bAdd 64 5 3)))) (show '(6)))
			full)
		# objects of 0 slots or 0 octets next to each other are not the same, and new ones are empty
		(list 'fresh
			(block '() (list (const 1 0) (const 2 1)) '(oNew 1 2 1 () 4 ()))
			(block '(oAny) (list (const 2 1) (const 3 0)) '(oNew 2 3 2 (1) 4 ()))
			(block '(oAny oAny) (list (const 3 0) (const 4 9)) '(oNew 3 4 3 (1 2) 4 ()))
			(block '(oAny oAny oAny)
				(list (const 4 0) (const 5 1) (const 6 8) '(7 (oGet 2 4)) '(8 oEmpty) '(9 (oSame 7 8)) '(10 (oSame 1 2)) '(11 (oSame 2 3))
					'(12 (oSame 1 3)) '(13 (oB (bZext 64 9))) '(14 (oB (bZext 64 10))) '(15 (oB (bZext 64 11))) '(16 (oB (bZext 64 12)))
					'(17 (oLoad 1 3 4)) '(18 (oB (bZext 64 17))) '(19 (oLoad 8 1 5)) '(20 (oLoad 1 1 6)) '(21 (oB (bZext 64 20))))
				(show '(13 14 15 16 18 19 21)))
			full)
		(list 'arithmetic
			(block '()
				(list (const 1 #xFEDCBA9876543210) (const 2 1000003) '(3 (oB (bMul 64 1 2))) '(4 (oB (bDivu 1 2))) '(5 (oB (bRemu 1 2)))
					'(6 (oB (bDivu 2 1))) '(7 (oB (bRemu 2 1))))
				(show '(3 4 5 6 7))))
		(list 'signs
			(block '()
				(list (const 1 #xFEDCBA9876543210) (const 2 1000003) '(3 (oB (bAnd 1 2))) '(4 (oB (bOr 1 2))) '(5 (oB (bXor 1 2)))
					'(6 (oB (bShlBy 64 1 2))) '(7 (oB (bLshrBy 64 1 2))) '(8 (oB (bAshrBy 64 1 2))) '(9 (oB (bAshr 64 12 1))) '(10 (oB (bLts 64 1 2)))
					'(10 (oB (bZext 64 10))) '(11 (oB (bDivs 64 1 2))) '(12 (oB (bRems 64 1 2))))
				(show '(3 4 5 6 7 8 9 10 11 12))))
		(list 'signs-32
			(block '()
				(list '(1 (oB (bConst 32 #xFEDCBA98))) '(2 (oB (bConst 32 1003))) '(3 (oB (bAnd 1 2))) '(4 (oB (bShlBy 32 1 2))) '(5 (oB (bLshrBy 32 1 2)))
					'(6 (oB (bAshrBy 32 1 2))) '(7 (oB (bAshr 32 12 1))) '(8 (oB (bLts 32 2 1))) '(9 (oB (bDivs 32 1 2))) '(10 (oB (bRems 32 1 2)))
					'(3 (oB (bSext 64 3))) '(4 (oB (bSext 64 4))) '(5 (oB (bSext 64 5))) '(6 (oB (bSext 64 6))) '(7 (oB (bSext 64 7)))
					'(8 (oB (bZext 64 8))) '(9 (oB (bSext 64 9))) '(10 (oB (bSext 64 10))) '(11 (oB (bSext 64 1))))
				(show '(3 4 5 6 7 8 9 10 11))))
		# a list of 1000 cells made in a loop, then its sum
		(list 'loop
			(block '() (list (const 1 1000) '(2 oEmpty)) '(oJump 1 (1 2)))
			(block `(,word oAny) (list (const 3 0) '(4 (oB (bEq 1 3))) (const 5 1) (const 6 8)) '(oBranch 4 (oJump 3 (2 3)) (oNew 5 6 2 (1 2) 5 ())))
			(block `(oAny ,word oAny)
				(list (const 4 0) '((oStore 8 1 4 2)) '((oSet 1 4 3)) (const 5 1) '(6 (oB (bSub 64 2 5)))) '(oJump 1 (6 1)))
			(block `(oAny ,word) (list '(3 oEmpty) '(4 (oSame 1 3))) '(oBranch 4 (oJump 4 (2)) (oJump 6 (1 2))))
			(block (list word) '() (show '(1)))
			full
			(block `(oAny ,word) (list (const 3 0) '(4 (oLoad 8 1 3)) '(5 (oB (bAdd 64 2 4))) '(6 (oGet 1 3))) '(oJump 3 (6 5))))))

# -- At random: a chain of blocks. A name is an object of R slots and B octets `(obj R B)`, a number C `(num C)`, which the
# lowering knows only where it is made, or an `any` or a word that the generator does not know

(define (randoms s n) (if (= n 0) '() (let ((t (modulo (+ (* s 1103515245) 12345) 2147483648))) (cons (quotient t 1024) (randoms t (- n 1))))))
(define (word? k) (memq (car k) '(num word)))
(define (any? k) (memq (car k) '(obj any)))
# 1 of the names of KS whose kind is P, by the number X, or #false
(define (pick ks p x) (let ((l (filter (λ (k) (p (cdr k))) ks))) (and (pair? l) (list-ref l (modulo x (length l))))))
# the kinds and ops, reversed, after 1 more op by the numbers A to D; names from N on are free
(define (more ks ops n a b c d)
	(define o (pick ks (λ (k) (eq? (car k) 'obj)) b))
	(define (add kind . new) (cons (cons (cons n kind) ks) (append (reverse new) ops)))
	(define (keep . new) (cons ks (append (reverse new) ops)))
	# F of the name of an index with SIZE of the object's BOUND, and of the op that makes it, if there is room
	(define (index size bound f)
		(if (< bound size) (keep)
			(let ((k (pick ks (λ (k) (and (eq? (car k) 'num) (<= (+ (cadr k) size) bound))) d)))
				(if (and k (even? c)) (f (car k) '()) (f (+ n 1) (list (const (+ n 1) (modulo d (+ 1 (- bound size))))))))))
	(let ((u (pick ks word? c)) (v (pick ks word? d)) (x (pick ks any? c)) (y (pick ks any? d)) (a (modulo a 10)))
		(cond
			((or (= a 0) (not u)) (add (list 'num (modulo b 4)) (const n (modulo b 4))))
			((= a 1)
				(let ((f (list-ref '(bAdd bSub bMul bShlBy bLshrBy bAshrBy bAnd bOr bXor) (modulo b 9))))
					(add '(word) (list n `(oB (,f ,@(if (memq f '(bAnd bOr bXor)) '() '(64)) ,(car u) ,(car v)))))))
			((= a 2) (add '(word) (list (+ n 1) `(oB (,(if (even? b) 'bEq 'bLtu) ,(car u) ,(car v)))) (list n `(oB (bZext 64 ,(+ n 1))))))
			((not o) (keep))
			((= a 3) (index 8 (caddr (cdr o)) (λ (i op) (apply keep (append op (list `((oStore 8 ,(car o) ,i ,(car u)))))))))
			((= a 4) (index 8 (caddr (cdr o)) (λ (i op) (apply add (cons '(word) (append op (list `(,n (oLoad 8 ,(car o) ,i)))))))))
			((= a 5)
				(index 1 (caddr (cdr o))
					(λ (i op) (apply keep (append op (list `(,(+ n 2) (oB (bTrunc 8 ,(car u)))) `((oStore 1 ,(car o) ,i ,(+ n 2)))))))))
			((= a 6)
				(index 1 (caddr (cdr o))
					(λ (i op) (apply add (cons '(word) (append op (list `(,(+ n 2) (oLoad 1 ,(car o) ,i)) `(,n (oB (bZext 64 ,(+ n 2)))))))))))
			((= a 7) (index 1 (cadr (cdr o)) (λ (i op) (apply keep (append op (list `((oSet ,(car o) ,i ,(car x)))))))))
			((= a 8) (index 1 (cadr (cdr o)) (λ (i op) (apply add (cons '(any) (append op (list `(,n (oGet ,(car o) ,i)))))))))
			(else (add '(word) (list (+ n 1) `(oSame ,(car x) ,(car y))) (list n `(oB (bZext 64 ,(+ n 1)))))))))
(define (type k) (if (word? k) word 'oAny))
# block I of LAST with parameters KS, and those after it; block LAST + 1 is `full`
(define (chain i last ks rs)
	(let loop ((s (cons (zip cons (iota 1 1 (+ 1 (length ks))) ks) '())) (n 30) (rs rs))
		(if (< n 102)
			(loop (more (car s) (cdr s) n (car rs) (cadr rs) (caddr rs) (cadddr rs)) (+ n 3) (cddddr rs))
			(lets ((ks2 (car s)) (types (map type ks)) (args (take ks2 (min 9 (length ks2)))) (names (map car args)) (kinds (map cdr args))
					(a (modulo (car rs) 4)) (r (modulo (cadr rs) 4)) (b (modulo (caddr rs) 25)) (j (+ i 1))
					(ends (λ (new end kinds) (cons (block types (append (reverse (cdr s)) new) end) (chain j last kinds (cddddr rs))))))
				(cond
					((= i last)
						(list (block types (reverse (cdr s)) (let ((l (filter (λ (k) (word? (cdr k))) ks2))) (show (map car (take l (min 10 (length l))))))) full))
					((< a 2)
						(lets ((k (and (= a 1) (pick ks2 (λ (k) (eq? (car k) 'num)) (cadddr rs)))) (r (if k (caddr k) r)))
							(ends (append (if k '() (list (const 110 r))) (list (const 111 b)))
								(list 'oNew (if k (car k) 110) 111 j names (+ last 1) '())
								(cons (if (= 0 (+ r b)) '(any) (list 'obj r b)) kinds))))
					((= a 2)
						(ends (list (list 110 (list 'oAddr j)) '(111 (oToAny 110)) '(112 (oToAny 111)) (list 113 (list 'oCast (map type kinds) 112)))
							(list 'oJumpInd 113 names) kinds))
					(else (ends '() (list 'oJump j names) kinds)))))))
(define (random-case seed) (cons (list 'random seed) (chain 0 6 '() (randoms seed 2000))))

# -- With the exit wanted, as the interpreter always has room; what is refused

(define (known r b) (list (block '() (list (const 1 r) (const 2 b)) '(oNew 1 2 1 () 2 ())) (block '(oAny) (list (const 2 1)) '(oExit 2)) full))
(define (unknown r b)
	(list (block '() (list (const 1 r) (const 2 b)) '(oJump 3 (1 2))) (block '(oAny) (list (const 2 1)) '(oExit 2)) full
		(block (list word word) '() '(oNew 1 2 1 () 2 ()))))
(define rooms
	(let ((k (expt 2 32)) (m (- (expt 2 64) 1)))
		(foldr append '()
			(map
				(λ (c)
					(let ((name (λ (s) (list s (car c) (cadr c)))))
						(list (list (name 'known) (caddr c) (known (car c) (cadr c))) (list (name 'unknown) (caddr c) (unknown (car c) (cadr c))))))
				(list '(0 0 1) '(1 0 1) '(0 1 1) (list 0 (- k 1) 1) (list (- k 1) 0 1) (list (- k 1) (- k 1) 1) (list k 0 99) (list 0 k 99) (list m m 99)
					(list 1 m 99) (list m 1 99) (list (expt 2 61) 0 99))))))
# takes 2^35 octets at a time until the arena has no more
(define until-full
	(list (list 'until-full) 99
		(list (block '() '() '(oJump 1 ())) (block '() (list (const 1 (- (expt 2 32) 1)) (const 2 0)) '(oNew 1 2 2 () 3 ())) (block '(oAny) '() '(oJump 1 ())) full)))
(define exit-1 '(oExit 1))
(define refused
	(list
		(list 'no-blocks) (list 'parameters (block (list word) '() exit-1)) (list 'name-0 (block '() (list (const 0 1)) '(oExit 0)))
		(list 'kind (block '() '((1 oEmpty) (2 (oKind 1))) '(oExit 2))) (list 'slots (block '() '((1 oEmpty) (2 (oSlots 1))) '(oExit 2)))
		(list 'octets (block '() '((1 oEmpty) (2 (oOctets 1))) '(oExit 2)))
		(list 'name-4093 (block '() (list (const 1 1) (const 4093 7)) '(oNew 1 1 0 (4093) 0 ())))))
# OPS after an object 1 of 1 slot and 8 octets, 2 = 0, 3 = 4096, the address 4 of 4096 octets, 5 and 6 of 16 and 32 bits
(define (with-all ops)
	(list (block '() (list (const 1 1) (const 2 8)) '(oNew 1 2 1 () 2 ()))
		(block '(oAny)
			(append (list (const 2 0) (const 3 4096) '(4 (oB (bMmap 3))) '(5 (oB (bConst 16 7))) '(6 (oB (bConst 32 7)))) ops) '(oExit 2))
		full))
(define each-op
	(cons 'each-op
		(with-all
			'((7 (oLoad 8 1 2)) (7 (oLoad 1 1 2)) ((oStore 8 1 2 3)) (7 (oB (bLoad 4 8))) (7 (oB (bLoad 4 1))) ((oB (bStore 4 8 3)))
				((oSet 1 2 1)) (7 oEmpty) (7 (oAddr 1))))))
# refused, and without a step where the last op is
(define stuck
	(map (λ (c) (cons (car c) (with-all (cdr c))))
		'((load-2 (7 (oLoad 2 1 2))) (load-4 (7 (oLoad 4 1 2))) (store-2 ((oStore 2 1 2 5))) (store-4 ((oStore 4 1 2 6)))
			(raw-load-2 (7 (oB (bLoad 4 2)))) (raw-load-4 (7 (oB (bLoad 4 4)))) (raw-store-2 ((oB (bStore 4 2 5)))) (raw-store-4 ((oB (bStore 4 4 6))))
			(let-set (7 (oSet 1 2 1))) (let-store (7 (oStore 8 1 2 3))) (let-raw-store (7 (oB (bStore 4 8 3)))) (let-forget (7 (oB (bForget 4 3))))
			(do-load ((oLoad 8 1 2))) (do-raw-load ((oB (bLoad 4 8)))) (do-const ((oB (bConst 64 0)))) (do-empty (oEmpty))
			(word (7 (oAddr 1)) (8 (oB (bWord 7)))) (code (7 (oB (bCode () 2)))))))

# -- The octets of 1 op more, in a block with 2 objects 1, 2, a word 3, and 4 known to be 1

(define (op-sizes)
	(define (size ops end) (length (elf (list (block '() '() '(oJump 0 ())) (block `(oAny oAny ,word) (cons (const 4 1) ops) end) full))))
	(define base (size '() '(oExit 3)))
	(define (new r b xs ys) (- (size '() (list 'oNew r b 0 xs 0 ys)) (size '() '(oJump 0 ()))))
	(append
		(map (λ (o) (cons (car o) (- (size (cdr o) '(oExit 3)) base)))
			'((to-any (5 (oToAny 1))) (address-and-cast (5 (oAddr 1)) (6 (oToAny 5)) (7 (oCast () 6))) (same (5 (oSame 1 2)))
				(empty (5 oEmpty)) (get (5 (oGet 1 4))) (get-unknown (5 (oGet 1 3))) (set ((oSet 1 4 2))) (set-unknown ((oSet 1 3 2)))
				(load-8 (5 (oLoad 8 1 3))) (load-1 (5 (oLoad 1 1 3))) (load-8-at-0 (6 (oB (bConst 64 0))) (5 (oLoad 8 1 6)))
				(store-8 ((oStore 8 1 3 3)))))
		(list (cons 'new (new 4 4 '() '())) (cons 'new-3-arguments (new 4 4 '(1 2 3) '())) (cons 'new-unknown (new 3 3 '() '())))))

(define (main sys)
	(define args (cdr (command-line sys)))
	(define (line . l) (write-stdout sys (string-append (foldr string-append "" (map (λ (x) (if (string? x) x (str x))) l)) "\n")))
	(define (name-of l) (if (pair? l) (string-append (str (car l)) (foldr (λ (x r) (string-append "-" (str x) r)) "" (cdr l))) (str l)))
	(define (write name l) (write-file (sys-fs sys) (string-append (car args) "/" name) l))
	(define (compiled name want blocks)
		(let ((e (elf blocks)))
			(if (pair? e) (begin (write (string-append (name-of name) ".elf") e) (line (name-of name) " " want)) (line (name-of name) " " e))))
	(if (null? args) (for-each (λ (s) (line (car s) " " (cdr s))) (op-sizes))
		(begin
			(for-each
				(λ (c)
					(let ((r (object-run (cdr c))))
						(if (eq? r 'undefined) (line (name-of (car c)) " undefined")
							(begin (write (string-append (name-of (car c)) ".want") (cadr r)) (compiled (car c) (car r) (cdr c))))))
				(append cases (list each-op) (map random-case (iota 1 1 61))))
			(for-each (λ (c) (compiled (car c) (cadr c) (caddr c))) (cons until-full rooms))
			(for-each (λ (c) (compiled (car c) 0 (cdr c))) refused)
			(for-each (λ (c) (if (eq? (object-run (cdr c)) 'undefined) (compiled (car c) 0 (cdr c)) (line (car c) " runs"))) stuck)))
	0)
