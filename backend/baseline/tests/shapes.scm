# Large inputs of 1 kind each: for each shape DIR/SHAPE has its pieces for shape.myair, and DIR/shapes a line SHAPE RANK NUMBER-OF-RECORDS.
# They are worst cases: 12 registers with values that are still needed, constants of 64 bits, arms that stay open. Where a record becomes
# much code there are fewer than RECORDS, so that an ELF for 1,000,000 is still possible
# Usage: ya-elab -I . shapes.scm DIR RECORDS

(import (owl toplevel) (ya sys))

(define (word n) (let loop ((i 0) (n n)) (if (= i 8) '() (cons (modulo n 256) (loop (+ i 1) (quotient n 256))))))
(define (words l) (foldr (λ (n r) (append (word n) r)) '() l))
(define (record-of l op n a b c d v) (words (append (list op n (length l) a b c d v) l)))
(define (record . fields) (apply record-of (cons '() fields)))
(define (cons* . xs) (let loop ((xs xs)) (if (null? (cdr xs)) (car xs) (cons (car xs) (loop (cdr xs))))))
(define (copies n x) (map (λ (_) x) (iota 0 1 n)))
(define (all . rs) (foldr append '() rs))
(define (each n f) (foldr (λ (i r) (append (f i) r)) '() (iota 0 1 n)))
# how many records the octets are
(define (records-in l)
	(if (null? l) 0 (+ 1 (records-in (drop l (+ 64 (* 8 (+ (list-ref l 16) (* 256 (list-ref l 17))))))))))

(define up 37)
(define any (expt 2 63))
(define big (- (expt 2 63) 1))

# A shape is (NAME RANK BLOCKS PIECE ...), and a piece (OCTETS TIMES) or (OCTETS TIMES FIELD) if that field of its 1st record is 1 more in
# each repetition
(define field-b 32)
(define field-c 40)
(define field-d 48)

# -- The ranks 0 and 1

# UNIT in an open arm, with 14 values of 64 bits: 1 to 12 in registers, 13 and 14 in cells. 15 to 17 are constants
(define (shape name rank n unit . after)
	(let ((o (if (= rank 0) 0 up)) (times (quotient n (records-in unit))))
		(cons* name rank 2
			(list
				(all (record o 0 0 0 0 0 0) (record (+ o 1) 64 1 0 0 0 big) (record-of (copies 14 1) (+ o 20) 0 0 1 0 0 0)
					(record-of (copies 14 64) o 0 0 1 0 0 0) (record (+ o 1) 64 15 0 0 0 big) (record (+ o 1) 64 16 0 0 0 (- big 1)) (record (+ o 1) 64 17 0 0 0 5)
					(record (+ o 19) 0 0 13 0 0 0))
				1)
			(list unit times)
			(if (null? after) (list (list (record (+ o 22) 0 0 1 0 0 0) 2)) ((car after) times)))))
# a record for each of 64 names from 20 on: more than registers
(define (ops name rank n op . fields) (shape name rank n (each 64 (λ (i) (apply record (cons* op (car fields) (+ i 20) (cdr fields)))))))
# blocks in an open arm
(define (blocks name rank n unit)
	(let ((o (if (= rank 0) 0 up)) (times (quotient n (records-in unit))))
		(list name rank (+ times 1)
			(list (all (record o 0 0 0 0 0 0) (record (+ o 1) 64 1 0 0 0 5) (record (+ o 19) 0 0 1 0 0 0) (record (+ o 22) 0 0 1 0 0 0)) 1)
			(list unit times field-b)
			(list (record (+ o 22) 0 0 1 0 0 0) 1))))

(define (low-shapes n rank)
	(define o (if (= rank 0) 0 up))
	(define float (if (= rank 0) 117 121))
	(define atomic (if (= rank 0) 125 128))
	(define (name s) (string-append (if (= rank 0) "" "o-") s))
	(define (exits times) (list (list (record (+ o 22) 0 0 1 0 0 0) (+ times 2))))
	# a block of k parameters that goes to another one with all of them, each at the place before
	(define (turned k)
		(all (record-of (copies k (if (= rank 0) 64 any)) o 0 0 1 0 0 0)
			(record-of (map (λ (i) (+ 1 (modulo (+ i 1) k))) (iota 0 1 k)) (+ o 20) 0 0 1 0 0 0)))
	(list
		(ops (name "const") rank n (+ o 1) 64 0 0 0 big)
		(ops (name "addr") rank n (+ o 2) 0 1 0 0 0)
		(ops (name "add") rank n (+ o 3) 64 15 16 0 0)
		(ops (name "add-cells") rank n (+ o 3) 64 13 14 0 0)
		(ops (name "eq") rank n (+ o 5) 0 15 16 0 0)
		(ops (name "zext") rank n (+ o 7) 32 13 0 0 0)
		(ops (name "trunc") rank n (+ o 8) 32 15 0 0 0)
		(ops (name "shl") rank n (+ o 9) 64 15 0 0 3)
		(ops (name "load") rank n (+ o 13) 8 15 0 0 0)
		(shape (name "store") rank n (record (+ o 14) 8 0 15 16 0 0))
		(ops (name "read") rank n (+ o 16) 0 15 16 15 0)
		(shape (name "ask") rank n (record-of (list 14) (+ o 16) 0 13 15 16 15 257))
		(ops (name "mmap") rank n (+ o 18) 0 15 0 0 0)
		(ops (name "mul") rank n (+ o 23) 64 13 16 0 0)
		(ops (name "remu") rank n (+ o 25) 0 15 16 0 0)
		(ops (name "and") rank n (+ o 26) 0 13 16 0 0)
		(ops (name "ashr-by") rank n (+ o 31) 64 13 15 0 0)
		(ops (name "lts") rank n (+ o 33) 64 15 16 0 0)
		(ops (name "rems") rank n (+ o 36) 64 15 16 0 0)
		(ops (name "float-floor") rank n (+ float 0) 64 13 0 0 1) (ops (name "float-max") rank n (+ float 1) 64 13 15 0 5) (ops (name "float-ge") rank n (+ float 2) 64 13 15 0 5)
		(ops (name "float-from") rank n (+ float 3) 64 13 0 0 1) (ops (name "float-to") rank n (+ float 3) 64 13 0 0 3)
		(ops (name "cas") rank n (+ atomic 0) 8 13 15 16 9) (ops (name "fetch-add") rank n (+ atomic 1) 8 13 15 0 9) (ops (name "fetch-and") rank n (+ atomic 1) 8 13 15 0 17)
		(shape (name "fence") rank n (record (+ atomic 2) 0 0 0 0 0 5))
		# arms in arms, by a value and by a comparison
		(shape (name "nested") rank (quotient n 2) (record (+ o 19) 0 0 13 0 0 0) exits)
		(shape (name "compared") rank (quotient (* n 2) 3) (all (record (+ o 6) 0 20 15 16 0 0) (record (+ o 19) 0 0 20 0 0 0)) exits)
		# the 1st arm ends at once
		(shape (name "chain") rank n (all (record (+ o 19) 0 0 13 0 0 0) (record (+ o 22) 0 0 1 0 0 0)))
		(blocks (name "jump-1") rank n (turned 1))
		(blocks (name "jump-12") rank n (turned 12))
		(blocks (name "jump-60") rank (quotient n 4) (turned 60))
		(blocks (name "jump-4000") rank (quotient n 400) (turned 4000))))

(define (object-shapes n)
	# with a collector, for which any 19 blocks do here, so there are as many more
	(define (heaped shape)
		(cons* (string-append "heap-" (car shape)) (cadr shape) (+ (caddr shape) 19)
			(append (cdddr shape) (list (list (all (record up 0 0 (caddr shape) 0 0 0) (record (+ up 1) 64 1 0 0 0 5) (record (+ up 22) 0 0 1 0 0 0)) 19 field-b)))))
	(define few (quotient n 4))
	# v arguments for the one block, W for the other
	(define (unseal v w) (all (record-of (copies 14 64) up 0 0 1 0 0 0) (record-of (copies (+ v w) 13) 113 0 13 1 1 1 v)))
	(define (new v w known?)
		(all (record-of (copies 14 64) up 0 0 1 0 0 0)
			(if known? (all (record (+ up 1) 64 15 0 0 0 5) (record (+ up 1) 64 16 0 0 0 9)) '())
			(record-of (copies (+ v w) 13) 79 0 (if known? 15 13) (if known? 16 14) 1 1 v)))
	(list
		(ops "get" 1 n 75 0 13 14 0 0) (ops "get-known" 1 n 75 0 13 17 0 0) (ops "load-at" 1 n 77 8 13 14 0 0)
		(shape "set" 1 n (record 76 0 0 13 14 14 0)) (shape "store-at" 1 n (record 78 8 0 13 14 14 0))
		(shape "seal" 1 n (record 112 0 0 1 13 14 0)) (blocks "unseal" 1 n (unseal 0 0)) (blocks "unseal-20" 1 (quotient n 2) (unseal 10 10))
		(blocks "new" 1 n (new 0 0 #false)) (blocks "new-known" 1 n (new 0 0 #true)) (blocks "new-20" 1 (quotient n 2) (new 10 10 #false))
		(blocks "new-2000" 1 (quotient n 400) (new 0 2000 #false))
		(heaped (blocks "new" 1 few (new 0 0 #false))) (heaped (blocks "new-known" 1 few (new 0 0 #true))) (heaped (blocks "new-20" 1 (quotient few 4) (new 10 10 #false)))
		# a block of rank 0 at the end of an arm, then the other arm of rank 1
		(heaped (list "arm" 1 3
			(list (all (record up 0 0 0 0 0 0) (record (+ up 1) 1 1 0 0 0 1) (record (+ up 19) 0 0 1 0 0 0) (record (+ up 22) 0 0 1 0 0 0)
				(record 0 0 0 1 0 0 0) (record 1 64 1 0 0 0 1) (record 22 0 0 1 0 0 0) (record (+ up 1) 64 1 0 0 0 1) (record (+ up 22) 0 0 1 0 0 0)
				(record 0 0 0 2 0 0 0) (record 1 64 1 0 0 0 1) (record 22 0 0 1 0 0 0)) 1)))
		(heaped (blocks "new-2000" 1 (max 4 (quotient n 1000)) (new 0 2000 #false)))))

# -- Rank 2

# the blocks of the runtime are only there, 0 to 27; 28 is the start, 29 the body that the program enters, and that may be a constant's target
(define runtime (each 28 (λ (i) (all (record up 0 0 i 0 0 0) (record (+ up 1) 64 1 0 0 0 5) (record (+ up 22) 0 0 1 0 0 0)))))
# as many constants as `run-constants` in ../lisp.myair, and the slot behind them
(define known 55)
(define behind (+ known 1))
# the start with the constants of the runtime and MORE
(define (program more) (all runtime (record 83 0 0 28 0 0 (+ known more)) (each known (λ (i) (record 86 0 0 0 (+ i 1) 0 5)))))
(define enter (record 89 0 0 29 0 0 0))
(define leave (record 98 0 0 1 0 0 0))
(define lambda-29 (record 84 0 0 29 0 0 0))
# the name 2 and a branch on it
(define fork (all (record 92 0 2 1 0 0 0) (record 97 0 0 2 0 0 0)))
(define (bodies name n unit)
	(let ((times (quotient n (records-in unit))))
		(list name 2 (+ times 30) (list (all (program 0) enter lambda-29 leave) 1) (list unit times field-b))))
# bodies with 16 times (F NAME) in an open arm, where NAME is the next one and as many names are there
(define (sets name n f) (bodies name n (all (record 84 0 0 30 0 0 0) fork (each 16 (λ (i) (f (+ i 3)))) leave leave)))
# the constant C, which has the slot `behind`, N times
(define (constants name n c)
	(list name 2 30 (list (program n) 1) (list c n field-c) (list (all enter lambda-29 leave) 1)))
(define (lisp-shapes n)
	(define few (quotient n 8))
	(define rare (quotient n 1000))
	(list
		(constants "l-word" few (record 86 0 0 0 behind 0 5)) (constants "l-pair" few (record 87 0 0 1 behind 1 1))
		(constants "l-octets" few (record-of (list big big 5) 88 0 0 0 behind 0 20)) (constants "l-long-octets" rare (record-of (append (copies 7999 big) '(5)) 88 0 0 0 behind 0 63999))
		(constants "l-integer" few (record-of (list #xFFFFFFFF #xFFFFFFFF) 101 0 0 0 behind 0 10))
		(constants "l-long-integer" rare (record-of (copies 8000 #xFFFFFFFF) 101 0 0 0 behind 0 2))
		(constants "l-symbol" few (record 102 0 0 1 behind 0 0))
		(sets "l-constant" n (λ (z) (record 90 0 z 1 0 0 0)))
		(sets "l-variable" n (λ (z) (record 91 0 z 0 5 0 0))) (sets "l-outwards" (quotient n 8) (λ (z) (record-of (copies 40 0) 91 0 z 0 5 0 0)))
		(sets "l-is-false" n (λ (z) (record 92 0 z 1 0 0 0)))
		(sets "l-closure" few (λ (z) (record-of (copies z 0) 93 0 z 29 0 0 2)))
		(sets "l-bind" few (λ (z) (record-of (copies z 0) 100 0 z 0 1 0 0)))
		(sets "l-frame" few (λ (z) (record-of (append (copies 9 1) (copies z 0)) 96 0 z 29 0 0 9)))
		(sets "l-group" few (λ (z) (all (record-of (copies z 0) 94 0 z 0 0 0 1) (record-of (copies (+ z 1) 0) 95 0 0 29 z 1 2))))
		(bodies "l-return" n (all (record 84 0 0 30 0 0 0) leave))
		(bodies "l-apply" few (all (record 84 0 0 30 0 0 0) (record-of '(0 1 0 1 0 0) 99 0 0 0 1 0 4)))
		(bodies "l-rest" few (all (record-of (copies 60 0) 85 0 0 30 0 0 0) leave))
		(bodies "l-long-outwards" (* 3 rare) (all (record 84 0 0 30 0 0 0) (record-of (copies 4000 0) 91 0 2 0 5 0 0) leave))
		(bodies "l-long-apply" (* 2 rare) (all (record 84 0 0 30 0 0 0) (record-of (copies 4002 0) 99 0 0 0 1 0 4000)))
		(bodies "l-long-rest" (* 2 rare) (all (record-of (copies 4000 0) 85 0 0 30 0 0 0) leave))
		# all the lambdas of 1 group, in an open arm
		(list "l-lambda" 2 30
			(list (all (program 0) enter lambda-29 fork (record-of (copies 3 0) 94 0 3 0 0 0 few)) 1)
			(list (record-of (copies 4 0) 95 0 0 29 3 1 2) few field-d)
			(list leave 2))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (dir (car args)) (n (string->number (cadr args) 10)) (shapes (append (low-shapes n 0) (low-shapes n 1) (object-shapes n) (lisp-shapes n))))
		(define (piece p)
			(all (words (list (length (car p)) (cadr p) (length (cddr p)))) (words (cddr p)) (car p)))
		(for-each
			(λ (s)
				(write-file (sys-fs sys) (string-append dir "/" (car s))
					(foldr (λ (p r) (append (piece p) r)) '()
						(cons (list (words (list 1 (caddr s) (cadr s) 0 (if (string=? (list->string (take (string->list (string-append (car s) "     ")) 5)) "heap-") 1 0) 0 0 0)) 1) (cdddr s)))))
			shapes)
		(write-file (sys-fs sys) (string-append dir "/shapes")
			(string->bytes
				(foldr string-append ""
					(map (λ (s) (string-append (car s) " " (str (cadr s)) " " (str (fold + 0 (map (λ (p) (* (cadr p) (records-in (car p)))) (cdddr s)))) "\n")) shapes))))
		0))
