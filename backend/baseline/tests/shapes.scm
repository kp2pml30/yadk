# Large inputs of 1 kind each, as pieces to repeat: for each shape DIR/SHAPE.plan has a line OCTETS TIMES NUMBER-OF-RECORDS for each piece,
# and DIR/SHAPE.pieces the pieces, 1 behind the other, for shape.sh. The octets are worst cases: 12 registers with values that are still
# needed, constants of 64 bits, arms that stay open. Shapes with long lists have fewer than RECORDS, so that the code fits for 1,000,000
# Usage: ya-elab -I . shapes.scm DIR RECORDS

(import (owl toplevel) (ya sys))

(define (word n) (let loop ((i 0) (n n)) (if (= i 8) '() (cons (modulo n 256) (loop (+ i 1) (quotient n 256))))))
(define (words l) (foldr (λ (n r) (append (word n) r)) '() l))
(define (record-of l op n a b c d v) (words (append (list op n (length l) a b c d v) l)))
(define (record . fields) (apply record-of (cons '() fields)))
(define (cons* . xs) (let loop ((xs xs)) (if (null? (cdr xs)) (car xs) (cons (car xs) (loop (cdr xs))))))
(define (copies n x) (map (λ (_) x) (iota 0 1 n)))
(define (all . rs) (foldr append '() rs))

(define up 23)
(define any (expt 2 63))
(define big (- (expt 2 63) 1))
(define names 64)
# a record for each of 64 names from 20 on: more than registers
(define (with-names f) (foldr (λ (i r) (append (f (+ i 20)) r)) '() (iota 0 1 names)))

# A shape is (NAME RANK BLOCKS PIECE ...), where PIECE is (OCTETS . TIMES), and block 0 goes to block 1 with 14 values, which are of 64 bits:
# 1 to 12 in registers, 13 and 14 in cells. 15 to 17 are constants
(define (shape name rank n unit records . after)
	(let ((o (if (= rank 0) 0 up)) (times (quotient n records)))
		(cons* name rank 2
			(cons
				(all (record o 0 0 0 0 0 0) (record (+ o 1) 64 1 0 0 0 big) (record-of (copies 14 1) (+ o 20) 0 0 1 0 0 0)
					(record-of (copies 14 64) o 0 0 0 0 0 0) (record (+ o 1) 64 15 0 0 0 big) (record (+ o 1) 64 16 0 0 0 (- big 1)) (record (+ o 1) 64 17 0 0 0 5)
					# an open arm, so that all changes are kept
					(record (+ o 19) 0 0 13 0 0 0))
				1)
			(cons unit times)
			(if (null? after) (list (cons (record (+ o 22) 0 0 1 0 0 0) 2)) ((car after) times)))))
(define (ops name rank n op . fields) (shape name rank n (with-names (λ (x) (apply record (cons* op (car fields) x (cdr fields))))) names))
# blocks of 1 kind behind that
(define (blocks name rank n unit records)
	(let ((o (if (= rank 0) 0 up)) (times (quotient n records)))
		(list name rank (+ times 1) (cons (all (record o 0 0 0 0 0 0) (record (+ o 22) 0 0 1 0 0 0)) 1) (cons unit times))))

(define (shapes n)
	(define (list-of k) (map (λ (i) (+ 1 (modulo (+ i 1) k))) (iota 0 1 k)))
	# a block of k parameters that goes to the next one with all of them, each at the place before
	(define (turned rank k)
		(let ((o (if (= rank 0) 0 up)))
			(all (record-of (copies k (if (= rank 0) 64 any)) o 0 0 0 0 0 0) (record-of (list-of k) (+ o 20) 0 0 1 0 0 0))))
	(define (new v w known?)
		(all (record-of (copies 14 64) up 0 0 0 0 0 0)
			(if known? (all (record (+ up 1) 64 15 0 0 0 5) (record (+ up 1) 64 16 0 0 0 9)) '())
			(record-of (copies (+ v w) 13) 51 0 (if known? 15 13) (if known? 16 14) 1 1 v)))
	(append
		(foldr append '()
			(map
				(λ (rank)
					(define o (if (= rank 0) 0 up))
					(define (name s) (string-append (if (= rank 0) "" "o-") s))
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
						(shape (name "store") rank n (record (+ o 14) 8 0 15 16 0 0) 1)
						(ops (name "read") rank n (+ o 16) 0 15 16 15 0)
						(ops (name "mmap") rank n (+ o 18) 0 15 0 0 0)
						# arms in arms, by a value and by a comparison
						(shape (name "nested") rank (quotient n 2) (record (+ o 19) 0 0 13 0 0 0) 1
							(λ (times) (list (cons (record (+ o 22) 0 0 1 0 0 0) (+ times 2)))))
						(shape (name "compared") rank (quotient (* n 2) 3) (all (record (+ o 6) 0 20 15 16 0 0) (record (+ o 19) 0 0 20 0 0 0)) 2
							(λ (times) (list (cons (record (+ o 22) 0 0 1 0 0 0) (+ times 2)))))
						# the 1st arm ends at once
						(shape (name "chain") rank n (all (record (+ o 19) 0 0 13 0 0 0) (record (+ o 22) 0 0 1 0 0 0)) 2)
						(blocks (name "jump-1") rank n (turned rank 1) 2)
						(blocks (name "jump-12") rank n (turned rank 12) 2)
						(blocks (name "jump-60") rank (quotient n 4) (turned rank 60) 2)
						(blocks (name "jump-4000") rank (quotient n 400) (turned rank 4000) 2)))
				'(0 1)))
		(list
			(ops "get" 1 n 47 0 13 14 0 0) (ops "get-known" 1 n 47 0 13 17 0 0) (ops "load-at" 1 n 49 8 13 14 0 0) (shape "set" 1 n (record 48 0 0 13 14 14 0) 1)
			(shape "store-at" 1 n (record 50 8 0 13 14 14 0) 1)
			(blocks "new" 1 n (new 0 0 #false) 2) (blocks "new-known" 1 n (new 0 0 #true) 4) (blocks "new-20" 1 (quotient n 2) (new 10 10 #false) 2)
			(blocks "new-2000" 1 (quotient n 400) (new 0 2000 #false) 2))))

# how many records the octets are
(define (records-in l)
	(if (null? l) 0 (+ 1 (records-in (drop l (+ 64 (* 8 (+ (list-ref l 16) (* 256 (list-ref l 17))))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (dir (car args)) (n (string->number (cadr args) 10)))
		(define (number k) (number->string k 10))
		(define (planned p k) (string-append (number (length (car p))) " " (number (cdr p)) " " (number k) "\n"))
		(for-each
			(λ (s)
				(lets ((path (string-append dir "/" (car s))) (header (cons (words (list 1 (caddr s) (cadr s) 0 0 0 0 0)) 1)) (pieces (cons header (cdddr s))))
					(write-file (sys-fs sys) (string-append path ".pieces") (foldr (λ (p r) (append (car p) r)) '() pieces))
					(write-file (sys-fs sys) (string-append path ".plan")
						(string->bytes (foldr string-append "" (cons (planned header 0) (map (λ (p) (planned p (records-in (car p)))) (cdddr s))))))))
			(shapes n))
		0))
