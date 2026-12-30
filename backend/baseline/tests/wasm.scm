# Bottom programs as records whose WASM can run: DIR/N.run, which has to do the same as the ELF, DIR/N.refused, and DIR/hang.wait, which never
# ends. rN are COUNT random ones of all ops but the calls of Linux, with the right widths, where blocks stand in the open arms of others.
# They end with 8 octets of output, made of all that they computed
# Usage: ya-elab -I . wasm.scm DIR COUNT SEED

(import (owl toplevel) (ya sys) (backend baseline tests records))

(define (rec-of list op n a b c d v) (append (cons op (cons n (cons (length list) (cons a (cons b (cons c (cons d (cons v '())))))))) list))
(define (rec . fields) (apply rec-of (cons '() fields)))
(define (const n x v) (rec 1 n x 0 0 0 v))
(define (block-of b widths) (rec-of widths 0 0 0 b 0 0 0))
(define (block b . widths) (block-of b widths))
(define (jump-to b xs) (rec-of xs 20 0 0 b 0 0 0))
(define (jump b . xs) (jump-to b xs))
(define (exit x) (rec 22 0 0 x 0 0 0))
(define (branch x) (rec 19 0 0 x 0 0 0))
(define (upto n f) (map f (iota 0 1 n)))
(define (all l) (foldr append '() l))

# -- Random programs. In a block with parameters 1 is what was computed so far and 2 the address of a page, neither of which is set in
# another way. E are the names in scope, (NAME . WIDTH), but for 2

(define factor 6364136223846793005)
(define widths '(1 7 8 31 32 32 33 63 64 64 64))
(define new-names (append (iota 3 1 40) '(0 0 126 127 128 129 4095)))
(define (edges n) (let ((h (expt 2 (- n 1)))) (list 0 1 (- h 1) h (- (* 2 h) 1) (quotient (* 2 h) 3))))
(define (bind x w e) (cons (cons x w) (filter (λ (b) (not (= (car b) x))) e)))
(define (of-width w e) (filter (λ (b) (= (cdr b) w)) e))
# name x of W bits into 1
(define (mixed x w) (list (rec 7 64 4090 x 0 0 0) (const 64 4091 factor) (rec 23 64 1 1 4091 0 0) (rec 28 0 1 1 4090 0 0)))
# records, the width of x that they set
(define (an-op x e s)
	(lets ((k s (pick s 27)) (b s (choose s e)) (y (car b)) (w (cdr b)) (c s (choose s (of-width w e))) (z (car c)) (n s (choose s widths))
			(v s (choose s (edges n))) (r s (pick s (expt 2 30))) (shift s (pick s 70)) (o s (pick s 3)) (wide? (or (= w 32) (= w 64))))
		(define (is w . rs) (values rs w s))
		# 4092 is a divisor from 1 to 65535
		(define (divided op n)
			(is w (const w 4093 65535) (rec 26 0 4092 z 4093 0 0) (const w 4093 1) (rec 27 0 4092 4092 4093 0 0) (rec op n x y 4092 0 0)))
		(cond
			((< k 2) (is n (const n x v)))
			((= k 2) (is n (const n x (modulo (* r factor) (expt 2 n)))))
			((= k 3) (is w (rec 3 w x y z 0 0)))
			((= k 4) (is w (rec 4 w x y z 0 0)))
			((= k 5) (is w (rec 23 w x y z 0 0)))
			((= k 6) (is 1 (rec 5 0 x y z 0 0)))
			((= k 7) (is 1 (rec 6 0 x y z 0 0)))
			((= k 8) (is (max n w) (rec 7 (max n w) x y 0 0 0)))
			((= k 9) (is (min n w) (rec 8 (min n w) x y 0 0 0)))
			((= k 10) (is w (rec 9 w x y 0 0 shift)))
			((= k 11) (is w (rec 10 0 x y 0 0 shift)))
			((< k 15) (is w (rec (+ 26 o) 0 x y z 0 0)))
			((= k 15)
				(is 8 (const 64 4092 (* 8 (modulo r 500))) (rec 3 64 4092 2 4092 0 0) (rec 14 8 0 4092 y 0 0) (rec 13 1 x 4092 0 0 0)))
			((= k 16)
				(is 64 (const 64 4092 (modulo r 4000)) (rec 3 64 4092 4092 2 0 0) (rec 14 8 0 4092 y 0 0) (rec 14 (expt 2 o) 0 4092 z 0 0) (rec 13 8 x 4092 0 0 0)))
			((= k 26)
				(is (* 8 (expt 2 o)) (const 64 4092 (modulo r 4000)) (rec 3 64 4092 4092 2 0 0) (rec 14 8 0 4092 y 0 0) (rec 13 (expt 2 o) x 4092 0 0 0)))
			((not wide?) (is n (const n x v)))
			((< k 20) (is w (rec (+ 29 o) w x y z 0 0)))
			((= k 20) (is w (rec 32 w x y 0 0 shift)))
			((= k 21) (is 1 (rec 33 w x y z 0 0)))
			((= k 22) (if (= w 32) (is 64 (rec 34 64 x y 0 0 0)) (is 64 (rec 11 0 x y 0 0 0))))
			((= k 23) (divided (+ 24 (modulo o 2)) 0))
			(else (divided (+ 35 (modulo o 2)) w)))))
(define (ops n e s)
	(if (= n 0) (values '() e s)
		(lets ((x s (choose s new-names)) (rs w s (an-op x e s)) (more e s (ops (- n 1) (bind x w e) s)))
			(values (append rs (append (mixed x w) more)) e s))))
# a jump from block I to a later one, of which TYPES has the parameters behind the first 2, or #false if there are none at all
(define (an-end i e types s)
	(lets ((n (length types)) (t s (pick s (- n i 1))) (t (+ i 1 t)) (ws (list-ref types t)) (how s (pick s 3)))
		(define (given ws s)
			(if (null? ws) (values '() '() s)
				(lets ((ok (of-width (car ws) e)) (b s (choose s (if (null? ok) '((4000 . 0)) ok))) (own (+ 3900 (length ws))) (rs xs s (given (cdr ws) s)))
					(if (null? ok) (values (cons (const (car ws) own 1) rs) (cons own xs) s) (values rs (cons (car b) xs) s)))))
		(lets ((rs xs s (given (or ws '()) s)) (xs (if ws (cons 1 (cons 2 xs)) '())))
			(values
				(append rs
					(case how
						((0) (list (rec 2 0 4088 t 0 0 0) (rec-of xs 21 0 0 4088 0 0 0)))
						((1) (list (rec 2 0 4088 t 0 0 0) (rec 11 0 4087 4088 0 0 0) (rec 12 0 4086 4087 0 0 0) (rec-of xs 21 0 0 4086 0 0 0)))
						(else (list (jump-to t xs)))))
				s))))
# the first N blocks of TODO, and those of it that stand in their arms; then what is left of TODO
(define (some-blocks n types todo s)
	(define (body i e depth todo s)
		(lets ((n s (pick s 12)) (rs e s (ops n e s)) (k s (pick s 3)))
			(if (or (= depth 0) (= k 0))
				(lets ((end s (an-end i e types s))) (values (append rs end) todo s))
				(lets ((y s (choose s e)) (z s (choose s (of-width (cdr y) e))) (o s (pick s 2)) (e (bind 41 1 e)) (a todo s (body i e (- depth 1) todo s))
						(n s (pick s 3)) (between todo s (several n todo s)) (b todo s (body i e (- depth 1) todo s)))
					(values (append rs (cons (rec (+ 5 o) 0 41 (car y) (car z) 0 0) (cons (branch 41) (append a (append between b))))) todo s)))))
	(define (a-block i todo s)
		(let ((ws (list-ref types i)))
			(cond
				((= i (- (length types) 1))
					(values
						(list (block i 64 64) (rec 14 8 0 2 1 0 0) (const 64 3 1) (const 64 4 8) (rec 17 0 5 3 2 4 0) (rec 8 6 6 1 0 0 0) (exit 6))
						todo s))
				(ws
					(lets ((d s (pick s 5)) (rs todo s (body i (cons '(1 . 64) (zip cons (iota 3 1 (+ 3 (length ws))) ws)) d todo s)))
						(values (cons (block-of i (cons 64 (cons 64 ws))) rs) todo s)))
				(else
					(lets ((d s (pick s 5)) (rs todo s (body i '((1 . 64)) d todo s)))
						(values (append (list (block i) (const 64 3 4096) (rec 18 0 2 3 0 0 0) (const 64 1 factor)) rs) todo s))))))
	(define (several n todo s)
		(if (or (= n 0) (null? todo)) (values '() todo s)
			(lets ((a todo s (a-block (car todo) (cdr todo) s)) (b todo s (several (- n 1) todo s))) (values (append a b) todo s))))
	(several n todo s))
(define (random-types n s)
	(if (= n 0) (values '() s)
		(lets ((k s (choose s '(#false 0 1 2 5 12 40 130))) (r s (random-types (- n 1) s)))
			(if k
				(let loop ((k k) (ws '()) (s s)) (if (= k 0) (values (cons ws r) s) (lets ((w s (choose s widths))) (loop (- k 1) (cons w ws) s))))
				(values (cons #false r) s)))))
(define (random-program s)
	(lets ((n s (pick s 10)) (types s (random-types n s)) (types (cons #false (append types '(())))) (n (length types)) (turn s (pick s (- n 1)))
			(rest (iota 1 1 n)) (rs todo s (some-blocks n types (cons 0 (append (list-tail rest turn) (take rest turn))) s)))
		(values (raw-records n 0 rs) s)))

# -- Others

# arms in arms, where a block follows the end of each: the 2nd arm at 2/3 of the depth jumps to the one in front of it
(define (deep n)
	(raw-records (+ n 1) 0
		(append (list (block 0) (const 64 1 (quotient (* 2 n) 3)))
			(append (all (upto n (λ (i) (list (const 64 2 i) (rec 6 0 3 2 1 0 0) (branch 3)))))
				(append (list (exit 1))
					(all (upto n (λ (i) (list (block (+ i 1) 64) (const 64 2 7) (rec 3 64 1 1 2 0 0) (rec 8 6 1 1 0 0 0) (exit 1) (jump (+ i 1) 2))))))))))
# copies stdin; 1 after an error of a call, 3 without memory
(define copy
	(raw-records 4 0
		(list (block 0) (const 64 1 65536) (rec 18 0 2 1 0 0 0) (const 64 3 (expt 2 47)) (rec 6 0 4 2 3 0 0) (branch 4) (jump 1 2) (const 64 5 3) (exit 5)
			(block 1 64) (const 64 2 0) (const 64 3 65536) (rec 16 0 4 2 1 3 0) (rec 6 0 5 3 4 0 0) (rec 5 0 6 4 2 0 0)
			(branch 5) (const 64 7 1) (exit 7) (branch 6) (exit 2) (jump 2 1 1 4)
			(block 2 64 64 64) (const 64 4 1) (rec 17 0 5 4 2 3 0) (rec 6 0 6 3 5 0 0) (branch 6) (exit 4) (rec 3 64 2 2 5 0 0) (rec 4 64 3 3 5 0 0) (const 64 7 0)
			(rec 5 0 6 3 7 0 0) (branch 6) (jump 1 1) (jump 2 1 2 3) (block 3) (const 64 1 0) (exit 1))))
# a file that isn't open: 2^64 - errno, which is another one for each host
(define no-file
	(raw-records 1 0 (list (block 0) (const 64 1 99) (rec 17 0 2 1 1 1 0) (const 64 3 (- (expt 2 64) 4096)) (rec 6 0 4 3 2 0 0) (exit 4))))
# more memory than there is, which fails on each host in its way
(define too-much
	(raw-records 1 0 (list (block 0) (const 64 1 (expt 2 62)) (rec 18 0 2 1 0 0 0) (const 64 3 (- (expt 2 64) 12)) (rec 5 0 4 2 3 0 0) (exit 4))))
(define (ends x) (raw-records 1 0 (list (block 0) (const 64 4095 x) (exit 4095))))
# the last of N parameters, from the name before 4095
(define (many n)
	(raw-records 2 0 (list (block 0) (const 64 4094 9) (const 64 4095 5) (jump-to 1 (append (upto (- n 1) (λ (_) 4094)) '(4095))) (block-of 1 (upto n (λ (_) 64))) (exit n))))
# a name that is a constant in turn, and a number that isn't one: 1 local
(define turns
	(raw-records 1 0
		(append (list (block 0) (const 64 1 1))
			(append (all (upto 60000 (λ (i) (list (const 64 0 (modulo i 7)) (rec 3 64 0 0 1 0 0))))) (list (exit 0))))))
# accesses of 1, 2, 4 and 8 octets in a program of rank 0 or 1: 100 if each load has the octets that the stores left. `filler` lets the names take other registers
(define (narrow rank)
	(define up (* 37 rank))
	(define (op o . fields) (apply rec (cons (+ up o) fields)))
	(define (filler from) (upto 7 (λ (i) (op 7 64 (+ from i) 1 0 0 0))))
	(define (store n at v) (append (filler 100) (list (op 1 64 3 0 0 0 at) (op 3 64 3 2 3 0 0) (op 1 64 4 0 0 0 v) (op 3 64 4 4 1 0 0) (op 14 n 0 3 4 0 0))))
	# 1 stays 0 as long as all is right
	(define (load n at want)
		(append (filler 110)
			(list (op 1 64 3 0 0 0 at) (op 3 64 3 2 3 0 0) (op 13 n 5 3 0 0 0) (op 7 64 6 5 0 0 0) (op 1 64 7 0 0 0 want) (op 28 0 8 6 7 0 0) (op 27 0 1 1 8 0 0))))
	(raw-records 2 rank
		(append (list (op 0 0 0 0 0 0 0) (op 1 64 2 0 0 0 4096) (op 18 0 1 2 0 0 0) (op 1 64 2 0 0 0 0) (rec-of '(2 1) (+ up 20) 0 0 1 0 0 0) (rec-of '(64 64) (+ up 0) 0 0 1 0 0 0))
			(append
				(all
					(list (store 8 8 #xF1F2F3F4F5F6F7F8) (store 8 16 #x0123456789ABCDEF) (store 8 24 #x1111111111111111)
						(load 1 8 #xF8) (load 2 8 #xF7F8) (load 4 8 #xF5F6F7F8) (load 8 8 #xF1F2F3F4F5F6F7F8) (load 2 15 #xEFF1) (load 4 13 #xEFF1F2F3)
						(store 1 9 #xAAAAAAAAAAAAAABB) (load 8 8 #xF1F2F3F4F5F6BBF8) (store 2 11 #xAAAAAAAAAAAACCDD) (load 8 8 #xF1F2F3CCDDF6BBF8)
						(store 4 14 #xAAAAAAAA99887766) (load 8 8 #x7766F3CCDDF6BBF8) (load 8 16 #x0123456789AB9988) (load 8 24 #x1111111111111111)))
				(list (op 1 64 3 0 0 0 0) (op 5 0 4 1 3 0 0) (op 19 0 0 4 0 0 0) (op 1 64 5 0 0 0 100) (op 22 0 0 5 0 0 0) (op 1 64 5 0 0 0 1) (op 22 0 0 5 0 0 0))))))
# what isn't set is 0
(define unset (raw-records 1 0 (list (block 0) (exit 0))))
(define (ask v) (raw-records 1 0 (list (block 0) (const 64 1 0) (rec 16 0 2 1 1 1 v) (exit 1))))
(define (listed v) (raw-records 1 0 (list (block 0) (const 64 1 0) (rec-of '(1) 16 0 2 1 1 1 v) (exit 1))))
(define runs
	(list (cons "deep" (deep 3000)) (cons "copy" copy) (cons "no-file" no-file) (cons "end-0" (ends 0)) (cons "end-1" (ends 1)) (cons "end-125" (ends 125))
		(cons "many-1" (many 1)) (cons "many-127" (many 127)) (cons "many-128" (many 128)) (cons "many-1000" (many 1000)) (cons "turns" turns) (cons "unset" unset)
		(cons "read" (ask 0)) (cons "too-much" too-much) (cons "narrow-0" (narrow 0)) (cons "narrow-1" (narrow 1))))
(define refused
	(list (cons "no-list" (ask 3)) (cons "exit" (listed 2)) (cons "import-9" (listed 9)) (cons "path_open-1" (listed 3)) (cons "fd_seek-1" (listed 6)) (cons "many-1001" (many 1001))
		(cons "fd_read-1" (listed 0))
		(cons "indirect-1001" (raw-records 1 0 (list (block 0) (rec 2 0 1 0 0 0 0) (rec-of (upto 1001 (λ (_) 1)) 21 0 0 1 0 0 0))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (dir (car args)) (count (string->number (cadr args) 10)))
		(define (write name end l) (write-file (sys-fs sys) (string-append dir "/" name end) l))
		(let loop ((i 0) (s (next (string->number (caddr args) 10))))
			(if (< i count) (lets ((p s (random-program s))) (write (string-append "r" (number->string i 10)) ".run" p) (loop (+ i 1) s))))
		(for-each (λ (p) (write (car p) ".run" (cdr p))) runs)
		(for-each (λ (p) (write (car p) ".refused" (cdr p))) refused)
		(write "hang" ".wait" (ends 126))
		0))
