# What holds at the start of each block from `compile` to the first `next`, for a program of rank 0 that becomes an ELF. All by hand, in the expressions of shape.scm
#
# What a parameter is, is a fact, also where the walk has a number for it. A fact (is E E) is on a word, whose value is known from then on; (table FIELD SIZE N) says that
# the words there are at most N, and (rows) that the table `rows` is written. A fact holds from the block on that it is given with, so each block has all of those before
(define-library (backend baseline proof start-shape)
	(import (owl toplevel)
		(only (backend baseline proof facts) number-of)
		(only (backend baseline proof certificates) with-pointers)
		(only (backend baseline proof shape) expression all-facts the-pointers)
		(only (backend baseline proof shape-facts) shape-facts))
	(export start? start-base start-target start-shapes start-pointers start-splits last-start head-words)
	(begin
		(define str string-append)
		(define (sym . parts) (string->symbol (list->string (string->list (foldr str "" parts)))))
		(define size '(- Stop In))
		(define room '(- End A))
		(define records '(lshr 6 (- Stop In)))
		(define code-at (number-of "blc_code-at"))
		(define most-code (- (expt 2 31) code-at))
		(define (zeros . xs) (map (λ (x) (cons x 0)) xs))
		# how the arena is split up: parts.myair has the numbers
		(define start-splits
			(all-facts
				(list '(= Blocks (+ A "blc_size_arena")) (list '= 'Opens (list '+ 'Blocks (list '* 16 records) 48)) (list '= 'Opens-end (list '+ 'Opens (list '* 512 records) 832))
					(list '= 'Out (list '+ 'Opens-end (list '* 4096 records) 4912)) (list '<= (list '+ 'Out (list '* 2048 records) 15469) 'End))))

		(define header-blocks '(word (+ In 8)))
		# the number of blocks is one that the header may have, or else it is refused
		(define counted (list 'when (list 'lt (list 'sub header-blocks 1) records) (list '= 'Count header-blocks)))
		(define order-word #xBA98276FED53)
		(define (nibble i) (remainder (quotient order-word (expt 16 i)) 16))
		(define (order-at i) (list '@ "order" (* 8 i)))
		# the frame with what `compile` still needs behind `head`
		(define (frame n) (list '@ "head-frame" n))
		(define head-words
			(list '(0 . #x10102464C457F) '(8 . 0) '(16 . #x1003E0002) '(24 . #x4000B0) '(32 . 64) '(40 . 0) '(48 . #x38004000000000) '(56 . 2) '(64 . #x600000001) '(72 . 0) '(80 . #x200000) '(88 . #x200000)
				'(96 . 0) '(104 . #x10000) '(112 . #x1000) '(120 . #x500000001) '(128 . 0) '(136 . #x400000) '(144 . #x400000) '(168 . #x1000) '(176 . #xBC00200000BB) '(184 . #x21)))

		# (BLOCK PARAMETERS FACTS-FROM-HERE-ON FACTS-HERE)
		(define (in-1st-half x1 at) (append (list (cons 'x1 x1) '(x3 . In) (cons 'x4 size) (cons 'x5 room)) (append (zeros 'x6 'x7 'x8) (if at (list (cons 'x9 (list '+ 'A at))) '()))))
		(define sized (append (list '(x3 . In) (cons 'x4 size) (cons 'x5 room)) (append (zeros 'x6 'x7) (list '(x8 . Count) (cons 'x9 records)))))
		(define (cleared out) (append (zeros 'x3 'x4) (list (cons out 'Out))))
		(define fill-steps
			(map
				(λ (i)
					(list (sym "fill_order_" (number->string i)) (ilist (cons 'x1 i) (cons 'x2 (quotient order-word (expt 16 i))) (append (zeros 'x4 'x5) '((x6 . Out))))
						(if (= i 0) '((is (@ "head") 0)) (list (list 'is (order-at (- i 1)) (nibble (- i 1))))) '((is (@ "pos") Out))))
				(iota 0 1 13)))
		(define steps
			(append
				(list
					(list 'compile (list '(x2 . In) (cons 'x3 size) (cons 'x4 room))
						'((is (@ "current") 0) (is (@ "held-x") 0) (is (@ "held-y") 0) (is (@ "held-z") 0) (is (@ "current" "work_front") 0) (is (@ "current" "work_shift") 0) (table "places" 65536 0))
						(list '(is (word (+ In 16)) 0) '(is (word (+ In 24)) 0) counted))
					(list 'compile_1664 (append (list '(x2 . In) (cons 'x3 size) (cons 'x4 room)) (zeros 'x5)) '((is (@ "records") 0) (is (@ "rank") 0) (is (@ "lowest") 0) (is (@ "ops") 37)) (list '(is (word (+ In 24)) 0) counted))
					(list 'compile_1660 (append (list '(x2 . In) (cons 'x3 size) (cons 'x4 room)) (zeros 'x5 'x6 'x7)) '() (list counted))
					(list 'compile_1657 (in-1st-half 37 "final") '() (list counted))
					(list 'compile_1654 (in-1st-half most-code "longest") '((is (@ "final") 37)) (list counted))
					(list 'compile_1651 (in-1st-half (expt 2 40) "heap-size") (list (list 'is '(@ "longest") most-code)) (list counted))
					(list 'compile_1648 (in-1st-half (expt 2 31) "code-end") (list (list 'is '(@ "heap-size") (expt 2 40))) (list counted))
					(list 'compile_1646 (in-1st-half code-at "code-from") (list (list 'is '(@ "code-end") (expt 2 31))) (list counted))
					(list 'compile_1643 (in-1st-half most-code "code-room") (list (list 'is '(@ "code-from") code-at)) (list counted))
					(list 'compile_1638 (in-1st-half 0 #false) (list (list 'is '(@ "code-room") most-code)) (list counted))
					(list 'compile_1629 (append (list '(x2 . In) (cons 'x3 size) (cons 'x4 room) '(x8 . Count) (cons 'x9 records)) (zeros 'x5 'x6 'x7 'x10)) (list '(is (@ "shift") 0) (list '= 'Count header-blocks)) '())
					(list 'compile_1625 (append (list '(x2 . In) (cons 'x3 size) (cons 'x4 room) '(x8 . Count) (cons 'x9 records)) (zeros 'x5 'x6 'x7)) '((is (@ "heap") 0)) '((<= x10 1)))
					(list 'compile_1624 (append (in-1st-half 0 #false) (list '(x9 . Count) (cons 'x10 records) '(x11 . (+ A "marked")))) '() '())
					(list 'clear_header (append (cdr (in-1st-half 0 #false)) (list '(x9 . Count) (cons 'x10 records))) '((is (@ "marked") 0)) '((<= x1 8)))
					(list 'compile_1619 (cons '(x1 . 0) sized) '() '())
					(list 'compile_1608 (append (list (cons 'x1 (list '+ (list '* 4096 records) 4912)) '(x10 . 0) '(x11 . (- Opens-end A))) sized) '() '())
					(list 'compile_1597 (append (list (cons 'x1 (list '+ (list '* 2048 records) 15469)) '(x10 . 0) '(x11 . (- Out A))) sized) '() '())
					(list 'compile_1590 (append (list (cons 'x1 (list '+ (list '* 2048 records) 15469)) '(x10 . 0) '(x11 . (- Out A))) sized) '() '())
					(list 'compile_1579 (append (list '(x1 . (- Out Opens-end)) (cons 'x3 room) '(x6 . Blocks) '(x7 . Opens-end)) (zeros 'x4 'x5))
						(append (list '(is (@ "stop") Stop) '(is (@ "next") (+ In 64)) '(is (@ "blocks") Blocks) (list 'is '(@ "blocks-end") (list '+ (list '* 2 records) 3)) '(is (@ "block-count") Count) '(is (@ "given") Count))
							(append (map (λ (f) (list 'is (list '@ f) 0)) '("blocks-seen" "stage" "lambda" "lambda-end" "body" "last-block" "gen" "scope" "wide" "held"))
								'((is (@ "top") (+ A "stack")) (is (@ "opens") Opens) (is (@ "open") Opens) (is (@ "opens-end") Opens-end) (is (@ "change") Opens-end))))
						'())
					(list 'clear_blocks (append (cleared 'x6) '((x5 . Blocks))) '((is (@ "changes-end") Out) (is (@ "out") Out) (is (@ "out-end") End)) (list '(is (@ "pos") Out) (list '<= 'x1 (list '+ (list '* 2 records) 3))))
					(list 'clear_names (cleared 'x5) '() '((is (@ "pos") Out) (<= x1 4096)))
					(list 'no_shapes (cleared 'x5) '((is (@ "entry-count") 0) (is (@ "next-entry") 8)) '((is (@ "pos") Out) (<= x1 512)))
					(list 'no_hashes (cleared 'x5) '() '((is (@ "pos") Out) (<= x1 1024))))
				(append fill-steps
					(list
						(list 'compile_1355 (append (zeros 'x2 'x3) '((x4 . Out))) '((rows)) '((is (@ "pos") Out)))
						(list 'compile_lift_used_860 (cleared 'x5) '() '((is (@ "pos") Out) (<= x1 37)))
						(list 'compile_float_used_860 (cleared 'x5) '() '((is (@ "pos") Out) (<= x1 2)))
						(list 'compile_object_used_860 (cleared 'x5) '() '((is (@ "pos") Out) (<= x1 137)))
						(list 'head '() (list (list 'is (frame 0) 'bln_compile_1331) (list 'is (frame 8) 0) (list 'is (frame 16) 0) (list 'is (frame 24) 'Out)) '((is (@ "pos") Out)))
						(list 'compile_1331 '() (cons '(is (@ "pos") (+ Out 186)) (map (λ (w) (list 'is (list 'word (list '+ 'Out (car w))) (cdr w))) head-words)) '())
						(list 'compile_1330 (append (zeros 'x2 'x3) '((x4 . Out))) '() '())
						(list 'compile_1252 '() '() '())
						(list 'start_next '() '((is (@ "item") (+ A "current"))) '())))))
		(define last-start 'start_next)

		# blocks of the loop that the start goes to, too: here they are others
		(define shared '(refused digits refused_18))
		(define (start-name b) (sym "start_" (symbol->string b)))
		(define bases (append (map (λ (b) (cons (start-name b) b)) (cons 'next shared)) (map (λ (s) (cons (car s) 'fill_order)) fill-steps)))
		(define names (fold (λ (ff s) (put ff (car s) #true)) (fold (λ (ff b) (put ff (car b) #true)) empty bases) steps))
		(define (start? name) (get names name #false))
		(define (start-base name) (let ((b (assq name bases))) (if b (cdr b) name)))
		# which one it is when NAME goes to BASE
		(define (start-target name base)
			(define (behind i) (sym "fill_order_" (number->string i)))
			(cond
				((or (eq? base 'next) (memq base shared)) (start-name base))
				((not (eq? base 'fill_order)) base)
				((eq? name 'no_hashes) (behind 0))
				(else (let loop ((i 0)) (if (eq? name (behind i)) (behind (+ i 1)) (loop (+ i 1)))))))
		(define (as-pointers ps) (map (λ (p) (cons (expression (car p)) (expression (cdr p)))) ps))
		(define start-pointers
			(fold (λ (ff b) (put ff (start-name b) (get the-pointers b '()))) (fold (λ (ff s) (put ff (car s) (as-pointers (cadr s)))) empty steps) shared))
		# as in shape-facts.scm, with what the parameters are
		(define start-shapes
			(map (λ (b) (cons (car b) (with-pointers (get start-pointers (car b) '()) (cdr b))))
				(append
					(let loop ((ss steps) (before '()))
						(if (null? ss) '()
							(lets ((s (car ss)) (before (append before (all-facts (caddr s))))) (cons (cons (car s) (append before (all-facts (cadddr s)))) (loop (cdr ss) before)))))
					(map (λ (b) (cons (start-name b) (cdr (assq b shape-facts)))) shared))))
))
