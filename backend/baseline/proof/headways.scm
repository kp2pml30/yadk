# Specs for ways of the rows of rank 2 that push items without a block of its own for what is behind them
#
# The items are in the order of the pushes, so the last one is the next at work: each (OP N A B C D V), and with (E LIST SHIFT) behind it where it has words
(define-library (backend baseline proof headways)
	(import (owl toplevel)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal))
	(export item names last-name current at-work free num-of size-of words-of a-lisp-name named-way)
	(begin
		(define str string-append)
		(define item (offset "blc_size_work"))
		(define names (offset "blc_names"))
		# a body has fewer names than this, as each row may need a few more
		(define last-name (- names 10))
		(define (current f) (+ (field "current") (offset (str "blf_work_" f))))
		(define at-work '(load A "item" (at A "current")))
		# the Kth free name of rank 1 behind the names of V
		(define (free v k) (list 'lin (+ 3 k) (list 1 v)))
		(define (num-of x i) (list "any-const" 64 x 0 0 0 i))
		(define (op-of xs) (offset (str "blc_" (car xs))))
		(define (listed? xs) (> (length xs) 7))
		# each (OFFSET . VALUE)
		(define (words-of xs)
			(append (zip cons '(0 8 16 24 32 40 48 56) (append (list (op-of xs) (cadr xs) (if (listed? xs) (list-ref xs 7) 0)) (cddr (take xs 7))))
				(if (listed? xs) (list (cons (offset "blf_work_front") 0) (cons (offset "blf_work_list") (list-ref xs 8)) (cons (offset "blf_work_shift") (list-ref xs 9))) '())))
		(define (size-of items) (* item (length items)))

		# the field F of the item at work is V, a name of rank 2
		(define (a-lisp-name v f)
			(list (list 'below v names) (list 'load 'A (current f) v) (list 'fact (list 'ltu v 'Nn) 'yes (str "paLT " (symbol->string v) " Nn"))))
		# the row sets the next name, of the type KIND, with GIVEN besides, and pushes ITEMS
		(define (named-way name block params given kind items)
			(define octets (size-of items))
			(list name block
				(append (list '(grouped) at-work (list 'below 'Nn last-name) '(load A "wide" Nn) (list 'load 'A (current "a") 'Nn))
					(append given
						(list '(fact (eq Nn Nn) yes "Nn = Nn") (list 'fact (list 'ltu 'Nn last-name) 'yes (str "paLT Nn " (number-text last-name)))
							'(base Tv 8) (list 'fact (list 'add (list 'at 'A (field "types")) '(lin 16 (8 Nn))) '(at Tv 0) "cgr_sum (pAdd A blf_types) (pAdd u10 (pMul u8 Nn)) Tv")
							'(apart A 0 "numbers" Tv 0 8)
							'(load A "block-count" Bc) '(load A "top" (at Pv 0)) (list 'base 'Pv octets) (list 'apart 'A 0 "stack" 'Pv 0 octets) (list 'apart 'A "blocks" "args" 'Pv 0 octets) (list 'apart 'Tv 0 8 'Pv 0 octets))))
				params '() (list 'spans '(A "top" "stack") (list 'Pv 0 octets) '(Tv 0 8) '(A "wide" "opens"))
				(append (list (list 'load 'A "top" (list 'at 'Pv octets)) '(load A "wide" (lin 1 (1 Nn))) '(load A "block-count" Bc) (list 'load 'Tv 0 kind))
					(foldr append '() (zip (λ (i xs) (map (λ (w) (list 'load 'Pv (+ (* item i) (car w)) (cdr w))) (words-of xs))) (iota 0 1 (length items)) items)))
				(ok-goal "next" '("A"))))
))
