# What the reader knows before it reads: its own words, and how much of the arena each octet of a text may need, as parts.myair
# Usage: ya-elab -I elab -I . parts.scm FILE ..., the other files of the reader

(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip))

# -- The words, in the order of their numbers. The runtime knows the first 7 by these. (WORD . NAME) gives the number a name

(define symbols
	'((utf8 . word-utf8) pure bind op write read fail (Ok . word-ok) (Err . word-err) (io . word-io) (main . word-main) (define . word-define) (quote . word-quote)))
(define hashed
	'(("#quote" . word-quote-form) ("#lambda" . word-lambda) ("#if" . word-if) ("#letrec" . word-letrec) ("#seq" . word-seq) ("#let" . word-let) ("#t" . word-true)
		("#true" . word-true-long) ("#f" . word-false) ("#false" . word-false-long) ("#u8" . word-octets-open)))
# by their numbers in ../source/primitives.mm0
(define primitives
	'(cons car cdr null? pair? (eq? . word-eq) + - * quotient remainder = < integer? symbol? boolean? procedure? bytevector? list->bytevector bytevector-length
		bytevector-u8-ref typed? typed type-name inner error))
# these can't be defined either
(define taken '((eqv? . word-eqv) values call-with-values apply))
# numbers of R7RS, so no words
(define units '("+i" "-i" "+I" "-I"))
(define words (append symbols (append hashed (append primitives (append taken units)))))

(define (is name n) (list 'define name n))
(define word-defines
	(lets ((h (length symbols)) (p (+ h (length hashed))) (t (+ p (length primitives))) (u (+ t (length taken))))
		(append (list (is 'first-hash h) (is 'last-hash (- p 1)) (is 'first-primitive p) (is 'primitive-count (length primitives)) (is 'last-taken (- u 1)) (is 'first-unit u)
				(is 'last-unit (- (+ u (length units)) 1)))
			(foldr (λ (c l) (if (cddr c) (cons (is (cddr c) (car c)) l) l)) '() (zip cons (iota 0 1 (length words)) (map (λ (w) (if (pair? w) w (cons w #false))) words))))))
(define text (foldr (λ (w l) (append (string->bytes (str (if (pair? w) (car w) w))) (cons 32 l))) '() words))
# 8 octets in a word, the first one lowest
(define (stores l)
	(let loop ((l l) (at 0) (done '()))
		(if (null? l) (reverse done)
			(lets ((n (min 8 (length l))) (w (foldr (λ (c n) (+ c (* 256 n))) 0 (take l n)))) (loop (list-tail l n) (+ at 8) (cons (list 'mem_raw_store (list '+ 'p at) 8 w 'na) done))))))

# -- The shares

(define (shares-of ds)
	(define (find tag name) (let loop ((l ds)) (cond ((null? l) (error "parts: nothing named " name)) ((and (eq? (caar l) tag) (eq? (cadar l) name)) (car l)) (else (loop (cdr l))))))
	(define (value name) (caddr (find 'define name)))
	(define (size name) (fold (λ (n f) (+ n (if (pair? f) (cadr f) 8))) 0 (cddr (find 'struct name))))
	(define (occurs t p) (if (pair? t) (+ (if (p t) 1 0) (occurs (car t) p) (occurs (cdr t) p)) 0))
	# what is counted below, and in which block, procedure or macro how often
	(define (only what wanted p)
		(define got
			(filter (λ (c) (> (cdr c) 0))
				(map (λ (d) (cons (if (pair? (cadr d)) (caadr d) (cadr d)) (occurs (cddr d) p))) (filter (λ (d) (memq (car d) '(block procedure macro))) ds))))
		(if (not (equal? got wanted)) (error "parts: the shares have to be thought through again: " (list what got))))
	(define (uses name) (λ (t) (eq? (car t) name)))
	(define (calls name) (λ (t) (and (eq? (car t) 'call) (eq? (cadr t) name))))
	(define node (size 'node))
	(define step (size 'step))
	(define symbol (size 'symbol))
	(define undone (size 'undone))
	(define todo (size 'todo))
	(define put (size 'put))
	(define (record words) (+ put (* 8 words)))

	(only 'nodes '((opens-list . 1) (row-nothing . 1) (row-hashed . 1) (symbol-ends . 1) (row-number . 1) (row-string . 1)) (calls 'add))
	(only 'waits
		'((write-direct . 3) (write-frame . 2) (with-value . 1) (write-cut . 1) (program-starts . 2) (row-expression . 1) (row-choice . 2) (row-second . 1) (leaves-later . 1)
			(row-let . 1) (row-operands . 1) (row-rest-of . 2) (row-body-of . 2) (write-group . 1) (write-letrec . 1) (row-forms . 1) (row-define . 1) (row-datum . 1) (row-element . 2))
		(uses 'waits))
	(only 'constants
		'((small-word . 1) (two-of . 1) (octets-slot . 1)) (calls 'constant))
	(only 'records
		'((puts . 1) (write-direct . 1) (write-frame . 1) (write-cut . 1) (row-operands . 1)) (calls 'write-record))
	(only 'puts
		'((write-variable . 3) (write-direct . 1) (write-cut . 2) (program-starts . 1) (row-expression . 1) (row-choice . 2) (write-bind . 1) (row-rest-of . 1) (row-body-of . 1)
			(write-group . 2) (row-forms . 1))
		(uses 'puts))

	# The records of a call. Its names are at most `many-names` and the values so far. An operand that needs a frame while N values wait: the frame, the cut
	# in it and the block behind it
	(define most (value 'most-listed))
	(define free (value 'many-names))
	(define (frame n) (fold + 0 (map record (list (+ n n free 2) (+ n free 3) n 0 0 0))))
	# N is another one for each operand, from 1 to most - 3, so on average it isn't more than the middle. Each operand pays for that, and for 1 word in the
	# list of the call and 1 more name there
	(define waits (+ 16 (- (frame (quotient (- most 2) 2)) (frame 0))))
	# what each of these pays: a name; the parentheses of a call; a ' with its call of `quote`; the 1 operand of that call, if it is a name
	(define name (record (value 'most-outwards)))
	(define operand (+ name waits))
	(define call (+ waits (frame 0) (record (+ free 1))))
	(define mark (+ call name))
	(define marked (+ name 48))
	# The share S. A name is 1 octet, and so is a ', which is too little for them: `a` lacks operand - S, `'a` lacks mark + marked - 2S. Behind it is a space,
	# which has S, or a parenthesis. That is of a call, whose 2 parentheses and first name have 3S - call - name left, for the 2 names in front of them
	(define (per n cost) (quotient (+ cost (- n 1)) n))
	(define result-share (max (per 5 (+ (* 2 operand) call name)) (per 7 (+ (* 2 (+ mark marked)) call name))))
	(list
		# ' makes 2 nodes. The root, and what may end behind the text
		(is 'node-share (* 2 node)) (is 'node-slack (* 2 node))
		# an octet of a word is 4 steps
		(is 'step-share (* 4 step)) (is 'step-slack (* step (+ 1 (* 4 (length text)))))
		# a word needs 2 octets, itself and what ends it, but for the last one
		(is 'symbol-share (/ symbol 2)) (is 'symbol-slack (* symbol (+ 1 (length words))))
		(is 'undone-share (/ undone 2)) (is 'undone-slack undone)
		# a ' in a datum waits with its element `quote` and its pair. In an expression a node leaves at most 3 items, but has 3 octets then
		(is 'todo-share (* 2 todo)) (is 'todo-slack (* 8 todo))
		# a ' in a datum is 2 pairs. The first ones, each primitive, the booleans, (), and the last symbol
		(is 'const-share (* 2 put)) (is 'const-slack (* put (+ 12 (length primitives))))
		(is 'result-share result-share) (is 'result-slack (* 8 (record most)))))

(define (main sys)
	(define (datums name)
		(let ((text (read-file-string (sys-fs sys) name))) (if text (map strip (read-datums name (string->bytes text))) (error "parts: cannot read " name))))
	(define (lines ds) (foldr (λ (d s) (string-append (str d) "\n" s)) "" ds))
	(define out
		(string-append "# Written by parts.scm, see there: the numbers of the reader's own words, these words, and the octets that each part of the arena needs for each\n"
			"# octet of the text and once\n" (lines word-defines) (lines (list (is 'word-octets (length text)) (is 'word-room (* 8 (+ 1 (quotient (length text) 8))))))
			"(macro (put-words-at p)\n\t(begin" (foldr (λ (d s) (string-append "\n\t\t" (str d) s)) "" (stores text)) "))\n" (lines (shares-of (foldr append '() (map datums (cdr (command-line sys))))))))
	(if (write-stdout sys out) 0 1))
