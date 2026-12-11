# Tests of the lossless reader (fix cst): ya-lisp ya-elab/cst-unit.scm [FILE ...] prints each failure
# and a summary. Each FILE must read the same through the CST as through read-ll: its tokens are its
# bytes, and the reader reads each node's span as the datum at the node's path; files on
# $YA_LISP_JOBS threads

(import (fix cst) (ya par))

(define (bytes s) (list->bytevector (string->bytes s)))

(define (lexed s)
	(let ((c (read-cst s)))
		(if (cst? c)
			(map (λ (t) (list (token-kind t) (cst-text c t))) (cst-tokens c))
			c)))

# the tree as (kind text child ...)
(define (tree s)
	(let ((c (read-cst s)))
		(define (walk n)
			(append (list (node-kind n) (cst-text c n)) (map walk (node-children n))))
		(if (cst? c) (map walk (node-children (cst-root c))) c)))

(define (failure s)
	(let ((c (read-cst s)))
		(if (cst-error? c)
			(list (cst-error-message c) (cst-error-offset c) (cst-error-line c) (cst-error-column c))
			'accepted)))

(define (datums s)
	(let ((c (read-cst s)))
		(map (λ (n) (cst-datum c n)) (node-children (cst-root c)))))

(define (spliced s edits) (bytes->string (bytevector->list (splice (bytes s) edits))))

# equal?, but string=? is #false for equal strings past 4096 runes (owl/string.scm string-eq-walk
# does not force a nested thunk), and the corpus has such formulas
(define (same? a b)
	(cond
		((and (string? a) (string? b)) (equal? (string->list a) (string->list b)))
		((and (pair? a) (pair? b)) (and (same? (car a) (car b)) (same? (cdr a) (cdr b))))
		((and (vector? a) (vector? b)) (same? (vector->list a) (vector->list b)))
		(else (equal? a b))))

(define missing (list 'missing))

(define (datum-ref d i)
	(cond
		((vector? d) (if (< i (vector-length d)) (vector-ref d i) missing))
		((bytevector? d) (if (< i (bytevector-length d)) (bytevector-u8-ref d i) missing))
		(else
			(let loop ((d d) (i i))
				(cond
					((not (pair? d)) missing)
					((= i 0) (car d))
					(else (loop (cdr d) (- i 1))))))))

# At every datum path of the file, a node, if any, reads as the datum there, and locating it gives the
# path back (the root shares its span with a lone form)
(define (paths-agree? s)
	(let ((c (read-cst s)))
		(let walk ((d (read-ll s)) (path '()))
			(let ((x (cst-ref c (reverse path))))
				(and
					(or (not x)
						(and (same? (cst-datum c x) d)
							(or (null? path) (equal? (cst-locate c (node-start x) (node-end x)) (reverse path)))))
					(let loop ((i 0))
						(let ((di (datum-ref d i)))
							(or (eq? di missing) (and (walk di (cons i path)) (loop (+ i 1)))))))))))

# accepted by both, the same tokens as bytes, the same datums at every path
(define (as-read? s)
	(let ((c (read-cst s)) (d (read-ll s)))
		(and d (cst? c)
			(equal? (bytevector-concatenate
					(map (λ (t) (bytevector-copy (cst-bytes c) (token-start t) (token-end t))) (cst-tokens c)))
				(bytes s))
			(same? (cst-datum c (cst-root c)) d)
			(paths-agree? s))))

# accepted by both as above or rejected by both
(define (same-verdict? s)
	(if (read-ll s) (as-read? s) (cst-error? (read-cst s))))

(define (ref-texts s paths)
	(let ((c (read-cst s)))
		(map (λ (p) (let ((x (cst-ref c p))) (and x (cst-text c x)))) paths)))

(define path-cases
	'("(a . (b c))" "(a . 'b)" "#((a) ,b)" "#(a b)" "(a . #(b))" "(. (b))" "(a . (b . (c)))" "(a . ,@b)"
		"#(#!x\n)" "'(a b)" "(a #u8(1 2) . c)"))

# (datum) when the reader reads the node's span as exactly 1 datum, else #false
(define (node-datum c x)
	(let ((ds (read-ll (cst-text c x))))
		(and (pair? ds) (null? (cdr ds)) ds)))

(define (first-of f xs)
	(and (pair? xs) (or (f (car xs)) (first-of f (cdr xs)))))

(define (tail-after d k)
	(cond
		((= k 0) d)
		((pair? d) (tail-after (cdr d) (- k 1)))
		(else missing)))

# The first node in x, which reads as dx, that the reader does not read as 1 datum over its span equal
# to the datum at its path, x when its elements miss one of dx, else #false
(define (bad-node c x dx)
	(define (check y d)
		(let ((dy (node-datum c y)))
			(if (and dy (same? d (car dy))) (bad-node c y (car dy)) y)))
	(lets ((children (node-children x))
			(elements (cst-elements c x))
			(k (if (eq? (node-kind x) 'dotted) (- (length children) 1) (length children)))
			(items
				(cond
					((vector? dx) dx)
					((bytevector? dx) (list->vector (bytevector->list dx)))
					(else (list->vector (let loop ((d dx)) (if (pair? d) (cons (car d) (loop (cdr d))) '())))))))
		(define (item i) (if (< i (vector-length items)) (vector-ref items i) missing))
		(or
			# the first k elements are x's children, a dotted tail's are within it
			(first-of (λ (e) (check (cdr e) (item (car e)))) (take elements k))
			(and (< k (length children)) (check (last children #f) (tail-after dx k)))
			(and (not (eq? (node-kind x) 'atom))
				(< (if (null? elements) 0 (+ 1 (car (last elements #f)))) (vector-length items))
				x))))

(define every-syntax
	"#!hashbang\n(a 'b `(c ,d ,@e) #(1 x) #u8(1 #x10) |p q| #\\( #\\) #\\space . \"s\\\"\\n\")\n#\"x | y\" 1/2 -3 1+2i #t #false # c\n#| a #| b |# |# ...")

(define (tests)
	(list
		(list "every token" (lexed every-syntax)
			'((atom "#!hashbang\n") (open "(") (atom "a") (space " ") (quote "'") (atom "b") (space " ")
				(quasiquote "`") (open "(") (atom "c") (space " ") (unquote ",") (atom "d") (space " ")
				(unquote-splicing ",@") (atom "e") (close ")") (space " ") (vector-open "#(") (atom "1") (space " ")
				(atom "x") (close ")") (space " ") (bytevector-open "#u8(") (atom "1") (space " ") (atom "#x10")
				(close ")") (space " ") (atom "|p q|") (space " ") (atom "#\\(") (space " ") (atom "#\\)") (space " ")
				(atom "#\\space") (space " ") (dot ".") (space " ") (atom "\"s\\\"\\n\"") (close ")") (space "\n")
				(atom "#\"x | y\"") (space " ") (atom "1/2") (space " ") (atom "-3") (space " ") (atom "1+2i") (space " ")
				(atom "#t") (space " ") (atom "#false") (space " ") (comment "# c") (space "\n")
				(block-comment "#| a #| b |# |#") (space " ") (atom "...")))
		(list "every datum" (datums every-syntax) (read-ll every-syntax))
		(list "tree" (tree "(a '(b . c) #(d))")
			'((list "(a '(b . c) #(d))" (atom "a" ) (quote "'(b . c)" (dotted "(b . c)" (atom "b") (atom "c")))
				(vector "#(d)" (atom "d")))))
		(list "quote with trivia" (tree "' # c\n x") '((quote "' # c\n x" (atom "x"))))
		(list "quote with trivia datum" (datums "' # c\n x") '((quote x)))
		# the reader delimits atoms: # ends a symbol and starts a comment, 1+ is 1 then +
		(list "hash ends a symbol" (lexed "a# b") '((atom "a") (comment "# b")))
		(list "1+" (lexed "1+") '((atom "1") (atom "+")))
		(list "1+ datums" (datums "(1+ x)") (read-ll "(1+ x)"))
		(list "symbol starting with a dot" (lexed "(a .b)") '((open "(") (atom "a") (space " ") (atom ".b") (close ")")))
		(list "dot before a list" (tree "(a .(b))") '((dotted "(a .(b))" (atom "a") (list "(b)" (atom "b")))))
		(list "only a tail" (datums "(. b)") '(b))
		(list "empty lists" (tree "() ( ) #()") '((list "()") (list "( )") (vector "#()")))
		(list "raw string with pipes and hashes" (lexed "#\"{x | y} # |# \"") '((atom "#\"{x | y} # |# \"")))
		(let ((long (list->string (map (λ (i) 120) (iota 0 1 5000)))))
			(list "long raw string" (same? (datums (string-append "(#\"" long "\")")) (list (list long))) #t))
		(list "string with a transparent break" (datums "\"a\\\n   b\"") '("ab"))
		(list "nested block comments" (lexed "#|#||##|x|#|#1") '((block-comment "#|#||##|x|#|#") (atom "1")))
		(list "nested block comments datums" (datums "#|#||##|x|#|#1") (read-ll "#|#||##|x|#|#1"))
		(list "block comment with a pipe" (lexed "#|a|b|#") '((block-comment "#|a|b|#")))
		(list "comment at a line end" (lexed "#\n#\r1") '((comment "#") (space "\n") (comment "#") (space "\r") (atom "1")))
		(list "comment at the end" (lexed "1 #") '((atom "1") (space " ") (comment "#")))
		(list "CRLF" (lexed "(a\r\n b) # c\r\n") '((open "(") (atom "a") (space "\r\n ") (atom "b") (close ")")
			(space " ") (comment "# c") (space "\r\n")))
		(list "CRLF datums" (datums "(a\r\n b) # c\r\n") '((a b)))
		(list "unicode" (map (λ (n) (list (node-start n) (node-end n))) (node-children (cst-root (read-cst "(λ \"é\") #\"∀\" é-λ"))))
			'((0 9) (10 16) (17 22)))
		(list "unicode datums" (datums "(λ \"é\") #\"∀\" é-λ") (read-ll "(λ \"é\") #\"∀\" é-λ"))
		(list "trailing whitespace" (lexed "x \t\n\n") '((atom "x") (space " \t\n\n")))
		(list "no final newline" (lexed "(x)") '((open "(") (atom "x") (close ")")))
		(list "empty file" (lexed "") '())
		(list "empty root" (cst-root (read-cst "")) '(file 0 0 ()))
		(list "only trivia" (tree " # a\n#| b |#") '())
		(list "bytevector input" (lexed (bytes "x")) '((atom "x")))
		# the round trip's node check finds a node that is not the datum at its path, and a missing one
		(let ((c (read-cst "(a b) (c)")))
			(list "node check"
				(map (λ (d) (let ((x (bad-node c (cst-root c) d))) (and x (cst-text c x))))
					'(((a b) (c)) ((a x) (c)) ((a b c) (c)) ((a b) (c) d) ((a b) c)))
				'(#f "(a b)" "(a b)" "(a b) (c)" "(c)")))
		# malformed input: (message offset line column), the first error in the file, placed where the
		# loader places it (checked by hand with ya-lisp), but for #( and #u8( with a dot, which crash it
		(list "unclosed list" (failure "\n (a (b)") '("an unclosed (" 3 2 3))
		(list "unexpected close" (failure "(a))") '("an unexpected )" 3 1 4))
		(list "first error in file order" (failure "(a))\n\"abc") '("an unexpected )" 3 1 4))
		(list "close after unicode" (failure "\"é\" )") '("an unexpected )" 5 1 5))
		(list "top-level dot" (failure "a . b") '("an unexpected ." 3 1 4))
		(list "bare quote" (failure "(a ')") '("a quote without a datum" 4 1 5))
		(list "quote at the end" (failure "'") '("a quote without a datum" 0 1 1))
		(list "dot without a datum" (failure "(a . )") '("a dot without a datum after it" 5 1 6))
		(list "two after a dot" (failure "(a . b c)") '("a datum after a dotted tail" 6 1 7))
		(list "dot in a vector" (failure "#(a . b)") '("a dot in a vector" 4 1 5))
		(list "dot in a bytevector" (failure "#u8(1 . 2)") '("a dot in a vector" 6 1 7))
		(list "unclosed vector" (cdr (failure "#(1 2")) '(2 1 3))
		(list "unclosed comment in a list" (cdr (failure "'(a #|")) '(5 1 6))
		(list "unclosed string place" (cdr (failure "\"abc")) '(1 1 2))
		(list "unclosed raw string place" (cdr (failure "#\"abc")) '(2 1 3))
		(list "unclosed block comment" (failure "(1\n#| x |") '("an unclosed #| comment" 8 2 6))
		(list "hash tab" (car (failure "#\tx")) "syntax error")
		(list "semicolon" (cadr (failure "(a;b)")) 2)
		# failure places are the reader's: the loader reports #u8(300) at 1:7 and #u8((1)) at 1:4
		(list "hash in a symbol" (cadr (failure "abc#d")) 4)
		(list "bytevector element" (cdr (failure "#u8(300)")) '(6 1 7))
		(list "bytevector list" (cdr (failure "#u8((1))")) '(3 1 4))
		(list "unclosed string" (cst-error? (read-cst "(a \"bc")) #t)
		(list "unclosed raw string" (cst-error? (read-cst "#\"bc")) #t)
		(list "hashbang without a newline" (cst-error? (read-cst "#!x")) #t)
		(list "bad UTF-8" (failure (list->bytevector '(40 97 32 255 41))) '("Bad extension byte" 4 1 5))
		# a block comment that cannot close as nested backtracks to skipping the #
		(list "block comment backtracking" (tree "(a #| #|# b)") '((list "(a #| #|# b)" (atom "a") (atom "b"))))
		(list "block comment verdicts"
			(map (λ (s) (cons s (same-verdict? s)))
				'("#| #|# 1" "(a #| #|# b)" "#|#|#|#" "#|#|#|# 1 |#" "#| #| |# |# 1" "#| #| |#" "#|#||##|x|#|#1" "#||#"
					"#|#|" "#| |# |# 1"))
			(map (λ (s) (cons s #t))
				'("#| #|# 1" "(a #| #|# b)" "#|#|#|#" "#|#|#|# 1 |#" "#| #| |# |# 1" "#| #| |#" "#|#||##|x|#|#1" "#||#"
					"#|#|" "#| |# |# 1")))
		# ,@ without a datum is , and a symbol from @
		(list ",@ fallback" (map (λ (s) (cons s (as-read? s))) '("(a ,@)" "(a ,@ )" "`(a ,@b ,@ c)" "(a ,@. b)" ",@,@x" "(,@#| c |#)"))
			'(("(a ,@)" . #t) ("(a ,@ )" . #t) ("`(a ,@b ,@ c)" . #t) ("(a ,@. b)" . #t) (",@,@x" . #t) ("(,@#| c |#)" . #t)))
		(list ",@ fallback tree" (tree "(a ,@)") '((list "(a ,@)" (atom "a") (unquote ",@" (atom "@")))))
		# paths are the reader's datum paths through its desugaring
		(list "paths agree" (map (λ (s) (cons s (paths-agree? s))) (cons every-syntax path-cases))
			(map (λ (s) (cons s #t)) (cons every-syntax path-cases)))
		(list "dotted list tail" (ref-texts "(a . (b c))" '((0 1) (0 2) (0 3))) '("b" "c" #f))
		(list "dotted quote tail" (ref-texts "(a . 'b)" '((0 1) (0 2))) '(#f "b"))
		(list "dotted vector tail" (ref-texts "(a . #(b))" '((0 0) (0 1))) '("a" #f))
		(list "nested dotted tails" (ref-texts "(a . (b . (c)))" '((0 1) (0 2))) '("b" "c"))
		(list "only a tail path" (ref-texts "(. (b))" '((0 0))) '("b"))
		(list "vector of pairs" (ref-texts "#((a) ,b)" '((0 0) (0 1) (0 2) (0 2 1))) '(#f "(a)" ",b" "b"))
		(list "vector of atoms" (ref-texts "#(a b)" '((0 0) (0 1))) '("a" "b"))
		(list "vector with a hashbang" (ref-texts "#(#!x\n)" '((0 0) (0 1))) '(#f "#!x\n"))
		# lookup and splicing
		(let ((c (read-cst "(a (b 'c) . d) e")))
			(list "path"
				(map (λ (p) (let ((n (cst-ref c p))) (and n (cst-text c n))))
					'(() (0) (0 1 1) (0 1 1 1) (0 1 1 0) (0 2) (1) (2) (0 0 0)))
				# d is the cdr, at no datum index
				'("(a (b 'c) . d) e" "(a (b 'c) . d)" "'c" "c" #f #f "e" #f #f)))
		(let ((c (read-cst "(a (b 'c) . d) e")))
			(list "locate"
				(map (λ (s) (cst-locate c (car s) (cdr s))) '((7 . 8) (6 . 8) (4 . 5) (3 . 9) (2 . 4) (15 . 16) (0 . 16) (0 . 17)))
				'((0 1 1 1) (0 1 1) (0 1 0) (0 1) (0) (1) () #f)))
		(list "splice" (spliced "(a b c)" '((5 6 "x y") (1 2 "") (3 3 "q ") (3 4 #u8(66))))
			"( q B x y)")
		(list "splice nothing" (spliced "abc" '()) "abc")
		(let ((c (read-cst "(x #\"a\" # keep\n  y)")))
			(list "replace" (bytes->string (bytevector->list (cst-replace c (cst-ref c '(0 1)) "#\"b /\\ c\"")))
				"(x #\"b /\\ c\" # keep\n  y)"))))

(define (show-value x) (list->string (render x '())))

# → #false when the CST agrees with read-ll, rejected when both reject the file, else a message
(define (round-trip bv)
	(if (not bv)
		"cannot read"
			(let ((c (read-cst bv)) (expected (read-ll (bytes->string (bytevector->list bv)))))
				(cond
					((not expected) (if (cst? c) "read-ll rejects, the CST accepts" 'rejected))
					((cst-error? c)
						(string-append "CST rejects at " (show-value (cst-error-line c)) ":"
							(show-value (cst-error-column c)) ": " (cst-error-message c)))
					((not (equal? (bytevector-concatenate
							(map (λ (t) (bytevector-copy bv (token-start t) (token-end t))) (cst-tokens c)))
							bv))
						"tokens do not concatenate to the file")
					((not (same? (map (λ (n) (cst-datum c n)) (node-children (cst-root c))) expected))
						"top-level datums differ from read-ll")
					((bad-node c (cst-root c) expected) =>
						(λ (x) (string-append "the node at " (show-value (node-start x)) " is not the reader's")))
					(else #f)))))

(define (main sys)
	(let ((fs (sys-fs sys)))
		(let loop ((ts (tests)) (failed 0) (n 0))
			(if (null? ts)
				(lets ((files (cdr (command-line sys)))
						(bad rejected
							(fold2
								(λ (bad rejected path-result)
									(let ((path (car path-result)) (r (cdr path-result)))
										(cond
											((not r) (values bad rejected))
											((eq? r 'rejected)
												(write-stdout sys (string-append "REJECTED BY BOTH " path "\n"))
												(values bad (+ rejected 1)))
											(else
												(write-stdout sys (string-append "FAIL " path ": " r "\n"))
												(values (+ bad 1) rejected)))))
								0 0 (zip cons files (par-map round-trip (map (λ (path) (read-file fs path)) files)))))
						(passed (- (length files) bad rejected)))
					(write-stdout sys (string-append "cst: " (show-value n) " tests, " (show-value failed) " failed; "
						(show-value (length files)) " files: " (show-value passed) " passed, " (show-value bad) " failed, "
						(show-value rejected) " rejected by both\n"))
					# files given, so a round trip that checks nothing fails
					(if (and (= (+ failed bad) 0) (or (null? files) (> passed 0))) 0 1))
				(let* ((t (car ts)) (ok (equal? (cadr t) (caddr t))))
					(if (not ok)
						(write-stdout sys
							(string-append "FAIL " (car t) ": got " (show-value (cadr t)) ", expected " (show-value (caddr t)) "\n")))
					(loop (cdr ts) (if ok failed (+ failed 1)) (+ n 1)))))))
