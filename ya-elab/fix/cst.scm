(define-library (fix cst)
	(import (owl toplevel) (only (owl sexp) sexp-parser))
	(export
		read-cst          # bytevector | string → cst | cst-error
		cst? cst-bytes cst-tokens cst-root
		token-kind token-start token-end
		node-kind node-start node-end node-children
		cst-error? cst-error-message cst-error-offset cst-error-line cst-error-column
		cst-text          # cst node|token → string
		cst-datum         # cst node → what read gives for the node's text
		cst-elements      # cst node → ((datum-index . node) ...)
		cst-ref           # cst path → node | #false
		cst-locate        # cst start end → path of the innermost node around start..end | #false
		splice            # bytevector ((start end text) ...) → bytevector
		cst-replace)      # cst node text → bytevector
	(begin
		# A token is (kind start end), byte offsets; every byte is in exactly 1 token. Kinds: space,
		# comment, block-comment, open, vector-open, bytevector-open, close, dot, quote, quasiquote,
		# unquote, unquote-splicing and atom, which the reader delimits itself.
		# A node is (kind start end children), its span without surrounding trivia. Kinds: file (the
		# root), atom, list, dotted (the tail is the last child), vector, bytevector and the 4 quotes.
		# A path indexes the datum read from the file, through cst-elements
		(define (token-kind t) (car t))
		(define (token-start t) (cadr t))
		(define (token-end t) (caddr t))
		(define (node-kind x) (car x))
		(define (node-start x) (cadr x))
		(define (node-end x) (caddr x))
		(define (node-children x) (cadddr x))
		(define (node kind start end children) (list kind start end children))

		(define-record-type cst
			(make-cst bytes tokens root)
			cst?
			(bytes cst-bytes)
			(tokens cst-tokens)
			(root cst-root))

		# line and column from 1, columns in runes, as the reader's syntax errors
		(define-record-type cst-error
			(make-cst-error message offset line column)
			cst-error?
			(message cst-error-message)
			(offset cst-error-offset)
			(line cst-error-line)
			(column cst-error-column))

		(define quote-kinds '(quote quasiquote unquote unquote-splicing))
		(define open-kinds '((open . list) (vector-open . vector) (bytevector-open . bytevector)))
		(define (trivia? t) (memq (token-kind t) '(space comment block-comment)))

		(define (to-bytes x)
			(if (string? x) (list->bytevector (string->bytes x)) x))

		(define (bytes-from bv i n)
			(λ () (if (= i n) '() (cons (bytevector-u8-ref bv i) (bytes-from bv (+ i 1) n)))))

		# The reader's own datum at i: (values bytes-read #false) or (values failure message), the failure
		# relative to i and placed as the loader's syntax-error-place places it
		(define (read-extent bv i n)
			(lets ((l r p why (sexp-parser #n (bytes-from bv i n) 0 (λ (l r p v) (values l r p v)))))
				(if l
					(values p #f)
					(values (min (max (- p 1) 0) (- n i)) (if (string? why) why "syntax error")))))

		(define (line-column bv offset)
			(let loop ((i 0) (line 1) (column 1))
				(if (= i offset)
					(values line column)
					(let ((b (bytevector-u8-ref bv i)))
						(cond
							((eq? b 10) (loop (+ i 1) (+ line 1) 1))
							((eq? (band b #xc0) #x80) (loop (+ i 1) line column))
							(else (loop (+ i 1) line (+ column 1))))))))

		(define (lex bv n fail)
			(define (at i) (if (< i n) (bytevector-u8-ref bv i) -1))
			(define (space? c) (or (eq? c 32) (<= 9 c 13)))
			(define (line-end? c) (memq c '(10 13 -1)))
			(define (scan-while i ok?) (if (and (< i n) (ok? (at i))) (scan-while (+ i 1) ok?) i))
			# past the |# closing a #| at start, from i inside it
			(define (block-end i depth start)
				(cond
					((>= i n) (fail "an unclosed #| comment" start))
					((and (eq? (at i) 124) (eq? (at (+ i 1)) 35))
						(if (= depth 1) (+ i 2) (block-end (+ i 2) (- depth 1) start)))
					((and (eq? (at i) 35) (eq? (at (+ i 1)) 124)) (block-end (+ i 2) (+ depth 1) start))
					(else (block-end (+ i 1) depth start))))
			(define (atom-end i)
				(lets ((p why (read-extent bv i n)))
					(if why (fail why (+ i p)) (+ i p))))
			(let loop ((i 0) (out '()))
				(if (= i n)
					(reverse out)
					(let ((c (at i)) (d (at (+ i 1))))
						(define (emit kind j) (loop j (cons (list kind i j) out)))
						(cond
							((space? c) (emit 'space (scan-while i space?)))
							((eq? c 35)
								(cond
									((eq? d 32) (emit 'comment (scan-while i (λ (c) (not (line-end? c))))))
									((line-end? d) (emit 'comment (+ i 1)))
									((eq? d 124) (emit 'block-comment (block-end (+ i 2) 1 i)))
									((eq? d 40) (emit 'vector-open (+ i 2)))
									((and (eq? d 117) (eq? (at (+ i 2)) 56) (eq? (at (+ i 3)) 40))
										(emit 'bytevector-open (+ i 4)))
									(else (emit 'atom (atom-end i)))))
							((eq? c 40) (emit 'open (+ i 1)))
							((eq? c 41) (emit 'close (+ i 1)))
							((eq? c 39) (emit 'quote (+ i 1)))
							((eq? c 96) (emit 'quasiquote (+ i 1)))
							((eq? c 44) (if (eq? d 64) (emit 'unquote-splicing (+ i 2)) (emit 'unquote (+ i 1))))
							# a dot the reader does not read as a symbol is a dotted tail's
							((eq? c 46)
								(lets ((p why (read-extent bv i n)))
									(emit (if why 'dot 'atom) (if why (+ i 1) (+ i p)))))
							(else (emit 'atom (atom-end i))))))))

		(define (skip-trivia ts)
			(if (and (pair? ts) (trivia? (car ts))) (skip-trivia (cdr ts)) ts))

		(define (datum-next? ts)
			(and (pair? ts) (not (memq (token-kind (car ts)) '(close dot)))))

		# ts starts with a datum's first token → (values node tokens-after)
		(define (build-datum ts fail)
			(let* ((t (car ts)) (kind (token-kind t)) (start (token-start t)))
				(cond
					((eq? kind 'atom) (values (node 'atom start (token-end t) '()) (cdr ts)))
					((memq kind quote-kinds)
						(let ((ts (skip-trivia (cdr ts))))
							(if (datum-next? ts)
								(lets ((child rest (build-datum ts fail)))
									(values (node kind start (node-end child) (list child)) rest))
								(fail "a quote without a datum" start))))
					(else
						(let ((kind (cdr (assq kind open-kinds))))
							(let loop ((ts (skip-trivia (cdr ts))) (children '()))
								(cond
									((null? ts) (fail "an unclosed (" start))
									((eq? (token-kind (car ts)) 'close)
										(values (node kind start (token-end (car ts)) (reverse children)) (cdr ts)))
									((eq? (token-kind (car ts)) 'dot)
										(let ((dot (token-start (car ts))) (ts (skip-trivia (cdr ts))))
											(cond
												((not (eq? kind 'list)) (fail "a dot in a vector" dot))
												((not (datum-next? ts)) (fail "a dot without a datum after it" dot))
												(else
													(lets ((tail rest (build-datum ts fail)) (rest (skip-trivia rest)))
														(cond
															((null? rest) (fail "an unclosed (" start))
															((eq? (token-kind (car rest)) 'close)
																(values
																	(node 'dotted start (token-end (car rest)) (reverse (cons tail children)))
																	(cdr rest)))
															(else (fail "a datum after a dotted tail" (token-start (car rest))))))))))
									(else
										(lets ((child rest (build-datum ts fail)))
											(loop (skip-trivia rest) (cons child children)))))))))))

		(define (build-file tokens fail)
			(let loop ((ts (skip-trivia tokens)) (out '()))
				(cond
					((null? ts) (reverse out))
					((datum-next? ts)
						(lets ((child rest (build-datum ts fail)))
							(loop (skip-trivia rest) (cons child out))))
					(else (fail (if (eq? (token-kind (car ts)) 'dot) "an unexpected ." "an unexpected )")
						(token-start (car ts)))))))

		(define (read-cst input)
			(let* ((bv (to-bytes input)) (n (bytevector-length bv)))
				(call/cc
					(λ (k)
						(define (fail message offset)
							(lets ((line column (line-column bv offset)))
								(k (make-cst-error message offset line column))))
						(let* ((tokens (lex bv n fail)) (top (build-file tokens fail)))
							# the reader must read each top-level node as 1 datum, nothing more or less
							(for-each
								(λ (x)
									(lets ((p why (read-extent bv (node-start x) n)))
										(cond
											(why (fail why (+ (node-start x) p)))
											((not (= (+ (node-start x) p) (node-end x)))
												(fail "the reader reads a different datum here" (node-start x))))))
								top)
							(make-cst bv tokens (node 'file 0 n top)))))))

		(define (cst-text cst x)
			(bytes->string (bytevector->list (bytevector-copy (cst-bytes cst) (node-start x) (node-end x)))))

		(define (cst-datum cst node)
			(if (eq? (node-kind node) 'file)
				(read-ll (cst-text cst node))
				(read (cst-text cst node))))

		(define (indexed from xs)
			(if (null? xs) '() (cons (cons from (car xs)) (indexed (+ from 1) (cdr xs)))))

		# The nodes at datum indexes, as the reader desugars: (a . (b c)) is (a b c), (a . 'b) is
		# (a quote b), a vector holding a pair is (_sharp_vector x ...). A tail that is not a list, and
		# the head symbols of quotes and _sharp_vector, have no index
		(define (cst-elements cst x)
			(let ((children (node-children x)))
				(case (node-kind x)
					((file list bytevector) (indexed 0 children))
					((vector) (indexed (if (any (λ (c) (pair? (cst-datum cst c))) children) 1 0) children))
					((dotted)
						(lets ((k (- (length children) 1)) (tail (list-ref children k)))
							(append (indexed 0 (take children k))
								(if (memq (node-kind tail) '(list dotted quote quasiquote unquote unquote-splicing))
									(map (λ (e) (cons (+ k (car e)) (cdr e))) (cst-elements cst tail))
									'()))))
					((quote quasiquote unquote unquote-splicing) (list (cons 1 (car children))))
					(else '()))))

		(define (cst-ref cst path)
			(let loop ((x (cst-root cst)) (path path))
				(cond
					((null? path) x)
					((assv (car path) (cst-elements cst x)) => (λ (e) (loop (cdr e) (cdr path))))
					(else #f))))

		(define (cst-locate cst start end)
			(let ((root (cst-root cst)))
				(and (<= 0 start end (node-end root))
					(let loop ((x root) (path '()))
						(let find ((es (cst-elements cst x)))
							(cond
								((null? es) (reverse path))
								((<= (node-start (cdar es)) start end (node-end (cdar es)))
									(loop (cdar es) (cons (caar es) path)))
								(else (find (cdr es)))))))))

		# Edits apply to the original bytes, in order of start, ties in the given order; they may not
		# overlap. Text is a string or a bytevector
		(define (splice bv edits)
			(let ((n (bytevector-length bv)))
				(let loop ((at 0) (edits (sort (λ (a b) (< (car a) (car b))) edits)) (out '()))
					(if (null? edits)
						(bytevector-concatenate (reverse (cons (bytevector-copy bv at n) out)))
						(let* ((e (car edits)) (start (car e)) (end (cadr e)))
							(if (not (and (fixnum? start) (fixnum? end) (<= at start end n)))
								(error "splice: an edit out of range or overlapping another: " e))
							(loop end (cdr edits) (cons (to-bytes (caddr e)) (cons (bytevector-copy bv at start) out))))))))

		(define (cst-replace cst node text)
			(splice (cst-bytes cst) (list (list (node-start node) (node-end node) text))))))
