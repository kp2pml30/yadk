(define-library (fix cst)
	(import (owl toplevel) (only (owl sexp) sexp-parser))
	(export
		read-cst          # bytevector | string → cst | cst-error
		cst? cst-bytes cst-tokens cst-root
		scan-tokens       # bytevector → its tokens, up to the first that cannot be read
		token-kind token-start token-end
		node-kind node-start node-end node-children
		cst-error? cst-error-message cst-error-offset cst-error-line cst-error-column
		cst-text          # cst node|token → string
		cst-datum         # cst node → what read gives for the node's text
		cst-elements      # cst node → ((datum-index . node) ...)
		cst-ref           # cst path → node | #false
		cst-locate        # cst start end → path of the innermost node around start..end | #false
		line-column       # bytevector offset → line column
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

		(define (pair-at? bv n i a b)
			(and (< (+ i 1) n) (eq? (bytevector-u8-ref bv i) a) (eq? (bytevector-u8-ref bv (+ i 1)) b)))

		# i → how many |# start at i or later, a vector; #false when the file has no #|
		(define (close-counts bv n)
			(and (let loop ((i 0)) (and (< i n) (or (pair-at? bv n i 35 124) (loop (+ i 1)))))
				(let loop ((i n) (out '(0)))
					(if (= i 0)
						(list->vector out)
						(loop (- i 1) (cons (+ (car out) (if (pair-at? bv n (- i 1) 124 35) 1 0)) out))))))

		# The token at i < n
		(define (token-at bv n closes i fail)
			(define (at i) (if (< i n) (bytevector-u8-ref bv i) -1))
			(define (space? c) (or (eq? c 32) (<= 9 c 13)))
			(define (line-end? c) (memq c '(10 13 -1)))
			(define (scan-while i ok?) (if (and (< i n) (ok? (at i))) (scan-while (+ i 1) ok?) i))
			# The reader's block comment takes the first of |# (close), #| (nest), any byte (skip) that
			# still lets it end, backtracking otherwise. From i, depth levels can close iff at least depth
			# |# follow, as skipping is always allowed; so closing always can, nesting when 1 more follows
			(define (closable? i depth) (>= (vector-ref closes (min i n)) depth))
			(define (block-end i depth)
				(cond
					((pair-at? bv n i 124 35) (if (= depth 1) (+ i 2) (block-end (+ i 2) (- depth 1))))
					((and (pair-at? bv n i 35 124) (closable? (+ i 2) (+ depth 1))) (block-end (+ i 2) (+ depth 1)))
					(else (block-end (+ i 1) depth))))
			(define (atom-end i)
				(lets ((p why (read-extent bv i n)))
					(if why (fail why (+ i p) #t) (+ i p))))
			(let ((c (at i)) (d (at (+ i 1))))
				(define (token kind j) (list kind i j))
				(cond
					((space? c) (token 'space (scan-while i space?)))
					((eq? c 35)
						(cond
							((eq? d 32) (token 'comment (scan-while i (λ (c) (not (line-end? c))))))
							((line-end? d) (token 'comment (+ i 1)))
							((eq? d 124)
								(if (closable? (+ i 2) 1)
									(token 'block-comment (block-end (+ i 2) 1))
									(fail "an unclosed #| comment" i #t)))
							((eq? d 40) (token 'vector-open (+ i 2)))
							((and (eq? d 117) (eq? (at (+ i 2)) 56) (eq? (at (+ i 3)) 40))
								(token 'bytevector-open (+ i 4)))
							(else (token 'atom (atom-end i)))))
					((eq? c 40) (token 'open (+ i 1)))
					((eq? c 41) (token 'close (+ i 1)))
					((eq? c 39) (token 'quote (+ i 1)))
					((eq? c 96) (token 'quasiquote (+ i 1)))
					((eq? c 44) (if (eq? d 64) (token 'unquote-splicing (+ i 2)) (token 'unquote (+ i 1))))
					# a dot the reader does not read as a symbol is a dotted tail's
					((eq? c 46)
						(lets ((p why (read-extent bv i n)))
							(if why (token 'dot (+ i 1)) (token 'atom (+ i p)))))
					(else (token 'atom (atom-end i))))))

		(define (scan-tokens bv)
			(let* ((n (bytevector-length bv)) (closes (close-counts bv n)))
				(let loop ((i 0) (out '()))
					(let ((t (and (< i n) (call/cc (λ (k) (token-at bv n closes i (λ (message offset reader-safe) (k #f))))))))
						(if t (loop (token-end t) (cons t out)) (reverse out))))))

		(define (datum? t) (and t (not (memq (token-kind t) '(close dot)))))

		# Tokens are lexed in file order, so the first error in the file is the one reported. A failure is
		# (fail message offset reader-safe?): reader-safe when the reader can be asked where it fails on
		# the form, as it does not crash on it
		(define (read-cst input)
			(let* ((bv (to-bytes input)) (n (bytevector-length bv)) (closes (close-counts bv n)))
				# → (values token acc): the first non-trivia token from i or #false, trivia pushed onto acc
				(define (next i acc fail)
					(if (= i n)
						(values #f acc)
						(let ((t (token-at bv n closes i fail)))
							(if (trivia? t) (next (token-end t) (cons t acc) fail) (values t acc)))))
				# t starts a datum → (values node acc), acc then holding the node's tokens
				(define (datum t acc fail)
					(let ((kind (token-kind t)) (start (token-start t)))
						(cond
							((eq? kind 'atom) (values (node 'atom start (token-end t) '()) (cons t acc)))
							# the reader takes ,@ as , then a symbol from @ when no datum follows it
							((eq? kind 'unquote-splicing)
								(let ((r (call/cc
											(λ (back)
												(lets ((x acc (quoted t acc (λ (message offset reader-safe) (back #f)))))
													(cons x acc))))))
									(if r
										(values (car r) (cdr r))
										(quoted (list 'unquote start (+ start 1)) acc fail))))
							((memq kind quote-kinds) (quoted t acc fail))
							(else
								(let ((kind (cdr (assq kind open-kinds))))
									(let loop ((i (token-end t)) (acc (cons t acc)) (children '()))
										(lets ((u acc (next i acc fail)))
											(cond
												((not u) (fail "an unclosed (" start #t))
												((eq? (token-kind u) 'close)
													(values (node kind start (token-end u) (reverse children)) (cons u acc)))
												((eq? (token-kind u) 'dot) (dotted kind start u acc children fail))
												(else
													(lets ((child acc (datum u acc fail)))
														(loop (node-end child) acc (cons child children))))))))))))
				(define (quoted t acc fail)
					(lets ((u acc (next (token-end t) (cons t acc) fail)))
						(if (datum? u)
							(lets ((child acc (datum u acc fail)))
								(values (node (token-kind t) (token-start t) (node-end child) (list child)) acc))
							(fail "a quote without a datum" (token-start t) #t))))
				(define (dotted kind start dot acc children fail)
					(lets ((v acc (next (token-end dot) (cons dot acc) fail)))
						(cond
							# the reader reads it, then crashes in list->vector
							((not (eq? kind 'list)) (fail "a dot in a vector" (token-start dot) #f))
							((not (datum? v)) (fail "a dot without a datum after it" (token-start dot) #t))
							(else
								(lets ((tail acc (datum v acc fail)) (w acc (next (node-end tail) acc fail)))
									(cond
										((not w) (fail "an unclosed (" start #t))
										((eq? (token-kind w) 'close)
											(values (node 'dotted start (token-end w) (reverse (cons tail children))) (cons w acc)))
										(else (fail "a datum after a dotted tail" (token-start w) #t))))))))
				(call/cc
					(λ (k)
						(define (error-at message offset)
							(lets ((line column (line-column bv offset)))
								(k (make-cst-error message offset line column))))
						# for the form the reader starts at i, placed where the loader places it
						(define (form-fail i)
							(λ (message offset reader-safe)
								(if reader-safe
									(lets ((p why (read-extent bv i n)))
										(error-at message (if why (+ i p) offset)))
									(error-at message offset))))
						(let loop ((i 0) (acc '()) (top '()))
							(lets ((t acc (next i acc (form-fail i))))
								(cond
									((not t) (make-cst bv (reverse acc) (node 'file 0 n (reverse top))))
									((datum? t)
										# the reader must read the form as 1 datum, nothing more or less
										(lets ((x acc (datum t acc (form-fail i))) (p why (read-extent bv i n)))
											(cond
												(why (error-at why (+ i p)))
												((not (= (+ i p) (node-end x)))
													(error-at "the reader reads a different datum here" (node-start x)))
												(else (loop (node-end x) acc (cons x top))))))
									(else
										((form-fail i) (if (eq? (token-kind t) 'dot) "an unexpected ." "an unexpected )")
											(token-start t) #t)))))))))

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
