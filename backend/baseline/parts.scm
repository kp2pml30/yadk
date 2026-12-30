# What the compiler needs of its arena: the most that an item can write, by the source of each row of `rows`, as the defines of parts.myair
# Usage: ya-elab -I elab -I . parts.scm [--rows] FILE ..., where --rows prints what each row takes, for each kind of output

(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip))

# -- What code takes at most, #false if it only refuses: (FIXED WAYS V W). FIXED is octets of output, changes, opened arms, items on the stack,
# opened arms less ended ones, and how many words more than its record an item has. V and W are octets and changes for each word of the
# 1st v ones of the list and of the others. WAYS are such pairs by the name of a way: a word goes only 1 of them, so the longest one counts

(define none '((0 0 0 0 0 0) () (0 0) (0 0)))
(define (fixed out changes opens places left) (list (list out changes opens places left 0) '() '(0 0) '(0 0)))
(define (way-of ways w) (let ((p (assq w ways))) (if p (cdr p) '(0 0))))
(define (join f a b)
	(append (map (λ (p) (cons (car p) (zip f (cdr p) (way-of b (car p))))) a) (filter (λ (p) (not (assq (car p) a))) b)))
(define (sums a b) (append (zip + (take a 5) (take b 5)) (list (max (list-ref a 5) (list-ref b 5)))))
(define (add a b)
	(and a b (list (sums (car a) (car b)) (join + (cadr a) (cadr b)) (zip + (caddr a) (caddr b)) (zip + (cadddr a) (cadddr b)))))
(define (most a b)
	(cond
		((not a) b)
		((not b) a)
		(else
			(list (zip max (car a) (car b)) (join max (cadr a) (cadr b)) (zip max (caddr a) (caddr b)) (zip max (cadddr a) (cadddr b))))))
(define (longest c) (fold (λ (m p) (zip max m (cdr p))) '(0 0) (cadr c)))
(define (per-word c) (zip + (longest c) (zip max (caddr c) (cadddr c))))
(define (part c i) (list-ref (car c) i))

# How often a loop runs that writes: a number, or the way of a word that it does once. `each` evicts what is in the 7 registers of `lost`.
# A word from the 13th on goes to its cell by `out` and `bring`, 1 before is moved in its turn, or in a ring, or loaded. For WASM an argument
# is given and may also have a part in a new type; a number has 32 or 64 bits, 7 in each octet
(define loops
	'((each . 7) (out . cells) (bring . cells) (sort . turn) (sort-late . late-turn) (keep . ring) (unkeep . ring) (loads . load)
		(parameters . block) (objects . block) (groups . 5) (signed-groups . 10) (host-operands . give) (give . give) (kind-words . give) (wasm-parameters . block)))

# -- The source

(define (named tag ds) (filter (λ (d) (and (pair? d) (eq? (car d) tag))) ds))
(define (by-name f ds) (map (λ (d) (cons (f d) d)) ds))
(define (find-in l x) (let ((p (assq x l))) (and p (cdr p))))
(define (within? x t) (or (equal? x t) (and (pair? t) (or (within? x (car t)) (within? x (cdr t))))))
# T with the values of AS for their names
(define (instance t as)
	(cond ((pair? t) (cons (instance (car t) as) (instance (cdr t) as))) ((and (symbol? t) (assq t as)) => cdr) (else t)))

(define (costs-of files)
	(define ds (foldr append '() files))
	(define defines (by-name cadr (named 'define ds)))
	(define structs (by-name cadr (named 'struct ds)))
	(define macros (by-name caadr (named 'macro ds)))
	(define blocks (by-name cadr (append (named 'block ds) (named 'procedure ds))))
	(define lowerings (by-name cadr (named 'lowering ds)))
	# the loop goes on where the file with the block `next` is
	(define elsewhere (foldr append '() (map (λ (f) (let ((bs (by-name cadr (named 'block f)))) (if (assq 'next bs) (map car bs) '()))) files)))
	(define (expanded x)
		(let ((m (and (pair? x) (symbol? (car x)) (find-in macros (car x)))))
			(and m (instance (caddr m) (zip cons (cdadr m) (cdr x))))))

	(define (value x op)
		(define (v x) (value x op))
		(cond
			((number? x) x)
			((symbol? x) (let ((d (find-in defines x))) (if d (v (caddr d)) (error "parts: no number: " x))))
			((equal? x '(item op)) op)
			((eq? (car x) '+) (fold + 0 (map v (cdr x))))
			((eq? (car x) '*) (fold * 1 (map v (cdr x))))
			((eq? (car x) '-) (- (v (cadr x)) (v (caddr x))))
			((eq? (car x) '<<) (* (v (cadr x)) (expt 2 (v (caddr x)))))
			((eq? (car x) 'size)
				(fold (λ (n f) (+ n (if (pair? f) (v (cadr f)) 8))) 0 (cddr (find-in structs (cadr x)))))
			((expanded x) => v)
			(else (error "parts: no number: " x))))
	# a length as a number, and how often it has v and the rest of e; `paid` is as many names as the record has words besides
	(define (length-of x op)
		(cond
			((equal? x '(item e)) '(0 1 1))
			((equal? x '(item v)) '(0 1 0))
			((equal? x 'paid) '(0 0 1))
			((equal? x '(- (item e) (item v))) '(0 0 1))
			((and (pair? x) (memq (car x) '(+ -))) (zip (if (eq? (car x) '+) + -) (length-of (cadr x) op) (length-of (caddr x) op)))
			(else (list (value x op) 0 0))))
	(define (table-of name) (map (λ (r) (cons (value (car r) 0) (cadr r))) (cddr (find-in (by-name cadr (named 'code-table ds)) name))))
	(define rows (table-of 'rows))
	(define wasm-rows (table-of 'wasm-rows))
	(define (row-name op) (let ((p (assv op rows))) (if p (cdr p) (error "parts: no row " op))))
	(define up (value 'up 0))
	(define (maker? op) (pair? (filter (λ (o) (= op (value o 0))) '(op-new op-new-klass op-new-with-klass))))
	# the lengths that a lowering has names for, to be put into what it pushes
	(define (lengths-of begins)
		(define paid? (within? 'a-charge begins))
		(foldr
			(λ (x r)
				(cond
					((not (and (pair? x) (eq? (car x) 'let))) r)
					((equal? (caddr x) '(state wide)) (if paid? (cons (cons (cadr x) 'paid) r) r))
					((within? '(item e) (caddr x)) (cons (cons (cadr x) (caddr x)) r))
					(else r)))
			'() (cdr begins)))

	# the items XS of a lowering, where `of-known-sizes` is around those that take the 1st way of their row: a slot is a constant that was pushed since the last
	# item that sets another name. The counts of a new object may be known too, but the image may have no room for their Klass
	(define (marked xs op)
		(define ops-of-slots (list (value 'op-get 0) (value 'op-set 0)))
		(define const (value 'any-const 0))
		(define (known? x names) (pair? (filter (λ (y) (equal? x y)) names)))
		(let loop ((xs xs) (names '()))
			(if (null? xs) '()
				(lets ((x (car xs)) (h (and (pair? x) (car x))) (keep (λ (x names) (cons x (loop (cdr xs) names)))) (o (and (memq h '(push push-long)) (value (cadr x) op))))
					(cond
						((memq h '(begin local items)) (loop (append (cdr x) (cdr xs)) names))
						((and (eq? h 'push) (= o const)) (keep x (cons (list-ref x 3) names)))
						((and (eq? h 'push) (memv o ops-of-slots) (known? (list-ref x 5) names)) (keep (list 'of-known-sizes x) '()))
						((memq h '(push push-long push-list)) (keep x '()))
						((expanded x) => (λ (y) (loop (cons y (cdr xs)) names)))
						(else (keep x names)))))))

	# FINAL is the first op that isn't for the sink: 0 for an ELF, -1 for WASM, else the output is records, each item of which is as long as 1 of the input.
	# Unless it KNOWS, an item takes the longest way wherever it is pushed: then what a row takes is at least the sum of what its items take
	(define (costs-for final knows)
		# IN is the block or procedure, OP the op at work, and LS are the loops around
		(define (ends? xs ls)
			(and (pair? xs)
				(let last? ((x (last xs #false)))
					(and (pair? x)
						(cond
							((or (memq (car x) '(jump return dispatch)) (memq (car x) ls)) #true)
							((eq? (car x) 'begin) (ends? (cdr x) ls))
							((and (eq? (car x) 'if) (pair? (cdddr x))) (and (last? (caddr x)) (last? (cadddr x))))
							((expanded x) => last?)
							(else #false))))))
		(define (all xs in op ls)
			(if (null? xs) none
				(lets ((x (car xs)) (h (and (pair? x) (car x))))
					(cond
						((memq h '(begin local items)) (all (append (cdr x) (cdr xs)) in op ls))
						((memq h '(when unless))
							(lets ((then (all (cddr x) in op ls)) (rest (all (cdr xs) in op ls)))
								(add (one (cadr x) in op ls) (if (ends? (cddr x) ls) (most then rest) (add (most then none) rest)))))
						((and (not (memq h '(emit state! push push-list push-long))) (expanded x)) => (λ (y) (all (cons y (cdr xs)) in op ls)))
						(else (add (one x in op ls) (all (cdr xs) in op ls)))))))
		(define (one x in op ls)
			(define (parts-of xs) (all (filter pair? xs) in op ls))
			(if (not (pair? x)) none
				(case (car x)
					((emit) (add (fixed (value (caddr x) op) 0 0 0 0) (parts-of (cdr x))))
					((call)
						(add (parts-of (caddr x))
							(cond
								((eq? (cadr x) 'assign) (fixed 0 1 0 0 0))
								# a comparison has paid for it
								((and (eq? (cadr x) 'compare) (not (eq? in 'flush))) none)
								(else (code (cadr x) op)))))
					((jump)
						(cond
							((memq (cadr x) '(refused)) #false)
							((eq? (cadr x) 'ended) (fixed 0 0 0 0 -1))
							((memq (cadr x) elsewhere) none)
							(else (code (cadr x) op))))
					((state!)
						(cond
							((and (eq? (cadr x) 'held) (not (equal? (caddr x) 0))) (code 'flush op))
							((and (eq? (cadr x) 'open) (pair? (caddr x))) (fixed 0 0 1 0 1))
							(else (parts-of (cddr x)))))
					((push) (pushed (value (cadr x) op) '(0 0 0)))
					((of-known-sizes) (pushed-by (row-of (value (cadadr x) op) #true) (if (eq? (caadr x) 'push) '(0 0 0) (length-of (caddr (cadr x)) op))))
					((push-list) (pushed (value (cadr x) op) (length-of (list '+ (list-ref x 8) (list-ref x 3)) op)))
					# what is left of its list is counted with the row
					((push-long) (if (= (value (cadr x) op) op) (fixed 0 0 0 1 0) (pushed (value (cadr x) op) (length-of (caddr x) op))))
					((if) (add (one (cadr x) in op ls) (most (all (list (caddr x)) in op ls) (all (cdddr x) in op ls))))
					((loop)
						(lets ((c (all (cdddr x) in op (cons (cadr x) ls))) (c (or c none)) (n (find-in loops (cadr x))))
							(cond
								((equal? (cdr c) (cdr none))
									(add (parts-of (map cadr (caddr x)))
										(cond
											((equal? (car c) (car none)) none)
											((number? n) (cons (map (λ (k) (* n k)) (car c)) (cdr none)))
											((and n (equal? (cddar c) (cddar none))) (list (car none) (list (cons n (take (car c) 2))) '(0 0) '(0 0)))
											(else (error "parts: a loop that writes needs a bound: " (cadr x))))))
								(else (error "parts: a loop around one for each word: " (cadr x))))))
					(else
						(cond
							((memq (car x) ls) none)
							((expanded x) => (λ (y) (all (list y) in op ls)))
							(else (parts-of x)))))))
		(define (code name op)
			(let ((b (find-in blocks name)))
				(if b (all (list-tail b (if (eq? (car b) 'block) 3 5)) name op '()) (error "parts: no block " name))))
		(define (pushed op len) (pushed-by (row op) len))
		(define (pushed-by c len)
			(lets ((per (per-word c)) (k (car len)) (f (car c)) (times (λ (n) (map (λ (k) (* n k)) per))))
				(list (list (+ (car f) (* k (car per))) (+ (cadr f) (* k (cadr per))) (caddr f) 1 (list-ref f 4) (+ k (list-ref f 5)))
					'() (times (cadr len)) (times (caddr len)))))
		(define (pushes l op)
			(if (and (pair? l) (eq? (car l) 'if)) (most (pushes (caddr l) op) (pushes (cadddr l) op)) (all (if knows (marked l op) l) 'lowering op '())))
		# which op of rank 0 behind the other ranks it is, those on floats, those on memory and then `op-image`, or #false
		(define (behind-of op)
			(define (among first n) (let ((k (- op (value first 0)))) (and (<= 0 k) (< k (value n 0)) k)))
			(if (= op (value 'op-image 0)) (+ (value 'floats 0) (value 'atomics 0))
				(or (among 'op-float-1 'floats) (let ((k (among 'op-cas 'atomics))) (and k (+ (value 'floats 0) k))))))
		# in the table for WASM a 2nd arm is behind the ops of rank 0, and behind the end those
		(define (name-of op)
			(let ((i (cond ((= op (value 'op-arm 0)) up) ((behind-of op) => (λ (k) (+ up 2 k))) (else op))))
				(if (and (< final 0) (or (< op up) (not (= i op)))) (cdr (assv i wasm-rows)) (row-name op))))
		(define (own op)
			(lets ((name (name-of op)) (l (find-in lowerings name)))
				(cond
					((or (< op final) (and (< 0 final) (behind-of op)))
						(let ((k (if (< op up) op (- op up))) (size (value '(size record) 0)))
							(add (list (car none) '() '(8 0) '(8 0))
								(cond
									((= k (value 'op-branch 0)) (fixed size 0 1 0 1))
									((or (maker? op) (memv k (map (λ (o) (value o 0)) '(op-jump op-jump-indirect op-exit)))) (fixed size 0 0 0 -1))
									(else (fixed size 0 0 0 0))))))
					# the end of an arm is on the account of its branch
					((= op (value 'op-branch 0)) (add (code name op) (code (name-of (value 'op-arm 0)) op)))
					(l (all (list (list-ref l 4)) name op '()))
					(else (code name op)))))
		(define (row op) (row-of op #false))
		# SIZED: with the 1st way of its pushes, that for numbers which are known
		(define (row-of op sized)
			(let ((l (and (>= op final) (find-in lowerings (row-name op)))))
				(cond
					((not l) (own op))
					# 1 round for each word, then the last one
					((within? 'rest-of l)
						(lets ((o (own op)) (ps (list-ref l 5)) (last (add o (pushes (caddr ps) op))) (round (add o (pushes (cadddr ps) op))) (each (take (car round) 2)))
							(if (not (and (equal? (cdr round) (cdr none)) (equal? (cdr last) (cdr none)) (= 0 (part round 2)) (= 0 (part round 5))))
								(error "parts: a round with lists or branches: " (cadr l)))
							(list (append (take (car last) 3) (cons (max (part last 3) (part round 3)) (list-tail (car last) 4))) '() each each)))
					(else
						(lets ((ps (instance (list-ref l 5) (lengths-of (list-ref l 4)))))
							(add (own op) (pushes (if (and sized (eq? (car ps) 'if)) (caddr ps) ps) op)))))))
		# what a comparison that waits takes, then (OP NAME ALL OWN) for each row, where OWN is without what it pushes
		(cons (code 'flush 0)
			(map (λ (r) (list (car r) (name-of (car r)) (row (car r)) (own (car r)))) (filter (λ (r) (or (< (car r) (value 'op-arm 0)) (< (value 'op-finish 0) (car r)))) rows))))

	# -- Which items a row pushes

	# (OP LENGTH FRONT) for each item, for each way through the row; #false for an op that the sink takes
	(define (items-of op final)
		(define (flat xs)
			(foldr
				(λ (x r)
					(cond
						((not (pair? x)) r)
						((memq (car x) '(begin local items)) (append (flat (cdr x)) r))
						((eq? (car x) 'push) (cons (list (value (cadr x) op) '(0 0 0) 0) r))
						((eq? (car x) 'push-list)
							(cons (list (value (cadr x) op) (length-of (list '+ (list-ref x 8) (list-ref x 3)) op) (value (list-ref x 3) op)) r))
						((eq? (car x) 'push-long)
							(let ((to (value (cadr x) op))) (cons (list to (if (= to op) '(0 0 0) (length-of (caddr x) op)) 0) r)))
						((memq (car x) '(if when unless loop)) (error "parts: a condition around some of the items: " x))
						((expanded x) => (λ (y) (append (flat (list y)) r)))
						(else r)))
				'() xs))
		(define (ways ps) (if (and (pair? ps) (eq? (car ps) 'if)) (append (ways (caddr ps)) (ways (cadddr ps))) (list (flat ps))))
		(let ((l (and (>= op final) (find-in lowerings (row-name op)))))
			(and l (ways (instance (list-ref l 5) (lengths-of (list-ref l 4)))))))

	# What items do to the open branches: (FIRST TOP LEFT ENDED). FIRST is `block`, `other`, or #false without any item, TOP the most that are
	# open, LEFT those at the end, and ENDED whether a body has come to its end: the next item closes a branch then, but not if it's a block
	(define (then a b)
		(cond
			((not (car a)) b)
			((not (car b)) a)
			(else
				(let ((left (if (and (cadddr a) (eq? (car b) 'other)) (- (caddr a) 1) (caddr a))))
					(list (car a) (max (cadr a) (+ left (cadr b))) (+ left (caddr b)) (cadddr b))))))
	(define nothing '(#false 0 0 #false))
	(define plain '(other 0 0 #false))
	(define (union a b) (foldr (λ (x r) (if (has? r x) r (cons x r))) b a))
	(define (has? l x) (and (pair? l) (or (equal? (car l) x) (has? (cdr l) x))))
	(define (pairs a b) (foldr (λ (x r) (union (map (λ (y) (then x y)) b) r)) '() a))
	# for each way through the item
	(define (arms op final)
		(let ((ways (items-of op final)) (k (if (< op up) op (- op up))))
			(cond
				(ways
					(let ((all
								(foldr (λ (w r) (union (foldr (λ (i r) (if (= (car i) op) r (pairs (arms (car i) final) r))) (list nothing) w) r)) '() ways)))
						(when (and (has? (map (λ (i) (= (car i) op)) (foldr append '() ways)) #true) (pair? (filter (λ (s) (not (or (equal? s nothing) (equal? s plain)))) all)))
							(error "parts: a round with branches or blocks: " op))
						all))
				((= k (value 'op-block 0)) '((block 0 0 #false)))
				((= k (value 'op-branch 0)) '((other 1 1 #false)))
				((or (maker? op) (memv k (map (λ (o) (value o 0)) '(op-jump op-jump-indirect op-exit)))) '((other 0 0 #true)))
				(else (list plain)))))
	# how many items are at most below one with a lowering, from the start of OP on
	(define (height op final)
		(define (below is)
			(cond
				((null? is) 0)
				((not (items-of (caar is) final)) (below (cdr is)))
				((= (caar is) op) (if (null? (cdr is)) 0 (error "parts: a round has to push its rest last: " op)))
				(else (max (+ (length (cdr is)) (height (caar is) final)) (below (cdr is))))))
		(fold max 0 (map below (or (items-of op final) '()))))

	# -- What the costs above take for granted

	(define (occurs t p) (if (pair? t) (+ (if (p t) 1 0) (occurs (car t) p) (occurs (cdr t) p)) 0))
	# only DEFINITIONS have what P says
	(define (only-in what definitions p)
		(for-each
			(λ (d)
				(let ((name (if (pair? (cadr d)) (caadr d) (cadr d))))
					(when (and (< 0 (occurs d p)) (not (memq name definitions))) (error "parts: this is not counted: " (list what 'in name)))))
			(filter (λ (d) (and (pair? d) (pair? (cdr d)))) ds)))
	(define (sets f) (λ (t) (and (eq? (car t) 'state!) (pair? (cdr t)) (eq? (cadr t) f))))
	(define (check-writes)
		# `emit-chain` and `close-section` are only for the module, for which there is as much room as for the code
		# `sink-jump` and `sink-block` only go back over a jump
		(only-in 'pos '(emit head record-item compile emit-chain sink-jump sink-block) (sets 'pos))
		(only-in 'change '(assign second-arm compile) (sets 'change))
		(only-in 'open '(opened second-arm compile) (sets 'open))
		(only-in 'block-count '(a-split-if compile) (sets 'block-count))
		(only-in 'top '(push push-long push-list next compile) (sets 'top))
		(only-in 'mem_raw_store '(emit sink-arm sink-block refused emit-chain close-section) (λ (t) (eq? (car t) 'mem_raw_store)))
		(for-each
			(λ (l)
				(unless (= 1 (occurs ds (λ (t) (and (eq? (car t) 'loop) (pair? (cdr t)) (eq? (cadr t) (car l))))))
					(error "parts: the bound is for 1 loop of this name: " (car l))))
			loops))
	(define (splits t)
		(cond
			((not (pair? t)) 0)
			((memq (car t) '(a-split a-split-if)) 1)
			((expanded t) => splits)
			(else (fold + 0 (map splits t)))))
	# with those of the items that it pushes
	(define (splits-of op final)
		(let ((l (and (>= op final) (find-in lowerings (row-name op)))))
			(if l
				(+ (splits (list-ref l 4))
					(fold max 0 (map (λ (w) (fold + 0 (map (λ (i) (if (= (car i) op) 0 (splits-of (car i) final))) w))) (or (items-of op final) '()))))
				0)))
	(define (check-row op final)
		(let ((l (find-in lowerings (row-name op))) (ways (items-of op final)))
			(when ways
				(let ((begins (list-ref l 4)) (all (foldr append '() ways)))
					(when (pair? (filter (λ (i) (> (cadr (cadr i)) (caddr (cadr i)))) all))
						(unless (or (within? '(wanted (<= (item v) (item e)) bad-list) begins) (within? '(a-charge (item v) n) begins))
							(error "parts: v is a length, but not known to be e at most: " (cadr l))))
					(when (pair? (filter (λ (i) (> (* 8 (caddr i)) (value (cadr (assq 'fronts (filter pair? (find-in structs 'work)))) 0))) all)) (error "parts: too many words in front: " (cadr l)))
					# the array of blocks has 2 for each record, and 1 more for `op-program`
					(when (> (+ (splits-of op final) (if (has? (map car (arms op final)) 'block) 1 0)) (if (= op (value 'op-program 0)) 3 2))
						(error "parts: more than 2 blocks: " (cadr l)))))))

	(define start (value 'op-start 0))
	(define cursors (map (λ (o) (value o 0)) '(op-fill op-outwards op-load-names op-put-words op-collect op-save op-bring op-collect-here)))
	(define finals (list 0 up start -1))
	(define tables (map (λ (final) (costs-for final #true)) finals))
	(define table (foldr append '() (map cdr tables)))
	(define sums (map (λ (final) (cdr (costs-for final #false))) finals))
	(define (record? op) (not (or (= op start) (memv op cursors))))
	(define (records-of sums) (filter (λ (r) (record? (car r))) (foldr append '() sums)))
	(define wasm (list-ref sums 3))
	(define ops (map car (cdar tables)))
	# the most of (F OP FINAL) for the ops
	(define (top-of f ops) (fold (λ (m final) (fold (λ (m op) (max m (f op final))) m ops)) 0 finals))
	(define (of-arms i) (λ (op final) (fold (λ (m s) (max m (list-ref s i))) 0 (arms op final))))
	(check-writes)
	(for-each (λ (final) (for-each (λ (op) (check-row op final)) ops)) finals)
	(list (car sums) table (filter (λ (r) (or (< (car r) start) (<= (value 'op-seal 0) (car r)))) (car sums)) (records-of (take sums 3)) (records-of (list wasm))
		(caddr (assv start table)) (caddr (assv start wasm)) (caar tables)
		(value '(size change) 0) (value '(size branch) 0) (max (value 'head-size 0) (value '(size header) 0)) (value 'wasm-head 0) (value 'image-tail 0) (value '(size record) 0)
		(top-of (of-arms 1) ops) (- (quotient (value 'stack-size 0) (value '(size work) 0)) (top-of height ops))))

# -- The defines

# SMALL has the sums for an ELF from the ranks 0 and 1, WASM those for all records and WASM, RECORDS those for all records and the other
# outputs, TABLE what each row takes, also for what is no record. OPENED is how many branches are open at most while a record is at work besides
# those before it; the stack has ROOM left
(define (defines-of table small records wasm start wasm-start flush change branch head wasm-head image-tail size opened room)
	(define (top rs f) (fold (λ (m r) (max m (f (caddr r)))) 0 rs))
	(define (own f) (fold (λ (m r) (max m (f (cadddr r)))) 0 table))
	(define words (/ size 8))
	# the factors of a number that isn't known here have to be powers of 2
	(define (power n) (let loop ((p 1)) (if (>= p n) p (loop (* p 2)))))
	(define (times x n)
		(cons '+ (let loop ((n n) (k 0) (r '())) (if (= n 0) r (loop (quotient n 2) (+ k 1) (if (= 1 (modulo n 2)) (cons (list '<< x k) r) r))))))
	# a comparison that waits is written before the item
	(define octets (+ (own (λ (c) (part c 0))) (part flush 0)))
	(define a-word (own (λ (c) (car (per-word c)))))
	(define changes (+ (own (λ (c) (part c 1))) (part flush 1)))
	(define changes-a-word (own (λ (c) (cadr (per-word c)))))
	(define all (append records wasm))
	(define more (max (part start 5) (top all (λ (c) (part c 5)))))
	(define (out-slack start) (+ (part start 0) octets (* more a-word) 8))
	# what comes before an item and what `enter` keeps for its list are both within the share of its record. A share is for the sum of all that an
	# item is lowered to, as if no branch were closed again
	(define (share rs i a-word) (top rs (λ (c) (max (part c i) (* words (+ a-word (list-ref (per-word c) i)))))))
	(define (out-share rs) (power (share rs 0 a-word)))
	(define (change-share rs) (power (* change (share rs 1 changes-a-word))))
	(define (is name n) (list 'define name n))
	(define pushes (max (part start 3) (top table (λ (c) (part c 3)))))
	(when (> pushes room) (error "parts: the stack is too small, it needs more items by " (- pushes room)))
	(list
		(is 'most-octets octets) (list 'macro '(octets-of-words n) (times 'n a-word))
		(is 'most-changes changes) (list 'macro '(changes-of-words n) (times 'n (* change changes-a-word)))
		(is 'most-pushes pushes)
		(is 'out-share (out-share small)) (is 'out-share-large (out-share records))
		# the code, then the module, which has less for each function and type than the code
		(is 'out-share-wasm (* 2 (out-share wasm)))
		(is 'change-share (change-share small)) (is 'change-share-large (change-share all))
		(is 'branch-share (power (* branch (top all (λ (c) (part c 2))))))
		# what is there before the first record, what an ELF has behind the code, and what the last item may take. A store is of 8 octets
		(is 'out-slack (+ head image-tail (out-slack start))) (is 'out-slack-wasm (+ wasm-head (* 2 (out-slack wasm-start))))
		(is 'change-slack (* change (+ (max (part start 1) (part wasm-start 1)) changes (* more changes-a-word))))
		(is 'branch-slack (* branch opened))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (flag? (λ (s) (and (pair? args) (equal? (car args) s)))) (rows? (flag? "--rows"))
			(names (if rows? (cdr args) args)))
		(define (datums name)
			(let ((text (read-file-string (sys-fs sys) name)))
				(if text (map strip (read-datums name (string->bytes text))) (error "parts: cannot read " name))))
		(define t (costs-of (map datums names)))
		(define (line . xs) (string-append (foldr (λ (x r) (if (equal? r "") (str x) (string-append (str x) " " r))) "" xs) "\n"))
		(define text
			(if rows?
				(foldr (λ (r s) (let ((c (caddr r))) (string-append (line (car r) (cadr r) (car c) (per-word c)) s))) "" (cadr t))
				(string-append "# Written by parts.scm from the rows, see there: what an item takes at most, then the parts of the arena. A share is the octets for\n"
					"# each 64 of the input, as many as a record has, rounded up to a power of 2, and a slack is added once\n"
					(foldr (λ (d s) (string-append (str d) "\n" s)) "" (apply defines-of (cdr t))))))
		(if (write-stdout sys text) 0 1)))
