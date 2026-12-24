# What the compiler needs of its arena: the most that an item can write, by the source of each row of `rows`, as the defines of parts.myair
# Usage: ya-elab -I elab -I . parts.scm [--rows] FILE ..., where --rows prints what each row takes

(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip))

# -- What code takes at most, #false if it only refuses: (FIXED WAYS V W). FIXED is octets of output, changes, opened arms, items on the stack
# and opened arms less ended ones. V and W are octets and changes for each word of the 1st v ones of the list and of the others. WAYS are
# such pairs by the name of a way: a word goes only 1 of them, so the longest one counts

(define none '((0 0 0 0 0) () (0 0) (0 0)))
(define (fixed out changes opens places left) (list (list out changes opens places left) '() '(0 0) '(0 0)))
(define (way-of ways w) (let ((p (assq w ways))) (if p (cdr p) '(0 0))))
(define (join f a b)
	(append (map (λ (p) (cons (car p) (zip f (cdr p) (way-of b (car p))))) a) (filter (λ (p) (not (assq (car p) a))) b)))
(define (add a b)
	(and a b (list (zip + (car a) (car b)) (join + (cadr a) (cadr b)) (zip + (caddr a) (caddr b)) (zip + (cadddr a) (cadddr b)))))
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
# A word from the 13th on goes to its cell by `out` and `bring`, 1 before is moved in its turn, or in a ring, or loaded
(define loops
	'((each . 7) (out . cells) (bring . cells) (sort . turn) (sort-late . late-turn) (keep . ring) (unkeep . ring) (loads . load)
		(parameters . block) (objects . block)))

# -- The source

(define (named tag ds) (filter (λ (d) (and (pair? d) (eq? (car d) tag))) ds))
(define (by-name f ds) (map (λ (d) (cons (f d) d)) ds))
(define (find-in l x) (let ((p (assq x l))) (and p (cdr p))))

(define (costs-of files)
	(define ds (foldr append '() files))
	(define defines (by-name cadr (named 'define ds)))
	(define structs (by-name cadr (named 'struct ds)))
	(define macros (by-name caadr (named 'macro ds)))
	(define blocks (by-name cadr (append (named 'block ds) (named 'procedure ds))))
	(define lowerings (by-name cadr (named 'lowering ds)))
	# the loop goes on where the file with the block `next` is
	(define elsewhere (foldr append '() (map (λ (f) (let ((bs (by-name cadr (named 'block f)))) (if (assq 'next bs) (map car bs) '()))) files)))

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
			(else (error "parts: no number: " x))))
	# a length as a number, and how often it has v and the rest of e
	(define (length-of x op)
		(cond
			((equal? x '(item e)) '(0 1 1))
			((equal? x '(item v)) '(0 1 0))
			((equal? x '(- (item e) (item v))) '(0 0 1))
			((and (pair? x) (eq? (car x) '+)) (zip + (length-of (cadr x) op) (length-of (caddr x) op)))
			(else (list (value x op) 0 0))))
	(define rows (map (λ (r) (cons (value (car r) 0) (cadr r))) (cddar (named 'code-table ds))))

	(define (expanded x)
		(let ((m (and (pair? x) (symbol? (car x)) (find-in macros (car x)))))
			(and m
				(let ((as (zip cons (cdadr m) (cdr x))))
					(let subst ((t (caddr m)))
						(cond ((pair? t) (cons (subst (car t)) (subst (cdr t)))) ((and (symbol? t) (assq t as)) => cdr) (else t)))))))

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
					((and (not (memq h '(emit state! push push-list))) (expanded x)) => (λ (y) (all (cons y (cdr xs)) in op ls)))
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
				((push-list) (pushed (value (cadr x) op) (length-of (list '+ (list-ref x 8) (list-ref x 3)) op)))
				((if) (add (one (cadr x) in op ls) (most (all (list (caddr x)) in op ls) (all (cdddr x) in op ls))))
				((loop)
					(lets ((c (all (cdddr x) in op (cons (cadr x) ls))) (c (or c none)) (n (find-in loops (cadr x))))
						(cond
							((equal? (cdr c) (cdr none))
								(add (parts-of (map cadr (caddr x)))
									(cond
										((equal? (car c) (car none)) none)
										((number? n) (cons (map (λ (k) (* n k)) (car c)) (cdr none)))
										((and n (equal? (cddar c) '(0 0 0))) (list (car none) (list (cons n (take (car c) 2))) '(0 0) '(0 0)))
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
	(define (pushed op len)
		(lets ((c (row op)) (per (per-word c)) (times (λ (n) (map (λ (k) (* n k)) per))))
			(list (zip + (append (times (car len)) '(0 1 0)) (car c)) '() (times (cadr len)) (times (caddr len)))))
	(define (pushes l op)
		(if (eq? (car l) 'if) (most (pushes (caddr l) op) (pushes (cadddr l) op)) (all l 'lowering op '())))
	(define (row op)
		(lets ((name (find-in-numbers rows op)) (l (find-in lowerings name)))
			(if l (add (all (list (list-ref l 4)) name op '()) (pushes (list-ref l 5) op)) (code name op))))
	(define (find-in-numbers l n) (let ((p (assv n l))) (if p (cdr p) (error "parts: no row " n))))
	# (OP NAME ALL OWN), where OWN is without what it pushes
	(define table
		(map (λ (r) (lets ((l (find-in lowerings (cdr r))) (c (row (car r)))) (list (car r) (cdr r) c (if l (all (list (list-ref l 4)) (cdr r) (car r) '()) c)))) rows))
	(define start (value 'op-start 0))
	(list (filter (λ (r) (not (= (car r) start))) table) (caddr (assv start table)) (code 'flush 0)
		(value '(size change) 0) (value '(size branch) 0) (value 'head-size 0) (value '(size record) 0)))

# -- The defines

(define (defines-of table start flush change branch head size)
	(define (top f) (fold (λ (m r) (max m (f (caddr r)))) 0 table))
	(define (own f) (fold (λ (m r) (max m (f (cadddr r)))) 0 table))
	(define words (/ size 8))
	# what is a factor of a word has to be a power of 2
	(define (power n) (let loop ((p 1)) (if (>= p n) p (loop (* p 2)))))
	# the end of an arm gives its changes back
	(define (goes-on? c) (>= (part c 4) 0))
	# a comparison that waits is written before the item
	(define octets (+ (own (λ (c) (part c 0))) (part flush 0)))
	(define a-word (power (own (λ (c) (car (per-word c))))))
	(define changes (+ (own (λ (c) (part c 1))) (part flush 1)))
	(define changes-a-word (power (own (λ (c) (cadr (per-word c))))))
	(list
		(cons 'most-octets octets) (cons 'octets-a-word a-word) (cons 'most-changes changes) (cons 'changes-a-word changes-a-word)
		(cons 'most-pushes (max (part start 3) (top (λ (c) (part c 3)))))
		# with the list of the item at work, for which `enter` keeps room
		(cons 'out-share (power (max (* words a-word) (top (λ (c) (max (part c 0) (* words (car (per-word c)))))))))
		(cons 'change-share
			(power (* change (max (* words changes-a-word) (top (λ (c) (max (if (goes-on? c) (part c 1) 0) (* words (cadr (per-word c))))))))))
		(cons 'branch-share (power (* branch (top (λ (c) (part c 4))))))
		# what is there before the first record, and what the last item may take, with up to 3 words before its list. A store is of 8 octets
		(cons 'out-slack (+ head (part start 0) octets (* 3 a-word) 8))
		(cons 'change-slack (* change (+ (max (part start 1) (top (λ (c) (part c 1)))) changes (* 3 changes-a-word))))
		(cons 'branch-slack (* branch (max (part start 2) (top (λ (c) (part c 2))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (rows? (and (pair? args) (equal? (car args) "--rows"))) (names (if rows? (cdr args) args)))
		(define (datums name)
			(let ((text (read-file-string (sys-fs sys) name)))
				(if text (map strip (read-datums name (string->bytes text))) (error "parts: cannot read " name))))
		(define t (costs-of (map datums names)))
		(define (line . xs) (string-append (foldr (λ (x r) (if (equal? r "") (str x) (string-append (str x) " " r))) "" xs) "\n"))
		(define text
			(if rows?
				(foldr (λ (r s) (let ((c (caddr r))) (string-append (line (car r) (cadr r) (take (car c) 5) (per-word c)) s))) "" (car t))
				(string-append "# Written by parts.scm from the rows, see there: what an item takes at most, then the parts of the arena. A share is the octets for\n"
					"# each 64 of the input, as many as a record has, rounded up to a power of 2, and a slack is added once\n"
					(foldr (λ (d s) (string-append "(define " (str (car d)) " " (str (cdr d)) ")\n" s)) "" (apply defines-of t)))))
		(if (write-stdout sys text) 0 1)))
