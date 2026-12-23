# Random programs with objects that run: each is made along 1 run of it, with a store of its own by the ops of
# docs/spec/yair/{core,ref}.yamd, so that no op is UB and the status is known: a digest of all that the last block can reach
# Usage: ya-elab -I . THIS COUNT SEED DIR: writes DIR/oN.yair and DIR/oN.status

(import (owl toplevel) (ya sys))

(define (str n) (number->string n 10))
(define (name c n) (string->symbol (string-append c (str n))))
(define (rnd s n) (let ((t (modulo (+ (* s 6364136223846793005) 1442695040888963407) 18446744073709551616))) (values t (modulo (quotient t 4294967296) n))))

# A world is (S N E H ITEMS): the random state, the next number of a name, the scope, the store and the items of the block, the
# last one first. The scope is ((NAME TYPE VALUE) ...); a value is a number, the name of a block for a `code` type, and for `any`
# (obj . ID) or (code . NAME). The store is ((ID SLOTS OCTETS) ...), 0 the empty object
(define (scope w) (caddr w))
(define (store w) (cadddr w))
(define (items w) (list-ref w 4))
(define (roll w n) (lets ((s i (rnd (car w) n))) (values (cons s (cdr w)) i)))
(define (pick w l) (lets ((w i (roll w (length l)))) (values w (list-ref l i))))
# the item `let` of OP, whose name is then the first of the scope
(define (bind w op type value)
	(let ((x (name "v" (cadr w))))
		(list (car w) (+ (cadr w) 1) (cons (list x type value) (scope w)) (store w) (cons (list 'let x op) (items w)))))
(define (act w item h) (list (car w) (cadr w) (scope w) h (cons item (items w))))
(define (last-name w) (car (car (scope w))))
(define (word w v) (bind w (list 'const 64 v) 64 v))

(define (of-type w t) (filter (λ (b) (equal? (cadr b) t)) (scope w)))
(define (objects w) (filter (λ (b) (eq? (car (caddr b)) 'obj)) (of-type w 'any)))
(define (object w b) (cdr (assv (cdr (caddr b)) (store w))))
(define (with l i v) (append (take l i) (cons v (drop l (+ i 1)))))
(define (put h id slots octets) (map (λ (o) (if (= (car o) id) (list id slots octets) o)) h))
(define (repeat n v) (map (λ (_) v) (iota 0 1 n)))
# a word of the value V, one in scope if there is
(define (index w v)
	(let ((l (filter (λ (b) (= (caddr b) v)) (of-type w 64))))
		(if (null? l) (let ((w (word w v))) (values w (last-name w))) (values w (car (car l))))))
(define (little l) (foldr (λ (x r) (+ x (* 256 r))) 0 l))
(define (octets-of v n) (if (= n 0) '() (cons (modulo v 256) (octets-of (quotient v 256) (- n 1)))))

# -- Ops with an object, each a new world

(define (read-slot w b i)
	(lets ((w x (index w i))) (bind w (list 'any-read-slot (car b) x) 'any (list-ref (car (object w b)) i))))
(define (write-slot w b i y)
	(lets ((w x (index w i)) (o (object w b)))
		(act w (list 'any-write-slot (car b) x (car y)) (put (store w) (cdr (caddr b)) (with (car o) i (caddr y)) (cadr o)))))
(define (read-octets w b i n)
	(lets ((w x (index w i)))
		(bind w (list 'any-read-octets (* 8 n) (car b) x) (* 8 n) (little (take (drop (cadr (object w b)) i) n)))))
(define (write-octets w b i n y)
	(lets ((w x (index w i)) (o (object w b)) (l (cadr o)))
		(act w (list 'any-write-octets (* 8 n) (car b) x (car y))
			(put (store w) (cdr (caddr b)) (car o) (append (take l i) (append (octets-of (caddr y) n) (drop l (+ i n))))))))
(define (same w a b) (bind w (list 'any-eq (car a) (car b)) 1 (if (equal? (caddr a) (caddr b)) 1 0)))

(define (a-constant w)
	(lets ((w n (pick w '(8 64 64))) (w v (roll w 1000000007)) (v (modulo (* v v) (expt 2 n)))) (bind w (list 'const n v) n v)))
(define (step w)
	(lets ((objs (objects w)) (full (filter (λ (b) (pair? (car (object w b)))) objs)) (w n (pick w '(1 8)))
			(wide (filter (λ (b) (>= (length (cadr (object w b))) n)) objs)) (w k (roll w 9)))
		(cond
			((< k 2) (a-constant w))
			((= k 2) (bind w '(ref_empty) 'any '(obj . 0)))
			((and (= k 3) (pair? objs)) (lets ((w a (pick w objs)) (w b (pick w objs))) (same w a b)))
			((and (memv k '(4 5)) (pair? full))
				(lets ((w b (pick w full)) (w i (roll w (length (car (object w b))))) (w y (pick w (of-type w 'any))))
					(if (= k 4) (read-slot w b i) (write-slot w b i y))))
			((and (> k 5) (pair? wide))
				(lets ((w b (pick w wide)) (w i (roll w (- (+ (length (cadr (object w b))) 1) n))) (l (of-type w (* 8 n))))
					(if (or (= k 6) (null? l)) (read-octets w b i n) (lets ((w y (pick w l))) (write-octets w b i n y)))))
			(else (a-constant w)))))
(define (steps w n) (if (= n 0) w (steps (step w) (- n 1))))

# -- The digest: 31 times that of the ones before plus the word

(define (add w d b)
	(lets ((w (bind w (list 'int_zext 64 (car b)) 64 (caddr b))) (x (car (scope w)))
			(w (bind w (list 'int_shl 5 (car d)) 64 (modulo (* 32 (caddr d)) (expt 2 64)))) (y (car (scope w)))
			(w (bind w (list 'int_sub (car y) (car d)) 64 (modulo (- (caddr y) (caddr d)) (expt 2 64)))) (z (car (scope w)))
			(w (bind w (list 'int_add (car z) (car x)) 64 (modulo (+ (caddr z) (caddr x)) (expt 2 64)))))
		w))
# D once more, as the first of the scope
(define (word-again w d) (bind w (list 'int_zext 64 (car d)) 64 (caddr d)))
# F for each of L, with the digest so far, which is the first of the scope, and leaves the new one there
(define (over f w l) (fold (λ (w x) (f w (car (scope w)) x)) w l))
(define (add-of make) (λ (w d x) (let ((w (make w x))) (add w d (car (scope w))))))
(define (digest w)
	(lets ((words (filter (λ (b) (number? (cadr b))) (scope w))) (objs (objects w)) (objs (take objs (min 5 (length objs)))) (w (word w 1)))
		(define (inside w b)
			(lets ((w (over (add-of (λ (w i) (read-octets w b i 1))) w (iota 0 1 (min 12 (length (cadr (object w b))))))))
				# whose object is in each slot that has one
				(fold
					(λ (w i)
						(lets ((d (car (scope w))) (w (read-slot w b i)) (x (car (scope w))))
							(if (eq? (car (caddr x)) 'obj) (over (add-of (λ (w o) (same w x o))) (word-again w d) objs) (word-again w d))))
					w (iota 0 1 (length (car (object w b)))))))
		(fold inside (over add w words) objs)))

# -- Blocks. DONE has those behind it, HEAD the parameters of the block B

(define (type-text t) (if (number? t) (list 'bv t) (if (pair? t) (cons 'code (map type-text (cdr t))) t)))
(define (close w b head end done) (cons (append (list 'block b head) (reverse (cons end (items w)))) done))
(define (some w l) (if (null? l) (values w '()) (lets ((w k (roll w 3)) (w r (some w (cdr l)))) (values w (if (and (> k 0) (< (length r) 9)) (cons (car l) r) r)))))
# a run from the block B on, LEFT more of them, with parameters for the entries FIRST and ARGS
(define (go w left b first args done)
	(lets ((n (cadr w)) (entries (append first args)) (e (zip (λ (i x) (cons (name "p" (+ n i)) (cdr x))) (iota 0 1 (length entries)) entries))
			(head (map (λ (x) (list (car x) (type-text (cadr x)))) e)) (w (list (car w) (+ n (length e)) e (store w) '()))
			(w k (roll w 12)) (w (steps w k)) (w k (roll w 6)) (next (name "b" left)))
		(define (jump-to w first end)
			(lets ((w args (some w (scope w)))) (go w (- left 1) next first args (close w b head (end (map car args)) done))))
		(cond
			((= left 0)
				(lets ((w (digest w)) (d (car (scope w))) (w (bind w (list 'int_lshr 32 (car d)) 64 (quotient (caddr d) (expt 2 32)))) (w (add w d (car (scope w)))) (d (car (scope w))))
					(values (car w) (reverse (close w b head (list 'linux_amd64_exit (car d)) done)) (modulo (caddr d) 256))))
			((= k 0) (jump-to w '() (λ (xs) (list 'jump next xs))))
			((and (= k 1) (pair? (of-type w 1)))
				(lets ((w c (pick w (of-type w 1))) (dead '((let z (const 64 97)) (linux_amd64_exit z))))
					(jump-to w '() (λ (xs) (let ((live (list (list 'jump next xs)))) (cons 'branch (cons (car c) (if (= (caddr c) 1) (list live dead) (list dead live)))))))))
			# through a slot, if an object has one
			((= k 2)
				(lets ((w args (some w (scope w))) (t (cons 'code (map cadr args))) (w (bind w (list 'addr next) t next))
						(w (bind w (list 'to-any (last-name w)) 'any (cons 'code next))) (y (car (scope w)))
						(full (filter (λ (b) (pair? (car (object w b)))) (objects w)))
						(w (if (null? full) w (lets ((w b (pick w full)) (w i (roll w (length (car (object w b)))))) (read-slot (write-slot w b i y) b i))))
						(w (bind w (list 'cast (type-text t) (last-name w)) t next)))
					(go w (- left 1) next '() args (close w b head (list 'jump-indirect (last-name w) (map car args)) done))))
			# from 2^32 slots or octets on the lowering takes the second target
			((= k 3)
				(lets ((w r (pick w '(0 1 4294967296 18446744073709551615))) (w o (pick w (if (< r 2) '(4294967296 18446744073709551608) '(0 8 4294967296))))
						(w x (index w r)) (w y (index w o)))
					(jump-to w '() (λ (xs) (list 'ref_new x y '(made ()) (list next xs))))))
			(else
				(lets ((w r (roll w 6)) (w o (pick w '(0 1 7 8 9 16 40))) (w x (index w r)) (w y (index w o))
						# the kinds of 0 slots and 0 octets are 1 object
						(id (if (and (= r 0) (= o 0)) 0 (length (store w))))
						(h (if (= id 0) (store w) (append (store w) (list (list id (repeat r '(obj . 0)) (repeat o 0)))))) (w (list (car w) (cadr w) (scope w) h (items w))))
					(jump-to w (list (list 'new 'any (cons 'obj id))) (λ (xs) (list 'ref_new x y (list next xs) '(full ())))))))))

(define (a-program s)
	(lets ((s left (rnd s 12)) (s blocks status (go (list s 0 '() '((0 () ())) '()) left 'start '() '() '())))
		(values s (append '((dialect int) (dialect ref) (dialect linux_amd64)) (append blocks '((block full () (let z (const 64 98)) (linux_amd64_exit z)) (block made ((o any)) (let z (const 64 99)) (linux_amd64_exit z))))) status)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (count (string->number (car args) 10)) (dir (caddr args)))
		(let loop ((n 0) (s (string->number (cadr args) 10)))
			(if (= n count) (begin (write-stdout sys (string-append "yair-text objects: " (str count) " to run\n")) 0)
				(lets ((s forms status (a-program s)))
					(define (write end what) (write-file-string (sys-fs sys) (string-append dir "/o" (str n) end) what))
					(write ".yair" (foldr (λ (f r) (string-append (list->string (render f '())) "\n" r)) "" forms))
					(write ".status" (string-append (str status) "\n"))
					(loop (+ n 1) s))))))
