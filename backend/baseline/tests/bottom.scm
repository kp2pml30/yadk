# Bottom programs as records, DIR/N.in, and what `bl-image` makes of them, DIR/N.want, which is empty for a refusal: random ones, whose
# names are below 4096 and whose types may be wrong, those at the limits, and with `all` the lowered programs of
# elab/tests/sx-baseline/elf.scm. DIR/N.low is what `ol-program` makes of one with objects, as records. DIR/N.why is what a refusal says,
# where only 1 is right. DIR/N.broken are records with mistakes
# Usage: ya-elab -I . THIS DIR COUNT SEED [all]

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src base) (backend amd64-baseline image)
	(backend object lower) (frontend sx source read) (only (frontend sx source eval) from-list) (frontend sx baseline stack) (bootstrap yair-compiler main) (backend baseline tests records))

(define (several f n s) (if (= n 0) (values '() s) (lets ((x s (f s)) (r s (several f (- n 1) s))) (values (cons x r) s))))
(define num number->nat)
(define (sx-list l) (foldr (λ (x r) (list 'Cons x r)) 'Nil l))

(define constants
	(list 0 1 7 255 #x7FFFFFFF #x80000000 #xFFFFFFFF #x100000000 #x123456789ABCDEF0 #x7FFFFFFFFFFFFFFF #x8000000000000000 #xFFFFFFFFFFFFFFFF))
(define widths '(1 7 8 32 63 64 64 64 64))

# E are the names in scope, (NAME . WIDTH), 0 for an address. With WILD? an op can be wrong
(define (any-name e s) (if (null? e) (values 3 s) (lets ((b s (choose s e))) (values (car b) s))))
(define (bind x w e) (cons (cons x w) (filter (λ (b) (not (= (car b) x))) e)))
# one with a width, or #false
(define (name-of-width e s) (let ((ok (filter (λ (b) (> (cdr b) 0)) e))) (if (null? ok) (values #false s) (choose s ok))))
(define (an-op e blocks wild? s)
	(lets ((k s (pick s 48)) (y s (any-name e s)) (z s (any-name e s)) (w s (any-name e s)) (b s (name-of-width e s))
			(k (if b k 0)) (b (or b (cons 0 1))) (n s (choose s widths))
			(c s (choose s constants)) (r s (pick s 15000)) (c2 (if (= 0 (modulo r 3)) c (modulo r 5000))) (shift s (pick s 66)) (l s (pick s blocks))
			(odd s (pick s 60)) (bn (if (and wild? (= odd 0)) (+ (cdr b) 1) (cdr b))))
		(define (is o w) (values (cons o w) s))
		(define (N x) (num x))
		(cond
			((< k 6) (is (list 'bConst (N n) (N c2)) n))
			((= k 6) (is (list 'bAddr (N (if (and wild? (= odd 1)) blocks l))) 0))
			((< k 10) (is (list 'bAdd (N bn) (N (car b)) (N y)) (cdr b)))
			((< k 12) (is (list 'bSub (N bn) (N (car b)) (N y)) (cdr b)))
			((< k 15) (is (list 'bEq (N y) (N z)) 1))
			((< k 17) (is (list 'bLtu (N y) (N z)) 1))
			((= k 17) (is (list 'bZext (N n) (N y)) n))
			((= k 18) (is (list 'bTrunc (N n) (N y)) n))
			((= k 19) (is (list 'bShl (N bn) (N shift) (N (car b))) (cdr b)))
			((= k 20) (is (list 'bLshr (N shift) (N (car b))) (cdr b)))
			((= k 21) (is (list 'bWord (N y)) 64))
			((= k 22) (is (list 'bCode 'Nil (N y)) 0))
			((= k 23) (is (list 'bLoad (N y) (N 1)) 8))
			((< k 26) (is (list 'bLoad (N y) (N (if (and wild? (= odd 2)) 3 8))) (if (and wild? (= odd 2)) 24 64)))
			((= k 26) (is (list 'bRead (N y) (N z) (N w)) 64))
			((= k 27) (is (list 'bWrite (N y) (N z) (N w)) 64))
			((= k 28) (is (list 'bMmap (N y)) 64))
			((< k 31) (is (list 'bMul (N bn) (N (car b)) (N y)) (cdr b)))
			((= k 31) (is (list 'bDivu (N (car b)) (N y)) (cdr b)))
			((= k 32) (is (list 'bRemu (N (car b)) (N y)) (cdr b)))
			((= k 33) (is (list 'bAshr (N bn) (N shift) (N (car b))) (cdr b)))
			((= k 34) (is (list 'bSext (N n) (N y)) n))
			((= k 35) (is (list 'bLts (N bn) (N (car b)) (N y)) 1))
			((< k 39) (is (list (list-ref '(bAnd bOr bXor) (- k 36)) (N (car b)) (N y)) (cdr b)))
			((< k 44) (is (list (list-ref '(bShlBy bLshrBy bAshrBy bDivs bRems) (- k 39)) (N bn) (N (car b)) (N y)) (cdr b)))
			((< k 46) (is (list 'bAsk (N (modulo c (expt 2 31))) (N y) (N z) (N w) (N (car b))) 64))
			(else (is (list 'bLoad (N y) (N 8)) 64)))))
(define (a-do e s)
	(lets ((k s (pick s 4)) (y s (any-name e s)) (z s (any-name e s)))
		(values (cond ((= k 0) (list 'bForget (num y) (num z))) ((= k 1) (list 'bStore (num y) (num 1) (num z))) (else (list 'bStore (num y) (num 8) (num z)))) s)))
(define (new-name s)
	(lets ((k s (pick s 40)) (x s (pick s 60)))
		(cond ((= k 0) (values 4095 s)) ((= k 1) (values 0 s)) ((= k 2) (pick s 4096)) (else (values x s)))))
(define (arguments e s)
	(lets ((k s (pick s 8)) (n s (pick s (if (= k 0) 40 (if (< k 4) 15 6)))) (scattered s (pick s 2)) (from s (pick s 3)))
		(if (= scattered 0) (several (λ (s) (any-name e s)) n s)
			# positions near their own, for chains and rings of moves
			(several (λ (s) (lets ((i s (pick s 14))) (values (+ i from) s))) n s))))
(define (an-end e blocks s)
	(lets ((k s (pick s 6)) (xs s (arguments e s)) (l s (pick s blocks)) (v s (any-name e s)))
		(values
			(cond ((= k 0) (list 'bExit (num v))) ((= k 1) (list 'bJumpInd (num v) (sx-list (map num xs)))) (else (list 'bJump (num l) (sx-list (map num xs))))) s)))
(define (body e blocks size depth wild? s)
	(lets ((k s (pick s 12)))
		(cond
			((= size 0)
				(lets ((k s (pick s 2)) (c s (any-name e s)))
					(if (and (= k 0) (> depth 0))
						(lets ((n s (pick s 9)) (m s (pick s 9)) (a s (body e blocks n (- depth 1) wild? s)) (b s (body e blocks m (- depth 1) wild? s)))
							(values (list 'bBranch (num c) a b) s))
						(an-end e blocks s))))
			((= k 0) (lets ((f s (a-do e s)) (r s (body e blocks (- size 1) depth wild? s))) (values (list 'bDo f r) s)))
			((and (= k 1) (> depth 0))
				(lets ((x s (new-name s)) (y s (any-name e s)) (z s (any-name e s)) (o s (choose s '(bEq bLtu))) (n s (pick s size)) (e (bind x 1 e))
						(a s (body e blocks n (- depth 1) wild? s)) (b s (body e blocks (- size 1) (- depth 1) wild? s)))
					(values (list 'bLet (num x) (list o (num y) (num z)) (list 'bBranch (num x) a b)) s)))
			(else
				(lets ((x s (new-name s)) (r s (an-op e blocks wild? s)) (t s (body (bind x (cdr r) e) blocks (- size 1) depth wild? s)))
					(values (list 'bLet (num x) (car r) t) s))))))
(define (type-of n) (if (= n 0) (list 'bCodeOf 'Nil) (list 'bBv (num n))))
(define (block blocks first? wild? s)
	(lets ((k s (pick s 6)) (n s (if first? (values 0 s) (pick s (if (= k 0) 30 (if (= k 1) 13 6))))) (ws s (several (λ (s) (choose s (cons 0 widths))) n s))
			(size s (pick s 40)) (depth s (pick s 4)) (e (zip cons (iota 1 1 (+ n 1)) ws)) (t s (body e blocks size depth wild? s)))
		(values (list 'bBlock (sx-list (map type-of ws)) t) s)))
(define (program s)
	(lets ((k s (pick s 4)) (blocks s (pick s 8)) (blocks (+ blocks 1)) (wild? (= k 0)))
		(let loop ((i 0) (s s) (done '()))
			(if (= i blocks) (values (sx-list (reverse done)) s) (lets ((b s (block blocks (= i 0) wild? s)) ) (loop (+ i 1) s (cons b done)))))))

# -- Programs with objects, made of bottom ones: some ops and jumps become those on objects. No name 0, as nothing may set it

(define (width-of-op f e)
	(define (of y) (let ((b (assv (nat->number y) e))) (if b (cdr b) 0)))
	(case (car f)
		((bConst bAdd bSub bMul bZext bTrunc bShl bShlBy bLshrBy bAshrBy bAshr bSext bDivs bRems) (nat->number (cadr f)))
		((bEq bLtu bLts) 1) ((bLshr) (of (caddr f))) ((bDivu bRemu bAnd bOr bXor) (of (cadr f))) ((bLoad) (* 8 (nat->number (caddr f)))) ((bAddr bCode) 0) (else 64)))
(define small-sizes (list 0 0 1 2 3 7 8 9 16 4000 #xFFFFFFFF #x100000000 #x2000000000000000))
(define (with-objects program s)
	(define (name y) (let ((n (nat->number y))) (cond ((= n 0) (num 61)) ((>= n 4093) (num 4092)) (else y))))
	(define (names l) (sx-list (map name (from-list l))))
	(define (renamed f)
		(case (car f)
			((bConst bAddr) f)
			((bZext bTrunc bShl bLshr bAshr bSext) (append (reverse (cdr (reverse f))) (list (name (list-ref f (- (length f) 1))))))
			((bAdd bSub bMul bShlBy bLshrBy bAshrBy bLts bDivs bRems) (list (car f) (cadr f) (name (caddr f)) (name (cadddr f))))
			((bAsk) (cons 'bAsk (cons (cadr f) (map name (cddr f)))))
			((bLoad) (list 'bLoad (name (cadr f)) (caddr f)))
			((bStore) (list 'bStore (name (cadr f)) (caddr f) (name (cadddr f))))
			((bCode) (list 'bCode (cadr f) (name (caddr f))))
			(else (cons (car f) (map name (cdr f))))))
	(define (an-object-op f e s)
		(lets ((words (filter (λ (b) (= (cdr b) 64)) e)) (wild s (pick s 200)) (from (if (or (null? words) (= wild 0)) e words)) (k s (pick s 3))
				(k (if (null? words) 0 k)) (y s (any-name from s)) (i s (any-name from s)) (z s (any-name e s)) (m s (pick s 3)))
			(values
				(case (car f)
					((bAddr) (list 'oAddr (cadr f)))
					((bWord) (list 'oToAny (cadr f)))
					((bCode) (list 'oCast 'Nil (caddr f)))
					((bEq) (if (= k 0) (cons 'oSame (cdr f)) (list 'oB f)))
					((bStore) (if (= k 0) (list 'oB f) (if (= k 1) (list 'oSet (num y) (num i) (num z)) (list 'oStore (caddr f) (num y) (num i) (num z)))))
					((bLoad)
						(cond
							((= k 0) (list 'oB f))
							((or (= k 1) (= 1 (nat->number (caddr f)))) (list 'oLoad (caddr f) (num y) (num i)))
							(else (list 'oGet (num y) (num i)))))
					((bMmap) (if (= k 0) (list 'oB f) (if (= m 0) 'oEmpty (list 'oGet (num y) (num i)))))
					(else (list 'oB f)))
				s)))
	(define (sized x e k s)
		(lets ((c s (choose s small-sizes)) (unknown s (pick s 3)) (ok (filter (λ (b) (= (cdr b) 64)) e)))
			(if (and (= unknown 0) (pair? ok))
				(lets ((b s (choose s ok))) (k (car b) (λ (t) t) s))
				(k x (λ (t) (list 'oLet (num x) (list 'oB (list 'bConst (num 64) (num c))) t)) s))))
	(define (term t e blocks s)
		(case (car t)
			((bLet)
				(lets ((x (name (cadr t))) (f (renamed (caddr t))) (w (width-of-op f e)) (g s (an-object-op f e s))
						(r s (term (cadddr t) (bind (nat->number x) w e) blocks s)))
					(values (list 'oLet x g r) s)))
			((bDo) (lets ((g s (an-object-op (renamed (cadr t)) e s)) (r s (term (caddr t) e blocks s))) (values (list 'oDo g r) s)))
			((bBranch)
				(lets ((a s (term (caddr t) e blocks s)) (b s (term (cadddr t) e blocks s))) (values (list 'oBranch (name (cadr t)) a b) s)))
			((bExit) (values (list 'oExit (name (cadr t))) s))
			(else
				(lets ((k s (pick s 3)) (xs (names (caddr t))))
					(cond
						((eq? (car t) 'bJumpInd) (values (list 'oJumpInd (name (cadr t)) xs) s))
						((= k 0) (values (list 'oJump (cadr t) xs) s))
						(else
							(lets ((ys s (arguments e s)) (m s (pick s blocks)) (ys (names (sx-list (map num ys)))))
								(sized 70 e
									(λ (r with-r s)
										(sized 71 (bind r 64 e) (λ (b with-b s) (values (with-r (with-b (list 'oNew (num r) (num b) (cadr t) xs (num m) ys))) s)) s))
									s))))))))
	(let ((bs (from-list program)))
		(let loop ((l bs) (s s) (done '()))
			(if (null? l) (values (sx-list (reverse done)) s)
				(lets ((ws (map (λ (t) (if (eq? (car t) 'bBv) (nat->number (cadr t)) 0)) (from-list (cadar l)))) (e (zip cons (iota 1 1 (+ 1 (length ws))) ws))
						(ts s (several (λ (s) (pick s 2)) (length ws) s))
						(types (zip (λ (w k) (cond ((= w 0) (list 'oCodeOf 'Nil)) ((and (= w 64) (= k 0)) 'oAny) (else (list 'oBv (num w))))) ws ts))
						(t s (term (caddr (car l)) e (length bs) s)))
					(loop (cdr l) s (cons (list 'oBlock (sx-list types) t) done)))))))
(define (image-with-objects p) (let ((low (ol-program p))) (if (eq? low 'None) 'None (bl-image (cadr low)))))

# -- The limits: names, positions of parameters and of arguments below 4096, a block 0 without parameters

(define (a-let x k) (list 'bLet (num x) (list 'bConst (num 64) (num x)) k))
(define (blocks-of . bs) (sx-list (map (λ (b) (list 'bBlock (sx-list (map type-of (car b))) (cadr b))) bs)))
(define (exit x) (list 'bExit (num x)))
(define (jump-with n to) (a-let 4095 (list 'bJump (num to) (sx-list (map (λ (_) (num 4095)) (iota 0 1 n))))))
(define (wide n) (map (λ (_) 64) (iota 0 1 n)))
(define limits
	(list 'Nil (blocks-of (list '() (exit 0))) (blocks-of (list '(64) (exit 1)))
		(blocks-of (list '() (a-let 4095 (exit 4095)))) (blocks-of (list '() (a-let 4096 (exit 1)))) (blocks-of (list '() (exit 4096)))
		(blocks-of (list '() (jump-with 4095 1)) (list (wide 4095) (exit 4095)))
		(blocks-of (list '() (jump-with 4096 1)) (list (wide 4096) (exit 1)))
		(blocks-of (list '() (jump-with 12 1)) (list (wide 5000) (exit 4095)))
		(blocks-of (list '() (jump-with 1 1)) (list '(64) (exit 2))) (blocks-of (list '() (jump-with 1 2)) (list '(64) (exit 2)))
		# parameters that are wider than a word, in a register and in a cell
		(blocks-of (list '() (jump-with 1 1)) (list '(65) (exit 1))) (blocks-of (list '() (jump-with 1 1)) (list (list (- (expt 2 63) 1)) (exit 1)))
		(blocks-of (list '() (jump-with 14 1)) (list (map (λ (i) (+ 100 i)) (iota 0 1 14)) (jump-with 14 1)))
		# a width that no op takes
		(blocks-of (list '() (jump-with 1 1)) (list '(100) (list 'bLet (num 2) (list 'bLshr (num 3) (num 1)) (exit 2))))
		(blocks-of (list '() (jump-with 1 1)) (list '(100) (list 'bLet (num 2) (list 'bAdd (num 100) (num 1) (num 1)) (exit 2))))
		(blocks-of (list '() (list 'bLet (num 2) (list 'bConst (num 0) (num 1)) (exit 2))))
		(blocks-of (list '() (list 'bLet (num 2) (list 'bConst (num 65) (num 1)) (exit 2))))))

# The last slot whose place is below 2^64, the one behind it, and a parameter that is an object already
(define (object-blocks . bs) (sx-list (map (λ (b) (list 'oBlock (sx-list (car b)) (cadr b))) bs)))
(define (o-exit x) (list 'oExit (num x)))
(define (with-slot i k) (list 'oLet (num 1) 'oEmpty (list 'oLet (num 2) (list 'oB (list 'bConst (num 64) (num i))) k)))
(define (get-of i) (object-blocks (list '() (with-slot i (list 'oLet (num 3) (list 'oGet (num 1) (num 2)) (o-exit 2))))))
(define (set-of i) (object-blocks (list '() (with-slot i (list 'oDo (list 'oSet (num 1) (num 2) (num 1)) (o-exit 2))))))
(define last-slot (- (expt 2 61) 3))
(define object-limits
	(list (get-of last-slot) (get-of (+ last-slot 2)) (set-of last-slot) (set-of (+ last-slot 2))
		(object-blocks (list '() (list 'oLet (num 1) 'oEmpty (list 'oJump (num 1) (sx-list (list (num 1) (num 1))))))
			(list (list 'oAny (list 'oBv (num 64)))
				(list 'oLet (num 3) (list 'oToAny (num 1)) (list 'oLet (num 4) (list 'oToAny (num 2)) (o-exit 2)))))))

# Records that no program stands for, all to refuse: of another rank than the program, and a parameter `any` in rank 0. In front the
# number of the record that is refused, and the reason
(define any (expt 2 63))
(define ends-with-1 (list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) '(59 0 0 0 1 0 0 0)))
# Programs of rank 2 with BLOCKS blocks, whose records RS end with a mistake; behind it is no op, for another refusal if it's taken. With 31 blocks 0 to 27
# stand for the runtime, 28 is the start, 29 a lambda, 30 isn't there yet, and what is split off begins at 31. The mistake is at the start; behind that
# and all constants but LAST; in the lambda, with all; and there behind a group of V lambdas, whose name is 2
(define (wrong blocks why rs) (cons (list (length rs) why) (raw-records blocks 2 (append rs (list '(199 0 0 0 0 0 0 0))))))
(define (first-blocks n) (foldr (λ (i l) (append (list (list 37 0 0 0 i 0 0 0) '(38 64 0 1 0 0 0 1) '(59 0 0 0 1 0 0 0)) l)) '() (iota 0 1 n)))
(define (at-start why . rs) (wrong 31 why (append (first-blocks 28) rs)))
# as many constants as `run-constants` in ../lisp.myair, so this is the slot of the last one, and the one behind it isn't there
(define last 55)
(define behind (+ last 1))
(define (start-at block) (list 83 0 0 0 block 0 0 last))
(define (starts n k) (append (first-blocks n) (cons (start-at 28) (map (λ (i) (list 86 0 0 0 0 i 0 5)) (iota 1 1 (+ k 1))))))
(define (in-start why . rs) (wrong 31 why (append (starts 28 (- last 1)) rs)))
# as `wrong`, in a program with small integers, behind K constants, of which that in slot 13 is #f
(define (in-small-start k why . rs)
	(let ((w (wrong 31 why
				(append (first-blocks 28)
					(cons (start-at 28) (append (map (λ (i) (list 86 0 0 0 0 i 0 (if (= i 13) 13 (* 2 i)))) (iota 1 1 (+ k 1))) rs))))))
		(cons (car w) (with-small (cdr w)))))
(define begun (append (starts 28 last) (list '(89 0 0 0 29 0 0 0) '(84 0 0 0 29 0 0 0))))
(define (in-body why . rs) (wrong 31 why (append begun rs)))
(define (in-group v why . rs) (wrong 31 why (append begun (cons (list 94 0 2 2 0 0 0 v 0 0) rs))))
(define (in-bottom why r) (cons (list 3 why) (raw-records 1 0 (list '(0 0 0 0 0 0 0 0) '(1 64 0 1 0 0 0 1) r '(22 0 0 0 1 0 0 0)))))
(define (a-lambda c d) (list 95 0 3 0 2 c d 2 0 0 0))
(define (in-body-of-objects why r) (cons (list 3 why) (raw-records 1 1 (list (quote (37 0 0 0 0 0 0 0)) (quote (38 64 0 1 0 0 0 1)) r (quote (59 0 0 0 1 0 0 0))))))
# in a program with small integers, behind 1 of 30 bits and the empty object
(define (beside-integers why r) (cons (list 4 why) (with-small (raw-records 1 1 (list (quote (37 0 0 0 0 0 0 0)) (quote (38 30 0 1 0 0 0 1)) (quote (74 0 0 2 0 0 0 0)) r (quote (59 0 0 0 1 0 0 0)))))))
# the records L with a collector from block H on; blocks from B on with as many parameters as KS says; the 20 that stand for a collector; and a new object at
# record 5 in front of them with N words
# of the name X in its list
(define (heaped h l) (append (take l 32) (words (list h) (list-tail l 40))))
(define (low-blocks b ks)
	(foldr append '() (zip (λ (b k) (list (append (list 0 0 k 0 b 0 0 0) (map (λ (_) 64) (iota 0 1 k))) (quote (1 64 0 1 0 0 0 1)) (quote (22 0 0 0 1 0 0 0)))) (iota b 1 (+ b (length ks))) ks)))
(define (a-heap b) (low-blocks b (append (list 2 4 5) (iota 5 1 22))))
(define (new-with n x) (append (list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) (list 38 64 0 4090 0 0 0 1) (list 38 64 0 4089 0 0 0 1)
	(append (list 79 0 n 0 1 1 1 0) (map (λ (_) x) (iota 0 1 n))) '(37 0 0 0 1 0 0 0) '(38 64 0 1 0 0 0 1) '(59 0 0 0 1 0 0 0)) (a-heap 2)))
(define odd-records
	(list
		# a charge that is too short; a block that isn't there; too many arguments; a list with too few names, and with one that is not set
		(in-body 7 '(93 0 1 2 1 0 0 2 0)) (in-body 4 '(93 0 2 2 99 0 0 2 0 0)) (in-body 8 (list 93 0 2 2 1 0 0 (expt 2 28) 0 0))
		(in-body 7 '(96 0 4 2 1 0 0 3 0 0 0 0)) (in-body 5 '(96 0 3 2 1 0 0 1 7 0 0)) (in-body 5 '(96 0 3 2 1 0 0 1 2 0 0))
		(in-body 5 '(99 0 4 0 0 1 0 2 1 2 0 0)) (in-body 7 '(99 0 2 0 0 1 0 3 0 0))
		(in-body 7 '(100 0 1 2 0 1 0 0 0)) (in-body 5 '(100 0 2 2 2 1 0 0 0 0)) (in-body 5 '(100 0 2 2 0 2 0 0 0 0)) (in-body 5 '(100 0 2 3 0 1 0 0 0 0))
		(in-body 8 (list 94 0 2 2 0 0 0 (expt 2 27) 0 0)) (in-body 8 (list 91 0 0 2 0 (expt 2 27) 0 0)) (in-body 5 '(90 0 0 3 1 0 0 0))
		# 8 octets need 2 words; words that no small value has, 1 is a symbol
		(in-start 7 (list 88 0 1 0 0 last 0 8 0)) (in-start 8 (list 86 0 0 0 0 last 0 (expt 2 31))) (in-start 8 (list 86 0 0 0 0 last 0 1)) (in-start 8 (list 87 0 0 0 1 last 1 16))
		# with small integers: #f in another slot, something else in its slot, words that are too large, and 1 constant less than the start says
		(in-small-start 54 8 '(86 0 0 0 0 55 0 13)) (in-small-start 12 8 '(86 0 0 0 0 13 0 26)) (in-small-start 54 8 (list 86 0 0 0 0 55 0 (expt 2 31))) (in-small-start 54 3 '(89 0 0 0 29 0 0 0))
		# integers: no digit, one that is too large, a last one of 0, a small number, another kind, not in the next slot
		(in-start 7 (list 101 0 0 0 0 last 0 2)) (in-start 8 (list 101 0 2 0 0 last 0 2 (expt 2 32) 1)) (in-start 8 (list 101 0 2 0 0 last 0 10 5 0))
		(in-start 8 (list 101 0 1 0 0 last 0 2 (- (expt 2 29) 1))) (in-start 8 (list 101 0 1 0 0 last 0 10 0))
		(in-start 8 (list 101 0 1 0 0 last 0 5 (expt 2 29))) (in-start 8 (list 101 0 1 0 0 behind 0 2 (expt 2 29)))
		(in-body 3 (list 101 0 1 0 0 behind 0 2 (expt 2 29)))
		# symbols: not in the next slot; with the name in slot 0, in its own slot, in one that isn't there; in a body
		(in-start 8 (list 102 0 0 0 1 behind 0 0)) (in-start 8 (list 102 0 0 0 0 last 0 0)) (in-start 8 (list 102 0 0 0 last last 0 0))
		(in-start 8 (list 102 0 0 0 (expt 2 26) last 0 0)) (in-body 3 (list 102 0 0 0 1 behind 0 0))
		# constants: too many of them, fewer than the runtime reads; not in the next slot, too few; a pair of 1 that comes later, or of itself, or
		# of slot 0
		(at-start 8 (list 83 0 0 0 28 0 0 (expt 2 27))) (at-start 8 (list 83 0 0 0 28 0 0 (- last 1))) (at-start 8 '(83 0 0 0 28 0 0 0))
		(in-start 8 (list 86 0 0 0 0 last 0 5) (list 86 0 0 0 0 behind 0 5))
		(in-start 8 (list 86 0 0 0 0 (- (expt 2 27) 1) 0 5)) (in-start 8 '(86 0 0 0 0 0 0 5)) (in-start 8 (list 87 0 0 0 1 behind 1 1))
		(in-start 8 (list 88 0 1 0 0 behind 0 0 0)) (in-start 3 '(89 0 0 0 29 0 0 0)) (in-start 8 (list 87 0 0 0 1 last last 1))
		(in-start 8 (list 87 0 0 0 last last 1 1)) (in-start 8 (list 87 0 0 0 1 last (expt 2 26) 1))
		(in-start 8 (list 87 0 0 0 0 last 1 1)) (in-start 8 (list 87 0 0 0 1 last 0 1))
		# an op of a body at the start, a body before that, no start; a constant, a 2nd start and its end in a body; a slot of `rt` that isn't there
		# or has no constant
		(in-start 3 '(90 0 0 0 0 0 0 0)) (at-start 3 '(84 0 0 0 28 0 0 0)) (at-start 3 '(85 0 0 0 28 0 0 0)) (cons '(3 3) (raw-records 1 2 ends-with-1))
		(in-body 3 '(86 0 0 0 0 0 0 5)) (in-body 3 (list 86 0 0 0 0 behind 0 5)) (in-body 3 '(89 0 0 0 29 0 0 0)) (in-body 8 (list 90 0 0 2 behind 0 0 0))
		(in-body 8 '(90 0 0 2 0 0 0 0)) (in-body 3 '(98 0 0 0 1 0 0 0) (start-at 30))
		# lambdas: without a group, 1 too many, too few; not in the next slot; in another environment
		(in-body 3 (list 95 0 2 0 2 0 1 2 0 0)) (in-group 0 3 (a-lambda 2 1)) (in-group 1 3 (a-lambda 2 1) (a-lambda 2 2)) (in-group 1 3 '(98 0 0 0 1 0 0 0))
		(in-group 1 8 (a-lambda 2 (expt 2 20))) (in-group 2 8 (a-lambda 2 2)) (in-group 2 8 (a-lambda 2 1) (a-lambda 2 1)) (in-group 1 5 (a-lambda 0 1))
		(in-group 2 3 (a-lambda 2 1) '(98 0 0 0 1 0 0 0))
		# the start, a lambda and a frame as a block of the runtime, which isn't there
		(wrong 3 4 (append ends-with-1 (list (start-at 1)))) (wrong 31 4 (append (first-blocks 27) (list (start-at 27))))
		(wrong 31 4 (append (starts 27 last) (list '(89 0 0 0 29 0 0 0) '(84 0 0 0 27 0 0 0)))) (wrong 31 4 (append (starts 20 last) (list '(89 0 0 0 29 0 0 0) '(84 0 0 0 20 0 0 0))))
		(wrong 31 4 (append (starts 27 last) (list '(89 0 0 0 29 0 0 0) '(85 0 0 0 27 0 0 0))))
		# blocks that the compiler splits off, in each op that names 1
		(in-body 4 '(93 0 2 2 31 0 0 2 0 0)) (in-body 4 '(96 0 2 2 31 0 0 0 0 0)) (in-group 1 4 '(95 0 3 0 31 2 1 2 0 0 0))
		(in-start 4 (list 86 0 0 0 0 last 0 5) '(89 0 0 0 31 0 0 0))
		(in-body 4 '(98 0 0 0 1 0 0 0) '(37 0 0 0 30 0 0 0) '(57 0 0 0 31 0 0 0)) (in-body 4 '(98 0 0 0 1 0 0 0) '(37 0 0 0 30 0 0 0) '(39 0 0 1 31 0 0 0))
		(in-body 4 '(98 0 0 0 1 0 0 0) '(37 0 0 0 30 0 0 0) '(79 0 0 1 1 31 1 0)) (in-body 4 '(98 0 0 0 1 0 0 0) '(37 0 0 0 30 0 0 0) '(79 0 0 1 1 1 31 0))
		# a block of rank 1 and of rank 2 in an arm
		(in-body 3 '(92 0 0 2 0 0 0 0) '(97 0 0 0 2 0 0 0) '(98 0 0 0 1 0 0 0) '(37 0 0 0 30 0 0 0))
		(in-body 3 '(92 0 0 2 0 0 0 0) '(97 0 0 0 2 0 0 0) '(98 0 0 0 1 0 0 0) '(84 0 0 0 30 0 0 0))
		(wrong 2 3 (list '(37 0 0 0 0 0 0 0) '(38 1 0 1 0 0 0 1) '(56 0 0 0 1 0 0 0) '(59 0 0 0 1 0 0 0) '(37 0 0 0 1 0 0 0)))
		# ops of rank 1, 0 and the compiler's own
		(in-body 2 '(38 64 0 1 0 0 0 1)) (in-body 2 '(1 64 0 1 0 0 0 1)) (in-body 2 '(103 0 0 0 0 0 0 0)) (in-body 2 '(107 0 0 0 0 0 0 0))
		(cons '(4 2) (raw-records 2 2 (append ends-with-1 (list '(0 0 0 0 1 0 0 0)))))
		(cons '(2 2) (raw-records 1 2 (list '(37 0 0 0 0 0 0 0) '(90 0 0 1 0 0 0 0))))
		(cons '(1 2) (raw-records 1 1 (list '(84 0 0 0 0 0 0 0))))
		# a block twice, in a body, and not at the start; an op outside of a block; a body and an arm without an end
		(cons '(7 4) (raw-records 3 1 (append ends-with-1 (list '(37 0 0 0 1 0 0 0) '(38 64 0 1 0 0 0 1) '(59 0 0 0 1 0 0 0) '(37 0 0 0 1 0 0 0)))))
		(cons '(2 3) (raw-records 2 1 (list '(37 0 0 0 0 0 0 0) '(37 0 0 0 1 0 0 0)))) (cons '(1 3) (raw-records 1 0 (list '(0 0 1 0 0 0 0 0 64))))
		(cons '(1 3) (raw-records 2 0 (list '(0 0 0 0 1 0 0 0) '(0 0 0 0 0 0 0 0)))) (cons '(4 3) (raw-records 1 1 (append ends-with-1 (list '(38 64 0 1 0 0 0 1)))))
		(cons '(2 3) (raw-records 1 1 (list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1))))
		(cons '(4 3) (raw-records 1 1 (list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) '(56 0 0 0 1 0 0 0) '(59 0 0 0 1 0 0 0))))
		# records of a higher rank than the program, and an output that there isn't
		(cons '(0 1) (raw-records-to 2 1 0 (list '(0 0 0 0 0 0 0 0)))) (cons '(0 1) (raw-records-to 4 1 2 ends-with-1))
		# a collector in rank 0, or that is not there; blocks of rank 0 without one; a name that it uses, and more names than it has room for; its block with an op
		# of rank 1, and with a jump to a block that is not there
		(cons (quote (0 1)) (heaped 1 (raw-records 21 0 (cons (quote (0 0 0 0 0 0 0 0)) (cons (quote (1 64 0 1 0 0 0 1)) (cons (quote (22 0 0 0 1 0 0 0)) (a-heap 1)))))))
		(cons (quote (0 1)) (heaped 2 (raw-records 21 1 (append ends-with-1 (a-heap 1))))) (cons (quote (4 2)) (raw-records 3 1 (append ends-with-1 (a-heap 1))))
		(cons (quote (5 5)) (heaped 2 (raw-records 22 1 (new-with 1 4090)))) (cons (quote (5 7)) (heaped 2 (raw-records 22 1 (new-with 8193 1))))
		(cons (quote (5 2)) (heaped 1 (raw-records 21 1 (append ends-with-1 (list (quote (0 0 0 0 1 0 0 0)) (quote (38 64 0 1 0 0 0 1)) (quote (22 0 0 0 1 0 0 0)) (quote (0 0 0 0 2 0 0 0))) (low-blocks 3 (iota 0 1 18))))))
		(cons (quote (5 4)) (heaped 1 (raw-records 21 1 (append ends-with-1 (list (quote (0 0 0 0 1 0 0 0)) (quote (20 0 0 0 21 0 0 0)) (quote (0 0 0 0 2 0 0 0))) (low-blocks 3 (iota 0 1 18))))))
		# block 0 with a parameter, of rank 0; rank 0 in the 2nd arm of a block of rank 1, behind a block of rank 0; a name of 128 bits beside a new object
		(cons (quote (1 3)) (heaped 1 (raw-records 21 1 (cons (quote (0 0 1 0 0 0 0 0 64)) (a-heap 1)))))
		(cons (quote (8 2)) (heaped 1 (raw-records 21 1 (append (list (quote (37 0 0 0 0 0 0 0)) (quote (38 1 0 1 0 0 0 1)) (quote (56 0 0 0 1 0 0 0)) (quote (59 0 0 0 1 0 0 0))
			(quote (0 0 0 0 1 0 0 0)) (quote (1 64 0 1 0 0 0 1)) (quote (22 0 0 0 1 0 0 0)) (quote (1 64 0 1 0 0 0 1))) (low-blocks 2 (iota 0 1 18))))))
		(cons (quote (6 6)) (heaped 3 (raw-records 23 1 (append ends-with-1 (list (quote (37 0 1 0 1 0 0 0 128)) (quote (38 64 0 4 0 0 0 1)) (quote (79 0 1 4 4 2 2 1 1)) (quote (37 0 0 0 2 0 0 0)) (quote (38 64 0 1 0 0 0 1)) (quote (59 0 0 0 1 0 0 0))) (a-heap 3)))))
		# a new end of the heap
		(cons '(4 2) (raw-records 3 1
			(list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) '(38 64 0 2 0 0 0 0) '(1 64 0 2 0 0 0 0) '(79 0 0 1 2 1 2 0)
				(list 37 0 1 0 1 0 0 0 any) '(38 64 0 2 0 0 0 7) '(59 0 0 0 2 0 0 0) '(37 0 0 0 2 0 0 0) '(38 64 0 1 0 0 0 9) '(59 0 0 0 1 0 0 0))))
		# a jump that would go 1 block too far
		(cons '(2 2) (raw-records 3 0 (list '(0 0 0 0 0 0 0 0) '(57 0 0 0 1 0 0 0) '(0 0 0 0 1 0 0 0) '(1 64 0 1 0 0 0 1) '(22 0 0 0 1 0 0 0) '(0 0 0 0 2 0 0 0) '(1 64 0 1 0 0 0 2) '(22 0 0 0 1 0 0 0))))
		# accesses of 0, 3, 5 and 16 octets
		(in-bottom 6 '(13 0 0 2 1 0 0 0)) (in-bottom 6 '(13 3 0 2 1 0 0 0)) (in-bottom 6 '(14 5 0 0 1 1 0 0)) (in-bottom 6 '(14 16 0 0 1 1 0 0))
		# products and divisions: a name that is too high in each place, and a width of 0
		(in-bottom 5 '(23 64 0 4096 1 1 0 0)) (in-bottom 5 '(23 64 0 2 4096 1 0 0)) (in-bottom 5 '(23 64 0 2 1 4096 0 0)) (in-bottom 6 '(23 0 0 2 3 1 0 0))
		# a call of Linux: its number, 2 names in the list, 1 that is too high there
		(in-bottom 8 (list 16 0 0 2 1 1 1 (expt 2 31))) (in-bottom 7 '(16 0 2 2 1 1 1 3 1 1)) (in-bottom 5 '(16 0 1 2 1 1 1 3 4096))
		(in-body-of-objects 7 '(53 0 2 2 1 1 1 3 1 1)) (in-body-of-objects 5 '(53 0 1 2 1 1 1 3 4096)) (in-body-of-objects 5 (list 53 0 1 2 1 1 1 3 (- (expt 2 64) 1)))
		# sealed objects: in rank 0, the numbers next to them, blocks that are not there, names that are too high, and more arguments than words
		(in-bottom 2 '(112 0 0 0 0 1 1 0)) (in-body-of-objects 2 '(111 0 0 0 0 0 0 0)) (in-body-of-objects 2 '(114 0 0 0 0 0 0 0))
		(in-body-of-objects 4 '(112 0 0 0 99 1 1 0)) (in-body-of-objects 5 '(112 0 0 0 0 4096 1 0)) (in-body-of-objects 5 '(112 0 0 0 0 1 4096 0))
		(in-body-of-objects 4 '(113 0 0 1 99 0 0 0)) (in-body-of-objects 4 '(113 0 0 1 0 99 0 0)) (in-body-of-objects 4 '(113 0 0 1 0 0 99 0))
		# small integers: numbers next to them, in rank 0, a width that is not 30, an object that is none, names that are too high, and another word in the header
		(beside-integers 2 (quote (111 0 0 0 0 0 0 0))) (beside-integers 2 (quote (117 0 0 0 0 0 0 0)))
		(in-bottom 2 (quote (114 0 0 2 1 0 0 0)))
		(beside-integers 6 (quote (114 0 0 3 2 0 0 0))) (beside-integers 6 (quote (115 0 0 3 1 0 0 0))) (beside-integers 6 (quote (116 0 0 3 1 0 0 0)))
		(beside-integers 5 (quote (114 0 0 4096 1 0 0 0))) (beside-integers 5 (quote (114 0 0 3 4096 0 0 0))) (beside-integers 5 (quote (115 0 0 3 4096 0 0 0))) (beside-integers 5 (quote (116 0 0 4096 2 0 0 0)))
		(cons (quote (0 1)) (let ((l (raw-records 1 1 ends-with-1))) (append (take l 40) (cons 2 (list-tail l 41)))))
		# 4093 is the 1st one that the lowering uses
		(in-body-of-objects 5 '(112 0 0 0 0 4093 1 0)) (in-body-of-objects 5 '(113 0 0 4093 0 0 0 0))
		(in-body-of-objects 5 '(113 0 0 4096 0 0 0 0)) (in-body-of-objects 5 '(113 0 1 1 0 0 0 0 4093)) (in-body-of-objects 7 '(113 0 1 1 0 0 0 2 1))
		(in-bottom 5 '(24 0 0 4096 1 1 0 0)) (in-bottom 5 '(24 0 0 2 4096 1 0 0)) (in-bottom 5 '(25 0 0 2 1 4096 0 0))
		# the ops of 32 and 64 bits: such names, and another width than that of the operand
		(in-bottom 5 '(26 0 0 4096 1 1 0 0)) (in-bottom 5 '(27 0 0 2 4096 1 0 0)) (in-bottom 5 '(28 0 0 2 1 4096 0 0)) (in-bottom 5 '(29 64 0 2 1 4096 0 0))
		(in-bottom 6 '(29 32 0 2 1 1 0 0)) (in-bottom 6 '(30 32 0 2 1 1 0 0)) (in-bottom 6 '(31 0 0 2 1 1 0 0)) (in-bottom 6 '(33 32 0 2 1 1 0 0))
		(in-bottom 5 '(32 64 0 2 4096 0 0 1)) (in-bottom 6 '(32 32 0 2 1 0 0 1)) (in-bottom 5 '(34 64 0 4096 1 0 0 0)) (in-bottom 6 '(34 65 0 2 1 0 0 0))
		(in-bottom 5 '(35 64 0 2 4096 1 0 0)) (in-bottom 6 '(35 32 0 2 1 1 0 0)) (in-bottom 6 '(36 32 0 2 1 1 0 0))
		# floats: ops of the other rank and what is behind them, names that are too high, widths that no float has or another one than that of the operand, a float of its
		# own width, and numbers that say no op
		(in-bottom 2 '(121 64 0 2 1 0 0 0)) (in-bottom 2 '(124 64 0 2 1 0 0 0)) (in-body-of-objects 2 '(117 64 0 2 1 0 0 0)) (in-body-of-objects 2 '(120 64 0 2 1 0 0 0))
		(in-body-of-objects 2 '(125 64 0 2 1 0 0 0)) (beside-integers 2 '(120 64 0 3 1 0 0 0)) (in-body 2 '(117 64 0 2 1 0 0 0)) (in-body 2 '(121 64 0 2 1 0 0 0))
		(in-bottom 5 '(117 64 0 4096 1 0 0 0)) (in-bottom 5 '(117 64 0 2 4096 0 0 0)) (in-bottom 5 '(118 64 0 2 1 4096 0 0)) (in-bottom 5 '(119 64 0 2 1 4096 0 0))
		(in-bottom 5 '(120 64 0 2 4096 0 0 0)) (in-body-of-objects 5 '(121 64 0 0 1 0 0 0)) (in-body-of-objects 5 '(122 64 0 2 1 4096 0 0))
		(in-bottom 6 '(117 32 0 2 1 0 0 0)) (in-bottom 6 '(118 32 0 2 1 1 0 0)) (in-bottom 6 '(119 32 0 2 1 1 0 0)) (in-bottom 6 '(117 63 0 2 1 0 0 0)) (in-bottom 6 '(120 16 0 2 1 0 0 0))
		(in-bottom 6 '(120 64 0 2 3 0 0 0)) (in-bottom 6 '(120 64 0 2 1 0 0 4)) (in-body-of-objects 6 '(124 64 0 2 1 0 0 4)) (in-body-of-objects 6 '(123 32 0 2 1 1 0 0))
		(in-bottom 8 '(117 64 0 2 1 0 0 5)) (in-bottom 8 '(118 64 0 2 1 1 0 6)) (in-bottom 8 '(119 64 0 2 1 1 0 6)) (in-bottom 8 '(120 64 0 2 1 0 0 5))
		# atomic accesses, updates and fences: ops of the other rank and what is behind them, orders that the op can't have, also 64 more than one that it can have, an
		# update that there isn't, names that are too high, 3 octets, and other widths than that of the access
		(in-bottom 2 '(128 8 0 2 1 1 1 9)) (in-bottom 2 '(130 0 0 0 0 0 0 5)) (in-bottom 2 '(131 0 0 0 0 0 0 0)) (in-body-of-objects 2 '(126 8 0 2 1 1 0 1))
		(in-body-of-objects 2 '(141 0 0 0 0 0 0 0)) (in-body 2 '(127 0 0 0 0 0 0 5)) (in-body 2 '(130 0 0 0 0 0 0 5))
		(in-bottom 8 '(13 8 0 2 1 0 0 3)) (in-bottom 8 '(13 8 0 2 1 0 0 65)) (in-bottom 8 '(14 8 0 0 1 1 0 2)) (in-bottom 8 '(14 8 0 0 1 1 0 4)) (in-body-of-objects 8 '(51 8 0 0 1 1 0 2))
		(in-bottom 8 '(125 8 0 2 1 1 1 8)) (in-bottom 8 '(125 8 0 2 1 1 1 13)) (in-bottom 8 '(125 8 0 2 1 1 1 1)) (in-bottom 8 '(125 8 0 2 1 1 1 25)) (in-bottom 8 '(125 8 0 2 1 1 1 521))
		(in-bottom 8 '(126 8 0 2 1 1 0 0)) (in-bottom 8 '(126 8 0 2 1 1 0 5)) (in-bottom 8 '(126 8 0 2 1 1 0 33)) (in-body-of-objects 8 '(129 8 0 2 1 1 0 33))
		(in-bottom 8 '(127 0 0 0 0 0 0 0)) (in-bottom 8 '(127 0 0 0 0 0 0 1)) (in-bottom 8 '(127 0 0 0 0 0 0 6)) (in-bottom 8 '(127 0 0 0 0 0 0 69)) (in-body-of-objects 8 '(130 0 0 0 0 0 0 1))
		(in-bottom 5 '(125 8 0 4096 1 1 1 9)) (in-bottom 5 '(125 8 0 2 4096 1 1 9)) (in-bottom 5 '(125 8 0 2 1 4096 1 9)) (in-bottom 5 '(125 8 0 2 1 1 4096 9))
		(in-body-of-objects 5 '(128 8 0 0 1 1 1 9)) (in-body-of-objects 5 '(128 8 0 2 1 1 4096 9)) (in-body-of-objects 5 '(129 8 0 2 1 4096 0 1))
		(in-bottom 5 '(126 8 0 4096 1 1 0 1)) (in-bottom 5 '(126 8 0 2 4096 1 0 1)) (in-bottom 5 '(126 8 0 2 1 4096 0 1))
		(in-bottom 6 '(125 3 0 2 1 1 1 9)) (in-bottom 6 '(125 4 0 2 1 1 1 9)) (in-bottom 6 '(125 8 0 2 1 1 3 9)) (in-bottom 6 '(126 3 0 2 1 1 0 1)) (in-bottom 6 '(126 1 0 2 1 1 0 1))
		(in-body-of-objects 6 '(128 3 0 2 1 1 1 9)) (in-body-of-objects 6 '(129 4 0 2 1 1 0 1))))
# more of them, as `list` takes at most 256
(define (in-the-widest r)
	(cons '(5 5) (raw-records 3 1
		(list '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) (append '(57 0 4093 0 1 0 0 0) (map (λ (_) 1) (iota 0 1 4093)))
			(append '(37 0 4093 0 1 0 0 0) (wide 4093)) r '(59 0 0 0 1 0 0 0) '(37 0 1 0 2 0 0 0 64) '(59 0 0 0 1 0 0 0)))))
(define odd-objects
	(list
		# objects: ops of another rank, a 2nd name that is too high, no such way to count the octets of an access
		(in-body-of-objects 2 '(140 0 0 2 1 0 0 0)) (in-bottom 2 '(137 0 0 2 0 0 0 0)) (in-body 2 '(131 0 0 2 1 0 0 0)) (in-body-of-objects 5 '(131 0 0 0 1 0 0 0))
		(in-body-of-objects 5 '(131 0 0 2 4096 0 0 0)) (in-body-of-objects 5 '(137 0 0 4094 0 0 0 0)) (in-body-of-objects 5 '(138 0 0 1 4096 0 0 0)) (in-body-of-objects 4 '(139 0 0 1 0 1 2 0))
		(in-body-of-objects 7 '(138 0 0 1 1 0 0 1)) (in-body-of-objects 8 '(77 8 0 2 1 1 0 2)) (in-body-of-objects 8 '(78 8 0 0 1 1 1 2))
		# the image: no such entry, a shape for a fixed one, none for another one, and 2 for 1
		(in-bottom 8 '(140 0 0 2 512 0 0 8)) (in-bottom 8 '(140 0 0 2 1 0 0 8)) (in-bottom 8 '(140 0 0 2 8 0 0 0))
		(cons '(4 8) (raw-records 1 0 (list '(0 0 0 0 0 0 0 0) '(1 64 0 1 0 0 0 1) '(140 0 0 2 8 0 0 8) '(140 0 0 2 8 0 0 9) '(22 0 0 0 1 0 0 0))))
		# the collector's block takes the entry that a new object with 1 slot and 8 octets gets, for another shape
		(cons '(10 8) (heaped 4 (raw-records 24 1
			(append
				(list '(37 0 0 0 0 0 0 0) '(57 0 0 0 2 0 0 0) '(0 0 0 0 1 0 0 0) '(140 0 0 2 8 0 0 5) '(1 64 0 1 0 0 0 1) '(22 0 0 0 1 0 0 0)
					'(37 0 0 0 2 0 0 0) '(38 64 0 1 0 0 0 1) '(38 64 0 2 0 0 0 8) '(79 0 0 1 2 3 0 0) (list 37 0 1 0 3 0 0 0 any) '(38 64 0 2 0 0 0 0) '(59 0 0 0 2 0 0 0))
				(a-heap 4)))))
		# names from 4093 on, which the lowering uses in the middle of a body: new ones, and the last one of 4093 parameters
		(in-body-of-objects 5 '(38 64 0 4093 0 0 0 7)) (in-body-of-objects 5 '(77 8 0 4093 1 1 0 0)) (in-body-of-objects 5 '(131 0 0 4093 1 0 0 0))
		(in-the-widest '(59 0 0 0 4093 0 0 0)) (in-the-widest '(40 64 0 1 1 4093 0 0)) (in-the-widest '(57 0 1 0 2 0 0 0 4093)) (in-the-widest '(58 0 1 0 1 0 0 0 4093))
		(in-the-widest '(53 0 1 1 1 1 1 0 4093))
		# the compiler's own op for the start
		(cons '(1 2) (raw-records 2 1 (list '(80 0 0 0 0 0 0 0) '(37 0 0 0 0 0 0 0) '(38 64 0 1 0 0 0 1) '(59 0 0 0 1 0 0 0))))
		(cons '(4 6) (raw-records 2 0 (list '(0 0 0 0 0 0 0 0) '(1 64 0 1 0 0 0 1) '(20 0 1 0 1 0 0 0 1) (list 0 0 1 0 1 0 0 0 any) '(3 64 0 2 1 1 0 0) '(22 0 0 0 2 0 0 0))))))
# What an op uses, by the places of the words in its record: 1 is n, 2 the list, then a, b, c, d and v
(define bottom-uses
	'((0 2 4) (1 1 3 7) (2 3 4) (3 1 3 4 5) (4 1 3 4 5) (5 3 4 5) (6 3 4 5) (7 1 3 4) (8 1 3 4) (9 1 3 4 7) (10 3 4 7) (11 3 4) (12 3 4) (13 1 3 4 7)
		(14 1 4 5 7) (15 4 5) (16 2 3 4 5 6 7) (17 3 4 5 6) (18 3 4) (19 4) (20 2 4) (21 2 4) (22 4) (23 1 3 4 5) (24 3 4 5) (25 3 4 5)
		(26 3 4 5) (27 3 4 5) (28 3 4 5) (29 1 3 4 5) (30 1 3 4 5) (31 1 3 4 5) (32 1 3 4 7) (33 1 3 4 5) (34 1 3 4) (35 1 3 4 5) (36 1 3 4 5)))
(define float-uses '((117 1 3 4 7) (118 1 3 4 5 7) (119 1 3 4 5 7) (120 1 3 4 7)))
(define atomic-uses '((125 1 3 4 5 6 7) (126 1 3 4 5 7) (127 7)))
(define image-uses '((140 3 4 7)))
(define object-uses (append (map (λ (u) (cons (+ 37 (car u)) (cdr u))) bottom-uses) '((74 3) (75 3 4 5) (76 4 5 6) (77 1 3 4 5 7) (78 1 4 5 6 7) (79 2 3 4 5 6 7) (112 4 5 6) (113 2 3 4 5 6 7) (131 3 4) (132 3 4) (133 3 4) (134 3 4) (135 3 4) (136 3 4) (137 3) (138 2 3 4 5 6 7) (139 2 3 5 6 7))))
(define lisp-uses
	'((83 4 7) (84 4) (85 2 4) (86 5 7) (87 4 5 6 7) (88 2 5 7) (89 4) (90 3 4) (91 2 3 4 5) (92 3 4) (93 2 3 4 5 7) (94 2 3 4 7) (95 2 4 5 6 7)
		(96 2 3 4 7) (97 4) (98 4 5) (99 2 4 5 7) (100 2 3 4 5) (101 2 5 7) (102 4 5)))
# a record of each op with a 1 in a field that it doesn't use, where BEFORE are the records in front of it
(define (unused blocks rank before uses)
	(foldr append '()
		(map
			(λ (u)
				(map
					(λ (k)
						(let ((r (cons (car u) (map (λ (i) (if (= i k) 1 0)) '(1 2 3 4 5 6 7)))))
							(cons (list (+ 1 (length before)) 11) (raw-records blocks rank (append before (list (if (= k 2) (append r '(0)) r)))))))
					(filter (λ (k) (not (memv k (cdr u)))) '(1 2 3 4 5 6 7))))
			uses)))
(define one-form
	(append
		(append (unused 1 0 '((0 0 0 0 0 0 0 0)) bottom-uses) (append (unused 1 1 '((37 0 0 0 0 0 0 0)) object-uses)
			(append (unused 2 2 ends-with-1 (take lisp-uses 3)) (unused 31 2 begun (list-tail lisp-uses 3)))))
		(append (unused 1 0 '((0 0 0 0 0 0 0 0)) float-uses) (unused 1 1 '((37 0 0 0 0 0 0 0)) (map (λ (u) (cons (+ 4 (car u)) (cdr u))) float-uses)))
		(append (unused 1 0 '((0 0 0 0 0 0 0 0)) (append atomic-uses image-uses)) (unused 1 1 '((37 0 0 0 0 0 0 0)) (map (λ (u) (cons (+ 3 (car u)) (cdr u))) atomic-uses)))
		(list
			# words that are only paid for, and 1 word too many
			(in-body 11 '(93 0 2 2 1 0 0 2 0 1)) (in-body 7 '(93 0 3 2 1 0 0 2 0 0 0)) (in-body 11 '(94 0 2 2 0 0 0 1 1 0)) (in-body 7 '(94 0 3 2 0 0 0 1 0 0 0))
			(in-group 1 11 '(95 0 3 0 1 2 1 2 0 0 1)) (in-group 1 7 '(95 0 2 0 1 2 1 2 0 0)) (in-body 11 '(96 0 3 2 1 0 0 1 1 0 1)) (in-body 7 '(96 0 4 2 1 0 0 1 1 0 0 0))
			(in-body 11 '(99 0 3 0 0 1 0 1 1 1 0)) (in-body 7 '(99 0 4 0 0 1 0 1 1 0 0 0)) (in-body 11 '(91 0 2 2 0 1 0 0 0 1))
			(in-body 11 '(98 0 0 0 1 0 0 0) '(85 0 2 0 30 0 0 0 0 1))
			# octets behind the last one
			(in-start 11 (list 88 0 1 0 0 last 0 0 1)) (in-start 11 (list 88 0 2 0 0 last 0 9 0 256)) (in-start 11 (list 88 0 1 0 0 last 0 7 (expt 2 56)))
			# the rest of the header
			(cons '(0 1) (append (words '(1 1 0 0 0 0 0 1) '()) (list-tail (raw-records 1 0 '((0 0 0 0 0 0 0 0) (22 0 0 0 0 0 0 0))) 64))))))
# L with 1 record that has the op of another rank
(define (mixed l i) (changed-record l i (λ (r) (cons (let ((o (car r))) (if (< o 37) (+ o 37) (if (< o 74) (- o 37) (- o 74)))) (cdr r)))))

# L, records, with a few octets changed, or cut
(define (broken l s)
	(lets ((n s (pick s 4)) (len (length l)) (cut s (pick s len)) (at s (several (λ (s) (pick s len)) n s)) (xs s (several (λ (s) (pick s 40)) n s)))
		(values
			(if (= n 0) (take l cut)
				(zip (λ (x i) (let loop ((at at) (xs xs)) (cond ((null? at) x) ((= (car at) i) (car xs)) (else (loop (cdr at) (cdr xs)))))) l (iota 0 1 len)))
			s)))

(define (made what x) (if (eq? x 'None) (error "bottom: refused by " what) (cadr x)))
(define-sx small (sx-cc-base)
	(define-type Out (or ('ok (List Nat)) 'err))
	(define-fn (rev-on (l (List Nat)) (r (List Nat))) (List Nat) (match l ('Nil r) (('Cons x s) (rev-on s `(Cons ,x ,r)))))
	(define-fn (t-rev (l (List Nat))) Out `(ok ,(rev-on l 'Nil))))

(define (main sys)
	(define args (cdr (command-line sys)))
	(define dir (car args))
	(define (write name p)
		(let ((r (bl-image p)))
			(write-file (sys-fs sys) (string-append dir "/" name ".in") (records-of p))
			(write-file (sys-fs sys) (string-append dir "/" name ".want") (if (eq? r 'None) '() (map nat->number (from-list (cadr r)))))
			(not (eq? r 'None))))
	(define (write-objects name p)
		(let ((r (image-with-objects p)) (low (ol-program p)))
			(write-file (sys-fs sys) (string-append dir "/" name ".in") (object-records-of p))
			(write-file (sys-fs sys) (string-append dir "/" name ".low") (if (eq? low 'None) '() (records-of (cadr low))))
			(write-file (sys-fs sys) (string-append dir "/" name ".want") (if (eq? r 'None) '() (map nat->number (from-list (cadr r)))))
			(not (eq? r 'None))))
	(define (write-refused name l)
		(write-file (sys-fs sys) (string-append dir "/" name ".in") l)
		(write-file (sys-fs sys) (string-append dir "/" name ".want") '()))
	(define (digits n k) (let ((s (number->string n 16))) (string-append (list->string (map (λ (_) #\0) (iota 0 1 (- k (string-length s))))) s)))
	(define (write-odd name l)
		(write-refused name (cdr l))
		(write-file (sys-fs sys) (string-append dir "/" name ".why") (string->bytes (string-append (digits (caar l) 14) (digits (cadar l) 2) "\n"))))
	# mistakes in the records L of the program I
	(define (write-mistakes name l i s)
		(lets ((m s (odd-field l 0 s)))
			(write-file (sys-fs sys) (string-append dir "/field-" name ".broken") m)
			(write-refused (string-append "mixed-" name) (mixed l (+ i (* 7 i))))
			s))
	(define count (string->number (cadr args) 10))
	(let loop ((i 0) (s (next (string->number (caddr args) 10))) (taken 0))
		(if (< i count)
			(lets ((p s (program s)) (name (number->string i 10)) (rs (records-of p)) (l s (broken rs s)) (s (write-mistakes name rs i s)))
				(write-file (sys-fs sys) (string-append dir "/" name ".broken") l)
				(loop (+ i 1) s (if (write name p) (+ taken 1) taken)))
			(write-stdout sys (string-append (number->string count 10) " random programs, " (number->string (- count taken) 10) " to refuse\n"))))
	(let loop ((i 0) (s (next (+ 1 (string->number (caddr args) 10)))) (taken 0))
		(if (< i count)
			(lets ((p s (program s)) (p s (with-objects p s)) (name (string-append "o" (number->string i 10))) (rs (object-records-of p)) (l s (broken rs s)) (s (write-mistakes name rs i s)))
				(write-file (sys-fs sys) (string-append dir "/" name ".broken") l)
				(loop (+ i 1) s (if (write-objects name p) (+ taken 1) taken)))
			(write-stdout sys (string-append (number->string count 10) " with objects, " (number->string (- count taken) 10) " to refuse\n"))))
	(define (write-limits write name l)
		(for-each (λ (c) (write (string-append name (number->string (car c) 10)) (cdr c))) (zip cons (iota 0 1 (length l)) l)))
	(write-limits write "limit-" limits)
	(write-limits write-objects "o-limit-" object-limits)
	(write-limits write-odd "odd-" odd-records)
	(write-limits write-odd "odd-object-" odd-objects)
	(write-limits write-odd "odd-form-" one-form)
	(if (pair? (cdddr args))
		(for-each
			(λ (c)
				(let ((p (made "the compiler" (sk-compile (sx-source-of (cadr c) (caddr c))))))
					(write (car c) (made "the lowering" (ol-program p)))
					(write-objects (string-append "o-" (car c)) p)))
			(list (list "rev" small 't-rev) (list "yc-main" sx-yair-compiler 'yc-main) (list "bl-image" sx-bl-image 'bl-image) (list "sk-compile" sx-stack 'sk-compile))))
	0)
