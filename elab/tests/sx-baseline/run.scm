# The baseline compiler (frontend/sx/baseline): its blocks run on the host (run.scm) against ya-lisp and against the meaning of
# their source (frontend/sx/source/eval.scm), on SX programs, on small and full memories, short reads and writes and failed
# system calls, and on random programs without types, most of which have no result
# Usage: ya-elab -I . -I elab/tests/sx THIS levels|threaded|stack [COUNT [SEED]]: compile.scm, threaded.scm or stack.scm,
# COUNT random programs

(import (owl toplevel) (owl ff) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)
	(frontend sx source read) (frontend sx source eval) (frontend sx baseline compile) (frontend sx baseline threaded) (frontend sx baseline stack)
	(frontend sx baseline run) (sxc-progs)
	(model yair object syntax) (frontend sx source syntax) (frontend sx lift) (bootstrap sx-compiler src sx main) (cmd sx cat))

(define-sx progs (sx-t-progs)
	(define-type Out (or ('ok (List Nat)) 'err ('other Nat)))
	(define-fn (rec8 (r Rec8)) (List Nat) (match r (('Rec8 a b c d e f g h) `(Cons ,a (Cons ,b (Cons ,c (Cons ,d (Cons ,e (Cons ,f (Cons ,g (Cons ,h Nil)))))))))))
	(define-fn (t-cat (l (List Nat))) Out `(ok ,l))
	(define-fn (t-rev (l (List Nat))) Out `(ok ,(list-rev l 'Nil)))
	# as many calls deep as there are octets, and a sum of many bits
	(define-fn (sum (l (List Nat))) Nat (match l ('Nil 0) (('Cons x r) (nat-add x (sum r)))))
	(define-fn (t-sum (l (List Nat))) Out (let ((s (sum l))) `(ok (Cons ,(nat-lo8 s) (Cons ,(nat-hi8 s) (Cons ,(nat-mul s s) Nil))))))
	# a loop of up to 1020 turns
	(define-fn (spin (n Nat) (a Nat)) Nat (match n ('Z a) (_ (spin (nat-pred n) (nat-inc a)))))
	(define-fn (t-spin (l (List Nat))) Out (match l (('Cons x _) `(ok (Cons ,(spin (nat-mul 4 x) 7) Nil))) ('Nil 'err)))
	(define-fn (t-rot (l (List Nat))) Out (match l (('Cons a ('Cons b _)) `(ok ,(rec8 (rot `(Rec8 ,a ,b 3 4 5 ,a ,b 8) 5)))) (_ '(other 3))))
	(define-fn (t-wide (l (List Nat))) Out (match l (('Cons a _) `(ok ,(list-append (list-concat (wide a)) (rec8 (big a))))) (_ 'err)))
	(define-fn (shape-of (l (List Nat))) Shape
		(match l
			('Nil 'Void)
			(('Cons 1 r) `(Line (Dot 1) ,(shape-of r)))
			(('Cons 2 r) `(Line ,(shape-of r) (Dot 2)))
			(('Cons 3 r) `(Wrap (Some ,(shape-of r))))
			(('Cons 4 _) '(Wrap None))
			(('Cons x _) `(Dot ,x))))
	(define-fn (t-shape (l (List Nat))) Out
		(let ((s (shape-of l))) `(ok (Cons ,(shape s) (Cons ,(shape (strip s)) (Cons ,(shape (strip-in `(Some ,s))) Nil))))))
	(define-fn (t-join (l (List Nat))) Out (match l ('Nil 'err) (('Cons x r) `(ok (Cons ,(join x r) (Cons ,(sum-to l) (Cons ,(both 'True 'False) Nil)))))))
	(define-fn (t-range (l (List Nat))) Out (match l (('Cons x _) `(ok ,(nat-range x))) (_ '(ok Nil)))))

# the compiler on the program `rev`, with the names and the block numbers of what it makes as the output
(define-sx self (sx-baseline)
	(define-type Out (or ('ok (List Nat)) 'err))
	(define-fn (names (t OTerm)) (List Nat)
		(match t
			(('oLet x _ k) `(Cons ,x ,(names k)))
			(('oDo _ k) (names k))
			(('oBranch c a b) `(Cons ,c ,(list-append (names a) (names b))))
			((or ('oJump l xs) ('oJumpInd l xs)) `(Cons ,l ,xs))
			(('oExit x) `(Cons ,x Nil))
			(('oNew r b l xs m ys) `(Cons ,r (Cons ,b (Cons ,l (Cons ,m ,(list-append xs ys))))))))
	(define-fn (all-names (bs (List OBlock))) (List Nat)
		(match bs ('Nil 'Nil) (('Cons ('oBlock ts t) r) `(Cons ,(list-len ts) ,(list-append (names t) (all-names r))))))
	(define-fn (rev) (List SFun)
		'(Cons (fun (pArg (pVar 0) pNil) (eCon 5 (eArg (eCall 1 (eArg (eVar 0) (eArg (eCon 3 eNil) eNil))) eNil)))
			(Cons
				(fun (pArg (pVar 0) (pArg (pVar 1) pNil))
					(eMatch (eVar 0) (Cons (row (pCon 3 pNil) 0) (Cons (row (pCon 4 (pArg (pVar 2) (pArg (pVar 3) pNil))) 1) Nil))
						(eArg (eVar 1) (eArg (eCall 1 (eArg (eVar 3) (eArg (eCon 4 (eArg (eVar 2) (eArg (eVar 1) eNil))) eNil))) eNil))))
				Nil)))
	(define-fn (t-self (l (List Nat))) Out (match (sb-compile (rev)) (('Some bs) `(ok ,(all-names bs))) ('None 'err))))

(define inputs(list '() '(0) '(1) '(1 7) '(2 9 3) '(2 2 1 5) '(3 4) '(3 3 1) '(200 100 255 128 1 0 64) '(255 255 255 255 255 255 255 255 255)))
(define cases
	(list (cons 't-cat t-cat) (cons 't-rev t-rev) (cons 't-sum t-sum) (cons 't-spin t-spin) (cons 't-rot t-rot) (cons 't-wide t-wide)
		(cons 't-shape t-shape) (cons 't-join t-join) (cons 't-range t-range)))
(define (sx-list l) (foldr (λ (x r) (list 'Cons (number->nat x) r)) 'Nil l))
(define plenty (expt 2 40))

# the exit and the octets of a program whose result is V, a value of eval.scm or #false
(define (wanted v)
	(cond
		((not v) '(2 ()))
		((not (= (car v) 5)) '(1 ()))
		((and (= (length v) 2) (octets-of-value (cadr v))) => (λ (l) (list 0 (map (λ (x) (modulo x 256)) l))))
		(else '(2 ()))))
(define (first-2 r) (list (car r) (cadr r)))
(define (prefix? a b) (or (null? a) (and (pair? b) (= (car a) (car b)) (prefix? (cdr a) (cdr b)))))

# --Random programs. A state is a number; numbers are below N

(define (next s) (modulo (+ (* s 6364136223846793005) 1442695040888963407) (expt 2 64)))
(define (pick s n) (values (modulo (quotient s (expt 2 33)) n) (next s)))
(define (several f n s) (if (= n 0) (values '() s) (lets ((x s (f s)) (r s (several f (- n 1) s))) (values (cons x r) s))))
(define (choose s l) (lets ((i s (pick s (length l)))) (values (list-ref l i) s)))
(define num number->nat)
(define (spine head end l) (foldr (λ (x r) (list head x r)) end l))
# constructors with 1 usual number of fields, but not always that
(define (head s) (lets ((t s (choose s '(0 1 2 3 4 4 5 6 7))) (odd s (pick s 12)) (k s (pick s 3))) (values t (if (= odd 0) k (list-ref '(0 1 1 0 2 1 0 1) t)) s)))
(define (random-pattern depth)
	(define (walk s)
		(lets ((c s (pick s 6)))
			(cond
				((= c 0) (values 'pAny s))
				((or (< c 4) (= depth 0)) (lets ((x s (pick s 5))) (values (list 'pVar (num x)) s)))
				(else (lets ((t k s (head s)) (qs s (several (random-pattern (- depth 1)) k s))) (values (list 'pCon (num t) (spine 'pArg 'pNil qs)) s))))))
	walk)
(define (all-vars q)
	(cond ((symbol? q) '()) ((eq? (car q) 'pVar) (list (nat->number (cadr q)))) ((eq? (car q) 'pCon) (all-vars (caddr q))) (else (append (all-vars (cadr q)) (all-vars (caddr q))))))
# FUNS: (NUMBER . PARAMETERS) of those that may be called
(define (random-exp depth env funs)
	(define (walk s)
		(lets ((c s (pick s (if (= depth 0) 3 11))) (wild s (pick s 400)))
			(cond
				((= wild 0) (choose s (list 'eNil (list 'eVar (num 77)) (list 'eCall (num 9) 'eNil) (list 'eCon (num 70000) 'eNil))))
				((and (< c 3) (pair? env)) (lets ((x s (choose s env))) (values (list 'eVar (num x)) s)))
				((or (= depth 0) (< c 5) (and (= c 5) (null? funs)))
					(lets ((t k s (head s)) (xs s (several (random-exp (max 0 (- depth 1)) env funs) (if (= depth 0) 0 k) s)))
						(values (list 'eCon (num (if (= depth 0) 0 t)) (spine 'eArg 'eNil xs)) s)))
				((< c 7)
					(if (null? funs) (values '(eCon Z eNil) s)
						(lets ((f s (choose s funs)) (odd s (pick s 60)) (xs s (several (random-exp (- depth 1) env funs) (if (= odd 0) 2 (cdr f)) s)))
							(values (list 'eCall (num (car f)) (spine 'eArg 'eNil xs)) s))))
				((= c 7)
					(lets ((x s (pick s 5)) (a s ((random-exp (- depth 1) env funs) s)) (b s ((random-exp (- depth 1) (cons x env) funs) s)))
						(values (list 'eLet (num x) a b) s)))
				(else
					(lets ((a s ((random-exp (- depth 1) env funs) s)) (n s (pick s 4)) (qs s (several (random-pattern 2) (+ n 1) s))
							(bs s (let loop ((qs qs) (s s))
									(if (null? qs) (values '() s)
										(lets ((b s ((random-exp (- depth 1) (append (all-vars (car qs)) env) funs) s)) (r s (loop (cdr qs) s))) (values (cons b r) s))))))
						(values (list 'eMatch a (spine 'Cons 'Nil (zip (λ (q i) (list 'row q (num i))) qs (iota 0 1 (length qs)))) (spine 'eArg 'eNil bs)) s))))))
	walk)
# function i calls those after it only, so a program ends. Only 1 in 4 has parameters that are no variables, which stack.scm refuses
(define (random-program s)
	(lets ((ks s (several (λ (s) (pick s 4)) 3 s)) (all (cons 1 ks)) (deep s (pick s 4)))
		(let loop ((i 0) (ks all) (s s))
			(if (null? ks) (values 'Nil s)
				(lets ((qs s (several (random-pattern (if (or (= i 0) (> deep 0)) 0 1)) (car ks) s))
						(e s ((random-exp 5 (foldr append '() (map all-vars qs)) (zip cons (iota (+ i 1) 1 (length all)) (cdr ks))) s)) (r s (loop (+ i 1) (cdr ks) s)))
					(values (list 'Cons (list 'fun (spine 'pArg 'pNil qs) e) r) s))))))

(define (main sys)
	(define compile (cdr (assoc (cadr (command-line sys)) (list (cons "levels" sb-compile) (cons "threaded" st-compile) (cons "stack" sk-compile)))))
	(define args (cddr (command-line sys)))
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" (map (λ (x) (if (string? x) x (str x))) l)) "\n")))
	(define count (if (pair? args) (string->number (car args) 10) 2000))
	(define seed (if (and (pair? args) (pair? (cdr args))) (string->number (cadr args) 10) 1))
	(define (expect what want got) (if (not (equal? want got)) (error "sx-baseline: " (list what 'wants want 'gets got))))
	(for-each
		(λ (c)
			(lets ((p (sx-source-of progs (car c))) (blocks (cadr (compile p))))
				(for-each
					(λ (in)
						(lets ((r ((cdr c) (sx-list in))) (want (wanted (sx-source-run p (value-of-octets in)))) (got (yo-run blocks in 5 plenty 0)))
							(expect (list (car c) in "ya-lisp")
								(if (and (pair? r) (eq? (car r) 'ok)) (list 0 (map (λ (x) (modulo (nat->number x) 256)) (from-list (cadr r)))) '(1 ())) want)
							(expect (list (car c) in) want (first-2 got))
							# half of the memory, and each system call failing once
							(expect (list (car c) in "half") '(2 ()) (first-2 (yo-run blocks in 5 (quotient (get (caddr got) 'new 0) 2) 0)))
							(let loop ((i 1))
								(let ((r (yo-run blocks in 40 plenty i)))
									(if (not (equal? want (first-2 r)))
										(begin
											(expect (list (car c) in "call" i) 3 (car r))
											(if (not (prefix? (cadr r) (cadr want))) (error "sx-baseline: other output before a failure" (list (car c) in i)))
											(loop (+ i 1)))
										(if (< i (if (= 0 (car want)) 4 3))(error "sx-baseline: a failed call is not noticed" (list (car c) in i))))))))
					inputs)
				(say (car c) ": OK, " (length (from-list blocks)) " blocks")))
		cases)
	# compilers as programs, against ya-lisp
	(for-each
		(λ (c)
			(lets ((name (car c)) (program (cadr c)) (in (cadddr c)) (r ((caddr c) (sx-list in))) (blocks (cadr (compile (sx-source-of program name)))) (got (yo-run blocks in 4096 plenty 0)))
				(expect name (list 0 (map (λ (x) (modulo (nat->number x) 256)) (from-list (cadr r)))) (first-2 got))
				(say name ": OK, " (length (from-list blocks)) " blocks, a run of " (get (caddr got) 'steps 0) " steps and " (get (caddr got) 'octets 0) " octets")))
		(list (list 't-self self t-self '()) (list 'sxc-main sx-top-main sxc-main (core-octets (sx-core cat 'main) 16))))
	(let loop ((i 0) (s (next seed))(refused 0) (exits empty))
		(if (= i count)
			(begin
				(say count " random programs: OK, refused " refused ", exits " (ff->list exits))
				(if (and (>= count 2000) (not (and (> refused 0) (get exits 0 #false) (get exits 1 #false) (get exits 2 #false)))) (error "sx-baseline: a kind of program is missing" exits)))
			(lets ((p s (random-program s)) (b (compile p)))
				(if (eq? b 'None) (loop (+ i 1) s (+ refused 1) exits)
					(lets ((in '(3 0)) (want (wanted (sx-source-run p (value-of-octets in)))) (got (yo-run (cadr b) in 5 plenty 0)))
						(expect p want (first-2 got))
						(loop (+ i 1) s refused (put exits (car want) (+ 1 (get exits (car want) 0)))))))))
	0)
