# The main theorem's premises for a literal module, by a generated proof. (sx-prem MODULE B K ARGS CONTROL DECODERS),
# MODULE an SX value datum of type Module (numerals for naturals), B the budget, K the table exponent, ARGS function
# 0's arguments (numerals) → (CLAIM . PROOF), the declarations of the claim .mm0 after its imports and the forms of
# its proof file after its imports, or a string saying why the module is refused. CONTROL is #false or a negative
# control: claim, the claim's module has function 0's peak 1 higher than the proof's; row, row 0 of function 0 states
# a peak 1 higher than its proof. The claim:
#   def sxp_mod: class = $ M $;   M the module in zf1b's syntax, naturals in binary (Tb0, Tb1), as the bridges decode
#   theorem sxp_premises: $ (ws_valid sxp_mod /\ fg_room sxp_mod B (r34_depth sxp_mod)) /\
#     (fg_stk (ws_params (fe_fn sxp_mod mz)) ARGS /\ paLT K u20) $;
# With DECODERS, instead the decoders on the inputs as `ya-prove sx` states them, M' A' B' K' (SX terms), by (sx-cmd dec):
#   theorem sxp_decMod: $ sxb_mod M' = M $;   sxp_decArgs: $ sxb_nats A' = ARGS $;   sxp_decB: $ natv B' = B $;
#   sxp_decK: $ natv K' = K $;
# and the inputs' types, by the constructors' typing rules of (bootstrap sx-compiler export fe wasm):
#   theorem sxp_tyMod: $ sx_isc_Module M' $;   sxp_tyArgs: $ sx_isc_Seq sxt_Nat A' $;   sxp_tyB: $ sx_isNat B' $;
#   sxp_tyK: $ sx_isNat K' $;
# the premises are the hypothesis `hp` of work/SX/cmd/e2e.mm0's `sxc_e2e`, the decoders and typings take it there. A
# function's certificate is a WASM type check under zf1b's `ws_rule`: a row per code suffix, each judgment's labels
# and stacks known from the top, its peak from below, then each row proved by its rule.
# Untrusted: a wrong row fails the check
(define-library (sx-cmd prem)
	(import (owl toplevel))
	(export sx-prem)
	(begin
		(define (cat . xs) (string-concatenate (map (λ (x) (cond ((string? x) x) ((symbol? x) (symbol->string x)) (else (number->string x 10)))) xs)))
		(define (sym . xs) (string->symbol (apply cat xs)))
		(define (join sep xs) (if (null? xs) "" (string-concatenate (cons (car xs) (foldr (λ (x acc) (cons sep (cons x acc))) '() (cdr xs))))))
		(define (drop xs n) (if (= n 0) xs (drop (cdr xs) (- n 1))))
		(define (take xs n) (if (= n 0) '() (cons (car xs) (take (cdr xs) (- n 1)))))
		(define (prefix? p xs) (or (null? p) (and (pair? xs) (equal? (car p) (car xs)) (prefix? (cdr p) (cdr xs)))))
		(define (iota0 n) (let loop ((k (- n 1)) (acc '())) (if (< k 0) acc (loop (- k 1) (cons k acc)))))
		(define (expt2 n) (if (= n 0) 1 (* 2 (expt2 (- n 1)))))
		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define w32 (expt2 32))
		(define w64 (expt2 64))

		# --Terms and proofs as data, written as text

		(define (pieces t acc)
			(if (pair? t)
				(cons "(" (pieces (car t) (foldr (λ (x acc) (cons " " (pieces x acc))) (cons ")" acc) (cdr t))))
				(cons (cat t) acc)))
		(define (txt t) (string-concatenate (pieces t '())))
		(define (stmt t) (if (pair? t) (join " " (map txt t)) (cat t)))
		(define (num n) (cond ((= n 0) 'mz) ((even? n) (list 'Tb0 (num (quotient n 2)))) (else (list 'Tb1 (num (quotient n 2))))))
		(define (un k) (if (= k 0) 'mz (list 'ms (un (- k 1)))))
		(define (seqt xs) (fold (λ (acc x) (list 'seq_cons x acc)) 'bytes_empty (reverse xs)))

		# --Numerals: R3.2.3 a64 sem's bkM-nat, -suc, -add, -lt, -mul; unary ones as zf1b's example's ws-xnk, ws-xlt

		(define (nat n) (if (= n 0) 'pZeroNat (list (if (even? n) 'gd0 'gd1) (nat (quotient n 2)))))
		(define (suc n)
			(cond
				((= n 0) '(Teqcom Tb10))
				((even? n) (list 'Tsucb0 (nat (quotient n 2))))
				(else (list 'Teqtr (list 'Tsucb1 (nat (quotient n 2))) (list 'Tb0eq (suc (quotient n 2)))))))
		(define (add a b)
			(cond
				((= a 0) (list 'Tadd01 (nat b)))
				((= b 0) (list 'Tadd0 (nat a)))
				(else
					(lets ((x (quotient a 2)) (y (quotient b 2)) (nx (nat x)) (ny (nat y)))
						(cond
							((and (even? a) (even? b)) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (add x y))))
							((even? a) (list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (add x y))))
							((even? b) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (add x y))))
							(else (list 'Teqtr (list 'Taddb11 nx ny) (list 'Tb0eq (list 'Teqtr (list 'Tsuceq (add x y)) (suc (+ x y)))))))))))
		(define (lt a b) (list 'gLt (nat (- b a 1)) (list 'Teqtr (list 'Taddeq1 (suc a)) (add (+ a 1) (- b a 1)))))
		(define (mul m n)
			(cond
				((= n 0) (list 'Tmul0 (nat m)))
				((= m 0) (list 'Tmul01 (nat n)))
				((= n 1) (list 'Teqtr '(Tmuleq2 Tb10) (list 'Tmul12 (nat m))))
				(else
					(lets ((b (quotient n 2)) (ev (list 'Teqtr (list 'Tmuladd (nat m) (nat b) (nat b)) (list 'Tb0eq (mul m b)))))
						(if (even? n) ev (list 'Teqtr (list 'TmulS2 (nat m) (nat (* 2 b))) (list 'Teqtr (list 'Taddeq1 ev) (add (* m (* 2 b)) m))))))))
		(define (unat k) (if (= k 0) 'pZeroNat (list 'pSuccNat (unat (- k 1)))))
		(define (ult a b) (if (= b (+ a 1)) (list 'ordLtSuccSelf (unat a)) (list 'ordTrans (unat a) (ult a (- b 1)) (list 'ordLtSuccSelf (unat (- b 1))))))
		# un k = num k
		(define (u2b k) (if (= k 0) 'mEqId (list 'mEqTr (list 'Tsuceq (u2b (- k 1))) (suc (- k 1)))))
		# ws_max (num a) (num b) = num (max a b)
		(define (wmax a b)
			(cond ((< a b) (list 'ws_ifT (lt a b))) ((= a b) (list 'ws_ifF (list 'ordIrrefl (nat a)))) (else (list 'ws_ifF (list 'ws_ltAsym (nat b) (lt b a))))))
		(define (word v m) (list 'ian (nat v) (lt v m)))

		# --zf1b's syntax

		(define (ty t) (if (eq? t 'I32) 'mz '(ms mz)))
		(define (tl ts) (seqt (map ty ts)))
		(define tags
			'((C32 . ws_tC32) (C64 . ws_tC64) (A32 . ws_tA32) (A64 . ws_tA64) (S32 . ws_tS32) (S64 . ws_tS64) (E32 . ws_tE32)
				(E64 . ws_tE64) (Z32 . ws_tZ32) (Z64 . ws_tZ64) (Get . ws_tGet) (Set . ws_tSet) (Block . ws_tBlock) (Loop . ws_tLoop)
				(Br . ws_tBr) (BrIf . ws_tBrIf) (Call . ws_tCall) (Ret . ws_tRet) (Load . ws_tLoad) (Store . ws_tStore) (Size . ws_tSize)))
		(define (tag op) (cdr (assq op tags)))
		(define (tag-of t) (let loop ((ts tags) (k 0)) (cond ((null? ts) #f) ((eq? (cdar ts) t) k) (else (loop (cdr ts) (+ k 1))))))
		# the disjunct of `ws_simple`, as R3.1.3 fg xmemTyRows's fgxm-or
		(define simple-index '((C32 . 0) (C64 . 1) (A32 . 2) (A64 . 3) (S32 . 4) (S64 . 5) (E32 . 6) (E64 . 7) (Z32 . 8) (Z64 . 9)
			(Get . 10) (Set . 11) (BrIf . 12) (Call . 13) (Load . 14) (Store . 15) (Size . 16)))
		# a disjunct's conjuncts after its tag's
		(define (eqs . ps) (fold (λ (acc p) (list 'ian acc p)) 'mEqId ps))
		(define (rule r . hs) (list 'ws_rowOkI (cons r hs)))
		(define (orsel k p) (let loop ((m 16)) (cond ((= m k) (if (= k 0) p (list 'orr p))) (else (list 'orl (loop (- m 1)))))))
		# an immediate, a nested code by CODE
		(define (imm i code)
			(case (car i)
				((C32 C64 Get Set Br BrIf Call) (num (cadr i)))
				((Load Store) (list 'ws_pr (num (cadr i)) (num (caddr i))))
				((Block Loop) (list 'ws_pr (tl (cadr i)) (code (caddr i))))
				(else 'mz)))
		(define (lit-code is) (fold (λ (acc i) (list 'ws_cons (list 'ws_inst (tag (car i)) (imm i lit-code)) acc)) 'mz (reverse is)))
		(define (lit-func f) (list 'ws_func (tl (car f)) (tl (cadr f)) (tl (caddr f)) (lit-code (cadddr f)) (num (list-ref f 4))))

		# --Sets and sequences; a symbol sxp_X is a local def, its set lemma sxp_X_S

		(define (sxp? t) (and (symbol? t) (let ((s (symbol->string t))) (and (> (string-length s) 4) (equal? (substring s 0 4) "sxp_")))))
		(define (numnat t)
			(cond ((eq? t 'mz) 'pZeroNat) ((eq? (car t) 'ms) (list 'pSuccNat (numnat (cadr t)))) ((eq? (car t) 'Tb0) (list 'gd0 (numnat (cadr t)))) (else (list 'gd1 (numnat (cadr t))))))
		# ws_isSet T; seq_of T (un n) seq_univ
		(define (set-of t)
			(define (useq t) (if (eq? t 'bytes_empty) '(! seq_emptySeq seq_univ) (list 'ws_consSeq (list 'ws_univ (set-of (cadr t))) (useq (caddr t)))))
			(cond
				((sxp? t) (sym t "_S"))
				((eq? t 'mz) '(ws_natSet pZeroNat))
				((eq? t 'bytes_empty) '(ws_seqSet (! seq_emptySeq seq_univ)))
				((and (symbol? t) (tag-of t)) (list 'ws_natSet (unat (tag-of t))))
				((memq (car t) '(ms Tb0 Tb1)) (list 'ws_natSet (numnat t)))
				((eq? (car t) 'seq_cons) (list 'ws_seqSet (useq t)))
				(else (foldr (λ (x acc) (if acc (list 'ws_prSet (set-of x) acc) (set-of x))) #f (cdr t)))))
		(define (useq t) (if (eq? t 'bytes_empty) '(! seq_emptySeq seq_univ) (list 'ws_consSeq (list 'ws_univ (set-of (cadr t))) (useq (caddr t)))))
		# ws_nth T (un k) X
		(define (unth t k) (if (= k 0) (list 'ws_nthCons0 (set-of (cadr t)) (useq (caddr t))) (list 'ws_nthConsS (useq (caddr t)) (unth (caddr t) (- k 1)))))
		# ws_nth T (num k) X
		(define (bnth t k) (if (= k 0) (unth t 0) (list 'mpbir (list 'ax_mp (list 'Teqcom (u2b k)) 'sxp_nthV) (unth t k))))

		# --Type lists: seq_of over ws_types, ws_tys, ws_len, ws_app

		(define (tseq ts)
			(if (null? ts) '(! seq_emptySeq ws_types) (list 'ws_consSeq (if (eq? (car ts) 'I32) 'ws_tyI32 'sxp_tyI64) (tseq (cdr ts)))))
		(define (tys ts) (list '!! 'ws_seqEx 'aux1 (tseq ts)))
		(define (tlen ts) (list 'mEqTr (list 'ws_lenOf (tseq ts)) (u2b (length ts))))
		(define (tset t) (list 'ws_natSet (if (eq? t 'I32) 'pZeroNat '(pSuccNat pZeroNat))))
		# ws_app (tl a) (tl c) = tl (a ++ c)
		(define (tapp a c)
			(if (null? a) (list 'ws_appEmptyL (tseq c))
				(list 'mEqTr (list 'fg_appCons (tset (car a)) (list 'fg_tysIsSeq (tys (cdr a))) (list 'fg_tysIsSeq (tys c)))
					(list 'seq_consCong (tapp (cdr a) c)))))
		(define (sig ts) (cond ((null? ts) '(orl (orl mEqId))) ((eq? (car ts) 'I32) '(orl (orr mEqId))) (else '(orr mEqId))))

		(define (def name body) (cat "(def P local " name " () class #\"" (stmt body) "\")"))
		(define (thm name binders s pf) (cat "(theorem P " name " " binders " #\"" s "\" '" (txt pf) ")"))
		(define (with-set name body) (list (def name body) (thm (sym name "_S") "()" (cat "ws_isSet " name) (set-of body))))

		(define (sx-prem module b k args control decoders)
			(call/cc
				(λ (ret)
					(define (refuse . xs) (ret (apply cat xs)))
					(define (check c . xs) (if (not c) (apply refuse xs)))
					(define (number d) (check (and (integer? d) (>= d 0)) "not a numeral: " (txt d)) d)
					(define (seq d f)
						(cond ((eq? d 'SNil) '()) ((and (pair? d) (eq? (car d) 'SCons) (= (length d) 3)) (cons (f (cadr d)) (seq (caddr d) f))) (else (refuse "not a Seq: " (txt d)))))
					(define (vt d) (check (memq d '(I32 I64)) "not a ValTy: " (txt d)) d)
					(define (code d)
						(cond ((eq? d 'CNil) '()) ((and (pair? d) (eq? (car d) 'CCons) (= (length d) 3)) (cons (instr (cadr d)) (code (caddr d)))) (else (refuse "not a Code: " (txt d)))))
					(define (instr d)
						(cond
							((memq d '(A32 A64 S32 S64 E32 E64 Z32 Z64 Ret Size)) (list d))
							((and (pair? d) (memq (car d) '(C32 C64 Get Set Br BrIf Call)) (= (length d) 2)) (list (car d) (number (cadr d))))
							((and (pair? d) (memq (car d) '(Load Store)) (= (length d) 3)) (list (car d) (number (cadr d)) (number (caddr d))))
							((and (pair? d) (memq (car d) '(Block Loop)) (= (length d) 3)) (list (car d) (seq (cadr d) vt) (code (caddr d))))
							(else (refuse "not an Instr: " (txt d)))))
					# (Ps Rs Vs CODE PEAK)
					(define (func d)
						(check (and (pair? d) (eq? (car d) 'Func) (= (length d) 6)) "not a Func: " (txt d))
						(list (seq (list-ref d 1) vt) (seq (list-ref d 2) vt) (seq (list-ref d 3) vt) (code (list-ref d 4)) (number (list-ref d 5))))
					(check (and (pair? module) (eq? (car module) 'Module) (= (length module) 4)) "not a Module")
					(define fs (seq (cadr module) func))
					(define pages (number (caddr module)))
					(define data (seq (cadddr module) number))
					(define nf (length fs))
					(check (pair? fs) "no function")
					(check (<= pages 65536) "more than 65536 pages")
					(check (all (λ (o) (< o 256)) data) "a data value past an octet")
					(check (< k 32) "a table exponent past 31")
					(for-each
						(λ (f) (check (and (<= (length (car f)) 1) (<= (length (cadr f)) 1)) "a function of more than 1 parameter or result"))
						fs)
					(define fnames (map (λ (j) (sym "sxp_f" j)) (iota0 nf)))
					(define fs-term (seqt fnames))

					# code suffixes: PTH the code's name, I the suffix's start
					(define (cname pth i is) (if (null? is) 'mz (sym pth "_" i)))
					(define (nest pth i) (cat pth "_" i "b"))
					(define (code-decls pth is)
						(let loop ((i (- (length is) 1)) (acc '()))
							(if (< i 0) acc
								(lets ((in (list-ref is i)) (blk (memq (car in) '(Block Loop)))
										(inner (if blk (code-decls (nest pth i) (caddr in)) '()))
										(v (if blk (list 'ws_pr (tl (cadr in)) (cname (nest pth i) 0 (caddr in))) (imm in #f)))
										(body (list 'ws_cons (list 'ws_inst (tag (car in)) v) (cname pth (+ i 1) (drop is (+ i 1))))))
									(loop (- i 1) (append acc inner (with-set (cname pth i (drop is i)) body)))))))

					# --A function's rows (I G TERM PROOF), post-order: a row's premises before it

					(define (rows-of f fk)
						(lets ((ps (car f)) (rs (cadr f)) (vs (caddr f)) (locals (append ps vs)) (pre (cat "sxp_f" fk "_")))
							(define (before j i eq) (list 'ws_beforeI (sym pre "n" j) (ult j i) eq))
							(define (glit G) (seqt (map tl G)))
							(define (add-row rows n G A Z c aux P proof)
								(lets ((P2 (if (and (eq? control 'row) (= n 0)) (+ P 1) P)))
									(values (cons (list n G (list 'ws_pr (list 'ws_jdg (glit G) c (tl A) (tl Z) (num P2)) (cons 'ws_aux aux)) (proof n)) rows) (+ n 1) n P)))
							# the judgment G ⊢ IS (from I of code PTH) : A → Z; → (values ROWS N INDEX PEAK)
							(define (jdg rows n G pth i is A Z)
								(if (null? is)
									(begin
										(check (equal? A Z) "function " fk ": a code ends with " (length A) " values, " (length Z) " expected")
										(add-row rows n G A Z 'mz '(mz mz mz bytes_empty mz mz mz mz) (length A)
											(λ (me) (rule 'sxp_ruleEndI (tys A) (tys '()) (list 'Teqcom (tlen A))))))
									(lets ((in (car is)) (op (car in)) (c (cname pth i is)) (bc (cname pth (+ i 1) (cdr is))) (a (length A)))
										(define (pop p) (check (prefix? p A) "function " fk ": " op " without its operands") (drop A (length p)))
										(define (label v) (check (< v (length G)) "function " fk ": " op " to no label " v) (list-ref G v))
										(define (terminal fl ret?)
											(check (null? (cdr is)) "function " fk ": code after " op)
											(let ((K (pop fl)))
												(if ret?
													(add-row rows n G A Z c (list 'ws_tRet 'mz 'mz (tl K) 'mz 'mz 'mz 'mz) a
														(λ (me) (rule 'ws_ruleRetI (tys A) (tys Z) (tys K) (list 'Teqcom (tapp rs K)) (list 'Teqcom (tlen A)))))
													(add-row rows n G A Z c (list 'ws_tBr (num (cadr in)) 'mz (tl K) 'mz 'mz 'mz (tl fl)) a
														(λ (me) (rule 'sxp_ruleBrI (tys A) (tys Z) (tys K) (bnth (glit G) (cadr in)) (list 'Teqcom (tapp fl K)) (list 'Teqcom (tlen A))))))))
										(define (nested blk?)
											(lets ((s (cadr in)) (inner (nest pth i)))
												(check (<= (length s) 1) "function " fk ": a block of more than 1 result")
												(lets ((rows n bi h (jdg rows n (cons (if blk? s '()) G) inner 0 (caddr in) '() s))
														(rows n ti q (jdg rows n G pth (+ i 1) (cdr is) (append s A) Z)))
													(add-row rows n G A Z c (list (tag op) (list 'ws_pr (tl s) (cname inner 0 (caddr in))) bc 'bytes_empty 'mz (num q) (num h) 'mz)
														(max (+ a h) q)
														(λ (me)
															(rule (if blk? 'sxp_ruleBlockI 'sxp_ruleLoopI) (tys A) (tys Z) (tys '())
																(cond ((null? s) '(orl (orl ws_fstPr))) ((eq? (car s) 'I32) '(orl (orr ws_fstPr))) (else '(orr ws_fstPr)))
																(before bi me (list 'mEqTr 'ws_fstPr (list 'ws_jdgEq (if blk? '(seq_consCongX (Teqcom ws_fstPr)) 'mEqId) '(Teqcom ws_sndPr) 'mEqId '(Teqcom ws_fstPr) 'mEqId)))
																(before ti me (list 'mEqTr 'ws_fstPr (list 'ws_jdgEq 'mEqId 'mEqId (list 'Teqcom (list 'mEqTr '(ws_appEq ws_fstPr mEqId) (tapp s A))) 'mEqId 'mEqId)))
																(list 'Teqcom (list 'mEqTr (list 'ws_maxEq (list 'mEqTr (list 'pAddEq (tlen A) 'mEqId) (add a h)) 'mEqId) (wmax (+ a h) q)))))))))
										(define (simple K U fl pf)
											(lets ((rows n ti q (jdg rows n G pth (+ i 1) (cdr is) U Z)))
												(add-row rows n G A Z c (list (tag op) (imm in #f) bc (tl K) (tl U) (num q) 'mz fl) (max a q)
													(λ (me)
														(rule 'ws_ruleSimpleI (tys A) (tys Z) (tys K) (orsel (cdr (assq op simple-index)) pf)
															(before ti me 'ws_fstPr)
															(list 'Teqcom (list 'mEqTr (list 'ws_maxEq (tlen A) 'mEqId) (wmax a q))))))))
										(define (bin t r) (let ((K (pop (list t t)))) (simple K (cons r K) 'mz (eqs 'mEqId 'mEqId 'mEqId))))
										(case op
											((Ret) (terminal rs #t))
											((Br) (terminal (label (cadr in)) #f))
											((Block) (nested #t))
											((Loop) (nested #f))
											((C32) (check (< (cadr in) w32) "C32 past 32 bits") (simple A (cons 'I32 A) 'mz (eqs (word (cadr in) w32) 'mEqId 'mEqId)))
											((C64) (check (< (cadr in) w64) "C64 past 64 bits") (simple A (cons 'I64 A) 'mz (eqs (word (cadr in) w64) 'mEqId 'mEqId)))
											((A32 S32 E32) (bin 'I32 'I32))
											((A64 S64) (bin 'I64 'I64))
											((E64) (bin 'I64 'I32))
											((Z32 Z64) (let ((K (pop (list (if (eq? op 'Z32) 'I32 'I64))))) (simple K (cons 'I32 K) 'mz (eqs 'mEqId 'mEqId 'mEqId))))
											((Size) (simple A (cons 'I32 A) 'mz (eqs 'mEqId 'mEqId 'mEqId)))
											((Get Set)
												(let ((v (cadr in)))
													(check (< v (length locals)) "function " fk ": " op " of no local " v)
													(lets ((t (list-ref locals v)) (K (if (eq? op 'Get) A (pop (list t)))) (U (if (eq? op 'Get) (cons t K) K)))
														(simple K U (ty t) (eqs (list 'mpbir (list 'ax_mp (tapp ps vs) 'ws_nthCongL) (bnth (tl locals) v)) 'mEqId 'mEqId)))))
											((BrIf)
												(lets ((fl (label (cadr in))) (K (pop (cons 'I32 fl))))
													(simple K (append fl K) (tl fl)
														(eqs (bnth (glit G) (cadr in)) (list 'seq_consCong (list 'Teqcom (tapp fl K))) (list 'Teqcom (tapp fl K))))))
											((Call)
												(let ((v (cadr in)))
													(check (< v nf) "function " fk ": a call of no function " v)
													(lets ((g (list-ref fs v)) (K (pop (car g))))
														(simple K (append (cadr g) K) (list-ref fnames v)
															(eqs (bnth fs-term v)
																(list 'Teqcom (list 'mEqTr '(ws_appEq ws_getParams mEqId) (tapp (car g) K)))
																(list 'Teqcom (list 'mEqTr '(ws_appEq ws_getResults mEqId) (tapp (cadr g) K))))))))
											((Load Store)
												(check (= (cadr in) 0) "function " fk ": " op " of an alignment other than 0")
												(check (< (caddr in) w32) "function " fk ": " op " of an offset past 32 bits")
												(let ((K (pop (if (eq? op 'Load) '(I32) '(I32 I32)))))
													(simple K (if (eq? op 'Load) (cons 'I32 K) K) 'mz
														(eqs 'ws_fstPr (list 'mpbir '(ax_mp ws_sndPr sxp_w32C) (word (caddr in) w32)) 'mEqId 'mEqId))))))))
							(lets ((rows n top peak (jdg '() 0 (list rs) (cat pre "c") 0 (cadddr f) '() rs)))
								(check (= peak (list-ref f 4)) "function " fk ": the operand peak is " peak ", annotated " (list-ref f 4))
								(cons top (reverse rows)))))

					(define certs (map (λ (j) (rows-of (list-ref fs j) j)) (iota0 nf)))
					(define depth (max 0 (- (fold max 0 (append-map (λ (c) (map (λ (r) (length (cadr r))) (cdr c))) certs)) 1)))
					(define D (un depth))
					# over the indices below N, (step j): G -> i = un j -> P
					(define (cases n step)
						(let loop ((j (- n 1))) (if (< j 0) '(La1i (absurd bytes_noZeroIndex)) (list 'ws_caseStep (unat j) (step j) (loop (- j 1))))))
					(define (fn-head f fk)
						(append
							(code-decls (cat "sxp_f" fk "_c") (cadddr f))
							(with-set (sym "sxp_f" fk) (list 'ws_func (tl (car f)) (tl (cadr f)) (tl (caddr f)) (cname (cat "sxp_f" fk "_c") 0 (cadddr f)) (num (list-ref f 4))))))
					(define (fn-body f fk c)
						(lets ((ps (car f)) (rs (cadr f)) (vs (caddr f)) (top (car c)) (rows (cdr c)) (n (length rows))
								(pre (cat "sxp_f" fk "_")) (fsym (sym "sxp_f" fk))
								(L (txt (list 'ws_app (tl ps) (tl vs)))) (Rt (txt (tl rs)))
								(d (λ (j) (sym pre "d" j))) (dq (λ (j) (if (= j n) '(! seq_emptySeq seq_univ) (sym pre "d" j "_q"))))
								(r (λ (j) (sym pre "r" j))) (nth (λ (j) (sym pre "n" j))) (D0 (sym pre "d0"))
								(head (cat "ws_rowOk sxp_fs " L " " Rt " " D0 " "))
								(lp (length ps)) (lv (length vs)) (pk (list-ref f 4)) (cost (+ lp lv pk 2)))
							(append
								(append-map (λ (row) (with-set (r (car row)) (caddr row))) rows)
								(append-map
									(λ (j)
										(list (def (d j) (list 'seq_cons (r j) (if (= (+ j 1) n) 'bytes_empty (d (+ j 1)))))
											(thm (sym (d j) "_q") "()" (cat "seq_of " (d j) " " (txt (un (- n j))) " seq_univ")
												(list 'ws_consSeq (list 'ws_univ (sym (r j) "_S")) (dq (+ j 1))))))
									(reverse (iota0 n)))
								(map
									(λ (j)
										(thm (nth j) "()" (cat "ws_nth " D0 " " (txt (un j)) " " (r j))
											(let loop ((m 0)) (if (= m j) (list 'ws_nthCons0 (sym (r j) "_S") (dq (+ j 1))) (list 'ws_nthConsS (dq (+ m 1)) (loop (+ m 1)))))))
									(iota0 n))
								(map (λ (row) (thm (sym pre "ok" (car row)) "()" (cat head (txt (un (car row))) " " (r (car row))) (cadddr row))) rows)
								(list
									(thm (sym pre "rows") "((i r set))" (cat "bytes_at " D0 " i r -> " head "i r")
										(list 'Lmpd (list 'Lsyl 'anl (list 'seq_bound (dq 0))) (cases n (λ (j) (list 'ws_rowOkAt (dq 0) (nth j) (sym pre "ok" j))))))
									(thm (sym pre "cert") "()" (cat "ws_cert sxp_fs " L " " Rt " " D0)
										(list 'ian (list '!! 'ws_seqEx 'aux1 (dq 0)) (list '!! 'ax_gen 'i (list '!! 'ax_gen 'r (sym pre "rows")))))
									(thm (sym pre "cap") "()" (cat "fg_capped " (txt D) " " D0)
										(list '!! 'ax_gen 'i (list '!! 'ax_gen 'r
											(list 'Lmpd (list 'Lsyl 'anl (list 'seq_bound (dq 0)))
												(cases n
													(λ (j)
														(let ((G (cadr (list-ref rows j))))
															(list 'exp
																(list 'mpbird (list 'Lsyl 'fgx_capC (list 'Lmpd 'anr (list 'Lmpd 'anl (list 'La1i (list 'ax_mp (dq 0) (list 'ax_mp (nth j) 'ws_nthAt))))))
																	(list 'La1i
																		(list 'mpbir (list 'ws_leCong (list 'mEqTr '(ws_lenEq (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) (list 'ws_lenOf (useq (glit-of G)))) 'mEqId)
																			(ult (length G) (+ depth 2)))))))))))))
									(thm (sym pre "ok") "()" (cat "ws_funcOk sxp_fs " fsym)
										(list 'ws_funcOkI (list 'ws_typedI (sig ps) (sig rs) (tys vs) (dq 0) (sym pre "cert") (nth top) 'ws_fstPr)))
									(thm (sym pre "der") "()"
										(cat "fg_der sxp_fs (fg_lt " fsym ") (ws_results " fsym ") " (txt D) " (ws_jdg (seq_cons (ws_results " fsym ") bytes_empty) (ws_body "
											fsym ") bytes_empty (ws_results " fsym ") (ws_peak " fsym "))")
										(list 'sxp_derFn (dq 0) (sym pre "cert") (sym pre "cap") (nth top) 'ws_fstPr))
									(thm (sym pre "room") "()" (cat "paLT (pAdd " (txt (num b)) " (ws_cost " fsym ")) word_mod64")
										(list 'mpbir
											(list 'ax_mp
												(list 'mEqTr
													(list 'pAddEq 'mEqId
														(list 'mEqTr
															(list 'pAddEq (list 'pAddEq (list 'pAddEq (list 'mEqTr '(ws_lenEq ws_getParams) (tlen ps)) (list 'mEqTr '(ws_lenEq ws_getLocals) (tlen vs))) 'ws_getPeak) (u2b 2))
															(list 'mEqTr (list 'pAddEq (list 'mEqTr (list 'pAddEq (add lp lv) 'mEqId) (add (+ lp lv) pk)) 'mEqId) (add (+ lp lv pk) 2))))
													(add b cost))
												'word_ltCongL)
											(lt (+ b cost) w64)))))))
					(define (glit-of G) (seqt (map tl G)))

					# --The module: every function by its index, as R3.1.3 ex ty's ex_fCases
					(define (all-f cong proof-of)
						(list '!! 'ax_gen 'i (list '!! 'ax_gen 'f (list 'Lmpd '(Lsyl anl (seq_bound sxp_fsQ))
							(cases nf (λ (j) (list 'exp (list 'mpbird (cong (list 'sylc (list 'ws_nthAt (sym "sxp_fn" j) 'sxp_fsQ) 'anl 'anr)) (list 'La1i (proof-of j))))))))))
					(define claimed (if (eq? control 'claim) (cons (append (take (car fs) 4) (list (+ 1 (list-ref (car fs) 4)))) (cdr fs)) fs))
					(define mod-term (list 'ws_module (seqt (map lit-func claimed)) (num pages) (seqt (map num data))))
					(define ps0 (car (car fs)))
					(check (= (length args) (length ps0)) (length args) " arguments for " (length ps0) " parameters")
					(for-each (λ (tv) (check (< (cdr tv) (if (eq? (car tv) 'I32) w32 w64)) "an argument past its type")) (zip cons ps0 args))
					(define args-term (seqt (map num args)))
					(define premises
						(cat "(ws_valid sxp_mod /\\ fg_room sxp_mod " (txt (num b)) " (r34_depth sxp_mod)) /\\ (fg_stk (ws_params (fe_fn sxp_mod mz)) "
							(txt args-term) " /\\ paLT " (txt (num k)) " u20)"))
					(define decls
						(append
							(append-map (λ (j) (fn-head (list-ref fs j) j)) (iota0 nf))
							(list
								(def 'sxp_fs fs-term)
								(thm 'sxp_fsQ "()" (cat "seq_of sxp_fs " (txt (un nf)) " seq_univ") (useq fs-term)))
							(map (λ (j) (thm (sym "sxp_fn" j) "()" (cat "ws_nth sxp_fs " (txt (un j)) " sxp_f" j) (unth fs-term j))) (iota0 nf))
							(append-map (λ (j) (fn-body (list-ref fs j) j (list-ref certs j))) (iota0 nf))
							(list
								(cat "(def P sxp_mod () class #\"" (stmt mod-term) "\")")
								(thm 'sxp_valid "()" "ws_valid sxp_mod"
									(list 'sxp_validI (list 'ws_consNe 'sxp_f0_S)
										(list 'mpbir (list 'ax_mp (suc 65536) 'ordLtCongR) (lt pages 65537))
										(list 'mpbir 'seq_bytes (fold (λ (acc v) (list 'ws_consSeq (list 'sxp_octet (nat v) (lt v 256)) acc)) '(! seq_emptySeq seq_octets) (reverse data)))
										'sxp_fsQ
										(all-f (λ (e) (list 'Lsyl 'ws_funcOkEq (list 'iand '(La1i mEqId) e))) (λ (j) (sym "sxp_f" j "_ok")))))
								(thm 'sxp_deep "()" (cat "fg_deep sxp_mod " (txt D))
									(list 'sxp_deepI (all-f (λ (e) (list 'Lsyl 'sxp_derEq e)) (λ (j) (sym "sxp_f" j "_der")))))
								(thm 'sxp_room "()" (cat "fg_room sxp_mod " (txt (num b)) " " (txt D))
									(list 'sxp_roomI (nat b) (unat depth)
										(list 'mpbir (list 'ax_mp (list 'mEqTr (list 'Tmuleq1 (u2b (+ depth 1))) (mul (+ depth 1) b)) 'word_ltCongL) (lt (* (+ depth 1) b) w64))
										(all-f (λ (e) (list 'Lsyl 'sxp_roomC e)) (λ (j) (sym "sxp_f" j "_room")))))
								(thm 'sxp_stk "()" (cat "fg_stk (ws_params (fe_fn sxp_mod mz)) " (txt args-term))
									(list 'mpbir
										(list 'ax_mp (list 'mEqTr (list 'ws_fstEq (list 'mEqTr '(ws_atEq ws_getFuncs mEqId) (list 'ws_atCons0 'sxp_f0_S (useq (caddr fs-term))))) 'ws_getParams) 'fgx_stkA)
										(fold (λ (acc tv) (list 'fg_stkCons (if (eq? (car tv) 'I32) (list 'orl (list 'iani 'mEqId (word (cdr tv) w32))) (list 'orr (list 'iani 'mEqId (word (cdr tv) w64)))) acc))
											'fg_stkEmpty (reverse (zip cons ps0 args)))))
								(cat "(theorem P pub sxp_premises () #\"" premises "\" '"
									(txt (list 'iani (list 'iani 'sxp_valid (list 'ax_mp 'sxp_room (list 'ax_mp 'sxp_deep (list 'ax_mp 'sxp_valid 'r34_room)))) (list 'iani 'sxp_stk (lt k 32)))) ")"))))
					(define (sx-term d)
						(cond
							((eqv? d 0) '(sx_Z))
							((integer? d) (list (if (odd? d) 'sx_B1 'sx_B0) (sx-term (quotient d 2))))
							((symbol? d) (list (sym "sx_" d)))
							(else (cons (sym "sx_" (car d)) (map sx-term (cdr d))))))
					(define decs
						(list
							(list 'sxp_decMod (list 'sxb_mod (sx-term module)) mod-term)
							(list 'sxp_decArgs (list 'sxb_nats (sx-term (foldr (λ (a acc) (list 'SCons a acc)) 'SNil args))) args-term)
							(list 'sxp_decB (list 'natv (sx-term b)) (num b))
							(list 'sxp_decK (list 'natv (sx-term k)) (num k))))
					(define (dec-stmt d) (cat (txt (cadr d)) " = " (txt (caddr d))))
					(define (ty-nat n)
						(cond
							((= n 0) 'sx_isNat_Z)
							((odd? n) (list 'sx_isNat_B1 (ty-nat (quotient n 2))))
							(else (list 'sx_isNat_B0 (ty-nat (quotient n 2)) (if (odd? (quotient n 2)) 'sxb_b1nz 'sxb_b0nz)))))
					(define (ty-seq el d) (if (eq? d 'SNil) 'sx_isc_Seq_SNil (list 'sx_isc_Seq_SCons (el (cadr d)) (ty-seq el (caddr d)))))
					(define (el-vt d) (list 'sx_isc_ValTy_el (sym "sx_isc_ValTy_" d)))
					(define (ty-code d) (if (eq? d 'CNil) 'sx_isc_Code_CNil (list 'sx_isc_Code_CCons (ty-instr (cadr d)) (ty-code (caddr d)))))
					(define (ty-instr d)
						(cond
							((symbol? d) (sym "sx_isc_Instr_" d))
							((memq (car d) '(Block Loop)) (list (sym "sx_isc_Instr_" (car d)) (ty-seq el-vt (cadr d)) (ty-code (caddr d))))
							(else (cons (sym "sx_isc_Instr_" (car d)) (map ty-nat (cdr d))))))
					(define (ty-func d)
						(list 'sx_isc_Func_Func (ty-seq el-vt (list-ref d 1)) (ty-seq el-vt (list-ref d 2)) (ty-seq el-vt (list-ref d 3))
							(ty-code (list-ref d 4)) (ty-nat (list-ref d 5))))
					(define (el-nat n) (list 'sx_isNat_el (ty-nat n)))
					(define tys
						(list
							(list 'sxp_tyMod (list 'sx_isc_Module (sx-term module))
								(list 'sx_isc_Module_Module (ty-seq (λ (f) (list 'sx_isc_Func_el (ty-func f))) (cadr module)) (ty-nat (caddr module))
									(ty-seq el-nat (cadddr module))))
							(list 'sxp_tyArgs (list 'sx_isc_Seq '(sxt_Nat) (sx-term (foldr (λ (a acc) (list 'SCons a acc)) 'SNil args)))
								(ty-seq el-nat (foldr (λ (a acc) (list 'SCons a acc)) 'SNil args)))
							(list 'sxp_tyB (list 'sx_isNat (sx-term b)) (ty-nat b))
							(list 'sxp_tyK (list 'sx_isNat (sx-term k)) (ty-nat k))))
					(if decoders
						(cons
							(string-concatenate
								(append (map (λ (d) (cat "theorem " (car d) ": $ " (dec-stmt d) " $;\n")) decs)
									(map (λ (d) (cat "theorem " (car d) ": $ " (txt (cadr d)) " $;\n")) tys)))
							(join "\n"
								(cons (cat "(generate P (λ (env param) (sx-cmd-dec env '" (txt (map (λ (d) (list (sym (car d) "V") (cadr d))) decs)) ")))")
									(append (map (λ (d) (cat "(theorem P pub " (car d) " () #\"" (dec-stmt d) "\" '" (car d) "V)")) decs)
										(map (λ (d) (cat "(theorem P pub " (car d) " () #\"" (txt (cadr d)) "\" '" (txt (caddr d)) ")")) tys)))))
						(cons
							(cat "def sxp_mod: class = $ " (stmt mod-term) " $;\ntheorem sxp_premises: $ " premises " $;\n")
							(join "\n" decls))))))))
