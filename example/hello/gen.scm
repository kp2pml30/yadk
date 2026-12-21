# The generator of example/hello/images, ported from Python (gen_images.py, R3.3.1/hello/gen.py, emit.py):
# closed evaluation of the logical compiler on a quote. For each quote, its instruction table comes
# from the frozen lemmas PRE_N, PRE_T<i>, PRE_V<i>, PRE_F<i> (R3.2.1's lowering, read in helloVals and
# twoVals), its data and the ELF header from the values of the frozen defs; the generator writes the
# image those make as octets and proves, with refine terms over the frozen writer lemmas:
#   def ELF: class = the image
#   cp_<name>Image: lw_image D Lets Body Exit = ELF
#   cp_<name>Compile: cp_compile mz D Lets Body Exit = cp_ok ELF
# with the helper theorems wrHello_* first, shared between the quotes as in the images.mm1 they replace.
# The result is a list of declarations for (generate F ...); nothing is printed or parsed. A
# negative control changes the generator (images ... MUTATION):
#   "octet"  the last octet of the first quote's image
#   "table"  the first quote's first tag, taken as RDX
#   "swap"   cp_<first>Compile states the second quote's ELF

(define-library (example hello gen)
	(import (owl toplevel) (mm0 env))
	(export images num number octets-of)
	(begin
		(define RAX #xB8) (define RDI #xBF) (define RSI #xBE) (define RDX #xBA) (define SYSCALL #x05)
		(define header-size 120)
		(define load-base #x400000)
		(define entry (+ load-base header-size))

		(define (sym . parts)
			(string->symbol (string-concatenate (map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		# --Numerals and octets of the logic

		(define (num n) (if (= n 0) '(mz) (list (if (even? n) 'Tb0 'Tb1) (num (quotient n 2)))))

		(define (eq a b) (list 'wceq a b))

		# a numeral expression → its value, or #false
		(define (number e)
			(cond
				((equal? e '(mz)) 0)
				((and (pair? e) (memq (car e) '(Tb0 Tb1)) (= (length e) 2))
					(let ((n (number (cadr e)))) (and n (+ (* 2 n) (if (eq? (car e) 'Tb1) 1 0)))))
				(else #f)))

		# the octets of a bytes_cat / bytes_one / bytes_empty tree, nullary defs expanded from env, or
		# #false; a cat's length must be its left part's
		(define (octets-of env e)
			(call/cc
				(λ (k)
					(let walk ((e e))
						(cond
							((equal? e '(bytes_empty)) '())
							((and (pair? e) (eq? (car e) 'bytes_one) (= (length e) 2))
								(let ((v (number (cadr e)))) (if (and v (< v 256)) (list v) (k #f))))
							((and (pair? e) (eq? (car e) 'bytes_cat) (= (length e) 4))
								(let ((a (walk (cadr e))) (n (number (caddr e))))
									(if (eqv? n (length a)) (append a (walk (cadddr e))) (k #f))))
							((and (pair? e) (null? (cdr e)) (env-term env (car e)))
								=> (λ (d) (if (and (null? (caddr d)) (list-ref d 5)) (walk (list-ref d 5)) (k #f))))
							(else (k #f)))))))

		# octet trees: (one 1 V) (empty 0) (cat LEN A B) (text LEN EXPR); the length comes second
		(define (tlen t) (cadr t))
		(define (one v) (list 'one 1 v))
		(define empty-tree (list 'empty 0))
		(define (cat a b) (list 'cat (+ (tlen a) (tlen b)) a b))

		(define (tree-octets t)
			(case (car t)
				((one) (list (caddr t)))
				((empty) '())
				((text) (cadddr t))
				(else (append (tree-octets (caddr t)) (tree-octets (cadddr t))))))

		(define (render t)
			(case (car t)
				((one) (list 'bytes_one (num (caddr t))))
				((empty) '(bytes_empty))
				((text) (caddr t))
				(else (list 'bytes_cat (render (caddr t)) (num (tlen (caddr t))) (render (cadddr t))))))

		# R1.2.1's balanced literal: halves, the left one shorter
		(define (balanced bs)
			(let ((n (length bs)))
				(cond
					((= n 0) empty-tree)
					((= n 1) (one (car bs)))
					(else (let ((k (quotient n 2))) (cat (balanced (take bs k)) (balanced (drop bs k))))))))

		(define (le-bytes v n) (if (= n 0) '() (cons (remainder v 256) (le-bytes (quotient v 256) (- n 1)))))

		(define (le64 v)
			(let ((b (map one (le-bytes v 8))))
				(cat (cat (cat (list-ref b 0) (list-ref b 1)) (cat (list-ref b 2) (list-ref b 3)))
					(cat (cat (list-ref b 4) (list-ref b 5)) (cat (list-ref b 6) (list-ref b 7))))))

		# --Emitted theorems: the state is (DONE . OUT), names emitted and ((VIS DECL PROOF) ...),
		# newest first; (save st name stmt prove) emits name once, prove: st → (values proof st)

		(define st-empty (cons empty '()))

		(define (save st name stmt prove)
			(if (get (car st) name #f)
				(values name st)
				(lets ((p st (prove st)))
					(values name
						(cons (put (car st) name #t) (cons (list 'local (list 'theorem name '() '() stmt) p) (cdr st)))))))

		(define (gather st f xs)
			(if (null? xs)
				(values '() st)
				(lets ((y st (f st (car xs))) (ys st (gather st f (cdr xs)))) (values (cons y ys) st))))

		# --Arithmetic (R0.2c/word/guarded.py and source.py: the proof trees of PA ground equalities)

		(define (guard st n)
			(if (= n 0)
				(values 'pZeroNat st)
				(save st (sym "wrHello_nat" n) (list 'pNat (num n))
					(λ (st) (lets ((p st (guard st (quotient n 2)))) (values (list (if (even? n) 'gd0 'gd1) p) st))))))

		# ms a = a + 1
		(define (succ-proof st a)
			(cond
				((= a 0) (values '(Teqcom Tb10) st))
				((even? a) (lets ((g st (guard st (quotient a 2)))) (values (list 'Tsucb0 g) st)))
				(else
					(lets ((g st (guard st (quotient a 2))) (s st (succ-proof st (quotient a 2))))
						(values (list 'Teqtr (list 'Tsucb1 g) (list 'Tb0eq s)) st)))))

		# pAdd a b = a + b
		(define (add-proof st a b)
			(cond
				((= a 0) (lets ((g st (guard st b))) (values (list 'Tadd01 g) st)))
				((= b 0) (lets ((g st (guard st a))) (values (list 'Tadd0 g) st)))
				(else
					(lets ((i (remainder a 2)) (j (remainder b 2)) (a2 (quotient a 2)) (b2 (quotient b 2))
							(ga st (guard st a2)) (gb st (guard st b2))
							(inner st
								(if (= (+ i j) 2)
									(lets ((p st (add-proof st a2 b2)) (s st (succ-proof st (+ a2 b2))))
										(values (list 'Teqtr (list 'Tsuceq p) s) st))
									(add-proof st a2 b2))))
						(values
							(list 'Teqtr (list (sym "Taddb" i j) ga gb) (list (if (= (+ i j) 1) 'Tb1eq 'Tb0eq) inner))
							st)))))

		(define (succ-eq st a)
			(save st (sym "wrHello_succ" a) (eq (list 'ms (num a)) (num (+ a 1))) (λ (st) (succ-proof st a))))

		(define (plus st a b)
			(save st (sym "wrHello_add" a "_" b) (eq (list 'pAdd (num a) (num b)) (num (+ a b))) (λ (st) (add-proof st a b))))

		(define (less st a b)
			(save st (sym "wrHello_lt" a "_" b) (list 'paLT (num a) (num b))
				(λ (st)
					(lets ((d (- b a 1)) (step st (succ-proof st a)) (g st (guard st d)) (p st (add-proof st (+ a 1) d)))
						(values (list 'gLt g (list 'Teqtr (list 'Taddeq1 step) p)) st)))))

		# pMul a b = a b, a 0 or a power of 2
		(define (product st a b)
			(save st (sym "wrHello_mul" a "_" b) (eq (list 'pMul (num a) (num b)) (num (* a b)))
				(λ (st)
					(cond
						((= a 0) (lets ((g st (guard st b))) (values (list 'Tmul01 g) st)))
						((= b 0) (lets ((g st (guard st a))) (values (list 'Tmul0 g) st)))
						((= a 1) (lets ((g st (guard st b))) (values (list 'Teqtr '(Tmuleq1 Tb10) (list 'Tmul11 g)) st)))
						((odd? a) (error "product: not a power of 2:" a))
						(else
							(lets ((g st (guard st (quotient a 2))) (h st (guard st b)) (p st (product st (quotient a 2) b)))
								(values (list 'Teqtr (list 'Taddmul g g h) (list 'Tb0eq p)) st)))))))

		# x_digit (x mod 256) (x div 256) = x
		(define (digit st x)
			(lets ((r (remainder x 256)) (q (quotient x 256)))
				(save st (sym "wrHello_digit" x) (eq (list 'x_digit (num r) (num q)) (num x))
					(λ (st)
						(lets ((m st (product st 256 q)) (p st (plus st r (* 256 q))))
							(values (list 'fxPlus 'mEqId m p) st))))))

		# wr_le64 E = le64 v from e: E = v
		(define (le64-eq st e v)
			(let loop ((k 7) (prev e) (x v) (steps '()) (st st))
				(if (= k 0)
					(values (append (list 'wrHello_le64) (map (λ (d) (list 'anli d)) (reverse steps)) (list prev)) st)
					(lets ((r (remainder x 256)) (q (quotient x 256))
							(gr st (guard st r)) (lt st (less st r 256)) (gq st (guard st q)) (dg st (digit st x))
							(d (list 'wrHello_digit prev gr lt gq dg)))
						(loop (- k 1) (list 'anri d) q (cons d steps) st)))))

		# --A quote: (NAME PREFIX DATA DATA-SEQ LEMMAS ELF OK), e.g.
		# (hello "quote_hello" lit_data lit_data_seq "cpH" cp_helloElf lw_helloOk)

		# a quote with its table and data read from env: an ff
		(define (lowered env q mutation)
			(lets ((name (list-ref q 0)) (pre (list-ref q 1)) (data (list-ref q 2)) (lemmas (list-ref q 4))
					(ast (map (λ (s) (list (sym pre s))) '("Lets" "Body" "Exit")))
					(T (cons 'lw_T ast)) (V (cons 'lw_V ast)) (F (cons 'lw_F ast)) (N (list 'lw_N (cadr ast)))
					(concl (λ (thm) (let ((d (env-thm env thm))) (if d (list-ref d 4) (error "no theorem" thm)))))
					(n (let ((c (concl (sym lemmas "_N"))))
							(if (and (eq? (car c) 'wceq) (equal? (cadr c) N) (number (caddr c))) (number (caddr c)) (error "not lw_N = n:" c))))
					(at (λ (x tbl i)
							(let ((c (concl (sym lemmas "_" x i))))
								(if (and (eq? (car c) 'wceq) (equal? (cadr c) (list 'x_at tbl (num i))) (number (caddr c)))
									(number (caddr c))
									(error "not x_at TABLE i = v:" c)))))
					(ins (map (λ (i) (list (at "T" T i) (at "V" V i) (at "F" F i))) (iota 0 1 n)))
					(ins (if (equal? mutation "table") (cons (cons RDX (cdr (car ins))) (cdr ins)) ins))
					(bytes (octets-of env (list data)))
					(lens (map (λ (x) (if (= (car x) SYSCALL) 2 10)) ins))
					(offs (let loop ((ls lens) (o 0) (out '(0))) (if (null? ls) (reverse out) (loop (cdr ls) (+ o (car ls)) (cons (+ o (car ls)) out)))))
					(code-len (last offs #f)))
				(if (not bytes) (error "not a literal:" data))
				(for-each
					(λ (x)
						(if (not (and (memv (car x) (list RAX RDI RSI RDX SYSCALL)) (memv (caddr x) '(0 1))
								(or (not (= (car x) SYSCALL)) (= (cadr x) (caddr x)) (= (cadr x) 0))))
							(error "not an instruction of the writer:" x)))
					ins)
				(list->ff
					(list (cons 'q q) (cons 'name name) (cons 'pre lemmas) (cons 'ast ast) (cons 'T T) (cons 'V V) (cons 'F F) (cons 'N N)
						(cons 'D (list data)) (cons 'seq (list-ref q 3)) (cons 'n n) (cons 'ins ins) (cons 'data bytes)
						(cons 'lens lens) (cons 'offs offs) (cons 'base (+ entry code-len))
						(cons 'size (+ header-size code-len (length bytes)))))))

		(define (fx-get fx k) (get fx k #f))
		(define (args fx) (map (λ (k) (fx-get fx k)) '(T V F N)))
		(define (h fx . parts) (apply sym (append (list "wrHello_cpGen" (fx-get fx 'pre)) parts)))
		(define (read fx x i) (sym (fx-get fx 'pre) "_" x i))
		(define (tag fx k) (car (list-ref (fx-get fx 'ins) k)))
		(define (offset fx k) (list-ref (fx-get fx 'offs) k))
		(define (len fx k) (list-ref (fx-get fx 'lens) k))
		(define (imm fx k) (let ((x (list-ref (fx-get fx 'ins) k))) (+ (cadr x) (* (caddr x) (fx-get fx 'base)))))

		(define (sys st fx k)
			(let ((goal (list 'wr_sys (fx-get fx 'T) (num k))))
				(if (= (tag fx k) SYSCALL)
					(save st (h fx "Sys" k) goal (λ (st) (values (read fx "T" k) st)))
					(save st (h fx "Mov" k) (list 'wn goal)
						(λ (st)
							(lets ((g st (guard st SYSCALL)) (lt st (less st SYSCALL (tag fx k))))
								(values (list 'wrHello_ne (read fx "T" k) (list 'lit_lessNe g lt)) st)))))))

		(define (ins-len st fx k)
			(save st (h fx "Len" k) (eq (list 'wr_insLen (fx-get fx 'T) (num k)) (num (len fx k)))
				(λ (st) (lets ((s st (sys st fx k))) (values (list (if (= (tag fx k) SYSCALL) 'wr_insLenSys 'wr_insLenMov) s) st)))))

		(define (off st fx k)
			(save st (h fx "Off" k) (eq (list 'wr_off (fx-get fx 'T) (num k)) (num (offset fx k)))
				(λ (st)
					(if (= k 0)
						(values 'wr_offZero st)
						(lets ((j (- k 1))
								(o st (off st fx j)) (l st (ins-len st fx j)) (p st (plus st (offset fx j) (len fx j)))
								(se st (succ-eq st j)) (g st (guard st j)))
							(values
								(list 'Teqtr (list 'wrHello_offEq (list 'Teqcom se))
									(list 'Teqtr (list 'wr_offSucc g) (list 'fxPlus o l p)))
								st))))))

		# wr_off T (lw_N Body) through PRE_N
		(define (off-n st fx)
			(lets ((o st (off st fx (fx-get fx 'n))))
				(values (list 'Teqtr (list 'wrHello_offEq (sym (fx-get fx 'pre) "_N")) o) st)))

		(define (rip st fx)
			(let ((o (offset fx (fx-get fx 'n))))
				(save st (h fx "Rip") (eq (list 'wr_rip (fx-get fx 'T) (fx-get fx 'N)) (num (fx-get fx 'base)))
					(λ (st)
						(lets ((on st (off-n st fx)) (a st (plus st header-size o)) (b st (plus st load-base (+ header-size o))))
							(values (list 'fxPlus 'mEqId (list 'fxPlus 'mEqId on a) b) st))))))

		(define (imm-eq st fx k)
			(lets ((x (list-ref (fx-get fx 'ins) k)) (v (cadr x)) (f (caddr x)))
				(save st (h fx "Imm" k) (eq (append (list 'wr_imm) (args fx) (list (num k))) (num (imm fx k)))
					(λ (st)
						(lets ((r st (rip st fx)) (m st (product st f (fx-get fx 'base))) (p st (plus st v (* f (fx-get fx 'base)))))
							(values (list 'fxPlus (read fx "V" k) (list 'fxTimes (read fx "F" k) r m) p) st))))))

		(define (enc fx k)
			(if (= (tag fx k) SYSCALL)
				(cat (one #x0F) (one #x05))
				(cat (cat (one #x48) (one (tag fx k))) (le64 (imm fx k)))))

		(define (enc-eq st fx k)
			(save st (h fx "Enc" k) (eq (append (list 'wr_enc) (args fx) (list (num k))) (render (enc fx k)))
				(λ (st)
					(if (= (tag fx k) SYSCALL)
						(lets ((s st (sys st fx k))) (values (list 'wr_encSysEq s) st))
						(lets ((ie st (imm-eq st fx k)) (le st (le64-eq st ie (imm fx k))) (s st (sys st fx k)))
							(values
								(list 'Teqtr (list 'wr_encMovEq s)
									(list 'wrHello_catEq (list 'wrHello_catEq 'mEqId 'mEqId (list 'wrHello_oneEq (read fx "T" k))) 'mEqId le))
								st))))))

		(define (code fx k)
			(fold (λ (c j) (cat c (enc fx j))) empty-tree (iota 0 1 k)))

		(define (code-eq st fx k)
			(save st (h fx "Code" k) (eq (append (list 'wr_code) (args fx) (list (num k))) (render (code fx k)))
				(λ (st)
					(if (= k 0)
						(values 'wr_codeZero st)
						(lets ((j (- k 1))
								(c st (code-eq st fx j)) (o st (off st fx j)) (e st (enc-eq st fx j))
								(se st (succ-eq st j)) (g st (guard st j)))
							(values
								(list 'Teqtr (list 'wrHello_codeEq (list 'Teqcom se))
									(list 'Teqtr (list 'wr_codeSucc g) (list 'wrHello_catEq c o e)))
								st))))))

		(define (size-eq st fx)
			(lets ((o (offset fx (fx-get fx 'n))) (m (length (fx-get fx 'data))))
				(save st (h fx "Size") (eq (list 'wr_size (fx-get fx 'T) (fx-get fx 'N) (fx-get fx 'D)) (num (fx-get fx 'size)))
					(λ (st)
						(lets ((on st (off-n st fx)) (p st (plus st o m)) (q st (plus st header-size (+ o m))))
							(values (list 'fxPlus 'mEqId (list 'fxPlus on (list 'x_seqLength (fx-get fx 'seq)) p) q) st))))))

		(define (image-proof st fx)
			(lets ((s st (size-eq st fx)) (le st (le64-eq st s (fx-get fx 'size)))
					(c st (code-eq st fx (fx-get fx 'n))) (on st (off-n st fx)))
				(values
					(list 'wrHello_catEq
						(list 'wrHello_catEq (list 'wrHello_catEq 'mEqId 'mEqId le) 'mEqId (list 'wrHello_catEq le 'mEqId 'mEqId))
						'mEqId
						(list 'wrHello_catEq (list 'Teqtr (list 'wrHello_codeEq (sym (fx-get fx 'pre) "_N")) c) on 'mEqId))
					st)))

		# the ELF: header (with the writer's wr_ehdr and wr_align as they are), code, data
		(define (image env fx)
			(define (text d) (let ((v (list-ref (env-term env d) 5))) (list 'text (length (octets-of env v)) v (octets-of env v))))
			(cat (cat (cat (text 'wr_ehdr) (le64 (fx-get fx 'size))) (cat (le64 (fx-get fx 'size)) (text 'wr_align)))
				(cat (code fx (fx-get fx 'n)) (balanced (fx-get fx 'data)))))

		# the last octet of a tree changed: v → v + 1 mod 256
		(define (bump t)
			(case (car t)
				((one) (one (remainder (+ (caddr t) 1) 256)))
				((cat) (cat (caddr t) (bump (cadddr t))))
				(else (error "bump: no last octet in" (car t)))))

		# the declarations of quotes on env, in the order of M-hello.1's images.mm1: the ELF defs, the
		# helper theorems, the public theorems
		(define (images env quotes mutation)
			(let loop ((qs quotes) (first #t) (st st-empty) (defs '()) (pubs '()))
				(if (null? qs)
					(append (reverse defs) (reverse (cdr st)) (reverse pubs))
					(lets ((q (car qs)) (fx (lowered env q (and first mutation)))
							(name (list-ref q 0)) (D (fx-get fx 'D)) (ast (fx-get fx 'ast)) (elf (list (list-ref q 5)))
							(img (image env fx))
							(img (cond
									((not (= (tlen img) (fx-get fx 'size))) (error "the image has" (tlen img) "octets, not" (fx-get fx 'size)))
									((and first (equal? mutation "octet")) (bump img))
									(else img)))
							(p st (image-proof st fx))
							(other (and (pair? (cdr qs)) (list (list-ref (cadr qs) 5))))
							(target (if (and first other (equal? mutation "swap")) other elf))
							(image-thm (sym "cp_" name "Image")))
						(loop (cdr qs) #f st
							(cons (list 'pub (list 'def (list-ref q 5) '() '(class ()) '() (render img)) #f) defs)
							(append
								(list
									(list 'pub (list 'theorem (sym "cp_" name "Compile") '() '() (eq (append (list 'cp_compile '(mz) D) ast) (list 'cp_ok target)))
										(list 'mpbir 'cp_okIff (list 'iani (list-ref q 6) (list 'Teqcom image-thm))))
									(list 'pub (list 'theorem image-thm '() '() (eq (append (list 'lw_image D) ast) elf)) p))
								pubs))))))))
