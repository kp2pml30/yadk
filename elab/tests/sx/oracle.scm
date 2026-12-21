# Untrusted test oracle for bootstrap/sx-compiler/src/fe: the old MM0 defs read from their sources and evaluated on concrete
# values, and the decoder `to_T` from SX values to old MM0 terms

(define-library (oracle)
	(import (owl toplevel) (ya sys) (owl sexp) (bootstrap sx lang sx))
	(export old-defs old-eval to-old mm0-parse)
	(begin
		# --MM0 terms: application, `=`, `~`, `/\`, `\/`; NAME or (HEAD ARG ...), #f if the text is not one

		(define op-or (string->symbol "\\/"))
		(define op-and (string->symbol "/\\"))
		(define op-not (string->symbol "~"))
		(define op-eq (string->symbol "="))

		(define (ident-char? c) (or (and (<= 48 c) (<= c 57)) (and (<= 65 c) (<= c 90)) (and (<= 97 c) (<= c 122)) (eq? c 95)))

		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define (drop-last l) (reverse (cdr (reverse l))))

		(define (tokens s)
			(let loop ((cs (string->list s)) (out '()))
				(cond
					((null? cs) (reverse out))
					((memv (car cs) '(32 9 10 13)) (loop (cdr cs) out))
					((eq? (car cs) 40) (loop (cdr cs) (cons 'lp out)))
					((eq? (car cs) 41) (loop (cdr cs) (cons 'rp out)))
					((eq? (car cs) 61) (loop (cdr cs) (cons op-eq out)))
					((eq? (car cs) 126) (loop (cdr cs) (cons op-not out)))
					((and (eq? (car cs) 92) (pair? (cdr cs)) (eq? (cadr cs) 47)) (loop (cddr cs) (cons op-or out)))
					((and (eq? (car cs) 47) (pair? (cdr cs)) (eq? (cadr cs) 92)) (loop (cddr cs) (cons op-and out)))
					((ident-char? (car cs))
						(let id ((cs cs) (acc '()))
							(if (and (pair? cs) (ident-char? (car cs)))
								(id (cdr cs) (cons (car cs) acc))
								(loop cs (cons (string->symbol (list->string (reverse acc))) out)))))
					(else #f))))

		(define (split-at-op items op)
			(let loop ((l items) (left '()))
				(cond
					((null? l) #f)
					((eq? (car l) op) (cons (reverse left) (cdr l)))
					(else (loop (cdr l) (cons (car l) left))))))

		(define (mm0-parse s)
			(call/cc
				(λ (no)
					# tokens to nested groups: (values GROUP REST)
					(define (groups ts)
						(let loop ((ts ts) (acc '()))
							(cond
								((or (null? ts) (eq? (car ts) 'rp)) (values (reverse acc) ts))
								((eq? (car ts) 'lp)
									(lets ((g rest (loop (cdr ts) '())))
										(if (and (pair? rest) (eq? (car rest) 'rp)) (loop (cdr rest) (cons (cons 'group g) acc)) (no #f))))
								(else (loop (cdr ts) (cons (car ts) acc))))))
					(define (items->term items)
						(cond
							((split-at-op items op-or) => (λ (p) (list op-or (items->term (car p)) (items->term (cdr p)))))
							((split-at-op items op-and) => (λ (p) (list op-and (items->term (car p)) (items->term (cdr p)))))
							((and (pair? items) (eq? (car items) op-not)) (list op-not (items->term (cdr items))))
							((split-at-op items op-eq) => (λ (p) (list op-eq (items->term (car p)) (items->term (cdr p)))))
							((null? items) (no #f))
							((null? (cdr items)) (item->term (car items)))
							((symbol? (car items)) (cons (car items) (map item->term (cdr items))))
							(else (no #f))))
					(define (item->term x) (if (symbol? x) x (items->term (cdr x))))
					(let ((ts (tokens s)))
						(if (not ts) #f (lets ((g rest (groups ts))) (if (null? rest) (items->term g) #f)))))))

		# --Defs: (NAME PARAMS TERM) of the `def` forms in ya-lisp unit sources, TERM #f where it does not parse

		(define (def-form? f) (and (pair? f) (eq? (car f) 'def)))

		(define (def-params ps)
			(append-map
				(λ (g) (if (and (pair? g) (not (eq? (car g) 'dummy)) (memq (last g #f) '(class set))) (drop-last g) '()))
				ps))

		(define (def-entry f)
			(let* ((f (cddr f)) (f (if (memq (car f) '(local pub)) (cdr f) f)))
				(list (car f) (def-params (cadr f)) (let ((b (last f #f))) (and (string? b) (mm0-parse b))))))

		(define (library-forms d) (let ((b (last d #f))) (if (and (pair? b) (eq? (car b) 'begin)) (cdr b) '())))

		# the defs of PATHS, a later file's def winning; missing files are skipped
		(define (old-defs fs paths)
			(fold
				(λ (ff path)
					(let ((s (read-file-string fs path)))
						(if (not s) ff
							(fold (λ (ff e) (put ff (car e) (cdr e))) ff
								(map def-entry (filter def-form? (append-map library-forms (read-ll s))))))))
				empty paths))

		# --Evaluation. Values: a natural (also `mz`, `cz` and the empty sequence), (P A B) for `ws_pr`, (K A B) for
		# `ir_pair`, (S X ...) for a non-empty sequence

		(define (hex-numeral s)
			(let ((cs (string->list (symbol->string s))))
				(and (pair? cs) (eq? (car cs) 117) (pair? (cdr cs)) (string->number (list->string (cdr cs)) 16))))

		(define (seq-elems v) (cond ((eq? v 0) '()) ((and (pair? v) (eq? (car v) 'S)) (cdr v)) (else #f)))
		(define (mk-seq l) (if (null? l) 0 (cons 'S l)))
		(define (nat v) (if (and (integer? v) (>= v 0)) v (error "oracle: not a natural" v)))
		(define (proj tag v i) (cond ((eq? v 0) 0) ((and (pair? v) (eq? (car v) tag)) (list-ref v i)) (else (error "oracle: not a pair" (list tag v)))))

		# r34_seen: some block (K C (K S T)) of the list B has code value C
		(define (seen b c)
			(cond
				((eq? b 0) #f)
				((and (pair? b) (eq? (car b) 'K)) (or (equal? (proj 'K (cadr b) 1) c) (seen (caddr b) c)))
				(else (error "oracle: not a block list" b))))

		(define (old-eval defs t)
			(define (ev t env)
				(cond
					((integer? t) t)
					((symbol? t)
						(cond
							((assq t env) => cdr)
							((memq t '(mz cz bytes_empty)) 0)
							((eq? t 'word_mod64) 18446744073709551616)
							((hex-numeral t) => (λ (n) n))
							(else (app t '() env))))
					(else (app (car t) (cdr t) env))))
			(define (app f args env)
				(define (a i) (ev (list-ref args i) env))
				(cond
					((eq? f op-eq) (equal? (a 0) (a 1)))
					((eq? f op-or) (or (a 0) (a 1)))
					((eq? f op-and) (and (a 0) (a 1)))
					((eq? f op-not) (not (a 0)))
					((eq? f 'ws_if) (if (a 0) (a 1) (a 2)))
					((eq? f 'ws_pr) (list 'P (a 0) (a 1)))
					((eq? f 'ws_fst) (proj 'P (a 0) 1))
					((eq? f 'ws_snd) (proj 'P (a 0) 2))
					((eq? f 'ir_pair) (list 'K (a 0) (a 1)))
					((eq? f 'bk_fst) (proj 'K (a 0) 1))
					((eq? f 'bk_snd) (proj 'K (a 0) 2))
					((eq? f 'ws_isSet) #t)
					((memq f '(ms cS)) (+ (nat (a 0)) 1))
					((eq? f 'Tb0) (* 2 (nat (a 0))))
					((eq? f 'Tb1) (+ 1 (* 2 (nat (a 0)))))
					((eq? f 'pAdd) (+ (nat (a 0)) (nat (a 1))))
					((eq? f 'pMul) (* (nat (a 0)) (nat (a 1))))
					((eq? f 'paLT) (< (nat (a 0)) (nat (a 1))))
					((eq? f 'pNat) (let ((v (a 0))) (and (integer? v) (>= v 0))))
					((eq? f 'ws_pred) (let ((d (a 0))) (if (and (integer? d) (> d 0)) (- d 1) 0)))
					((eq? f 'ws_minus) (let ((z (nat (a 0))) (n (nat (a 1)))) (if (<= n z) (- z n) 0)))
					((eq? f 'seq_cons) (mk-seq (cons (a 0) (or (seq-elems (a 1)) (error "oracle: not a sequence" (a 1))))))
					((eq? f 'ws_len) (let ((l (seq-elems (a 0)))) (if l (length l) 0)))
					# the padding of `ws_image` is `mz`, as is `ws_at` out of range: skip building it
					((and (eq? f 'ws_at) (pair? (car args)) (eq? (caar args) 'ws_image))
						(app 'ws_at (list (cadar args) (cadr args)) env))
					((eq? f 'ws_at)
						(let ((l (seq-elems (a 0))) (i (a 1)))
							(if (and l (integer? i) (< i (length l))) (list-ref l i) 0)))
					((eq? f 'ws_app) (mk-seq (append (seq-elems (a 0)) (seq-elems (a 1)))))
					((eq? f 'seq_rep) (let ((x (a 0))) (mk-seq (map (λ (_) x) (iota 0 1 (nat (a 1)))))))
					((eq? f 'r34_seen) (seen (a 0) (a 1)))
					((eq? f 'a64_pow2) (expt 2 (nat (a 0))))
					# the only list of `r34_tabP T K L N`
					((eq? f 'r34_tab)
						(let ((t (nat (a 0))) (k (a 1)) (l (a 2)))
							(fold (λ (acc i) (list 'K (if (< i t) k l) acc)) 0 (reverse (iota 0 1 (nat (a 3)))))))
					# `ws_if (ws_fits M) (ws_data M) bytes_empty` as (G b0 b1 ..)
					((eq? f 'r34_mem)
						(let ((env (list (cons 'M (a 0)))))
							(cons 'G (if (app 'ws_fits '(M) env) (seq-elems (app 'ws_data '(M) env)) '()))))
					((eq? f 'sx_graph) (cons 'G (map (λ (x) (ev x env)) args)))
					# the state `foldVal` reaches from `r34_z0` where `r34_done` holds
					((eq? f 'r34_fin)
						(let ((m (a 0)))
							(let loop ((u (app 'r34_z0 '() '())) (n 0))
								(cond
									((app 'r34_done (list 'M 'U) (list (cons 'M m) (cons 'U u))) u)
									((> n 100000) (error "oracle: r34_fin does not stop" n))
									(else (loop (app 'r34_next (list 'M 'U) (list (cons 'M m) (cons 'U u))) (+ n 1)))))))
					(else
						(let ((d (get defs f #f)))
							(cond
								((not d) (error "oracle: unknown name" f))
								((not (cadr d)) (error "oracle: def does not parse" f))
								((not (= (length (car d)) (length args))) (error "oracle: arity" (list f args)))
								(else (ev (cadr d) (zip cons (car d) (map (λ (x) (ev x env)) args)))))))))
			(ev t '()))

		# --The decoder: an SX value to the old MM0 term it stands for

		(define (sx-nat? v) (or (eq? v 'Z) (and (pair? v) (memq (car v) '(B0 B1)))))

		# constant heads
		(define con-old
			'((cz . cz) (nil . cz) (w1 . ir_w1) (w8 . ir_w8) (w64 . ir_w64) (fEq64 . ir_fEq64) (fAdd64 . ir_fAdd64)
				(fSub64 . ir_fSub64) (fZext8 . ir_fZext8) (fLoad8 . ir_fLoad8) (fLtU64 . ir_fLtU64) (fTrunc8 . ir_fTrunc8)
				(fShr32 . ir_fShr32) (fShl32 . ir_fShl32) (fLoad64 . ir_fLoad64) (eStore8 . ir_eStore8)
				(eStore64 . ir_eStore64) (CNil . mz) (SNil . bytes_empty) (I32 . mz)
				(I64 . (ms mz)) (None . mz)
				(A32 . (ws_inst ws_tA32 mz)) (A64 . (ws_inst ws_tA64 mz)) (S32 . (ws_inst ws_tS32 mz))
				(S64 . (ws_inst ws_tS64 mz)) (E32 . (ws_inst ws_tE32 mz)) (E64 . (ws_inst ws_tE64 mz))
				(Z32 . (ws_inst ws_tZ32 mz)) (Z64 . (ws_inst ws_tZ64 mz)) (Ret . (ws_inst ws_tRet mz))
				(Size . (ws_inst ws_tSize mz))))

		# heads with arguments: the old constructor, applied to the decoded arguments
		(define app-old
			'((s . ir_s) (pair . ir_pair) (tWord . ir_tWord) (tCode . ir_tCode) (tMem . ir_tMem) (tTable . ir_tTable)
				(fConst1 . ir_fConst1) (fConst64 . ir_fConst64) (fGet . ir_fGet) (fAddr . ir_fAddr) (fMem . ir_fMem)
				(fTable . ir_fTable) (eSet . ir_eSet) (op . ir_op) (eff . ir_eff) (br . ir_br) (jmp . ir_jmp)
				(exit . ir_exit) (block . ir_block) (CCons . ws_cons) (SCons . seq_cons) (Func . ws_func)
				(Module . ws_module) (st . r34_st)))

		# instructions with immediates: the tag; Block, Loop, Load and Store pair theirs
		(define inst-old
			'((C32 . ws_tC32) (C64 . ws_tC64) (Get . ws_tGet) (Set . ws_tSet) (Br . ws_tBr) (BrIf . ws_tBrIf)
				(Call . ws_tCall) (Block . ws_tBlock) (Loop . ws_tLoop) (Load . ws_tLoad) (Store . ws_tStore)))

		(define (to-old v)
			(cond
				((sx-nat? v) (nat->number v))
				((symbol? v) (let ((c (assq v con-old))) (if c (cdr c) (error "to-old: constant" v))))
				((eq? (car v) 'vCode) (to-old (cadr v)))
				((eq? (car v) 'vHelper) (list 'ir_pair 'cz (to-old (cadr v))))
				((eq? (car v) 'Some) (to-old (cadr v)))
				((memq (car v) '(wordV codeV handleV)) (to-old (cadr v)))
				# `ir_pair h (ir_pair Len (ir_pair Max Bytes))`, the octet list as its index graph
				((eq? (car v) 'heap)
					(list 'ir_pair (to-old (cadr v))
						(list 'ir_pair (to-old (caddr v))
							(list 'ir_pair (to-old (cadddr v))
								(cons 'sx_graph
									(let loop ((l (list-ref v 4)) (out '()))
										(if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (to-old (cadr l)) out)))))))))
				# `ir_pair X (ir_pair .. Y)`
				((memq (car v) '(tab old data))
					(let loop ((xs (cdr v))) (if (null? (cdr xs)) (to-old (car xs)) (list 'ir_pair (to-old (car xs)) (loop (cdr xs))))))
				((assq (car v) app-old) => (λ (c) (cons (cdr c) (map to-old (cdr v)))))
				((assq (car v) inst-old)
					=> (λ (c)
						(list 'ws_inst (cdr c)
							(if (null? (cddr v)) (to-old (cadr v)) (list 'ws_pr (to-old (cadr v)) (to-old (caddr v)))))))
				(else (error "to-old: head" v))))))
