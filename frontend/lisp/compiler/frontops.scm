# The ops of the runtime with their records, each as 1 theorem on closed terms: `lctAdd` is the op, `lctAddSet` that it is a set
(define-library (frontend lisp compiler frontops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(prefix (only (frontend lisp compiler frontwords) F) frontend/lisp/compiler/frontwords:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/frontops"))
		(import-unit F frontend/lisp/compiler/frontwords:F)
		(define (sym . parts) (string->symbol (apply str parts)))
		(define (joined ps) (foldr (λ (p r) (if r (str p " /\\ (" r ")") p)) #false ps))
		(define (both ps) (foldr (λ (p r) (if r (list 'iand p r) p)) #false ps))

		# the words of the text S, with the spaces and parentheses between them
		(define (words s)
			(let ((done (λ (w r) (if (null? w) r (cons (list->string (reverse w)) r)))))
				(let loop ((l (string->list s)) (w '()) (r '()))
					(cond
						((null? l) (reverse (done w r)))
						((memq (car l) '(#\space #\( #\))) (loop (cdr l) '() (cons (string (car l)) (done w r))))
						(else (loop (cdr l) (cons (car l) w) r))))))
		# the text S with each word that is one of the names CS in lower case
		(define (lower cs s) (foldr (λ (w r) (str (if (member w cs) (string (+ (string-ref w 0) 32)) w) r)) "" (words s)))
		(define (set-hyps cs) (map (λ (c) (list (sym "h" c) (str "xSet " c))) cs))

		# An op: its classes CS in the order of their E., the facts GS that it needs, the claim HEAD on F with its other PARTS, and
		# the SHAPE of the proof: (put C.. X), (dis I N X), (and X Y), `same`, a number for a fact, or the name of a part
		(define (add-op u name cs gs head parts shape)
			(define (is n) (foldr (λ (c r) (cons (str (lower cs c) " = " c) r)) '() (take cs n)))
			(define (premise n) (if (= n 0) "T." (joined (is n))))
			(define (eqs n) (if (= n 0) '(La1i tru) (both (map (λ (i) (at n i)) (iota 1 1 (+ n 1))))))
			(define (lemma u name s)
				(let* ((ws (words s)) (used (λ (l sort) (let ((l (filter (λ (x) (member x ws)) l))) (if (null? l) '() (list (append (map string->symbol l) (list sort))))))))
					(add-theorem u name (append (used (map (λ (c) (lower cs c)) cs) 'set) (used (append '("P" "G" "X") cs) 'class)) s '(:steps (by congr)))))
			# U with the lemmas for the leaves of the SHAPE under N names, and the proof
			(define (walk u shape n)
				(cond
					((eq? shape 'same) (values u '(La1i mEqId)))
					((number? shape)
						(let ((c (sym name "Fact" shape)) (g (list-ref gs shape)))
							(values (lemma u c (str (premise n) " -> (" (lower cs g) " <-> " g ")")) `(mpbird (Lsyl ,c ,(eqs n)) (La1i ,(sym "g" shape))))))
					((symbol? shape)
						(let ((t (cdr (assq shape parts))) (c (sym name "Is" shape)))
							(if (= n 0) (values u '(La1i mEqId)) (values (lemma u c (str (premise n) " -> " t " = " (lower cs t))) `(Lsyl ,c ,(eqs n))))))
					((eq? (car shape) 'put)
						(let ((c (list-ref cs n)))
							(lets ((u p (walk u (cadr shape) (+ n 1)))) (values u `(!! xPut ,(string->symbol (lower cs c)) ,(sym "h" c) ,p)))))
					((eq? (car shape) 'dis) (lets ((u p (walk u (list-ref shape 3) n))) (values u (dis (cadr shape) (caddr shape) p))))
					(else (lets ((u p (walk u (cadr shape) n)) (u q (walk u (caddr shape) n))) (values u (list 'iand p q))))))
			(lets ((u p (walk u shape 0)))
				(add-theorem u name
					(append (list (append (if (member "blv_op" (words head)) '(P G X) '(G)) (map string->symbol cs) '(class))) (set-hyps cs) (zip (λ (g i) (list (sym "g" i) g)) gs (iota 0 1 (length gs))))
					head (named `(ax_mp tru ,p)))))
		(define (add-set u name cs text proof)
			(add-theorem u (sym name "Set") (append (if (null? cs) '() (list (append (map string->symbol cs) '(class)))) (set-hyps cs)) (str "xSet " text) proof))
		(define (put n x) (if (= n 0) x (list 'put (put (- n 1) x))))
		(define frt '(and F (and R T)))
		(define (up n) (str "(pAdd blv_up " n ")"))
		(define (get a t) (str "pr " a " " t " e. G"))
		(define word "(yb_bv u40)")
		# an op with the value T: the record is I N A B C D V, the set of F is of the parts S
		(define (add-value u name cs gs f fields t shape s)
			(let ((r (str "(blv_put " fields ")")))
				(add-set (add-op u name cs gs (str "blv_op P blv_up G X " f " " r " " t) (list (cons 'F f) (cons 'R r) (cons 'T t)) shape) name cs f (apply pS s))))
		(define (add-two u name f i n t j c)
			(add-value u name '("A" "B" "N") (list (get "A" "(yb_bv N)") (get "B" "(yb_bv N)")) (str "(" f " A B)") (str (up i) " " n " X A B mz mz") t
				`(dis 2 10 ,(put 3 `(and (and 0 1) (dis ,j 7 ,frt)))) (list (num 1) (num c) 'hA 'hB)))
		(define (add-one u name f i fields t j shape gs c)
			(add-value u name '("A" "M" "N") (cons (get "A" "(yb_bv M)") gs) (str "(" f " N A)") (str (up i) " " fields) t
				`(dis 6 10 ,(put 3 `(and 0 (dis ,j 4 ,shape)))) (list (num 1) (num c) 'hN 'hA)))
		(define sized '(and (and F 1) (and R T)))
		(define (add-call u name f i j c)
			(add-value u name '("A" "B" "C") (list (get "A" word) (get "B" word) (get "C" word)) (str "(" f " A B C)") (str (up i) " mz X A B C mz") word
				`(dis 7 10 ,(put 1 `(and 0 (dis 2 3 ,(put 2 `(and (and 1 2) (dis ,j 2 ,frt))))))) (list (num 4) (num c) 'hA 'hB 'hC)))
		(define (objects i x) `(dis 9 10 (and same (dis ,i 3 ,x))))
		(define (add-any u name cs gs f fields t shape s)
			(add-value u name (cons "A" cs) (cons (get "A" "yo_any") gs) f fields t (objects 2 (put 1 `(and 0 ,shape))) s))

		(define F (add-value F 'lctConst '("N" "K") '("yb_bits N K") "(yb_const N K)" (str (up "u1") " N X mz mz mz K") "(yb_bv N)"
			`(dis 0 10 ,(put 2 '(and (and F 0) (and R T)))) (list (num 0) (num 0) 'hN 'hK)))
		(define F (add-value F 'lctAddr '("B" "S" "K") '("pr B (pr S K) e. P") "(yb_addr B)" (str (up "u2") " mz X B mz mz mz") "(yb_code S)"
			`(dis 1 10 ,(put 3 '(and F (and 0 (and R T))))) (list (num 0) (num 1) 'hB)))
		(define F (add-two F 'lctAdd "yb_add" "(Tb1 u1)" "N" "(yb_bv N)" 0 0))
		(define F (add-two F 'lctSub "yb_sub" "u4" "N" "(yb_bv N)" 1 1))
		(define F (add-two F 'lctMul "yb_mul" "(Tb1 (Tb1 (Tb1 u2)))" "N" "(yb_bv N)" 2 8))
		(define F (add-two F 'lctEq "yb_eq" "(Tb1 u2)" "mz" "(yb_bv u1)" 3 2))
		(define F (add-two F 'lctLtu "yb_ltu" "(Tb0 (Tb1 u1))" "mz" "(yb_bv u1)" 4 3))
		(define F (add-two F 'lctDivu "yb_divu" "(Tb0 (Tb0 (Tb0 (Tb1 u1))))" "mz" "(yb_bv N)" 5 9))
		(define F (add-two F 'lctRemu "yb_remu" "(Tb1 (Tb0 (Tb0 (Tb1 u1))))" "mz" "(yb_bv N)" 6 10))
		(define F (add-one F 'lctZext "yb_zext" "(Tb1 (Tb1 u1))" "N X A mz mz mz" "(yb_bv N)" 0 sized '("blv_width N") 4))
		(define F (add-one F 'lctTrunc "yb_trunc" "u8" "N X A mz mz mz" "(yb_bv N)" 1 sized '("blv_width N") 5))
		(define F (add-one F 'lctShl "yb_shl" "(Tb1 u4)" "M X A mz mz N" "(yb_bv M)" 2 frt '() 6))
		(define F (add-one F 'lctLshr "yb_lshr" "(Tb0 (Tb1 u2))" "mz X A mz mz N" "(yb_bv M)" 3 frt '() 7))
		(define F (add-value F 'lctLoad '("A" "K") (list (get "A" word) "mem_raw_size K") "(mem_raw_load A K)" (str (up "(Tb1 (Tb0 (Tb1 u1)))") " K X A mz mz mz")
			"(yb_bv (pMul u8 K))" `(dis 7 10 ,(put 1 `(and 0 (dis 0 3 ,(put 1 sized))))) (list (num 2) (num 0) 'hA 'hK)))
		(define F (add-value F 'lctMmap '("A") (list (get "A" word)) "(linux_amd64_mmap A)" (str (up "(Tb0 (Tb1 u4))") " mz X A mz mz mz") word
			`(dis 7 10 ,(put 1 `(and 0 (dis 1 3 ,frt)))) (list (num 4) (num 2) 'hA)))
		(define F (add-call F 'lctGets "linux_amd64_read" "u10" 0 0))
		(define F (add-call F 'lctPuts "linux_amd64_write" "(Tb1 u8)" 1 1))
		(define F (add-any F 'lctCast '("S") '() "(yo_cast S A)" (str (up "(Tb0 (Tb0 (Tb1 u1)))") " mz X A mz mz mz") "(yb_code S)"
			`(dis 0 3 ,(put 1 frt)) (list (num 10) (num 1) 'hS 'hA)))
		(define F (add-any F 'lctSame '("B") (list (get "B" "yo_any")) "(yo_eq A B)" (str (up "(Tb1 u2)") " mz X A B mz mz") "(yb_bv u1)"
			`(dis 1 3 ,(put 1 `(and 1 ,frt))) (list (num 10) (num 3) 'hA 'hB)))
		(define F (add-any F 'lctSlot '("B") (list (get "B" word)) "(yo_readSlot A B)" "(Tb1 (Tb1 (Tb0 (Tb1 u4)))) mz X A B mz mz" "yo_any"
			`(dis 2 3 ,(put 1 `(and 1 (dis 0 2 ,frt)))) (list (num 10) (num 6) 'hA 'hB)))
		(define F (add-any F 'lctOctets '("B" "K") (list (get "B" word) "mem_raw_size K") "(yo_readOctets K A B)" "(Tb1 (Tb0 (Tb1 (Tb1 u4)))) K X A B mz mz"
			"(yb_bv (pMul u8 K))" `(dis 2 3 ,(put 1 `(and 1 (dis 1 2 ,(put 1 '(and (and F 2) (and R T))))))) (list (num 10) (num 8) 'hK 'hA 'hB)))
		(define (add-boxed u name cs g shape)
			(add-value u name cs (list g) "(yo_toAny A)" (str (up "(Tb1 (Tb1 u2))") " mz X A mz mz mz") "yo_any"
				(objects 0 (put 1 `(and F (and ,shape (and R T))))) (list (num 10) (num 0) 'hA)))
		(define F (add-boxed F 'lctToAny '("A") (get "A" "yo_any") '(dis 0 2 0)))
		(define F (add-boxed F 'lctCodeAny '("A" "S") (get "A" "(yb_code S)") `(dis 1 2 ,(put 1 0))))
		(define F (add-value F 'lctEmptyRef '() '() "yo_refEmpty" "(Tb0 (Tb1 (Tb0 (Tb1 u4)))) mz X mz mz mz mz" "yo_any" (objects 1 frt) (list (num 11) (num 0))))

		# -- The ops without a value
		(define (add-do u name cs gs f fields shape s)
			(let ((r (str "(blv_put " fields ")")))
				(add-set (add-op u name cs gs (str "blv_do blv_up G " f " " r) (list (cons 'F f) (cons 'R r)) shape) name cs f (apply pS s))))
		(define F (add-do F 'lctStore '("A" "B" "K") (list (get "A" word) "mem_raw_size K" (get "B" "(yb_bv (pMul u8 K))")) "(mem_raw_store A K B)"
			(str (up "(Tb0 (Tb1 (Tb1 u1)))") " K mz A B mz mz") `(dis 0 2 ,(put 1 `(and 0 (dis 0 2 ,(put 2 '(and (and F 1) (and 2 R)))))))
			(list (num 2) (num 1) 'hA 'hK 'hB)))
		(define (add-write u name cs gs f fields j shape s)
			(add-do u name (append '("A" "B" "C") cs) (ilist (get "A" "yo_any") (get "B" word) gs) f fields
				`(dis 1 2 (and same ,(put 3 `(and (and 0 1) (dis ,j 2 ,shape))))) s))
		(define F (add-write F 'lctSetSlot '() (list (get "C" "yo_any")) "(yo_writeSlot A B C)" "(Tb0 (Tb0 (Tb1 (Tb1 u4)))) mz mz A B C mz" 0 '(and F (and 2 R))
			(list (num 10) (num 7) 'hA 'hB 'hC)))
		(define F (add-write F 'lctSetOctets '("K") (list "mem_raw_size K" (get "C" "(yb_bv (pMul u8 K))")) "(yo_writeOctets K A B C)" "(Tb0 (Tb1 (Tb1 (Tb1 u4)))) K mz A B C mz"
			1 (put 1 '(and (and F 2) (and 3 R))) (list (num 10) (num 9) 'hK 'hA 'hB 'hC)))
	))
