# From `start` to `compile`, for any input: the compiler reads all of it, gets an arena of as many octets as `need` says, and is at `compile`, or it exits with code 2.
# `ys_front` has the states of these blocks, and `ys_compiles` those at `compile`: there `ys_given` holds if the input has the header of 1 of rank 0 that becomes an ELF
(define-library (backend baseline proof start-front)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-suc bkM-ne)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof regs-calls) not-below word-bits)
		(only (backend baseline proof formulas) add-decls decls-text arena-size)
		(only (backend baseline proof safe) theorem-of replaced raw-number)
		(only (backend baseline proof closed) class-of end-parts set-of-block set-proof list-proof member-proof list-terms)
		(rename (only (backend baseline proof states) theorem set-of all-of any-of) (theorem named))
		(prefix (only (backend baseline proof start-areas) F) backend/baseline/proof/start-areas:)
		(prefix (only (backend baseline proof regs-words) F) backend/baseline/proof/regs-words:)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (model yair raw compose) F) model/yair/raw/compose:)
		(prefix (only (backend baseline proof walk-start) F) backend/baseline/proof/walk-start:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-front"))
		(import-unit F backend/baseline/proof/start-areas:F)
		(import-unit F backend/baseline/proof/regs-words:F)
		(import-unit F backend/baseline/proof/members:F)
		(import-unit F model/yair/raw/compose:F)
		(import-unit F backend/baseline/proof/walk-start:F)
		(define str string-append)
		(define (n x) (str "(" (term->text (num x)) ")"))

		# --The size of the arena
		# 1 term for each part of `need`, where R is the records of 64 octets
		(define shares '((clears 512 320) (branches 16 32)))
		(define (share shift slack) (list 'yw_add '(u40) (list 'yw_shl '(u40) (num shift) '(yw_add (u40) R (u1))) (num slack)))
		(define arena-term (list 'yw_add '(u40) (list 'yw_add '(u40) (num arena-size) (share 4 32)) (share 9 320)))
		(define changes-term (share 12 816))
		(define code-term (share 11 13421))
		(define (of-input t) (let loop ((t t)) (cond ((eq? t 'R) (list 'yw_lshr '(u40) (num 6) 'N)) ((pair? t) (cons (car t) (map loop (cdr t)))) (else t))))
		(define (part name t) (list 'def name 'pub (def-text name '((N class)) 'class (term->text (of-input t))) #false))
		(define F
			(add-decls F
				(list (part 'ys_arena_part arena-term) (part 'ys_changes_part changes-term) (part 'ys_code_part code-term)
					(list 'def 'ys_room 'pub (def-text 'ys_room '((N class)) 'class "yw_add u40 (yw_add u40 (ys_arena_part N) (ys_changes_part N)) (ys_code_part N)") #false))))
		(theorem F ys_shl_exact ((K C G class) (k #"pNat K") (e #"pow2 K = C") (c #"pNat C")) #"yb_bits u40 G ∧ paLT (pMul G C) u10000000000000000 → yw_shl u40 K G = pMul G C"
			(proof
				(a #"yb_bits u40 G ∧ pNat K → yb_bits u40 (yw_shl u40 K G) ∧ yv_shl u40 K G (yw_shl u40 K G)" yw_shl_is)
				(d #"pow2 K = C → (paRem (pMul G (pow2 K)) (pow2 u40) (yw_shl u40 K G) ↔ paRem (pMul G C) (pow2 u40) (yw_shl u40 K G))" (by congr))
				(m #"pNat G → pNat C → pNat (pMul G C)" pMulNat)
				(r #"(pNat (pMul G C) ∧ paLT (pMul G C) u10000000000000000) ∧ (pNat (yw_shl u40 K G) ∧ paRem (pMul G C) (pow2 u40) (yw_shl u40 K G)) → yw_shl u40 K G = pMul G C" rl_rem_small)
				(by taut k a e c d m r (yb_bits u40 G) (yb_bits u40 (yw_shl u40 K G)) (yv_shl u40 K G (yw_shl u40 K G)))))
		# each term over R as C R + K, by 1 step for each of its parts
		(define (line c k) (str "(pAdd (pMul R " (n c) ") " (n k) ")"))
		(define few "pNat R ∧ ¬ paLT u4000000 R")
		(define (value t) # (STEPS C K NAME): NAME is the step that says what T is, and NAMEb that it is a word
			(define (number t) (cond ((not (null? (cdr t))) (+ (* 2 (number (cadr t))) (if (eq? (car t) 'Tb1) 1 0))) ((eq? (car t) 'mz) 0) (else (string->number (list->string (cdr (string->list (symbol->string (car t))))) 16))))
			(define (below c) (if (= c 0) '(by lia) (list 'by 'lia ':cert (list (list 0 c)))))
			# the bounds go first: the certificates of `lia` count the equalities known before the other facts
			(define (in-order steps)
				(define (front? s) (memv (car (reverse (string->list (symbol->string (car s))))) '(#\l #\s)))
				(append (filter front? steps) (filter (λ (s) (not (front? s))) steps)))
			(let loop ((t t) (i 0) (done (λ (steps c k name i) (list (in-order (reverse steps)) c k name))) (steps '()))
				(define (finish steps i c k proofs result)
					(define name (str "v" (number->string i)))
					(define (at s) (string->symbol (str name s)))
					(done
						(ilist
							(list (at "b") (str few " → yb_bits u40 " (line c k)) (list 'Lsyl 'rl_word (list 'iand (at "n") (at "l"))))
							(list (at "l") (str few " → paLT " (line c k) " u10000000000000000") (below c))
							(list (at "n") (str few " → pNat " (line c k)) (list 'Lsyl (at "m") 'anl))
							(list (at "m") (str "pNat R → pNat " (line c k)) '(by lia))
							(append (proofs at) steps))
						c k name (+ i 1)))
				(define (sym a b) (string->symbol (str a b)))
				(cond
					((eq? t 'R) (finish steps i 1 0 (λ (at) (list (list (at "") (str few " → R = " (line 1 0)) (list 'Lsyl (at "e") 'anl)) (list (at "e") (str "pNat R → R = " (line 1 0)) '(by lia)))) #false))
					((eq? (car t) 'yw_add)
						(loop (caddr t) i
							(λ (steps c k a i)
								(loop (cadddr t) i
									(λ (steps c2 k2 b i)
										(define sum (str "pAdd " (line c k) " " (line c2 k2)))
										(define to (line (+ c c2) (+ k k2)))
										(finish steps i (+ c c2) (+ k k2)
											(λ (at)
												(list
													(list (at "") (str few " → " (term->text t) " = " to) (list 'mEqTrd (list 'yx_add_at (sym a "") (sym b "")) (list 'mEqTrd (list 'Lsyl 'rl_add_exact (list 'iand (list 'iand (sym a "b") (sym b "b")) (at "s"))) (list 'Lsyl (at "e") 'anl))))
													(list (at "s") (str few " → paLT (" sum ") u10000000000000000") (below (+ c c2)))
													(list (at "e") (str "pNat R → " sum " = " to) '(by lia))))
											#false))
									steps))
							steps))
					((eq? (car t) 'yw_shl)
						(let ((s (number (caddr t))))
							(loop (cadddr t) i
								(λ (steps c k a i)
									(define p (expt 2 s))
									(define times (str "pMul " (line c k) " " (n p)))
									(define to (line (* c p) (* k p)))
									(finish steps i (* c p) (* k p)
										(λ (at)
											(list
												(list (at "") (str few " → " (term->text t) " = " to)
													(list 'mEqTrd (list 'yx_shl_at (sym a "")) (list 'mEqTrd (list 'Lsyl (list 'ys_shl_exact (bkM-nat s) (pow2-num s) (bkM-nat p)) (list 'iand (sym a "b") (at "s"))) (list 'Lsyl (at "e") 'anl))))
												(list (at "s") (str few " → paLT (" times ") u10000000000000000") (below (* c p)))
												(list (at "e") (str "pNat R → " times " = " to) '(by lia))))
										#false))
								steps)))
					(else # a number
						(let ((k (number t)))
							(finish steps i 0 k (λ (at) (list (list (at "") (str few " → " (term->text t) " = " (line 0 k)) (list 'Lsyl (at "e") 'anl)) (list (at "e") (str "pNat R → " (term->text t) " = " (line 0 k)) '(by lia)))) #false))))))
		(define room-term (list 'yw_add '(u40) (list 'yw_add '(u40) arena-term changes-term) code-term))
		(define room-value (value room-term))
		(define F
			(add-decls F
				(list
					(named 'ys_room_of 'local '((R class)) (str few " → " (term->text room-term) " = " (line (cadr room-value) (caddr room-value)) " ∧ yb_bits u40 " (line (cadr room-value) (caddr room-value)))
						(cons ':steps (append (car room-value) (list (list 'iand (string->symbol (cadddr room-value)) (string->symbol (str (cadddr room-value) "b")))))))
					(named 'ys_room_fits 'local '((N class)) "yb_bits u40 N ∧ ¬ paLT u100000000 N → (pNat (ys_need N) ∧ ys_room N = ys_need N) ∧ ¬ paLT (ys_need N) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))))))))))))))"
						(let* ((six (list (bkM-nat 6) (pow2-num 6) (bkM-lt 0 64))) (R (str "(yw_lshr u40 " (n 6) " N)")) (c (cadr room-value)) (k (caddr room-value)) (to (str "(pAdd (pMul " R " " (n c) ") " (n k) ")")))
							(list ':steps
								(list 'b (str "yb_bits u40 N → yb_bits u40 " R) (append (cons 'yx_lshr_bits six) '(Lid)))
								(list 'nr (str "yb_bits u40 N → pNat " R) '(yl_word_nat b))
								(list 'lo (str "yb_bits u40 N → ¬ paLT N (pMul " R " u40)") (append (cons 'yx_lshr_low six) '(Lid)))
								'(nn "yb_bits u40 N → pNat N" (yl_word_nat Lid))
								(list 'l (str "((pNat N ∧ pNat " R ") ∧ paLT u4000000 " R ") ∧ ¬ paLT N (pMul " R " u40) → paLT u100000000 N") '(by lia :cert ((0 64) (1 1))))
								(list 'f (str "pNat " R " ∧ ¬ paLT u4000000 " R " → ys_room N = " to " ∧ yb_bits u40 " to) 'ys_room_of)
								(list 'g (str "ys_need N = " to) 'mEqId)
								(list 'h (str "ys_room N = " to " → ys_room N = ys_need N") 'Lid)
								(list 'p (str "pNat " R " → pNat " to) '(by lia))
								(list 'p1 (str "pNat " R " → pNat (ys_need N)") 'p)
								(list 'o (str "pNat " R " → ¬ paLT " to " " (n arena-size)) '(by lia))
								(list 'o1 (str "pNat " R " → ¬ paLT (ys_need N) " (n arena-size)) 'o)
								'(by taut b nr lo nn l f h p1 o1)))))))

		# --What holds of the input
		(def F ys_holds ((B M In N H class)) wff
			#"(yi_memory M ∧ ya_area M In u100000000) ∧ ((¬ paLT u800000000000 (pAdd In u100000000) ∧ ¬ paLT u100000000 N) ∧ ys_reads B N (bytes_slice M In N) H)")
		# behind the last `read`, which gave nothing
		(def F ys_input ((B M In N H class) (dummy h e set)) wff #"∃ h ∃ e (H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds B M In N h)")
		# at least a header, of rank 0 and for an ELF
		(def F ys_headed ((M In N class)) wff #"¬ paLT N u40 ∧ (yw_get M (pAdd In u10) = mz ∧ yw_get M (pAdd In (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = mz)")
		(define F (congr-lemmas F '((ys_reads 4 #true) (ys_holds 5 #true) (ys_input 5 #true) (ys_headed 3 #true) (ys_given 5 #true))))
		(define words (str "((yb_bits u40 In ∧ yb_bits u40 N) ∧ ¬ paLT u100000000 N)"))
		(theorem F ys_bits_most () #"yb_bits u40 u100000000" (word-bits (expt 2 32)))
		(theorem F ys_word_in ((In class)) #"pNat In ∧ ¬ paLT u800000000000 (pAdd In u100000000) → yb_bits u40 In"
			(proof
				(l #"pNat In ∧ ¬ paLT u800000000000 (pAdd In u100000000) → ¬ paLT u800000000000 In" (by lia :cert ((0 1))))
				(ys_small anl l)))
		(theorem F ys_holds_word ((B M In N H class)) #"ys_holds B M In N H → pNat In ∧ yb_bits u40 In"
			(proof
				(s #"ya_area M In u100000000 → (pNat In ∧ pNat u100000000) ∧ paLT (pAdd In u100000000) word_mod64" ya_area_size)
				(w #"pNat In ∧ ¬ paLT u800000000000 (pAdd In u100000000) → yb_bits u40 In" ys_word_in)
				(by taut s w (ys_holds B M In N H))))
		(theorem F ys_left ((N class) (bound k set)) #"yb_bits u40 N ∧ ¬ paLT u100000000 N → yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000"
			`(:steps
				(w #"yb_bits u40 N → pNat N" (yl_word_nat Lid))
				(m #"yb_bits u40 u100000000" ys_bits_most)
				(m1 #"pNat u100000000" ,(bkM-nat (expt 2 32)))
				(b #"(pNat u100000000 ∧ pNat N) ∧ ¬ paLT u100000000 N → ∃ k (finiteNat k ∧ pAdd N k = u100000000)" (!! ya_behind k))
				(nk #"finiteNat k → pNat k" indNatCv)
				(l #"(pNat k ∧ pNat N) ∧ pAdd N k = u100000000 → paLT k u10000000000000000" (by lia :cert ((0 1))))
				(t #"pNat k ∧ paLT k u10000000000000000 → yb_bits u40 k" rl_word)
				(c #"pNat k ∧ pNat N → pAdd k N = pAdd N k" (by lia))
				(c1 #"(pNat k ∧ pNat N) ∧ pAdd N k = u100000000 → pAdd k N = u100000000" (mEqTrd (Lsyl c anl) anr))
				(s #"(yb_bits u40 u100000000 ∧ yb_bits u40 N) ∧ (yb_bits u40 k ∧ pAdd k N = u100000000) → yw_sub u40 u100000000 N = k" yw_sub_known)
				(e #"yw_sub u40 u100000000 N = k → (yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000 ↔ yb_bits u40 k ∧ pAdd N k = u100000000)" (by congr))
				(k0 #"finiteNat k ∧ pAdd N k = u100000000 → yb_bits u40 N → yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000" (by taut w m nk l t c1 s e))
				(k1 #"(∃ k (finiteNat k ∧ pAdd N k = u100000000)) → yb_bits u40 N → yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000" (!! eex k k0))
				(by taut w m1 b k1)))
		(theorem F ys_place ((In N class)) #"((yb_bits u40 In ∧ yb_bits u40 N) ∧ ¬ paLT u100000000 N) ∧ ¬ paLT u800000000000 (pAdd In u100000000) → yw_add u40 In N = pAdd In N"
			(proof
				(a #"yb_bits u40 In → pNat In" (yl_word_nat Lid)) (b #"yb_bits u40 N → pNat N" (yl_word_nat Lid))
				(l #"((pNat In ∧ pNat N) ∧ ¬ paLT u100000000 N) ∧ ¬ paLT u800000000000 (pAdd In u100000000) → paLT (pAdd In N) u10000000000000000" (by lia :cert ((0 1) (1 1))))
				(e #"(yb_bits u40 In ∧ yb_bits u40 N) ∧ paLT (pAdd In N) u10000000000000000 → yw_add u40 In N = pAdd In N" rl_add_exact)
				(by taut a b l e)))

		# --From `start` to the loop
		(theorem F ys_none_read ((M I class)) #"ya_area M I mz ∧ yi_memory M → bytes_slice M I mz = bytes_empty"
			(proof
				(o #"yi_memory M → ya_area M I mz → bytes_seq (bytes_slice M I mz) mz" ya_area_octets)
				(e #"bytes_seq (bytes_slice M I mz) mz → bytes_slice (bytes_slice M I mz) mz mz = bytes_empty" bytes_endSlice)
				(s #"((pNat I ∧ pNat mz) ∧ (pNat mz ∧ pNat mz)) ∧ ¬ paLT mz (pAdd mz mz) → bytes_slice (bytes_slice M I mz) mz mz = bytes_slice M (pAdd I mz) mz" obl_sliceSlice)
				(z #"pNat mz ∧ ¬ paLT mz (pAdd mz mz)" (by lia))
				(i #"pNat I → pAdd I mz = I" (by lia))
				(c #"pAdd I mz = I → bytes_slice M (pAdd I mz) mz = bytes_slice M I mz" (by congr))
				(n #"ya_area M I mz → (pNat I ∧ pNat mz) ∧ paLT (pAdd I mz) word_mod64" ya_area_size)
				(ni #"ya_area M I mz ∧ yi_memory M → pNat I" (by taut n))
				(x0 #"ya_area M I mz ∧ yi_memory M → bytes_slice (bytes_slice M I mz) mz mz = bytes_slice M (pAdd I mz) mz" (by taut ni s z))
				(x #"ya_area M I mz ∧ yi_memory M → bytes_slice (bytes_slice M I mz) mz mz = bytes_slice M I mz" (mEqTrd x0 (Lsyl c (Lsyl i ni))))
				(mEqTrd (opsSym x) (by taut o e))))
		(theorem F ys_begin ((B M m i class) (bound x a b j y x1 x2 c d set)) #"yi_memory m ∧ yw_fresh M u100000000 m i → yb_bits u40 mz ∧ (yb_bits u40 i ∧ ys_holds B m i mz B)"
			`(:steps
				(k #"pNat u100000000" ,(bkM-nat (expt 2 32)))
				(z #"yb_bits u40 mz" ,(word-bits 0))
				(z0 #"¬ paLT u100000000 mz" ,(not-below (expt 2 32) 0))
				(f #"pNat u100000000 ∧ yw_fresh M u100000000 m i → ya_area m i u100000000" (!! ys_fresh_area x a b j))
				(f1 #"yi_memory m ∧ yw_fresh M u100000000 m i → ya_area m i u100000000" (by taut f k))
				(s #"ya_area m i u100000000 → (pNat i ∧ pNat u100000000) ∧ paLT (pAdd i u100000000) word_mod64" ya_area_size)
				(ni #"yi_memory m ∧ yw_fresh M u100000000 m i → pNat i" (by taut f1 s))
				(l #"pNat i → ¬ paLT i i ∧ ¬ paLT (pAdd i u100000000) (pAdd i mz)" (by lia))
				(a0 #"yi_memory m ∧ yw_fresh M u100000000 m i → ya_area m i mz" (!! ys_area_part x1 x2 f1 ni (La1i pZeroNat) (Lsyl (Lsyl anl l) ni) (Lsyl (Lsyl anr l) ni)))
				(e #"ya_area m i mz ∧ yi_memory m → bytes_slice m i mz = bytes_empty" ys_none_read)
				(r #"ys_reads B mz bytes_empty B" (!! ys_reads_none x y c d))
				(c1 #"bytes_slice m i mz = bytes_empty → (ys_reads B mz (bytes_slice m i mz) B ↔ ys_reads B mz bytes_empty B)" (by congr))
				(w #"pNat i ∧ ¬ paLT u800000000000 (pAdd i u100000000) → yb_bits u40 i" ys_word_in)
				(by taut z z0 f1 ni a0 e r c1 w (yw_fresh M u100000000 m i) (ys_holds B m i mz B))))

		# --The loop
		(define reading #"(((yb_bits u40 n ∧ yb_bits u40 In) ∧ ys_holds B M In n h) ∧ paLT n u100000000) ∧ (yi_memory m ∧ yw_got M (yw_add u40 In n) (yw_sub u40 u100000000 n) m j e)")
		(theorem F ys_lt_le ((N class)) #"pNat N ∧ paLT N u100000000 → ¬ paLT u100000000 N" (proof (by lia :cert ((0 1)))))
		(define F
			(add-decls F
				(list
					# what the call of `read` needs, and its arguments as sums
					(named 'ys_buffer 'local '((B M In N H class) (bound k x1 x2 set))
						"((yb_bits u40 N ∧ yb_bits u40 In) ∧ ys_holds B M In N H) ∧ paLT N u100000000 → (ya_area M (yw_add u40 In N) (yw_sub u40 u100000000 N) ∧ yw_add u40 In N = pAdd In N) ∧ (yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000)"
						'(:steps
							(nn "yb_bits u40 N → pNat N" (yl_word_nat Lid)) (ni "yb_bits u40 In → pNat In" (yl_word_nat Lid)) (nk "yb_bits u40 (yw_sub u40 u100000000 N) → pNat (yw_sub u40 u100000000 N)" (yl_word_nat Lid))
							(t "pNat N ∧ paLT N u100000000 → ¬ paLT u100000000 N" ys_lt_le)
							(s "yb_bits u40 N ∧ ¬ paLT u100000000 N → yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000" (!! ys_left k))
							(p "((yb_bits u40 In ∧ yb_bits u40 N) ∧ ¬ paLT u100000000 N) ∧ ¬ paLT u800000000000 (pAdd In u100000000) → yw_add u40 In N = pAdd In N" ys_place)
							(l "((pNat In ∧ pNat N) ∧ pNat (yw_sub u40 u100000000 N)) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000 → (pNat (pAdd In N) ∧ ¬ paLT (pAdd In N) In) ∧ ¬ paLT (pAdd In u100000000) (pAdd (pAdd In N) (yw_sub u40 u100000000 N))" (by lia :cert (#false ((0 1)))))
							(o "((yb_bits u40 N ∧ yb_bits u40 In) ∧ ys_holds B M In N H) ∧ paLT N u100000000 → ((ya_area M In u100000000 ∧ pNat (yw_sub u40 u100000000 N)) ∧ ((pNat (pAdd In N) ∧ ¬ paLT (pAdd In N) In) ∧ ¬ paLT (pAdd In u100000000) (pAdd (pAdd In N) (yw_sub u40 u100000000 N)))) ∧ (yw_add u40 In N = pAdd In N ∧ (yb_bits u40 (yw_sub u40 u100000000 N) ∧ pAdd N (yw_sub u40 u100000000 N) = u100000000))"
								(by taut nn ni nk t s p l (ys_holds B M In N H)))
							(a "((yb_bits u40 N ∧ yb_bits u40 In) ∧ ys_holds B M In N H) ∧ paLT N u100000000 → ya_area M (pAdd In N) (yw_sub u40 u100000000 N)"
								(!! ys_area_part x1 x2 (Lsyl (Lsyl anl (Lsyl anl anl)) o) (Lsyl (Lsyl anl (Lsyl anl (Lsyl anr anl))) o) (Lsyl (Lsyl anr (Lsyl anl anl)) o) (Lsyl (Lsyl anr (Lsyl anl (Lsyl anr anl))) o) (Lsyl (Lsyl anr (Lsyl anr anl)) o)))
							(c "yw_add u40 In N = pAdd In N → (ya_area M (yw_add u40 In N) (yw_sub u40 u100000000 N) ↔ ya_area M (pAdd In N) (yw_sub u40 u100000000 N))" (by congr))
							(by taut o a c)))
					# what stays, for each result
					(named 'ys_got_keeps 'local '((M P K N I E J class) (bound z set)) "((pNat P ∧ pNat K) ∧ (pNat J ∧ ya_area M J u100000000)) ∧ yw_got M P K N I E → ya_area N J u100000000"
						'(:steps
							(g "yw_got M P K N I E → ∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M P z K)" Lid)
							(s "bytes_seq z K ∧ pNat P → ya_same_but M (seq_write M P z K) (ym_window P K)" ya_write_same)
							(a "ya_same_but M (seq_write M P z K) (ym_window P K) ∧ ya_area M J u100000000 → ya_area (seq_write M P z K) J u100000000" (ya_area_same anl anr))
							(c "N = seq_write M P z K → (ya_area N J u100000000 ↔ ya_area (seq_write M P z K) J u100000000)" (by congr))
							(k "(bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M P z K → (pNat P ∧ pNat K) ∧ (pNat J ∧ ya_area M J u100000000) → ya_area N J u100000000" (by taut s a c))
							(k1 "(∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M P z K)) → (pNat P ∧ pNat K) ∧ (pNat J ∧ ya_area M J u100000000) → ya_area N J u100000000" (!! eex z k))
							(by taut g k1)))
					# the octets in front of those that were read, and how many these are
					(named 'ys_got_front 'local '((M S J K N I E class) (bound z set))
						"((pNat S ∧ pNat J) ∧ pNat K) ∧ yw_got M (pAdd S J) K N I E → bytes_slice N S J = bytes_slice M S J ∧ (¬ linux_amd64_error I → pNat I ∧ ¬ paLT K I)"
						'(:steps
							(g "yw_got M (pAdd S J) K N I E → ∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M (pAdd S J) z K)" Lid)
							(y "yi_got K z I E ↔ (linux_amd64_count K I ∧ E = bytes_slice z mz I) ∨ (linux_amd64_error I ∧ E = bytes_empty)" Lbiid)
							(c0 "linux_amd64_count K I ↔ pNat I ∧ ¬ paLT K I" Lbiid)
							(o "((pNat (pAdd S J) ∧ pNat K) ∧ (pNat S ∧ pNat J)) ∧ (¬ paLT S (pAdd (pAdd S J) K) ∨ ¬ paLT (pAdd S J) (pAdd S J)) → bytes_slice (seq_write M (pAdd S J) z K) S J = bytes_slice M S J" yf_other)
							(l "pNat S ∧ pNat J → pNat (pAdd S J) ∧ ¬ paLT (pAdd S J) (pAdd S J)" (by lia))
							(c "N = seq_write M (pAdd S J) z K → bytes_slice N S J = bytes_slice (seq_write M (pAdd S J) z K) S J" (by congr))
							(t "bytes_slice N S J = bytes_slice (seq_write M (pAdd S J) z K) S J ∧ bytes_slice (seq_write M (pAdd S J) z K) S J = bytes_slice M S J → bytes_slice N S J = bytes_slice M S J" (mEqTrd anl anr))
							(k "(bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M (pAdd S J) z K → (pNat S ∧ pNat J) ∧ pNat K → bytes_slice N S J = bytes_slice M S J ∧ (¬ linux_amd64_error I → pNat I ∧ ¬ paLT K I)" (by taut y c0 o l c t))
							(k1 "(∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M (pAdd S J) z K)) → (pNat S ∧ pNat J) ∧ pNat K → bytes_slice N S J = bytes_slice M S J ∧ (¬ linux_amd64_error I → pNat I ∧ ¬ paLT K I)" (!! eex z k))
							(by taut g k1)))
					# `ys_reads_got` where K is a term
					(named 'ys_got_more 'local '((B M S N K class) (n h j e set) (bound k d z a b v n1 d1 h1 k1 j1 e1 set))
						"(((pNat S ∧ pNat n) ∧ pNat K) ∧ (pAdd n K = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ bytes_seq (bytes_slice M S n) n) ∧ yw_got M (pAdd S n) K N j e) → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz K j e) h)"
						'(:steps
							(g "(((pNat S ∧ pNat n) ∧ pNat k) ∧ (pAdd n k = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ bytes_seq (bytes_slice M S n) n) ∧ yw_got M (pAdd S n) k N j e) → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h)"
								(!! ys_reads_got d z a b v n1 d1 h1 k1 j1 e1))
							(c1 "k = K → (pAdd n k = u100000000 ↔ pAdd n K = u100000000)" (by congr)) (c2 "k = K → (pNat k ↔ pNat K)" (by congr))
							(c3 "k = K → (yw_got M (pAdd S n) k N j e ↔ yw_got M (pAdd S n) K N j e)" (by congr))
							(c4 "k = K → (ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz k j e) h) ↔ ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz K j e) h))" (by congr))
							(x "((((pNat S ∧ pNat n) ∧ pNat K) ∧ (pAdd n K = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M S n) h ∧ bytes_seq (bytes_slice M S n) n) ∧ yw_got M (pAdd S n) K N j e)) ∧ (finiteNat k ∧ k = K) → ys_reads B (pAdd n j) (bytes_slice N S (pAdd n j)) (pr (linux_amd64_readEvent mz K j e) h)"
								(by taut g c1 c2 c3 c4))
							(!! opsUseNat k (Lsyl (Lsyl anr anl) anl) x)))
					# all of it, by parts
					(named 'ys_read_facts 'local '((B M In m class) (n h j e set) (bound k x1 x2 z set))
						(str reading " → ((((pNat In ∧ pNat n) ∧ pNat (yw_sub u40 u100000000 n)) ∧ pAdd n (yw_sub u40 u100000000 n) = u100000000) ∧ (yb_bits u40 j ∧ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e)) ∧ ((ya_area m In u100000000 ∧ bytes_seq (bytes_slice M In n) n) ∧ (bytes_slice m In n = bytes_slice M In n ∧ (¬ linux_amd64_error j → pNat j ∧ ¬ paLT (yw_sub u40 u100000000 n) j)))")
						(list ':steps
							'(b "((yb_bits u40 n ∧ yb_bits u40 In) ∧ ys_holds B M In n h) ∧ paLT n u100000000 → (ya_area M (yw_add u40 In n) (yw_sub u40 u100000000 n) ∧ yw_add u40 In n = pAdd In n) ∧ (yb_bits u40 (yw_sub u40 u100000000 n) ∧ pAdd n (yw_sub u40 u100000000 n) = u100000000)" (!! ys_buffer k x1 x2))
							'(nn "yb_bits u40 n → pNat n" (yl_word_nat Lid)) '(ni "yb_bits u40 In → pNat In" (yl_word_nat Lid)) '(nk "yb_bits u40 (yw_sub u40 u100000000 n) → pNat (yw_sub u40 u100000000 n)" (yl_word_nat Lid))
							'(c "yw_add u40 In n = pAdd In n → (yw_got M (yw_add u40 In n) (yw_sub u40 u100000000 n) m j e ↔ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e)" (by congr))
							(list 'q (str reading " → (((pNat In ∧ pNat n) ∧ yb_bits u40 (yw_sub u40 u100000000 n)) ∧ (pNat (yw_sub u40 u100000000 n) ∧ pAdd n (yw_sub u40 u100000000 n) = u100000000)) ∧ ((yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e ∧ ¬ paLT u100000000 n) ∧ (yi_memory M ∧ ya_area M In u100000000))")
								'(by taut b nn ni nk c (ys_holds B M In n h)))
							(list 'bj (str reading " → yb_bits u40 j") '(yz_got_bits (Lsyl (Lsyl anr (Lsyl anl anl)) q) (Lsyl (Lsyl anl (Lsyl anl anr)) q)))
							'(ns "pNat In ∧ pNat n → pNat (pAdd In n)" (by lia))
							'(a "((pNat (pAdd In n) ∧ pNat (yw_sub u40 u100000000 n)) ∧ (pNat In ∧ ya_area M In u100000000)) ∧ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e → ya_area m In u100000000" (!! ys_got_keeps z))
							'(f "((pNat In ∧ pNat n) ∧ pNat (yw_sub u40 u100000000 n)) ∧ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e → bytes_slice m In n = bytes_slice M In n ∧ (¬ linux_amd64_error j → pNat j ∧ ¬ paLT (yw_sub u40 u100000000 n) j)" (!! ys_got_front z))
							'(l "(pNat In ∧ pNat n) ∧ ¬ paLT u100000000 n → ¬ paLT In In ∧ ¬ paLT (pAdd In u100000000) (pAdd In n)" (by lia :cert (() ((0 1)))))
							(list 'l1 (str reading " → ¬ paLT In In ∧ ¬ paLT (pAdd In u100000000) (pAdd In n)") '(by taut q l))
							(list 'p (str reading " → ya_area M In n") '(!! ys_area_part x1 x2 (Lsyl (Lsyl anr (Lsyl anr anr)) q) (Lsyl (Lsyl anl (Lsyl anl (Lsyl anl anl))) q) (Lsyl (Lsyl anr (Lsyl anl (Lsyl anl anl))) q) (Lsyl anl l1) (Lsyl anr l1)))
							'(o "yi_memory M → ya_area M In n → bytes_seq (bytes_slice M In n) n" ya_area_octets)
							'(by taut q bj ns a f p o)))
					(named 'ys_read_more 'local '((B M In m class) (n h j e set) (bound k x1 x2 z a b v n1 d1 h1 k1 j1 e1 set))
						(str "(" reading " ∧ paLT j u8000000000000000) ∧ ¬ j = mz → yb_bits u40 (pAdd n j) ∧ (yb_bits u40 In ∧ ys_holds B m In (pAdd n j) (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h))")
						(list ':steps
							(list 'f (str reading " → ((((pNat In ∧ pNat n) ∧ pNat (yw_sub u40 u100000000 n)) ∧ pAdd n (yw_sub u40 u100000000 n) = u100000000) ∧ (yb_bits u40 j ∧ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e)) ∧ ((ya_area m In u100000000 ∧ bytes_seq (bytes_slice M In n) n) ∧ (bytes_slice m In n = bytes_slice M In n ∧ (¬ linux_amd64_error j → pNat j ∧ ¬ paLT (yw_sub u40 u100000000 n) j)))")
								'(!! ys_read_facts k x1 x2 z))
							'(e0 "paLT j u8000000000000000 → ¬ linux_amd64_error j" (!! ys_no_error a))
							'(l "(((pNat n ∧ pNat (yw_sub u40 u100000000 n)) ∧ pNat j) ∧ pAdd n (yw_sub u40 u100000000 n) = u100000000) ∧ ¬ paLT (yw_sub u40 u100000000 n) j → ¬ paLT u100000000 (pAdd n j)" (by lia :cert ((0 1) (1 1))))
							'(w "(pNat n ∧ pNat j) ∧ ¬ paLT u100000000 (pAdd n j) → paLT (pAdd n j) u10000000000000000" (by lia :cert ((0 1))))
							'(w1 "pNat (pAdd n j) ∧ paLT (pAdd n j) u10000000000000000 → yb_bits u40 (pAdd n j)" rl_word)
							'(n0 "pNat n → pNat j → pNat (pAdd n j)" pAddNat)
							'(g "(((pNat In ∧ pNat n) ∧ pNat (yw_sub u40 u100000000 n)) ∧ (pAdd n (yw_sub u40 u100000000 n) = u100000000 ∧ (¬ j = mz ∧ ¬ linux_amd64_error j))) ∧ ((ys_reads B n (bytes_slice M In n) h ∧ bytes_seq (bytes_slice M In n) n) ∧ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e) → ys_reads B (pAdd n j) (bytes_slice m In (pAdd n j)) (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h)"
								(!! ys_got_more k x1 z a b v n1 d1 h1 k1 j1 e1))
							'(by taut f e0 l w w1 n0 g (ys_holds B M In n h) (ys_holds B m In (pAdd n j) (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h)))))
					(named 'ys_read_last 'local '((B M In m class) (n h j e set) (bound k x1 x2 z set))
						(str "(" reading " ∧ paLT j u8000000000000000) ∧ j = mz → yb_bits u40 In ∧ (yb_bits u40 n ∧ ys_input B m In n (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h))")
						(list ':steps
							(list 'f (str reading " → ((((pNat In ∧ pNat n) ∧ pNat (yw_sub u40 u100000000 n)) ∧ pAdd n (yw_sub u40 u100000000 n) = u100000000) ∧ (yb_bits u40 j ∧ yw_got M (pAdd In n) (yw_sub u40 u100000000 n) m j e)) ∧ ((ya_area m In u100000000 ∧ bytes_seq (bytes_slice M In n) n) ∧ (bytes_slice m In n = bytes_slice M In n ∧ (¬ linux_amd64_error j → pNat j ∧ ¬ paLT (yw_sub u40 u100000000 n) j)))")
								'(!! ys_read_facts k x1 x2 z))
							'(c "bytes_slice m In n = bytes_slice M In n → (ys_reads B n (bytes_slice m In n) h ↔ ys_reads B n (bytes_slice M In n) h)" (by congr))
							'(v "j = mz → pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) mz e) h" (by congr))
							(list 'g (str "(" reading " ∧ paLT j u8000000000000000) ∧ j = mz → pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) mz e) h ∧ ys_holds B m In n h")
								'(by taut f c v (ys_holds B M In n h) (ys_holds B m In n h)))
							(list 'x (str "(" reading " ∧ paLT j u8000000000000000) ∧ j = mz → ys_input B m In n (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 n) j e) h)") '(by exi g h e))
							'(by taut x))))))

		# --From the input to `compile`
		(theorem F ys_not_below ((N class)) #"pNat N → ¬ paLT N N" (proof (by lia)))
		(define kept-by-fresh "(yi_memory M ∧ yi_memory m) ∧ ((pNat K ∧ yb_bits u40 N) ∧ yw_fresh M K m I)")
		(define F
			(add-decls F
				(list
					(named 'ys_holds_fresh 'local '((B M m K N I In H class) (bound a i x1 x2 set))
						(str "(" kept-by-fresh ") ∧ ys_holds B M In N H → ys_holds B m In N H ∧ (ya_area m In N ∧ ya_out (ym_window I K) In N)")
						(list ':steps
							'(nn "yb_bits u40 N → pNat N" (yl_word_nat Lid))
							'(s "ya_area M In u100000000 → (pNat In ∧ pNat u100000000) ∧ paLT (pAdd In u100000000) word_mod64" ya_area_size)
							'(l "(pNat In ∧ pNat N) ∧ ¬ paLT u100000000 N → ¬ paLT In In ∧ ¬ paLT (pAdd In u100000000) (pAdd In N)" (by lia :cert (() ((0 1)))))
							(list 'q (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → ((ya_area M In u100000000 ∧ pNat In) ∧ pNat N) ∧ (¬ paLT In In ∧ ¬ paLT (pAdd In u100000000) (pAdd In N))") '(by taut nn s l (ys_holds B M In N H)))
							(list 'p (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → ya_area M In N") '(!! ys_area_part x1 x2 (Lsyl (Lsyl anl (Lsyl anl anl)) q) (Lsyl (Lsyl anr (Lsyl anl anl)) q) (Lsyl (Lsyl anr anl) q) (Lsyl (Lsyl anl anr) q) (Lsyl (Lsyl anr anr) q)))
							'(d "pNat K ∧ yw_fresh M K m I → ya_same_but M m (ym_window I K)" ys_fresh_same)
							'(o "(yi_memory M ∧ ya_area M In N) ∧ yw_fresh M K m I → ya_out (ym_window I K) In N" (!! ys_fresh_out a i))
							'(e "(ya_same_but M m (ym_window I K) ∧ ya_out (ym_window I K) In N) ∧ pNat In → bytes_slice m In N = bytes_slice M In N" ya_slice_same)
							'(c "bytes_slice m In N = bytes_slice M In N → (ys_reads B N (bytes_slice m In N) H ↔ ys_reads B N (bytes_slice M In N) H)" (by congr))
							'(a1 "ya_same_but M m (ym_window I K) ∧ ya_area M In u100000000 → ya_area m In u100000000" (ya_area_same anl anr))
							'(a2 "ya_same_but M m (ym_window I K) ∧ ya_area M In N → ya_area m In N" (ya_area_same anl anr))
							'(by taut q p d o e c a1 a2 (ys_holds B M In N H) (ys_holds B m In N H))))
					# a word of the input that is there
					(named 'ys_field 'local '((B M m K N I In H D class) (bound a i x1 x2 set) (d "pNat D") (u "¬ paLT u100000000 (pAdd D u8)"))
						(str "(" kept-by-fresh ") ∧ ys_holds B M In N H → yw_get m (pAdd In D) = yw_get M (pAdd In D)")
						(list ':steps
							'(s "ya_area M In u100000000 → (pNat In ∧ pNat u100000000) ∧ paLT (pAdd In u100000000) word_mod64" ya_area_size)
							'(l "((pNat In ∧ pNat D) ∧ ¬ paLT u100000000 (pAdd D u8)) → (pNat (pAdd In D) ∧ ¬ paLT (pAdd In D) In) ∧ ¬ paLT (pAdd In u100000000) (pAdd (pAdd In D) u8)" (by lia :cert (#false ((0 1)))))
							(list 'q (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → ya_area M In u100000000 ∧ ((pNat (pAdd In D) ∧ ¬ paLT (pAdd In D) In) ∧ ¬ paLT (pAdd In u100000000) (pAdd (pAdd In D) u8))") '(by taut s l d u (ys_holds B M In N H)))
							(list 'p (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → ya_area M (pAdd In D) u8") (list '!! 'ys_area_part 'x1 'x2 '(Lsyl anl q) '(Lsyl (Lsyl anl (Lsyl anl anr)) q) (list 'La1i (bkM-nat 8)) '(Lsyl (Lsyl anr (Lsyl anl anr)) q) '(Lsyl (Lsyl anr anr) q)))
							'(!! ys_fresh_get a i (Lsyl (Lsyl anl anl) anl) (Lsyl (Lsyl anr anl) anl) (Lsyl (Lsyl anl (Lsyl anl anr)) anl) (Lsyl (Lsyl anr anr) anl) p)))
					(named 'ys_zeros_fresh 'local '((M m K I class) (bound r x1 x2 set))
						(str "(yi_memory m ∧ ya_area m I K) ∧ (yw_fresh M K m I ∧ ¬ paLT K " (n arena-size) ") → ys_zeros m I")
						(let ((Q (str "((yi_memory m ∧ ya_area m I K) ∧ (yw_fresh M K m I ∧ ¬ paLT K " (n arena-size) ")) ∧ yv_inside r u8 I (pAdd I " (n arena-size) ")")))
							(list ':steps
								'(s "ya_area m I K → (pNat I ∧ pNat K) ∧ paLT (pAdd I K) word_mod64" ya_area_size)
								(list 'i (str "yv_inside r u8 I (pAdd I " (n arena-size) ") ↔ pNat r ∧ (¬ paLT r I ∧ ¬ paLT (pAdd I " (n arena-size) ") (pAdd r u8))") 'Lbiid)
								(list 'l (str "((pNat I ∧ pNat K) ∧ pNat r) ∧ (¬ paLT K " (n arena-size) " ∧ ¬ paLT (pAdd I " (n arena-size) ") (pAdd r u8)) → ¬ paLT (pAdd I K) (pAdd r u8)") '(by lia :cert ((0 1) (1 1))))
								(list 'q (str Q " → (pNat K ∧ pNat r) ∧ (¬ paLT r I ∧ ¬ paLT (pAdd I K) (pAdd r u8))") '(by taut s i l))
								(list 'a (str Q " → ya_area m r u8") (list '!! 'ys_area_part 'x1 'x2 '(Lsyl (Lsyl anr anl) anl) '(Lsyl (Lsyl anr anl) q) (list 'La1i (bkM-nat 8)) '(Lsyl (Lsyl anl anr) q) '(Lsyl (Lsyl anr anr) q)))
								(list 'z (str Q " → yw_get m r = mz") '(ys_fresh_zero (Lsyl (Lsyl anl anl) anl) (Lsyl (Lsyl anl anr) anl) (Lsyl (Lsyl anl anl) q) (Lsyl (Lsyl anr anl) q) (Lsyl (Lsyl anl anr) q) (Lsyl (Lsyl anr anr) q) a))
								'(!! iald r (exp z)))))
					(named 'ys_give 'local '((B M m K N I In H class) (bound a i b j k l r x1 x2 set))
						(str "((" kept-by-fresh ") ∧ ys_holds B M In N H) ∧ (ys_headed M In N → K = ys_room N) → ys_headed m In N → ys_given m I In N K")
						(list ':steps
							(list 'h (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → ys_holds B m In N H ∧ (ya_area m In N ∧ ya_out (ym_window I K) In N)") '(!! ys_holds_fresh a i x1 x2))
							(list 'w1 (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → yw_get m (pAdd In u10) = yw_get M (pAdd In u10)") (list '!! 'ys_field 'a 'i 'x1 'x2 (bkM-nat 16) '(by lia)))
							(list 'w2 (str "(" kept-by-fresh ") ∧ ys_holds B M In N H → yw_get m (pAdd In " (n 24) ") = yw_get M (pAdd In " (n 24) ")") (list '!! 'ys_field 'a 'i 'x1 'x2 (bkM-nat 24) '(by lia)))
							'(g1 "yw_get m (pAdd In u10) = yw_get M (pAdd In u10) ∧ yw_get m (pAdd In u10) = mz → yw_get M (pAdd In u10) = mz" (mEqTrd (opsSym anl) anr))
							(list 'g2 (str "yw_get m (pAdd In " (n 24) ") = yw_get M (pAdd In " (n 24) ") ∧ yw_get m (pAdd In " (n 24) ") = mz → yw_get M (pAdd In " (n 24) ") = mz") '(mEqTrd (opsSym anl) anr))
							'(nn "yb_bits u40 N → pNat N" (yl_word_nat Lid))
							(list 'f (str "yb_bits u40 N ∧ ¬ paLT u100000000 N → (pNat (ys_need N) ∧ ys_room N = ys_need N) ∧ ¬ paLT (ys_need N) " (n arena-size)) 'ys_room_fits)
							'(e "K = ys_room N ∧ ys_room N = ys_need N → K = ys_need N" (mEqTrd anl anr))
							(list 'e1 (str "K = ys_need N → (¬ paLT K " (n arena-size) " ↔ ¬ paLT (ys_need N) " (n arena-size) ")") '(by congr))
							'(e2 "K = ys_need N → (¬ paLT K (ys_need N) ↔ ¬ paLT (ys_need N) (ys_need N))" (by congr)) '(e3 "pNat (ys_need N) → ¬ paLT (ys_need N) (ys_need N)" ys_not_below)
							'(ar "pNat K ∧ yw_fresh M K m I → ya_area m I K" (!! ys_fresh_area i a b j))
							'(s "ya_area m I K → (pNat I ∧ pNat K) ∧ paLT (pAdd I K) word_mod64" ya_area_size) '(s2 "ya_area M In u100000000 → (pNat In ∧ pNat u100000000) ∧ paLT (pAdd In u100000000) word_mod64" ya_area_size)
							(list 'z (str "(yi_memory m ∧ ya_area m I K) ∧ (yw_fresh M K m I ∧ ¬ paLT K " (n arena-size) ") → ys_zeros m I") '(!! ys_zeros_fresh r x1 x2))
							'(p1 "pNat N ∧ ¬ paLT N u40 → paLT mz N" (by lia :cert ((0 1))))
							(list 'p2 (str "pNat K ∧ ¬ paLT K " (n arena-size) " → paLT mz K") '(by lia :cert ((0 1))))
							'(o "(((pNat I ∧ pNat K) ∧ (pNat In ∧ pNat N)) ∧ (paLT mz K ∧ paLT mz N)) ∧ ya_out (ym_window I K) In N → yv_beside I (pAdd I K) In (pAdd In N)" (!! ys_out_beside a k j i l))
							'(t "((pNat In ∧ pNat N) ∧ ¬ paLT u100000000 N) ∧ ¬ paLT u800000000000 (pAdd In u100000000) → ¬ paLT u800000000000 (pAdd In N)" (by lia :cert ((0 1) (1 1))))
							'(by taut h w1 w2 g1 g2 nn f e e1 e2 e3 ar s s2 z p1 p2 o t (ys_holds B M In N H) (yw_fresh M K m I) (ys_headed M In N) (ys_headed m In N) (ys_given m I In N K)))))))
		(theorem F ys_input_has ((B M In N H class) (bound h e set)) #"ys_input B M In N H → (yi_memory M ∧ ya_area M In u100000000) ∧ pNat In"
			(proof
				(d #"ys_input B M In N H → ∃ h ∃ e (H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds B M In N h)" Lid)
				(w #"ys_holds B M In N h → pNat In ∧ yb_bits u40 In" ys_holds_word)
				(k #"H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds B M In N h → (yi_memory M ∧ ya_area M In u100000000) ∧ pNat In" (by taut w (ys_holds B M In N h)))
				(k1 #"(∃ h ∃ e (H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds B M In N h)) → (yi_memory M ∧ ya_area M In u100000000) ∧ pNat In" (!! eex h (!! eex e k)))
				(Lsyl k1 d)))
		(define F
			(add-decls F
				(list
					(named 'ys_come 'local '((B M m K N I In H class) (bound a i b j k l r x1 x2 h e set))
						(str "(" kept-by-fresh ") ∧ (ys_input B M In N H ∧ (ys_headed M In N → K = ys_room N)) → ys_input B m In N H ∧ (ys_headed m In N → ys_given m I In N K)")
						(let ((was "H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds B M In N h"))
							(list ':steps
								(list 'd (str "ys_input B M In N H → ∃ h ∃ e (" was ")") 'Lid)
								(list 'f (str "(" kept-by-fresh ") ∧ ys_holds B M In N h → ys_holds B m In N h ∧ (ya_area m In N ∧ ya_out (ym_window I K) In N)") '(!! ys_holds_fresh a i x1 x2))
								(list 'g (str "((" kept-by-fresh ") ∧ ys_holds B M In N h) ∧ (ys_headed M In N → K = ys_room N) → ys_headed m In N → ys_given m I In N K") '(!! ys_give a i b j k l r x1 x2))
								(list 'p (str "(" kept-by-fresh ") ∧ (" was ") → H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds B m In N h") '(by taut f))
								(list 'x (str "(" kept-by-fresh ") ∧ (" was ") → ys_input B m In N H") '(by exi p h e))
								(list 'y (str was " → (" kept-by-fresh ") → (ys_headed M In N → K = ys_room N) → ys_input B m In N H ∧ (ys_headed m In N → ys_given m I In N K)") '(by taut x g))
								(list 'z (str "(∃ h ∃ e (" was ")) → (" kept-by-fresh ") → (ys_headed M In N → K = ys_room N) → ys_input B m In N H ∧ (ys_headed m In N → ys_given m I In N K)") '(!! eex h (!! eex e y)))
								'(by taut d z))))
					# the words of the header
					(named 'ys_front_head 'local '((M In class) (bound x1 x2 set))
						(str "(yi_memory M ∧ ya_area M In u100000000) ∧ pNat In → ya_area M In u20 ∧ (ya_word M (pAdd In " (n 24) ") u8 (yw_get M (pAdd In " (n 24) ")) ∧ ya_word M (pAdd In u10) u8 (yw_get M (pAdd In u10)))")
						(let*
							((Q "(yi_memory M ∧ ya_area M In u100000000) ∧ pNat In")
								(part
									(λ (name at size)
										(list
											(list (string->symbol (str name "l")) (str "pNat In → (pNat " at " ∧ ¬ paLT " at " In) ∧ ¬ paLT (pAdd In u100000000) (pAdd " at " " size ")") '(by lia))
											(list (string->symbol (str name "a")) (str Q " → ya_area M " at " " size)
												(let ((l (string->symbol (str name "l")))) (list '!! 'ys_area_part 'x1 'x2 '(Lsyl anr anl) (list 'Lsyl '(Lsyl anl anl) (list 'Lsyl l 'anr)) (list 'La1i (bkM-nat (if (equal? size "u8") 8 32))) (list 'Lsyl '(Lsyl anr anl) (list 'Lsyl l 'anr)) (list 'Lsyl 'anr (list 'Lsyl l 'anr)))))))))
							(cons ':steps
								(append (part "p" "In" "u20")
									(append (part "q" (str "(pAdd In " (n 24) ")") "u8")
										(append (part "r" "(pAdd In u10)" "u8")
											'((iand pa (iand (yz_get (Lsyl anl anl) qa) (yz_get (Lsyl anl anl) ra))))))))))
					(named 'ys_fresh_word 'local '((M m K I class)) "yb_bits u40 K ∧ yw_fresh M K m I → yb_bits u40 I"
						'(:steps
							(d "yw_fresh M K m I ↔ ((ym_page I ∧ ¬ paLT u800000000000 (pAdd I K)) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class) ∧ m = seq_write M I (seq_rep mz K) K" Lbiid)
							(p "ym_page I → pNat I" yz_page_nat)
							(n "yb_bits u40 K → pNat K" (yl_word_nat Lid))
							(l "(pNat I ∧ pNat K) ∧ ¬ paLT u800000000000 (pAdd I K) → ¬ paLT u800000000000 I" (by lia :cert ((0 1))))
							(a "yb_bits u40 K ∧ yw_fresh M K m I → pNat I ∧ ¬ paLT u800000000000 I" (by taut d p n l))
							(ys_small (Lsyl anl a) (Lsyl anr a)))))))

		# --The states
		# (BLOCK (WIDTH ...) WFF) in the order of the blocks: the parameters are X1 ..., T is the trace at `start`
		(define headed-input '(ys_input T M X2 X3 H))
		(define (when-headed mem . xs) (list 'wi (list 'ys_headed mem 'X2 'X3) (all-of xs)))
		(define (is x y) (list 'wceq x y))
		(define zero (num 0))
		(define before-arena (all-of (list headed-input (when-headed 'M (is 'X1 '(ys_code_part X3)) (is 'X4 '(yw_add (u40) (ys_arena_part X3) (ys_changes_part X3)))))))
		(define at-compile (list 'compile '(64 64 64 64) (all-of (list headed-input (when-headed 'M '(ys_given M X1 X2 X3 X4))))))
		(define fronts
			(list
				(list 'start '() (list 'wa '(yi_memory M) (is 'H 'T)))
				'(fill (64 64) (ys_holds T M X2 X1 H))
				'(loaded (64 64) (ys_input T M X1 X2 H))
				(list 'loaded_61 '(1 64 64 64) (all-of (list headed-input (when-headed 'M (is 'X1 zero) (is 'X4 zero)))))
				(list 'loaded_50 '(64 64 64 64 1 64)
					(all-of (list headed-input (when-headed 'M (is 'X4 zero) (is 'X5 zero) (is 'X1 '(ys_changes_part X3)) (is 'X6 '(ys_arena_part X3))))))
				(list 'loaded_39 '(64 64 64 64) before-arena)
				(list 'loaded_32 '(64 64 64 64) before-arena)))
		(define (sym-with prefix x) (string->symbol (str prefix (if (symbol? x) (symbol->string x) (number->string x)))))
		(define (names-of b) (map (λ (i) (sym-with "X" i)) (iota 1 1 (+ 1 (length (cadr b))))))
		(define (listed xs) (if (null? xs) '(mz) (list 'sxd_from1 (foldr (λ (x r) (list 'sxd_cons x r)) '(mz) xs))))
		(define (pairs-of b) (zip (λ (w x) (list 'pr (list 'yb_bv (num w)) x)) (cadr b) (names-of b)))
		(define (types-of b) (listed (map (λ (w) (list 'yb_bv (num w))) (cadr b))))
		(define (pair-of b) (list 'pair (listed (pairs-of b)) '(pair M H)))
		(define (ok-of b) (all-of (append (zip (λ (w x) (list 'yb_bits (num w) x)) (cadr b) (names-of b)) (list (caddr b)))))
		(define (block-of b) (list (sym-with "bln_" (car b))))
		(define (is-of b) (sym-with "ys_front_is_" (car b)))
		(define (vars-of b) (ilist 'M 'H (names-of b)))
		(define (set-vars b) (map (λ (x) (caddr (assq x set-of))) (vars-of b)))
		(define (as-sets t) (replaced t set-of))
		(define text term->text)
		(define (existing vs x) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" (text x) ")"))
		(define J '(union_class (ys_front T) (ys_compiles T)))
		(define blocks (append fronts (list at-compile)))
		(define state-params '((T B Z class)))
		(define F
			(add-decls F
				(map
					(λ (b)
						(list 'def (is-of b) 'pub
							(def-text (is-of b) (append state-params (list (cons 'dummy (append (set-vars b) '(set))))) 'wff
								(str "B = " (text (block-of b)) " ∧ " (existing (set-vars b) (list 'wa (is 'Z (as-sets (pair-of b))) (as-sets (ok-of b)))))) #false))
					blocks)))
		(define F (add-decls F (list (list 'def 'ys_front_any 'pub (def-text 'ys_front_any state-params 'wff (text (any-of (map (λ (b) (list (is-of b) 'T 'B 'Z)) fronts)))) #false))))
		(define F (add-decls F (append (class-of 'ys_front 'ys_front_any '(T)) (class-of 'ys_compiles 'ys_front_is_compile '(T)))))
		(define F (congr-lemmas F '((ys_arena_part 1 #false) (ys_changes_part 1 #false) (ys_code_part 1 #false))))
		# ys_front_in_B: such a state is 1 of them
		(define (member b)
			(define xs (vars-of b))
			(define equations (map (λ (x) (is (cdr (assq x set-of)) x)) xs))
			(define all (text (all-of equations)))
			(define context (text (fold (λ (c e) (list 'wa c e)) 'Q equations)))
			(define same (is (pair-of b) (as-sets (pair-of b))))
			(define inner (list 'wa same (as-sets (ok-of b))))
			(define here (list (is-of b) 'T (block-of b) (pair-of b)))
			(define at (list 'pair (block-of b) (pair-of b)))
			(define compile? (eq? (car b) 'compile))
			(define (set-step x)
				(define w (memq x (names-of b)))
				(list (sym-with "s" x) (str "Q → is_set " (text x)) (if w (list 'yg_bits_set (sym-with "b" x)) (list 'La1i (if (eq? x 'M) 'm 'h)))))
			(named (sym-with "ys_front_in_" (car b)) 'local
				(list '(Q wff) (append '(T) (append xs '(class))) (cons 'bound (append (set-vars b) '(set))) '(m "is_set M") '(h "is_set H") (list 'k (text (list 'wi 'Q (ok-of b)))))
				(text (list 'wi 'Q (list 'wcel at J)))
				(cons ':steps
					(append (zip (λ (w x) (list (sym-with "b" x) (text (list 'wi 'Q (list 'yb_bits (num w) x))) '(by taut k))) (cadr b) (names-of b))
						(append (map set-step xs)
							(list
								(list 'c (str all " → (" (text (as-sets (ok-of b))) " ↔ " (text (ok-of b)) ")") '(by congr))
								(list 'y (str all " → " (text (is (as-sets (pair-of b)) (pair-of b)))) '(by congr))
								(list 'e (str context " → " all) '(by taut))
								(list 'z (str all " → " (text same)) '(opsSym y))
								(list 'in (str context " → " (text inner)) '(by taut e c z k))
								(list 't (text (list 'wi 'Q here))
									(list 'iand '(La1i mEqId)
										(let loop ((xs xs) (q 'Lid))
											(if (null? xs) 'in (list '!! 'yg_put (caddr (assq (car xs) set-of)) q (sym-with "s" (car xs)) (loop (cdr xs) (list 'Lsyl q 'anl)))))))
								(list 'n (str "is_set " (text (block-of b))) (set-of-block (car b)))
								(list 'f (str (text (list 'wcel at '(ys_front T))) " ↔ " (text (list 'ys_front_any 'T (block-of b) (pair-of b)))) '(ys_front_at n ym_pair_set))
								(list 'g (str (text (list 'wcel at '(ys_compiles T))) " ↔ " (text (list 'ys_front_is_compile 'T (block-of b) (pair-of b)))) '(ys_compiles_at n ym_pair_set))
								(list 'u (str (text (list 'wcel at '(ys_front T))) " ∨ " (text (list 'wcel at '(ys_compiles T))) " → " (text (list 'wcel at J))) '(ys_in_or ym_pair_set))
								(if compile? '(by taut t g u) (list 'by 'taut 't 'f 'u (list 'ys_front_any 'T (block-of b) (pair-of b))))))))))
		(define F (add-decls F (map member blocks)))
		(def F ys_failed ((dummy x y set)) class #"relationClass x y (x = u2)")
		(theorem F pub ys_failed_in ((Q wff) (M H class)) #"Q → pair u2 (pair M H) ∈ ys_failed"
			(proof
				(m #"pair x y ∈ ys_failed ↔ x = u2" (by member))
				(c #"x = u2 ∧ y = pair M H → (pair x y ∈ ys_failed ↔ pair u2 (pair M H) ∈ ys_failed)" (by congr))
				(k1 #"x = u2 → y = pair M H → pair u2 (pair M H) ∈ ys_failed" (by taut m c))
				(n1 #"pNat u2" (by lia))
				(k2 #"y = pair M H → pair u2 (pair M H) ∈ ys_failed" (ax_mp (ax_mp n1 yn_number) (!! yi_val0 x k1)))
				(La1i (ax_mp ym_pair_set (!! yi_val0 y k2)))))

		# --The blocks
		(def F ys_front_does ((P L T class) (q t y v w set)) wff #"yi_env P → pr q (pr (yb_types y) t) ∈ P → yi_body P L (union_class (ys_front T) (ys_compiles T)) ys_failed y t v w")
		(define does '(ys_front_does P L T q t y v w))
		(define walks (fold (λ (ff d) (if (eq? (car d) 'theorem) (put ff (cadr d) d) ff)) empty (get backend/baseline/proof/walk-start:F 'decls '())))
		(define (word-at k) (list 'yw_get '(cv vm) (list 'pAdd '(cv v1) (num k))))
		(define get-16 (text (word-at 16)))
		(define get-24 (text (word-at 24)))
		(define (reading-of count) (str "(((yb_bits u40 " count " ∧ yb_bits u40 v2) ∧ ys_holds T vm v2 " count " vh) ∧ paLT " count " u100000000) ∧ (yi_memory m1 ∧ yw_got vm (yw_add u40 v2 " count ") (yw_sub u40 u100000000 " count ") m1 i1 e1)"))
		(define (contradiction a k) # A = K and A = 0
			(list (list 'x1 (str a " = " (n k) " ∧ " a " = mz → mz = " (n k)) '(mEqTrd (opsSym anr) anl)) (list 'x2 (str "¬ mz = " (n k)) (bkM-ne 0 k))))
		# that the term T has W bits
		(define (bits-proof t w)
			(define k (raw-number t))
			(define (shift) (raw-number (caddr t)))
			(cond
				(k (list 'La1i (if (= w 64) (word-bits k) (list 'iani (list 'iani (list 'iani (bkM-nat w) (bkM-lt 0 w)) (not-below 64 w)) (list 'iani (bkM-nat k) (list 'mpbir (list 'ordLtCongR (pow2-num w)) (bkM-lt k (expt 2 w))))))))
				((eq? (car t) 'yw_add) (list 'yx_add_bits (bits-proof (caddr t) w) (bits-proof (cadddr t) w)))
				((eq? (car t) 'yw_shl) (list 'yx_shl_bits (bkM-nat (shift)) (bits-proof (cadddr t) w)))
				((eq? (car t) 'yw_lshr) (list 'yx_lshr_bits (bkM-nat (shift)) (pow2-num (shift)) (bkM-lt 0 (expt 2 (shift))) (bits-proof (cadddr t) w)))
				((eq? (car t) 'yw_eq) 'yx_eq_bits)
				((eq? (car t) 'yw_get) '(Lsyl word-bits (by taut has-input head)))
				(else '(by taut))))
		# for each end that isn't an exit: steps, which of them say with what holds at the start what holds there, and the parameters that are a part of the size of the arena
		(define ends
			(list
				(list 'to_fill_5
					(list '(x1 "yi_memory m1 ∧ yw_fresh vm u100000000 m1 i1 → yb_bits u40 mz ∧ (yb_bits u40 i1 ∧ ys_holds T m1 i1 mz T)" (!! ys_begin z1 z2 z3 z4 z5 z6 z7 z8 z9))
						'(x2 "vh = T → (ys_holds T m1 i1 mz vh ↔ ys_holds T m1 i1 mz T)" (by congr)))
					'(x1 x2) '())
				(list 'to_loaded_7
					(list (list 'x1 (str "(" (reading-of "v1")" ∧ paLT i1 u8000000000000000) ∧ i1 = mz → yb_bits u40 v2 ∧ (yb_bits u40 v1 ∧ ys_input T m1 v2 v1 (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 v1) i1 e1) vh))") '(!! ys_read_last z1 z2 z3 z4)))
					'(x1) '())
				(list 'to_fill_8
					(list
						(list 'x1 (str "(" (reading-of "v1")" ∧ paLT i1 u8000000000000000) ∧ ¬ i1 = mz → yb_bits u40 (pAdd v1 i1) ∧ (yb_bits u40 v2 ∧ ys_holds T m1 v2 (pAdd v1 i1) (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 v1) i1 e1) vh))")
							'(!! ys_read_more z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13)))
					'(x1) '())
				(list 'to_loaded_61_9 (contradiction get-16 2) '(x1 x2 head (ys_headed (cv vm) (cv v1) (cv v2))) '())
				(list 'to_loaded_61_10
					(list
						(list 'x1 (str get-24 " = mz → yw_eq u40 (" get-24 ") mz = u1") '(yx_eq_yes Lid))
						(list 'x2 (str "yw_eq u40 (" get-24 ") mz = u1 ∧ yw_eq u40 (" get-24 ") mz = mz → mz = u1") '(mEqTrd (opsSym anr) anl))
						(list 'x3 "¬ mz = u1" (bkM-ne 0 1))
						(list 'x4 (str "¬ yw_eq u40 (" get-24 ") mz = mz → yw_eq u1 (yw_eq u40 (" get-24 ") mz) mz = mz") '(yx_eq_no Lid)))
					'(x1 x2 x3 x4 head (ys_headed (cv vm) (cv v1) (cv v2))) '())
				(list 'to_loaded_50_8 (contradiction "v1" 1) '(x1 x2) '())
				'(to_loaded_50_9 () () ((X1 ys_changes_part) (X6 ys_arena_part)))
				(list 'to_loaded_32_10 (contradiction "v4" 3) '(x1 x2) '())
				(list 'to_loaded_39_11 (contradiction "v5" 1) '(x1 x2) '())
				(list 'to_loaded_39_12 '((x1"v1 = ys_changes_part v3 ∧ v6 = ys_arena_part v3 → yw_add u40 v6 v1 = yw_add u40 (ys_arena_part v3) (ys_changes_part v3)" (by congr))) '(x1) '((X1 ys_code_part)))
				'(to_loaded_32_8 () () ())
				(list 'to_compile_9
					(list
						'(x1 "((yi_memory vm ∧ yi_memory m1) ∧ ((pNat (yw_add u40 v4 v1) ∧ yb_bits u40 v3) ∧ yw_fresh vm (yw_add u40 v4 v1) m1 i1)) ∧ (ys_input T vm v2 v3 vh ∧ (ys_headed vm v2 v3 → yw_add u40 v4 v1 = ys_room v3)) → ys_input T m1 v2 v3 vh ∧ (ys_headed m1 v2 v3 → ys_given m1 i1 v2 v3 (yw_add u40 v4 v1))"
							(!! ys_come z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11))
						'(x2 "v1 = ys_code_part v3 ∧ v4 = yw_add u40 (ys_arena_part v3) (ys_changes_part v3) → yw_add u40 v4 v1 = yw_add u40 (yw_add u40 (ys_arena_part v3) (ys_changes_part v3)) (ys_code_part v3)" (by congr))
						'(x3 "yw_add u40 v4 v1 = yw_add u40 (yw_add u40 (ys_arena_part v3) (ys_changes_part v3)) (ys_code_part v3) → yw_add u40 v4 v1 = ys_room v3" Lid)
						'(x4 "yb_bits u40 (yw_add u40 v4 v1) → pNat (yw_add u40 v4 v1)" (yl_word_nat Lid))
						'(x5 "yb_bits u40 (yw_add u40 v4 v1) ∧ yw_fresh vm (yw_add u40 v4 v1) m1 i1 → yb_bits u40 i1" ys_fresh_word))
					'(x1 x2 x3 x4 x5 has-input) '())))
		(define zs (map (λ (i) (sym-with "z" i)) (iota 1 1 13)))
		(define (walk-of b) (get walks (sym-with "yw_" (car b)) #false))
		(define (bound-of b)
			(append (set-vars b) (append (filter (λ (x) (not (eq? x 'n))) (vector-ref (theorem-of (list-ref (walk-of b) 3)) 2)) (cons 'n zs))))
		(define (goes b)
			(define name (car b))
			(define d (walk-of b))
			(define parsed (theorem-of (list-ref d 3)))
			(define vars (set-vars b))
			(define bound (bound-of b))
			(define R (as-sets (ok-of b)))
			(define E (as-sets (listed (pairs-of b))))
			(define values
				(append (list (cons 'E E) (cons 'I J) (cons 'F '(ys_failed)) (cons 'Q R) (cons 'V1 (word-at 24)) (cons 'V2 (word-at 16))) set-of))
			(define (step name x proof) (list name (text x) proof))
			(define holds # what taut sees of R
				(cond ((eq? name 'start) '()) ((eq? name 'fill) '((ys_holds T (cv vm) (cv v2) (cv v1) (cv vh)))) (else '(has-input))))
			(define xs (pairs-of b))
			(define eq (is '(pair (cv y) (pair (cv v) (cv w))) (as-sets (pair-of b))))
			(define at-block (is '(cv q) (block-of b)))
			(define goal (list 'wi at-block does))
			(define (proof-of h)
				(define key (car h))
				(define hname (sym-with "h_" key))
				(define x (replaced (cadr h) values))
				(define of (and (eq? (car x) 'wi) (caddr x)))
				(cond
					((eq? key 'has) '())
					((assq key ends) =>
						(λ (entry)
							(define e (end-parts x))
							(define lhs (vector-ref e 0))
							(define target (find (λ (c) (eq? (car c) (vector-ref e 1))) blocks))
							(define new (append (list (cons 'M (vector-ref e 3)) (cons 'H (vector-ref e 4))) (zip cons (names-of target) (list-terms (vector-ref e 2)))))
							(define (own s) (if (and (symbol? s) (eq? (car (string->list (symbol->string s))) #\x)) (sym-with (str (symbol->string key) "_") s) s))
							(define (width-step w name) # of a parameter that is a term of its own
								(define v (cdr (assq name new)))
								(if (or (eq? (car v) 'cv) (eq? (car v) 'pAdd)) #false
									(step (own (sym-with "x" name)) (list 'wi lhs (list 'yb_bits (num w) v)) (bits-proof v w))))
							(define (equation p) (step (own (sym-with "x" (cadr p))) (is (cdr (assq (car p) new)) (list (cadr p) '(cv v3))) 'mEqId))
							(define more (append (filter self (zip width-step (cadr target) (names-of target))) (map equation (cadddr entry))))
							(define mine (sym-with "k_" key))
							(append (map (λ (s) (cons (own (car s)) (cdr s))) (cadr entry))
								(append more
									(list
										(step mine (list 'wi lhs (replaced (ok-of target) new)) (append '(by taut) (append (map own (caddr entry)) (map car more))))
										(step hname x (ilist '!! (sym-with "ys_front_in_" (car target)) (append (take zs (length (set-vars target))) (list (set-proof (vector-ref e 3)) (set-proof (vector-ref e 4)) mine)))))))))
					((eq? (car (string->list (symbol->string key))) #\t) (list (step hname x '(ys_failed_in))))
					((eq? (car of) 'yi_env) (list (step hname x (list 'yg_env (if (null? xs) 'yg_none (list-proof xs))))))
					((eq? (car of) 'yz_is) (list (step hname x (list 'yg_is (member-proof (raw-number (caddr of))) '(by taut)))))
					((eq? (car of) 'yi_memory) (list (step hname x (append '(by taut) holds))))
					((eq? key 'r6)
						(if (eq? name 'fill)
							(list
								'(buffer "((yb_bits u40 v1 ∧ yb_bits u40 v2) ∧ ys_holds T vm v2 v1 vh) ∧ paLT v1 u100000000 → (ya_area vm (yw_add u40 v2 v1) (yw_sub u40 u100000000 v1) ∧ yw_add u40 v2 v1 = pAdd v2 v1) ∧ (yb_bits u40 (yw_sub u40 u100000000 v1) ∧ pAdd v1 (yw_sub u40 u100000000 v1) = u100000000)" (!! ys_buffer z1 z2 z3))
								(step hname x '(by taut buffer)))
							(list (step hname x '(by taut has-input head)))))
					(else (list (step hname x '(by taut has-input head))))))
			(define hyps (foldr (λ (h r) (append (proof-of h) r)) '() (vector-ref parsed 3)))
			(define opened
				(let loop ((vs (reverse vars)) (i 1) (inner '()) (last 'g0) (steps '()))
					(if (null? vs) (cons last (reverse steps))
						(let ((g (sym-with "g" i)) (inner (cons (car vs) inner)))
							(loop (cdr vs) (+ i 1) inner g (cons (list g (str "(" (existing inner (list 'wa eq R)) ") → " (text goal)) (list '!! 'eex (car vs) last)) steps))))))
			(define state (str (symbol->string (is-of b)) " T q (pair y (pair v w))"))
			(define body (list (sym-with "blb_" name)))
			(define input-of (if (eq? name 'loaded) "ys_input T vm v1 v2 vh" "ys_input T vm v2 v3 vh"))
			(define In (if (eq? name 'loaded) "v1" "v2"))
			(define set-of-args (if (null? xs) '(ax_mp pZeroNat yn_number) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'ym_pair_set r)) '(ax_mp pZeroNat yn_number) xs))))
			(named (sym-with "ys_front_goes_" name) 'local
				(list '(P L T class) '(q t y v w set) (cons 'bound (append bound '(set))) '(has "blb_has P")) (str state " → " (text does))
				(cons ':steps
					(append
						(if (memq name '(start fill)) '()
							(list (list 'has-input (str input-of " → (yi_memory vm ∧ ya_area vm " In " u100000000) ∧ pNat " In) '(!! ys_input_has z1 z2))))
						(append
							(if (eq? name 'loaded)
								(list
									(list 'word-bits (str "ya_word vm (pAdd v1 " (n 24) ") u8 (" get-24 ") → yb_bits u40 (" get-24 ")") '(yz_word_bits Lid))
									(list 'head (str "(yi_memory vm ∧ ya_area vm v1 u100000000) ∧ pNat v1 → ya_area vm v1 u20 ∧ (ya_word vm (pAdd v1 " (n 24) ") u8 (" get-24 ") ∧ ya_word vm (pAdd v1 u10) u8 (" get-16 "))") '(!! ys_front_head z1 z2)))
								'())
							(append hyps
								(append
									(list
										(step 'body (list 'wi R (list 'yi_body 'P 'L J '(ys_failed) E body '(cv vm) '(cv vh)))
											(ilist '!! (cadr d) (append (vector-ref parsed 2) (map (λ (h) (if (eq? (car h) 'has) 'has (sym-with "h_" (car h)))) (vector-ref parsed 3)))))
										(step 'types (list 'wi R (is (list 'yb_types E) (types-of b)))
											(if (null? xs) '(La1i yg_types_none) (list 'yg_types_from1 (foldr (λ (_ r) (list 'yg_types_cons 'ym_pair_set '(La1i set_is_set) r)) '(La1i yg_types_none) xs))))
										(step 'use (list 'wi (list 'wa eq R) (list 'wi '(yi_env P) (list 'wi at-block (list 'wi '(wcel (pr (cv q) (pr (yb_types (cv y)) (cv t))) P) (list 'yi_body 'P 'L J '(ys_failed) '(cv y) '(cv t) '(cv v) '(cv w))))))
											(list 'yg_use (list 'ax_mp 'has (sym-with "blb_at_" name)) set-of-args 'ym_pair_set set-of-args 'types 'body))
										(step 'g0 (list 'wi (list 'wa eq R) goal) (list 'by 'taut 'use does)))
									(append (cdr opened)
										(list
											(list 'is (str state " → " (text at-block) " ∧ " (existing vars (list 'wa eq R))) 'Lid)
											(list 'by 'taut 'is (car opened)))))))))))
		(define F (add-decls F (map goes fronts)))
		(define all-bound (reverse (fold (λ (r x) (if (memq x r) r (cons x r))) '() (foldr (λ (b r) (append (bound-of b) r)) '() fronts))))
		(define F
			(add-decls F
				(list
					(named 'ys_front_safe0 'local (list '(P L T class) (append '(bound q t y v w) (append all-bound '(set))) '(has "blb_has P") '(env "yi_env P")) "yk_safe P L (ys_front T) (union_class (ys_front T) (ys_compiles T)) ys_failed"
						(cons ':steps
							(append (map (λ (b) (list (sym-with "s_" (car b)) (str (symbol->string (is-of b)) " T q (pair y (pair v w)) → " (text does)) (ilist '!! (sym-with "ys_front_goes_" (car b)) (append (bound-of b) '(has))))) fronts)
								(list
									'(i "pair q (pair y (pair v w)) ∈ ys_front T ↔ ys_front_any T q (pair y (pair v w))" (ys_front_at set_is_set ym_pair_set))
									(list 'b "pr q (pr (yb_types y) t) ∈ P ∧ pair q (pair y (pair v w)) ∈ ys_front T → yi_body P L (union_class (ys_front T) (ys_compiles T)) ys_failed y t v w"
										(append '(by taut i env) (append (map (λ (b) (sym-with "s_" (car b))) fronts) (list does '(ys_front_any T (cv q) (pair (cv y) (pair (cv v) (cv w))))))))
									'(!! ax_gen q (!! ax_gen t (!! ax_gen y (!! ax_gen v (!! ax_gen w b)))))))))
					(named 'ys_front_safe 'pub '((P L T class) (has "blb_has P") (env "yi_env P")) "yk_safe P L (ys_front T) (union_class (ys_front T) (ys_compiles T)) ys_failed"
						(list ':steps (ilist '!! 'ys_front_safe0 (append '(q t y v w) (append all-bound '(has env)))))))))
		(define mm0 (decls-text F '("start-areas.mm0" "regs-words.mm0" "members.mm0" "../../../model/yair/raw/compose.mm0" "walk-start.mm0") "Written by `../tests/safe.sh`: from `start` to `compile`"))
))
