# The way of an item to its row: what the body of `next` does up to `go`, for a record in an open body, by the paths of loop-path.scm
#
# An end that can't be is closed by `lw_no`, from what its path says and what is known at the start of the way; those that are the same but for the path are 1 premise
(define-library (backend baseline proof loop-way)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-add)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof facts) number-of field)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced fact-theorem)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls run-names)
		(rename (only (backend baseline proof states) name-with theorem all-of parameters-of arguments-of block-name parts-of number-of-block) (theorem named))
		(only (backend baseline proof closed) block-of set-of-block set-of-list)
		(only (backend baseline proof regs-calls) field-at outs not-below)
		(only (backend baseline proof loop-inside) keeps-K to-K)
		(only (backend baseline proof loop-item) item-words)
		(prefix (only (backend baseline proof loop-steps) F) backend/baseline/proof/loop-steps:)
		(only (backend baseline proof loop-path) used-of)
		(prefix (only (backend baseline proof loop-path) F) backend/baseline/proof/loop-path:)
		(prefix (only (backend baseline proof loop-known) F) backend/baseline/proof/loop-known:)
		(prefix (only (backend baseline proof loop-item) F) backend/baseline/proof/loop-item:))
	(export F run V layer found gathered facts-at rest-at state-at goes at off same never below place came is-short end-terms item-of record-fields not-left bits-A)
	(begin
		(define F (unit "backend/baseline/proof/loop-way"))
		(import-unit F backend/baseline/proof/loop-known:F)
		(import-unit F backend/baseline/proof/loop-item:F)
		(define cat string-append)
		(define text term->text)
		(define run (foldr (λ (x r) (cat " " (symbol->string x) r)) "" run-names))
		(define V to-K)
		(define up-op (num 37))

		# --Terms and the parts of a conjunction, where a name of a number is the number
		(define (unnamed t)
			(cond
				((or (not (pair? t)) (eq? (car t) 'cv)) t)
				((null? (cdr t))
					(let ((s (symbol->string (car t)))) (if (and (> (string-length s) 4) (or (equal? (substring s 0 4) "blf_") (equal? (substring s 0 4) "blc_"))) (num (number-of s)) t)))
				(else (cons (car t) (map unnamed (cdr t))))))
		# the proof `T → X` of the first part X of T for which WANTED? is so, or false
		(define (part-where t wanted?)
			(let loop ((t (unnamed t)) (h 'Lid))
				(define (under side) (if (eq? h 'Lid) side (list 'Lsyl side h)))
				(cond
					((wanted? t) h)
					((and (pair? t) (eq? (car t) 'wa)) (or (loop (cadr t) (under 'anl)) (loop (caddr t) (under 'anr))))
					(else #false))))
		(define (found t x) (let ((x (unnamed x))) (part-where t (λ (y) (equal? y x)))))
		(define (conjuncts t) (if (and (pair? t) (eq? (car t) 'wa)) (append (conjuncts (cadr t)) (conjuncts (caddr t))) (list t)))
		# the proof `ANTE → GOAL` from the parts of ANTE and from GIVEN, pairs of a formula and its proof
		(define (gathered ante goal given)
			(let loop ((x goal))
				(define old (find (λ (g) (equal? (unnamed (car g)) (unnamed x))) given))
				(cond
					(old (cdr old))
					((found ante x) => (λ (h) h))
					((eq? (car x) 'wa) (list 'iand (loop (cadr x)) (loop (caddr x))))
					(else (error "loop-way: nothing gives " (list x 'from ante))))))

		(define (is-in t) (eq? (car t) 'wi))
		(define (path-named name decls) (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) name)) decls) (error "loop-way: no theorem " name)) 3)))
		(define path-decls (append (get backend/baseline/proof/loop-path:F 'decls '()) (get backend/baseline/proof/loop-steps:F 'decls '())))
		(define (known name) (path-named name path-decls))
		# The theorem TH, as `path-named` has it, with the terms VARS for its variables, by GIVENS and, for each end, LEAF on its name, what its path says and the state
		(define (by-theorem th vars givens leaf)
			(ilist '!! (vector-ref th 0)
				(append (vector-ref th 2)
					(map
						(λ (h)
							(cond
								((assq (car h) givens) => cdr)
								(else (let ((x (replaced (cadr h) vars))) (leaf (car h) (cadr x) (cadr (caddr x)))))))
						(vector-ref th 3)))))
		(define (up-of ante) (found ante 'Q))
		# An end is closed by 1 of FALSES, (GUARD TRUE? . PROOF), where PROOF on ANTE and on that it has Q says that GUARD isn't so; if TRUE?, GUARD is `¬ X` and it says X
		(define (closed ante falses)
			(define up (up-of ante))
			(let loop ((fs falses))
				(if (null? fs) #false
					(let ((h (found ante (car (car fs)))))
						(cond ((not h) (loop (cdr fs))) ((cadr (car fs)) (list 'lw_no ((cddr (car fs)) ante up) h)) (else (list 'lw_no h ((cddr (car fs)) ante up))))))))
		(define (is-so step) (λ (ante up) (list 'Lsyl step up)))

		(define (names-at b) (map cadr (parameters-of b)))
		(define (vars-at b mem args) (cons (cons 'M mem) (zip cons (names-at b) args)))
		(define (facts-at name mem args) (let ((b (block-of name))) (replaced (all-of (parts-of b)) (vars-at b mem args))))
		(define (rest-at name mem args) (caddr (facts-at name mem args))) # without `yi_memory`
		(define (state-at name mem args) (let ((b (block-of name))) (list 'pair (block-name b) (list 'pair (replaced (arguments-of b) (vars-at b mem args)) (list 'pair mem 'H)))))
		(define (block-in state) (let ((s (symbol->string (car (cadr state))))) (string->symbol (substring s 4 (string-length s)))))
		(define (args-in state) (let loop ((l (cadr (cadr (caddr state))))) (if (eq? (car l) 'sxd_cons) (cons (caddr (cadr l)) (loop (caddr l))) '())))
		(define (memory-in state) (cadr (caddr (caddr state))))
		(define (goes ante state) (text (list 'wi ante (list 'wcel state V))))

		(define (at mem f) (list 'yw_get mem (list 'pAdd 'A (num f))))
		(define (off x f) (if (= f 0) x (list 'pAdd x (num f))))
		(define (op-in mem) (list 'yw_get mem (at mem 16)))
		(define held (field "held"))
		(define body (field "body"))
		(define (same a b) (list 'wceq a b))
		(define (not-zero x) (list 'wn (same x (num 0))))
		(define (is-branch x) (same x (num (number-of "blc_op_branch"))))
		(define held-x (field "held_x"))
		# for the record at X in FROM: no comparison waits in MEM, or the record is the branch on it
		(define (on-held mem from x) (same (list 'yw_get from (off x 32)) (at mem held-x)))
		(define (waits-not mem from x) (list 'or (same (at mem held) (num 0)) (list 'wa (is-branch (list 'yw_get from x)) (on-held mem from x))))
		(define (below x) (list 'paLT x up-op))

		# --What closes an end
		(theorem F lw_no ((Q A B wff) (h #"Q → A") (g #"Q → ¬ A")) #"Q → B" (proof (by taut h g)))
		(define (hidden d) (ilist (car d) (cadr d) 'local (cdddr d)))
		(define next-place '(yw_add (u40) (yw_add (u40) X2 (u40)) (yw_shl (u40) (Tb1 (u1)) X3)))
		(define (place x e) (list 'pAdd (list 'pAdd x (num 64)) (list 'pMul e (num 8))))
		(define record-fields '(0 8 16 24 32 40 48 56))
		(define (never x) (list 'wn x))
		(define (within r) (list 'wa (list 'pNat r) (list 'wa (never (list 'paLT r 'In)) (never (list 'paLT 'Stop (list 'pAdd r (num 8)))))))
		(define F
			(add-decls F
				(list
					(lemma 'lw_below_sub 'local '((Q wff) (O class) (b "Q → yb_bits u40 O") (l "Q → paLT O #37")) "Q → paLT (yw_sub u40 O mz) #37"
						'(z "yb_bits u40 mz" yp_bits_0)
						'(n "Q → pNat O" (yz_nat b))
						'(a "pNat O → pAdd O mz = O" (by lia))
						'(s "(yb_bits u40 O ∧ yb_bits u40 mz) ∧ (yb_bits u40 O ∧ pAdd O mz = O) → yw_sub u40 O mz = O" yw_sub_known)
						'(e "Q → yw_sub u40 O mz = O" (Lsyl s (iand (iand b (La1i z)) (iand b (Lsyl a n)))))
						'(c "yw_sub u40 O mz = O → (paLT (yw_sub u40 O mz) #37 ↔ paLT O #37)" (by congr))
						'(mpbird (Lsyl c e) l))
					(lemma 'lw_below_same 'local '((Q wff) (O I class) (e "Q → O = I") (l "Q → paLT I #37")) "Q → paLT O #37" '(c "O = I → (paLT O #37 ↔ paLT I #37)" (by congr)) '(mpbird (Lsyl c e) l))
					(lemma 'lw_ne_same 'local '((Q wff) (O I class) (e "Q → O = I") (l "Q → ¬ I = mz")) "Q → ¬ O = mz" '(c "O = I → (¬ O = mz ↔ ¬ I = mz)" (by congr)) '(mpbird (Lsyl c e) l))
					(lemma 'lw_eq_on 'local '((Q wff) (W A B class) (h "Q → yw_eq W A B = u1")) "Q → A = B" '(c "yw_eq W A B = u1 → (yw_eq W A B = mz ↔ u1 = mz)" Teqeq1) (list 'n "¬ u1 = mz" (bkM-ne 1 0)) '(z "Q → ¬ yw_eq W A B = mz" (by taut h c n)) '(yx_eq_on z))
					(lemma 'lw_or_same 'local '((Q R wff) (O I C X Y H class) (e "Q → O = I") (f "Q → X = Y") (l "Q → R ∨ (O = C ∧ X = H)")) "Q → R ∨ (I = C ∧ Y = H)"
						'(c "O = I → (O = C ↔ I = C)" Teqeq1) '(d "X = Y → (X = H ↔ Y = H)" Teqeq1) '(by taut e f l c d))
					(lemma 'lw_is_not 'local '((Q wff) (O C D class) (l "Q → paLT O C") (n "¬ paLT D C")) "Q → ¬ O = D" '(c "O = D → (paLT O C ↔ paLT D C)" (by congr)) '(by taut l n c))
					(hidden (fact-theorem 'lw_next_facts 'next '((1 A 64)) '() (list (same (at 'M (field "top")) (list 'pAdd 'A (num (field "stack")))))))
					(hidden
						(fact-theorem 'lw_record_facts 'next_record_136 '((1 A 64) (2 X2 64) (3 X3 64)) '()
							(list (same next-place (place 'X2 'X3)) (list 'wa '(pNat X2) (all-of (map (λ (f) (within (off 'X2 f))) record-fields))))))
					(lemma 'lw_arena 'local (list '(Q wff) (append '(M) (append run-names '(class))) (list 's (cat "Q → yv_state M" run)) '(b "Q → yb_bits u40 A")) "Q → ya_area M A blc_size_arena"
						(list 'p (cat "yv_state M" run " → yv_piece M A (pAdd A #" (number->string (number-of "blc_size_arena")) ")")
							(let ((words (reverse (cdr (reverse run-names))))) (list 'by 'taut (ilist 'yv_state 'M run-names) (ilist 'yv_parts 'M words))))
						'(n "Q → pNat A" (yz_nat b))
						'(l "pNat A → ¬ paLT A A" ordIrrefl)
						(list 'u (cat "pNat A → ¬ paLT (pAdd A #" (number->string (number-of "blc_size_arena")) ") (pAdd A #" (number->string (number-of "blc_size_arena")) ")") '(by lia))
						(list 'yv_piece_in (bkM-nat (number-of "blc_size_arena")) '(Lsyl p s) 'n '(Lsyl l n) '(Lsyl u n))))))

		# --The item behind the copy
		(define (word-at x mem) (λ (f) (list 'yw_get mem (off x f))))
		# the item of OUT, where the record is at X in MEM
		(define (item-of out mem x) (append (list 'lc_item out 'A) (append (map (word-at x mem) record-fields) (list (off x 64)))))
		(define (came from out mem x next) (list 'wa (list 'wa (list 'lc_way from out 'A) (same (at out 8) next)) (item-of out mem x)))
		(define item-body
			(lambda (mem) (list 'lc_item mem 'A 'I 'N 'E 'X 'Y 'C 'D 'V 'T)))
		(define way-window (list (list 8 8 152 (list-ref (field-at 8 'b) 3))))
		(define (kept-field name f)
			(lemma name 'local '((Q wff) (M N A class) (m "Q → yi_memory M") (a "Q → ya_area M A blc_size_arena") (b "Q → pNat A") (w "Q → lc_way M N A"))
				(cat "Q → yw_get N (pAdd A #" (number->string f) ") = yw_get M (pAdd A #" (number->string f) ")")
				'(d "lc_way M N A → yi_memory N ∧ ya_same_but M N (ym_window (pAdd A u8) #152)" Lid)
				'(s "Q → ya_same_but M N (ym_window (pAdd A u8) #152)" (Lsyl (Lsyl anr d) w))
				'(s1 "Q → ya_same_but M N (union_class (ym_window (pAdd A u8) #152) empty_class)" (ya_same_wider (yz_always yp_left) s))
				(list 'rl_get_same '(iand m (Lsyl (Lsyl anl d) w)) (list 'ya_area_in (bkM-nat 8) (bkM-add f 8) (not-below (number-of "blc_size_arena") (+ f 8)) 'a (list-ref (field-at f 'b) 3)) 's1 (outs (field-at f 'b) way-window 'none))))
		(define F
			(add-decls F
				(list
					(kept-field 'lw_keeps_body body)
					(kept-field 'lw_keeps_held held)
					(lemma 'lw_item_op 'local '((Q wff) (M A I N E X Y C D V T class) (h "Q → lc_item M A I N E X Y C D V T")) "Q → yw_get M (yw_get M (pAdd A #16)) = I"
						(list 'd1 (cat (text (item-body 'M)) " → yw_get M (pAdd A #24) = I") (list 'by 'taut (item-body 'M)))
						(list 'd2 (cat (text (item-body 'M)) " → yw_get M (pAdd A #16) = pAdd A #24") (list 'by 'taut (item-body 'M)))
						'(mEqTrd (yx_get_at (Lsyl d2 h)) (Lsyl d1 h)))
					(lemma 'lw_item_b 'local '((Q wff) (M A I N E X Y C D V T class) (n "Q → pNat A") (h "Q → lc_item M A I N E X Y C D V T")) "Q → yw_get M (pAdd (yw_get M (pAdd A #16)) #32) = Y"
						(list 'd1 (cat (text (item-body 'M)) " → yw_get M (pAdd A #56) = Y") (list 'by 'taut (item-body 'M)))
						(list 'd2 (cat (text (item-body 'M)) " → yw_get M (pAdd A #16) = pAdd A #24") (list 'by 'taut (item-body 'M)))
						'(c "yw_get M (pAdd A #16) = pAdd A #24 → pAdd (yw_get M (pAdd A #16)) #32 = pAdd (pAdd A #24) #32" (by congr)) '(s "pNat A → pAdd (pAdd A #24) #32 = pAdd A #56" (by lia))
						'(mEqTrd (yx_get_at (mEqTrd (Lsyl c (Lsyl d2 h)) (Lsyl s n))) (Lsyl d1 h)))
					(lemma 'lw_way_then 'local '((Q wff) (M N O A class) (h "Q → lc_way M N A") (k "Q → lc_way N O A")) "Q → lc_way M O A"
						'(d1 "lc_way M N A → yi_memory N ∧ ya_same_but M N (ym_window (pAdd A u8) #152)" Lid)
						'(d2 "lc_way N O A → yi_memory O ∧ ya_same_but N O (ym_window (pAdd A u8) #152)" Lid)
						'(i "Q → ym_window (pAdd A u8) #152 ⊆ ym_window (pAdd A u8) #152" (yz_always sub_refl))
						'(iand (Lsyl (Lsyl anl d2) k) (yz_same_into (Lsyl (Lsyl anr d1) h) (Lsyl (Lsyl anr d2) k) i i))))))

		# --From `enter` to `go`
		(define (is-short mem) (list 'paLT (list 'yw_sub (num 64) (at mem (field "pos")) (at mem (field "out"))) (at mem (field "longest"))))
		# what `enter` saw: the output is short, and no comparison waits, or the branch on it comes
		(define (waits which mem from x) (list 'wa (is-short mem) (if (eq? which 'go) (waits-not mem from x) (not-zero (at mem held)))))
		(define item-M (at 'M 16))
		(define given (ilist '(has "blb_has P") keeps-K '((links "Q → yw_links P L") (refuses "lc_refuses E") (sets "Q → is_set M ∧ is_set H"))))
		(define classes (append '(P L K E J M H) (append run-names '(class))))
		(define (givens-at ante facts memory)
			(define up (up-of ante))
			(list '(has . has) '(keeps . keeps) '(refuses . refuses) (cons 'links (list 'Lsyl 'links up)) (cons 'sets (list 'Lsyl 'sets up))
				(cons 'k (gathered ante facts (list (cons '(yi_memory M) (list 'Lsyl memory up)))))))
		(define op-M (op-in 'M))
		(define false-entered
			(append
				(list
					(ilist (same op-M (num 0)) #false (is-so 'nz))
					(ilist (never (below op-M)) #true (is-so 'lt))
					(ilist (same (at 'M body) (num 0)) #false (is-so 'open))
					(ilist (same (num 0) (num 1)) #false (λ (ante up) '(La1i zero-one)))
					(ilist (same (num 1) (num 0)) #false (λ (ante up) '(La1i yx_not_same))))
				(map (λ (n) (ilist (same op-M (num n)) #false (is-so (name-with "not" n)))) '(37 80))))
		(define (entered-leaf _ ante state)
			(define name (block-in state))
			(define args (args-in state))
			(or (closed ante false-entered)
				(case name
					((enter_133 enter_128 enter_123)
						(by-theorem (known (cdr (assq name '((enter_133 . yu_enter_133) (enter_128 . yu_enter_128) (enter_123 . lw_held)))))
							(cons (cons 'Q ante) (zip cons (names-at (block-of name)) args)) (givens-at ante (facts-at name 'M args) '(Lsyl anl k)) entered-leaf))
					((go) (list 'Lsyl 'to_go (list 'iand (up-of ante)
						(list 'iand (list 'iand (found ante (is-short 'M)) (let ((h (found ante (same (at 'M held) (num 0))))) (if h (list 'orld h) (list 'orrd (list 'iand (found ante (is-branch op-M)) (let ((x (on-held 'M 'M item-M))) (list 'lw_eq_on (found ante (same (ilist 'yw_eq (num 64) (cdr x)) (num 1)))))))))) (gathered ante (rest-at 'go 'M '(A)) '())))))
					((flush) (list 'Lsyl 'to_flush (list 'iand (up-of ante) (gathered ante (list 'wa (waits 'flush 'M 'M item-M) (rest-at 'flush 'M '(A))) '()))))
					(else (error "loop-way: an end that isn't closed: " name)))))
		(define entered-ends
			(map (λ (which) (list (name-with "to_" which) (list 'wi (list 'wa 'Q (list 'wa (waits which 'M 'M item-M) (rest-at which 'M '(A)))) (list 'wcel (state-at which 'M '(A)) V)))) '(go flush)))
		(define entered (vector 'lw_entered '() '() (append (map (λ (h) (list h #false)) '(has keeps links refuses sets k lt nz open)) entered-ends)))
		(define F
			(add-decls F
				(list
					(named 'lw_entered 'local
						(append (list '(Q wff) classes) (append given
							(list (list 'k (text (list 'wi 'Q (facts-at 'enter 'M '(A)))))
								(list 'lt (text (list 'wi 'Q (below op-M)))) (list 'nz (text (list 'wi 'Q (not-zero op-M)))) (list 'open (text (list 'wi 'Q (not-zero (at 'M body)))))
								(list 'to_go (text (cadr (assq 'to_go entered-ends)))) (list 'to_flush (text (cadr (assq 'to_flush entered-ends)))))))
						(goes 'Q (state-at 'enter 'M '(A)))
						(append
							(list ':steps
								'(zero-one "¬ mz = u1" (by lia))
								(list 'not37 (text (list 'wi 'Q (never (same op-M (num 37))))) (list 'lw_is_not 'lt (list 'ordIrrefl (bkM-nat 37))))
								(list 'not80 (text (list 'wi 'Q (never (same op-M (num 80))))) (list 'lw_is_not 'lt (not-below 80 37))))
							(list (by-theorem (known 'lw_enter) '() '((has . has) (keeps . keeps) (links . links) (refuses . refuses) (sets . sets) (k . k)) entered-leaf)))))))

		# --From `next_record_136` to `go`
		# lw_any_BLOCK: the premise on all sets as one on the class N
		(define n '(cv n))
		(define (arrived which mem from rec x next) (list 'wa (came from mem rec x next) (list 'wa (waits which mem rec x) (rest-at which mem '(A)))))
		(define (any-of-sets which)
			(define (ante mem) (arrived which mem 'M 'M 'X2 'X4))
			(define (state mem) (state-at which mem '(A)))
			(define eq (same n 'N))
			(define both (list 'wa eq (list 'wa 'Q (ante 'N))))
			(named (name-with "lw_any_" which) 'local
				(list '(Q wff) (append '(P L K E J M N H X2 X4) (append run-names '(class))) '(bound n set) '(s "is_set N") (list 'to (goes (list 'wa 'Q (ante n)) (state n)))) (goes (list 'wa 'Q (ante 'N)) (state 'N))
				(list ':steps
					(list 'c1 (cat "n = N → (" (text (ante n)) " ↔ " (text (ante 'N)) ")") '(by congr))
					(list 'c2 (cat "n = N → (" (text (list 'wcel (state n) V)) " ↔ " (text (list 'wcel (state 'N) V)) ")") '(by congr))
					(list 'k0 (text (list 'wi both (ante n))) '(mpbird (Lsyl c1 anl) (Lsyl anr anr)))
					(list 'k1 (text (list 'wi both (list 'wcel (state 'N) V))) '(mpbid (Lsyl c2 anl) (Lsyl to (iand (Lsyl anl anr) k0))))
					'(ax_mp s (!! yi_val0 n (exp k1))))))
		(define F (add-decls F (map any-of-sets '(go flush))))

		(define (word-in mem f) (let ((r (unnamed (list 'pAdd 'A (num f))))) (λ (t) (and (pair? t) (eq? (car t) 'ya_word) (equal? (cadr t) mem) (equal? (caddr t) r)))))
		(define (writes-of from mem) (λ (t) (and (pair? t) (eq? (car t) 'ya_same_but) (equal? (cadr t) from) (equal? (caddr t) mem))))
		(define (wanted ante p) (or (part-where ante p) (error "loop-way: nothing of this kind in " ante)))
		# the step `here_END` that the item is there at this end
		(define (copied-step end)
			(define ante (cadr (cadr end)))
			(define state (cadr (caddr (cadr end))))
			(define up (up-of ante))
			(define out (memory-in state))
			(define copy (cadr (find (λ (t) (and (pair? t) (eq? (car t) 'yi_memory))) (conjuncts ante)))) # the memory behind the copy
			(define shift (unnamed '(pAdd (pAdd A (blf_current)) (blf_work_shift))))
			(list (name-with "here_" (car end)) (text (list 'wi ante (came 'M out 'M 'X2 next-place)))
				(append
					(list 'lw_item (list 'iand (list 'iand (list 'Lsyl '(Lsyl anl k) up) (found ante (list 'yi_memory copy))) (found ante (list 'yi_memory out))) (list 'Lsyl 'area up)
						(wanted ante (writes-of 'M copy)) (wanted ante (writes-of copy out)))
					(append (map (λ (w) (wanted ante (word-in copy (car w)))) item-words)
						(list (wanted ante (λ (t) (and (pair? t) (eq? (car t) 'ya_word) (equal? (cadr t) out) (equal? (caddr t) shift)))) (wanted ante (word-in out 16)) (wanted ante (word-in out 8)))))))
		(define (copied-leaf end ante state)
			(define up (up-of ante))
			(define out (memory-in state))
			(define here (name-with "here_" end))
			(define is (list 'lw_item_op (list 'Lsyl 'anr here)))
			(define is-b (list 'lw_item_b (list 'Lsyl 'nat up) (list 'Lsyl 'anr here)))
			(by-theorem entered (list (cons 'Q ante) (cons 'M out))
				(list '(has . has) '(keeps . keeps) '(refuses . refuses) (cons 'links (list 'Lsyl 'links up)) (cons 'sets (list 'iand '(La1i set_is_set) (list 'Lsyl '(Lsyl anr sets) up)))
					(cons 'k (gathered ante (facts-at 'enter out '(A)) '()))
					(cons 'lt (list 'lw_below_same is (list 'Lsyl 'lt up))) (cons 'nz (list 'lw_ne_same is (list 'Lsyl 'nz up)))
					(cons 'open (list 'lw_ne_same (list 'lw_keeps_body (list 'Lsyl '(Lsyl anl k) up) (list 'Lsyl 'area up) (list 'Lsyl 'nat up) (list 'Lsyl '(Lsyl anl anl) here)) (list 'Lsyl 'open up))))
				(λ (_ ante2 state2)
					(define which (block-in state2))
					(list 'Lsyl (list '!! (name-with "lw_any_" which) 'n 'set_is_set (name-with "to_" which))
						(list 'iand (list 'Lsyl up 'anl) (list 'iand (list 'Lsyl here 'anl)
							(list 'iand (list 'iand '(Lsyl (Lsyl anl anl) anr) (if (eq? which 'go) (list 'lw_or_same (list 'Lsyl is 'anl) (list 'Lsyl is-b 'anl) '(Lsyl (Lsyl anr anl) anr)) '(Lsyl (Lsyl anr anl) anr))) '(Lsyl anr anr))))))))
		(define (end? h) (let ((s (symbol->string (car h)))) (and (> (string-length s) 3) (equal? (substring s 0 3) "to_"))))
		(define copy (known 'lw_copy))
		(define bits-A '(yb_bits (u40) A))
		(define op-X '(yw_get M X2))
		# the premises on the ends, for the record at X in REC, from where the way starts at M; the next place is NEXT
		(define (ends-of x next) (map (λ (which) (list (name-with "to_" which) (goes (list 'wa 'Q (arrived which n 'M 'M x next)) (state-at which n '(A))))) '(go flush)))
		(define (on-op x) (list (list 'lt (text (list 'wi 'Q (below x)))) (list 'nz (text (list 'wi 'Q (not-zero x)))) (list 'open (text (list 'wi 'Q (not-zero (at 'M body)))))))
		(define F
			(add-decls F
				(list
					(named 'lw_copied 'local
						(append (list '(Q wff) (append '(P L K E J M H) (append '(X2 X3 X4 X5) (append run-names '(class)))) '(bound n set)) (append given
							(cons (list 'k (text (list 'wi 'Q (facts-at 'next_record_136 'M '(A X2 X3 X4 X5))))) (append (on-op op-X) (ends-of 'X2 next-place)))))
						(goes 'Q (state-at 'next_record_136 'M '(A X2 X3 X4 X5)))
						(let ((facts (facts-at 'next_record_136 'M '(A X2 X3 X4 X5))))
							(cons ':steps
								(append
									(list
										(list 'bits (text (list 'wi 'Q bits-A)) (list 'Lsyl (found facts bits-A) 'k))
										'(nat "Q → pNat A" (yz_nat bits))
										(list 'area "Q → ya_area M A blc_size_arena" (list 'lw_arena '(Lsyl (Lsyl anl anr) k) 'bits)))
									(append (map copied-step (filter end? (vector-ref copy 3)))
										(list (by-theorem copy '() '((has . has) (keeps . keeps) (links . links) (refuses . refuses) (sets . sets) (k . k)) copied-leaf))))))))))
		# a theorem without a text to read as `by-theorem` wants it: its bound variables, the names of what is given, and the ends as terms
		(define (own name bound hyps ends) (vector name '() bound (append (map (λ (h) (list h #false)) hyps) ends)))
		(define (end-terms from rec x next)
			(map (λ (which) (list (name-with "to_" which) (list 'wi (list 'wa 'Q (arrived which n from rec x next)) (list 'wcel (state-at which n '(A)) V)))) '(go flush)))

		# --From `next_record_248`: the checks of an op
		(define (left-for block args) (list 'wi (list 'wa 'Q (rest-at block 'M args)) (list 'wcel (state-at block 'M args) V)))
		(define (loop-of name block args) (own name '() '(has keeps links refuses sets k) (list (list 'to (left-for block args)))))
		(define types (loop-of 'lw_types 'next_record_136 '(A X3 X4 X5 X6)))
		(define unused (loop-of 'lw_unused 'next_record_248 (list 'A 'X4 'X5 'X6 used-of)))
		(define checked-to (left-for 'next_record_136 '(A X2 X3 X4 X5)))
		(define (checked-leaf _ ante state)
			(define up (up-of ante))
			(define args (args-in state))
			(case (block-in state)
				((next_record_136) (list 'Lsyl 'to (gathered ante (cadr checked-to) '())))
				((types)
					(by-theorem types (cons (cons 'Q ante) (zip cons (names-at (block-of 'types)) args)) (givens-at ante (facts-at 'types 'M args) '(Lsyl anl k))
						(λ (_ ante state) (list 'Lsyl 'to (list 'iand (list 'Lsyl up 'anl) 'anr)))))
				(else (error "loop-way: an end that isn't closed: " state))))
		(define same-givens '((has . has) (keeps . keeps) (links . links) (refuses . refuses) (sets . sets) (k . k)))
		(define F
			(add-decls F
				(list
					(named 'lw_checked 'local
						(append (list '(Q wff) (append '(P L K E J M H) (append '(X2 X3 X4 X5) (append run-names '(class))))) (append given
							(list (list 'k (text (list 'wi 'Q (facts-at 'next_record_248 'M '(A X2 X3 X4 X5))))) (list 'to (text checked-to)))))
						(goes 'Q (state-at 'next_record_248 'M '(A X2 X3 X4 X5)))
						(list ':steps (by-theorem (known 'lw_checks) '() same-givens checked-leaf))))))
		(define checked (loop-of 'lw_checked 'next_record_136 '(A X2 X3 X4 X5)))

		# --What is read of the input is the same in all states that `K` has
		(define layer (cat "lc_layer K L" run))
		(define in-any (cat "yr_any L" run))
		(theorem F lw_reads_sets ((L A In Stop Blocks Count Opens Opens_end Out End Source B X N H class) (bound q y v w set) (b #"is_set B") (x #"is_set X") (m #"is_set N") (h #"is_set H"))
			#"yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B (pair X (pair N H)) ∧ pair B (pair X (pair N H)) ∈ yj_J1 A Source → yj_read Source N A In Stop"
			(proof
				(a #"yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q (pair y (pair v w)) ∧ pair q (pair y (pair v w)) ∈ yj_J1 A Source → yj_read Source v A In Stop" yj_reads)
				(p #"(q = B ∧ y = X) ∧ (v = N ∧ w = H) → pair y (pair v w) = pair X (pair N H)" (by congr))
				(c1 #"(q = B ∧ y = X) ∧ (v = N ∧ w = H) → (yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q (pair y (pair v w)) ↔ yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B (pair X (pair N H)))"
					(Lsyl yr_any_same (iand (Lsyl anl anl) p)))
				(c2 #"(q = B ∧ y = X) ∧ (v = N ∧ w = H) → (pair q (pair y (pair v w)) ∈ yj_J1 A Source ↔ pair B (pair X (pair N H)) ∈ yj_J1 A Source)" (by congr))
				(c3 #"(q = B ∧ y = X) ∧ (v = N ∧ w = H) → (yj_read Source v A In Stop ↔ yj_read Source N A In Stop)" (by congr))
				(k1 #"q = B → y = X → v = N → w = H → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B (pair X (pair N H)) ∧ pair B (pair X (pair N H)) ∈ yj_J1 A Source → yj_read Source N A In Stop" (by taut a c1 c2 c3))
				(k2 #"y = X → v = N → w = H → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B (pair X (pair N H)) ∧ pair B (pair X (pair N H)) ∈ yj_J1 A Source → yj_read Source N A In Stop" (ax_mp b (!! yi_val0 q k1)))
				(k3 #"v = N → w = H → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B (pair X (pair N H)) ∧ pair B (pair X (pair N H)) ∈ yj_J1 A Source → yj_read Source N A In Stop" (ax_mp x (!! yi_val0 y k2)))
				(k4 #"w = H → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B (pair X (pair N H)) ∧ pair B (pair X (pair N H)) ∈ yj_J1 A Source → yj_read Source N A In Stop" (ax_mp m (!! yi_val0 v k3)))
				(ax_mp h (!! yi_val0 w k4))))
		(define (at-block name) (text (block-name (block-of name))))
		(define (not-left name)
			(define (apart b) (bkM-ne (number-of-block name) (number-of-block b)))
			(lemma (name-with "lw_not_left_" name) 'local '() (cat "¬ lc_left " (at-block name))
				(list 'n1 (cat "¬ " (at-block name) " = bln_sink_float_1") (apart 'sink_float_1))
				(list 'n2 (cat "¬ " (at-block name) " = bln_sink_float_2") (apart 'sink_float_2))
				(list 'n3 (cat "¬ " (at-block name) " = bln_sink_float_compare") (apart 'sink_float_compare))
				(list 'n4 (cat "¬ " (at-block name) " = bln_sink_float_to") (apart 'sink_float_to))
				(list 'n5 (cat "¬ " (at-block name) " = bln_sink_image") (apart 'sink_image))
				(list 'by 'taut 'n1 'n2 'n3 'n4 'n5 (list 'lc_left (block-name (block-of name))))))
		(define (inside lo size) # as in loop-item.scm
			`(rl_window_in (iani ,(bkM-nat 152) ,(bkM-nat size)) ,(bkM-add (- lo 8) size) ,(not-below 152 (+ (- lo 8) size))
				(ya_off_base (iani ,(bkM-nat 8) (iani ,(bkM-nat (- lo 8)) ,(bkM-nat (- lo 8)))) ,(bkM-add 8 (- lo 8)) ,(bkM-add 8 (- lo 8)) ,(list-ref (field-at lo 'b) 3))))
		(define (e-name f) (name-with "e" f))
		(define place-2 (place 'X2 'X3))
		(define F
			(add-decls F
				(list
					(not-left 'next)
					(not-left 'next_record_136)
					(lemma 'lw_reads 'local (list '(Q wff) (append '(K L) (append run-names '(B X N H class))) '(b "is_set B") '(x "is_set X") '(m "is_set N") '(h "is_set H") (list 'l layer) '(o "¬ lc_left B")
							'(in "Q → pair B (pair X (pair N H)) ∈ K")) "Q → yj_read Source N A In Stop"
						(list 'a (cat layer " → pair B (pair X (pair N H)) ∈ K → " in-any " B (pair X (pair N H)) ∨ lc_left B") '(lk_at b ym_pair_set))
						(list 'd (cat layer " → (K ⊆ yj_J1 A Source ∧ K ⊆ yj_J2 A Count Opens Opens_end Out End) ∧ ∀ q ∀ z (pair q z ∈ K → " in-any " q z ∨ lc_left q)") 'Lid)
						(list 'j (cat layer " → K ⊆ yj_J1 A Source") '(Lsyl (Lsyl anl anl) d))
						(list 's "K ⊆ yj_J1 A Source → pair B (pair X (pair N H)) ∈ K → pair B (pair X (pair N H)) ∈ yj_J1 A Source" 'sub_mem)
						(list 'r (cat in-any " B (pair X (pair N H)) ∧ pair B (pair X (pair N H)) ∈ yj_J1 A Source → yj_read Source N A In Stop") '(!! lw_reads_sets q y v w b x m h))
						'(by taut a j s r l o in))
					(lemma 'lw_word_kept 'local '((Q wff) (M N A In Stop Source R class) (r "Q → yj_read Source M A In Stop") (s "Q → yj_read Source N A In Stop") (i "Q → yv_inside R u8 In Stop"))
						"Q → yw_get N R = yw_get M R"
						'(d1 "yj_read Source M A In Stop → yj_tables Source M A ∧ yv_alike Source M In Stop" Lid)
						'(d2 "yj_read Source N A In Stop → yj_tables Source N A ∧ yv_alike Source N In Stop" Lid)
						'(mEqTrd (yv_alike_at (Lsyl (Lsyl anr d2) s) i) (opsSym (yv_alike_at (Lsyl (Lsyl anr d1) r) i))))
					(lemma 'lw_way_record 'local '((Q wff) (M N A class) (m "Q → yi_memory N") (s "Q → ya_same_but M N (union_class (ym_window (pAdd A #152) u8) empty_class)") (b "Q → pNat A")) "Q → lc_way M N A"
						(list 'u "Q → union_class (ym_window (pAdd A #152) u8) empty_class ⊆ ym_window (pAdd A u8) #152" (list 'yz_into_and (inside 152 8) 'yz_into_none))
						'(iand m (ya_same_wider u s)))
					(let ((item (λ (mem) (item-of 'O mem 'X2))))
						(apply lemma
							(append
								(list 'lw_came_from 'local
									(append (list '(Q wff) '(M N O A X2 X3 class) '(w "Q → lc_way M N A") (list 'h (text (list 'wi 'Q (came 'N 'O 'N 'X2 next-place)))) (list 'p (text (list 'wi 'Q (same next-place place-2)))))
										(map (λ (f) (list (e-name f) (text (list 'wi 'Q (same (list 'yw_get 'N (off 'X2 f)) (list 'yw_get 'M (off 'X2 f))))))) record-fields))
									(text (list 'wi 'Q (came 'M 'O 'M 'X2 place-2))))
								(list
									(list 'c (cat (text (all-of (map (λ (f) (same (list 'yw_get 'N (off 'X2 f)) (list 'yw_get 'M (off 'X2 f)))) record-fields))) " → (" (text (item 'N)) " ↔ " (text (item 'M)) ")") '(by congr))
									(list 'iand '(iand (lw_way_then w (Lsyl (Lsyl anl anl) h)) (mEqTrd (Lsyl (Lsyl anr anl) h) p))
										(list 'mpbid (list 'Lsyl 'c (let loop ((fs record-fields)) (if (null? (cdr fs)) (e-name (car fs)) (list 'iand (e-name (car fs)) (loop (cdr fs)))))) '(Lsyl anr h))))))))))

		# --From `next_record_136`, in the memory N, with what is so at `next`, in M
		(define at-next (state-at 'next 'M '(A)))
		(define record-args '(A X2 X3 X4 X5))
		(define recorded-facts (facts-at 'next_record_136 'N record-args))
		(define recorded-ends (end-terms 'M 'M 'X2 place-2))
		(define copied (own 'lw_copied '(n) '(has keeps links refuses sets k lt nz open) (end-terms 'M 'M 'X2 next-place)))
		(define F
			(add-decls F
				(list
					(let* ((here (state-at 'next_record_136 'N record-args)) (Q4 (list 'wa 'Q (list 'wcel here 'K))) (q (cat (text Q4) " → "))
							(fact (λ (x) (list 'Lsyl (found recorded-facts x) '(Lsyl k anl))))
							(shown (list 'wa (same next-place place-2) (list 'wa '(pNat X2) (all-of (map (λ (f) (within (off 'X2 f))) record-fields)))))
							(shown-of (λ (x) (list 'Lsyl (found shown x) 'facts))))
						(named 'lw_recorded 'local
							(append (list '(Q wff) (append '(P L K E J M N H X2 X3 X4 X5) (append run-names '(class))) '(bound n set) '(has "blb_has P") keeps-K '(links "Q → yw_links P L") '(refuses "lc_refuses E")
									'(sm "is_set M") '(sn "is_set N") '(sh "is_set H") (list 'l layer) (list 'in (text (list 'wi 'Q (list 'wcel at-next 'K)))) '(w "Q → lc_way M N A") '(mm "Q → yi_memory M") '(area "Q → ya_area M A blc_size_arena")
									(list 'k (text (list 'wi 'Q recorded-facts)))) (append (on-op op-X) (map (λ (e) (list (car e) (text (cadr e)))) recorded-ends)))
							(goes 'Q here)
							(cons ':steps
								(append
									(list
										(list 'nat "Q → pNat A" (list 'yz_nat (list 'Lsyl (found recorded-facts bits-A) 'k)))
										(list 'r1 (cat q "yj_read Source M A In Stop") (list 'lw_reads (set-of-block 'next) (set-of-list (arguments-of (block-of 'next))) 'sm 'sh 'l 'lw_not_left_next '(Lsyl in anl)))
										(list 'r2 (cat q "yj_read Source N A In Stop") (list 'lw_reads (set-of-block 'next_record_136) (set-of-list (arguments-of (block-of 'next_record_136))) 'sn 'sh 'l 'lw_not_left_next_record_136 'anr))
										(list 'facts (cat q (text shown))
											(list 'lw_record_facts (fact '(yi_memory N)) (fact bits-A) (fact '(yb_bits (u40) X2)) (fact '(yb_bits (u40) X3)) (fact (cadr (caddr recorded-facts))) (fact (cadr (caddr (caddr recorded-facts)))))))
									(append
										(map (λ (f) (let ((r (off 'X2 f))) (list (name-with "i" f) (cat q (text (list 'yv_inside r (num 8) 'In 'Stop)))
											(cons 'yv_inside_is (map shown-of (list (list 'pNat r) (never (list 'paLT r 'In)) (never (list 'paLT 'Stop (list 'pAdd r (num 8)))))))))) record-fields)
										(append
											(map (λ (f) (let ((r (off 'X2 f))) (list (e-name f) (cat q (text (same (list 'yw_get 'N r) (list 'yw_get 'M r)))) (list 'lw_word_kept 'r1 'r2 (name-with "i" f))))) record-fields)
											(list
												(list 'Lsyl '(ob_to_if ym_pair_set)
													(list 'exp
														(by-theorem copied (list (cons 'Q Q4) (cons 'M 'N))
															'((has . has) (keeps . keeps) (links . (Lsyl links anl)) (refuses . refuses) (sets . (La1i (iani sn sh))) (k . (Lsyl k anl))
																(lt . (lw_below_same e0 (Lsyl lt anl))) (nz . (lw_ne_same e0 (Lsyl nz anl))) (open . (Lsyl (lw_ne_same (lw_keeps_body mm area nat w) open) anl)))
															(λ (_ ante state)
																(define which (block-in state))
																(list 'Lsyl (name-with "to_" which)
																	(list 'iand '(Lsyl anl anl)
																		(list 'iand
																			(append '(lw_came_from (Lsyl (Lsyl w anl) anl) (Lsyl anl anr)) (cons (list 'Lsyl (shown-of (same next-place place-2)) 'anl) (map (λ (f) (list 'Lsyl (e-name f) 'anl)) record-fields)))
																			(list 'iand
																				(list 'iand '(Lsyl (Lsyl anl anl) (Lsyl anr anr)) (if (eq? which 'go) '(lw_or_same (Lsyl e0 anl) (Lsyl e32 anl) (Lsyl (Lsyl anr anl) (Lsyl anr anr))) '(Lsyl (Lsyl anr anl) (Lsyl anr anr))))
																				'(Lsyl anr (Lsyl anr anr))))))))))))))))))))
		(define recorded (own 'lw_recorded '(n) '(has keeps links refuses sm sn sh l in w mm area k lt nz open) recorded-ends))

		# --The body of `next`
		(define rec-at (at 'M 8))
		(define op-at-rec (list 'yw_get 'M rec-at))
		(define place-at-rec (place rec-at (list 'yw_get 'M (off rec-at 16))))
		(define false-at-start
			(list
				(ilist (same rec-at '(yw_get M A)) #false (is-so 'more))
				(ilist (never (same (at 'M (field "top")) (list 'pAdd 'A (num (field "stack"))))) #true (is-so 'top))
				(ilist (never (below (list 'yw_sub (num 64) op-at-rec (num 0)))) #true (λ (ante up) (list 'lw_below_sub (found ante (list 'yb_bits (num 64) op-at-rec)) (list 'Lsyl 'lt up))))))
		(define (sets-at up) (list 'iand '(La1i set_is_set) '(La1i sh)))
		(define (given-in ante facts) (let ((up (up-of ante))) (list '(has . has) '(keeps . keeps) (cons 'links (list 'Lsyl 'links up)) '(refuses . refuses) '(sets . (iand (La1i set_is_set) (La1i sh))) (cons 'k (gathered ante facts '())))))
		(define (vars-of name ante state) (let ((mem (memory-in state))) (ilist (cons 'Q ante) (cons 'M mem) (zip cons (names-at (block-of name)) (args-in state)))))
		(define (start-leaf _ ante state)
			(or (closed ante false-at-start)
				(begin
					(if (not (eq? (block-in state) 'unused)) (error "loop-way: an end that isn't closed: " state))
					(by-theorem unused (vars-of 'unused ante state) (given-in ante (facts-at 'unused (memory-in state) (args-in state)))
						(λ (_ ante state)
							(by-theorem checked (vars-of 'next_record_248 ante state) (given-in ante (facts-at 'next_record_248 (memory-in state) (args-in state)))
								(λ (_ ante state)
									(define up (up-of ante))
									(define mem (memory-in state))
									(define (of step) (list 'Lsyl step up))
									(by-theorem recorded (ilist (cons 'Q ante) (cons 'N mem) (zip cons (names-at (block-of 'next_record_136)) (args-in state)))
										(list '(has . has) '(keeps . keeps) (cons 'links (of 'links)) '(refuses . refuses) '(sm . sm) '(sn . set_is_set) '(sh . sh) '(l . l) (cons 'in (of 'in))
											(cons 'w (list 'lw_way_record (found ante (list 'yi_memory mem)) (wanted ante (writes-of 'M mem)) (of 'nat))) (cons 'mm (of 'mm)) (cons 'area (of 'area))
											(cons 'k (gathered ante (facts-at 'next_record_136 mem (args-in state)) '())) (cons 'lt (of 'lt)) (cons 'nz (of 'nz)) (cons 'open (of 'open)))
										(λ (end ante state) (list 'Lsyl end (list 'iand (list 'Lsyl up 'anl) 'anr)))))))))))
		(define next-facts (facts-at 'next 'M '(A)))
		(define F
			(add-decls F
				(list
					(named 'lw_way 'local
						(append (list '(Q wff) classes '(bound n set) '(has "blb_has P") keeps-K '(links "Q → yw_links P L") '(refuses "lc_refuses E") '(sm "is_set M") '(sh "is_set H") (list 'l layer)
								(list 'in (text (list 'wi 'Q (list 'wcel at-next 'K)))) (list 'k (text (list 'wi 'Q next-facts))) (list 'more (text (list 'wi 'Q (never (same rec-at '(yw_get M A)))))))
							(append (on-op op-at-rec) (map (λ (e) (list (car e) (text (cadr e)))) (end-terms 'M 'M rec-at place-at-rec))))
						(text (list 'wi 'Q (list 'yi_body 'P 'L V 'E (arguments-of (block-of 'next)) '(blb_next) 'M 'H)))
						(list ':steps
							'(mm "Q → yi_memory M" (Lsyl anl k))
							(list 'bits (text (list 'wi 'Q bits-A)) (list 'Lsyl (found next-facts bits-A) 'k))
							'(nat "Q → pNat A" (yz_nat bits))
							'(area "Q → ya_area M A blc_size_arena" (lw_arena (Lsyl (Lsyl anl anr) k) bits))
							(list 'top (text (list 'wi 'Q (same (at 'M (field "top")) (list 'pAdd 'A (num (field "stack")))))) '(lw_next_facts mm bits (Lsyl (Lsyl anl anr) k)))
							(by-theorem (known 'lw_start) '() '((has . has) (keeps . keeps) (links . links) (refuses . refuses) (sets . (La1i (iani sm sh))) (k . k)) start-leaf))))))
		))
