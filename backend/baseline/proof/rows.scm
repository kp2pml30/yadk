# The table `rows` while it is as at the start: which block each row is, and at `go` that the op of the item has one
(define-library (backend baseline proof rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof facts) field number-of ops)
		(only (backend baseline proof formulas) add-decls decls-text all-of any-of op-wff)
		(rename (only (backend baseline proof states) theorem name-with) (theorem named))
		(only (backend baseline proof closed) picked)
		(backend baseline proof record-forms)
		(prefix (only (backend baseline proof kept) F) backend/baseline/proof/kept:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/rows"))
		(import-unit F backend/baseline/proof/kept:F)
		(define str string-append)
		(define text term->text)
		(define (offset k) (+ rows-at (* 8 k)))
		(define rows-end (+ (field "used") 1128))
		(define table (list 'yv_alike 'S 'M (in-arena rows-at) (in-arena rows-end)))

		# yj_row_same_K: the word of the row K is the same
		(define (same-row k)
			(define r (in-arena (offset k)))
			(named (name-with "yj_row_same_" k) 'local (list '(Q wff) '(S M A class) (list 'n "Q → pNat A") (list 't "Q → yj_tables S M A")) (str "Q → " (text (list 'wceq (list 'yw_get 'M r) (list 'yw_get 'S r))))
				(list ':steps
					(list 'd (str "yj_tables S M A → " (text (all-of (map (λ (p) (list 'yv_alike 'S 'M (in-arena (car p)) (in-arena (cdr p)))) read-parts)))) 'Lid)
					(list 'a (str "Q → " (text table)) '(Lsyl (Lsyl anl anr) (Lsyl d t)))
					(list 'x (str "pNat A → pNat (" (text r) ")") '(by lia))
					(list 'l (str "pNat A → ¬ paLT (" (text r) ") (" (text (in-arena rows-at)) ")") '(by lia))
					(list 'u (str "pNat A → ¬ paLT (" (text (in-arena rows-end)) ") (pAdd (" (text r) ") u8)") '(by lia))
					'(yv_alike_at a (yv_inside_is (Lsyl x n) (Lsyl l n) (Lsyl u n))))))
		(define F (add-decls F (map same-row dispatched)))
		# yj_row_at_K: what `yj_rows` says of it
		(define (row-at k)
			(named (name-with "yj_row_at_" k) 'local '((L M A class)) (str "yj_rows L M A → " (text (word-is k)))
				(list ':steps (list 'd (str "yj_rows L M A → " (text rows-body)) 'Lid) (list 'Lsyl (picked rows-body (λ (t) (equal? t (word-is k)))) 'd))))
		(define F (add-decls F (map row-at dispatched)))
		(define F
			(add-decls F
				(list
					(named 'yj_rows_then 'pub (list '(Q wff) '(L S M A class) '(n "Q → pNat A") '(r "Q → yj_rows L S A") '(t "Q → yj_tables S M A")) "Q → yj_rows L M A"
						(list ':steps
							(list 'd (str "Q → " (text rows-body))
								(let loop ((ks dispatched)) (let ((h (list 'mEqTrd (list (name-with "yj_row_same_" (car ks)) 'n 't) (list 'Lsyl (name-with "yj_row_at_" (car ks)) 'r)))) (if (null? (cdr ks)) h (list 'iand h (loop (cdr ks)))))))
							'd)))))

		# --At `go`
		(define branch-op (number-of "blc_op_branch"))
		(define cases (rows-of 'go))
		(define case-wffs (map (λ (r) (all-of (cdr r))) cases))
		(define F (add-decls F (list (fact-theorem 'yj_go_facts 'go '((1 A 64)) '() (list (list 'wi (list 'wn (list 'wceq held (num 0))) (list 'wceq op (num branch-op))) (list 'pNat 'A))))))
		(define F (add-decls F (list (list 'def 'yj_go_rows 'pub (str "def yj_go_rows (L M A: class): wff = $ " (text (any-of case-wffs)) " $;") #false))))
		(define waits (list 'wi (list 'wn (list 'wceq held (num 0))) (list 'wceq op (num branch-op))))
		(define P (list 'wa (list 'wa '(pNat A) waits) '(yj_rows L M A)))
		(define (path i n h) # the case I of N in the balanced tree
			(if (= n 1) h (let ((m (quotient n 2))) (if (< i m) (list 'orld (path i m h)) (list 'orrd (path (- i m) (- n m) h))))))
		# yj_go_op_K: the row of the op K
		(define (op-row i k)
			(define is (list 'wceq op (num k)))
			(define both (list 'wa P is))
			(define word (last (cdr (list-ref cases i)) #false))
			(define there (list 'pAdd (in-arena rows-at) (list 'pMul (num k) (num 8))))
			(define held-step (if (= k branch-op) '() (list
				(list 'ne (str "¬ " (text (num k)) " = " (text (num branch-op))) (bkM-ne k branch-op))
				(list 'nb (str (text is) " ∧ " (text (list 'wceq op (num branch-op))) " → " (text (list 'wceq (num k) (num branch-op)))) '(mEqTrd (opsSym anl) anr))
				(list 'f (str (text both) " → " (text (list 'wceq held (num 0)))) '(by taut ne nb)))))
			(named (name-with "yj_go_op_" k) 'local '((L M A class)) (str (text both) " → yj_go_rows L M A")
				(cons ':steps
					(append held-step
						(list
							(list 'c (str (text is) " → " (text (list 'wceq (cadr word) (list 'yw_get 'M there)))) '(by congr))
							(list 'n (str "pNat A → " (text (list 'wceq there (in-arena (offset k))))) '(by lia))
							(list 'g (str (text (list 'wceq there (in-arena (offset k)))) " → " (text (list 'wceq (list 'yw_get 'M there) (list 'yw_get 'M (in-arena (offset k)))))) '(by congr))
							(list 'w (str (text both) " → " (text word))
								(list 'mEqTrd '(Lsyl c anr) (list 'mEqTrd '(Lsyl g (Lsyl n (Lsyl anl (Lsyl anl anl)))) (list 'Lsyl (name-with "yj_row_at_" k) '(Lsyl anr anl)))))
							(list 'a (str (text both) " → " (text (list-ref case-wffs i))) (if (= k branch-op) '(iand anr w) '(iand anr (iand f w))))
							(list 'z (str (text both) " → " (text (any-of case-wffs))) (path i (length cases) 'a))
							'z)))))
		(define op-list (map car the-rows))
		(define F (add-decls F (zip op-row (iota 0 1 (length op-list)) op-list)))
		(theorem F yj_between ((X K N class) (n #"pNat K") (u #"pNat X ∧ paLT X N → ¬ paLT K X")) #"(pNat X ∧ ¬ paLT X K) ∧ paLT X N → X = K"
			(proof (p #"(pNat X ∧ pNat K) ∧ (¬ paLT X K ∧ ¬ paLT K X) → X = K" yz_point) (by taut n u p)))
		(define (not-above k)
			(named (name-with "yj_below_" k) 'local '((X class)) (str "pNat X ∧ paLT X (" (text (num (+ k 1))) ") → ¬ paLT (" (text (num k)) ") X") '(:steps (by lia :cert ((0 1))))))
		(define F (add-decls F (map not-above op-list)))
		# yj_go_from_LO: an op in this range
		(define (range r)
			(define lo (car r))
			(define hi (cdr r))
			(define H (list 'wa P (list 'wa (list 'yl_le (num lo) op) (list 'yl_le op (num hi)))))
			(define (below k) (text (list 'paLT op (num k))))
			(define (sname k) (name-with "s" k))
			(named (name-with "yj_go_from_" lo) 'local '((L M A class)) (str (text H) " → yj_go_rows L M A")
				(cons ':steps
					(append
						(list
							(list 'l (str (text (list 'yl_le (num lo) op)) " → (pNat (" (text (num lo)) ") ∧ pNat (" (text op) ")) ∧ ¬ " (below lo)) 'Lid)
							(list 'h (str (text (list 'yl_le op (num hi))) " → (pNat (" (text op) ") ∧ pNat (" (text (num hi)) ")) ∧ ¬ " (text (list 'paLT (num hi) op))) 'Lid)
							(list 'u (str "pNat (" (text op) ") ∧ ¬ " (text (list 'paLT (num hi) op)) " → " (below (+ hi 1))) '(by lia :cert ((0 1))))
							(list (sname lo) (str (text H) " → " (below lo) " → yj_go_rows L M A") '(by taut l)))
						(foldr
							(λ (k r)
								(ilist
									(list (name-with "z" k) (str "(pNat (" (text op) ") ∧ ¬ " (below k) ") ∧ " (below (+ k 1)) " → " (text (list 'wceq op (num k)))) (list 'yj_between (bkM-nat k) (name-with "yj_below_" k)))
									(list (name-with "r" k) (str (text P) " ∧ " (text (list 'wceq op (num k))) " → yj_go_rows L M A") (name-with "yj_go_op_" k))
									(list (sname (+ k 1)) (str (text H) " → " (below (+ k 1)) " → yj_go_rows L M A") (list 'by 'taut 'l (sname k) (name-with "z" k) (name-with "r" k))) r))
							(list (list 'by 'taut 'h 'u (sname (+ hi 1)))) (iota lo 1 (+ hi 1)))))))
		(define F (add-decls F (map range ops)))
		(define F
			(add-decls F
				(list
					(named 'yj_go_ops 'local '((L M A class)) (str (text (list 'wa P (list 'yv_op op))) " → yj_go_rows L M A")
						(cons ':steps
							(append (list (list 'd (str (text (list 'yv_op op)) " → " (text (op-wff op ops))) 'Lid))
								(append (map (λ (r) (list (name-with "o" (car r)) (str (text (list 'wa P (list 'wa (list 'yl_le (num (car r)) op) (list 'yl_le op (num (cdr r)))))) " → yj_go_rows L M A") (name-with "yj_go_from_" (car r)))) ops)
									(list (append '(by taut d) (map (λ (r) (name-with "o" (car r))) ops))))))))))
		(define run '(A In Stop Blocks Count Opens Opens_end Out End Source class))
		(define F
			(add-decls F
				(list
					(named 'yj_go_table 'pub
						(list '(Q wff) (append '(M L) run) '(m "Q → yi_memory M") '(p1 "Q → yb_bits u40 A") '(s "Q → yv_state M A In Stop Blocks Count Opens Opens_end Out End Source")
							'(f "Q → yv_at_go M A In Stop Blocks Count Opens Opens_end Out End Source") '(r "Q → yj_rows L Source A") '(t "Q → yj_tables Source M A") (list 'o (str "Q → " (text (list 'yv_op op)))))
						(str "Q → " (text (any-of case-wffs)))
						(list ':steps
							(list 'g (str "Q → " (text (list 'wa waits '(pNat A)))) '(yj_go_facts m p1 s f))
							'(n "Q → pNat A" (Lsyl anr g))
							'(w "Q → yj_rows L M A" (yj_rows_then n r t))
							(list 'k (str "Q → " (text (list 'wa P (list 'yv_op op)))) '(iand (iand (iand n (Lsyl anl g)) w) o))
							'(z "Q → yj_go_rows L M A" (Lsyl yj_go_ops k))
							'z)))))
		(define mm0 (decls-text F '("kept.mm0") "Written by `../tests/safe.sh`: the rows of the table `rows` while it is as at the start"))
))
