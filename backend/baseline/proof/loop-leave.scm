# The record of `exit` at `next`
#
#   (no-let-theorems NAME K)   no `let` has the number K: lc_let_not_NAME
#   lc_read_exit               what follows from its name and from what is behind the body follows
(define-library (backend baseline proof loop-leave)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-words) record-words)
		(only (backend baseline proof loop-kinds) small at-sets here word-at kinds-classes small-reading let-body is-nat nats-2 Q1 Q2 R0)
		(prefix (only (backend baseline proof loop-ops) set-of binary-unfold binary-is goal all-binary number-list not-these record-vars reads is) ops:)
		(prefix (only (backend baseline proof loop-kinds) F) backend/baseline/proof/loop-kinds:))
	(export F exit-at no-let-theorems vars zs-to lift put words)
	(begin
		(define F (unit "backend/baseline/proof/loop-leave"))
		(import-unit F backend/baseline/proof/loop-kinds:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define vars '(nj nn na nb nc nd nv))
		(define (zs-to n) (map (λ (k) (sym "z" (dec k))) (iota 1 1 (+ n 1))))
		(define (lift k h) (if (= k 0) h (list 'yz_lift (lift (- k 1) h))))
		(define put "(br_put nj nn na nb nc nd nv)")
		(define exit-words '("#22" "#0" "#0" "c" "#0" "#0" "#0"))
		(define exit-put (cat "(br_put" (apply cat (map (λ (w) (cat " " w)) exit-words)) ")"))
		(define words (small record-words))
		(define words-q (small (list->string (map (λ (c) (if (eq? c #\U) #\q c)) (string->list record-words))))) # the next record at q
		# the record is that of `exit` of the name Y, and behind it there is what `lc_after` says, with the open ARMS and their number
		(define (exit-at arms)
			(cat "((sx_isNat y ∧ k = (linux_amd64_exit (natv y))) ∧ (" (word-at R0 32) " = natv y ∧ " (word-at R0 16) " = mz)) ∧ (lc_after O W Y F " arms " q d ∧ (q = pAdd p #64 ∧ ¬ paLT Stop (pAdd " R0 " #64)))"))
		(define number (cat here " = #22"))
		(define after "lc_after O W Y F V N q d")
		(define facts "(k = linux_amd64_exit c ∧ br_long g c) ∧ br_record O p (br_put #22 mz mz c mz mz mz) mz q")
		(define exits (cat "∃ q (∃ c (" facts ") ∧ " after ")"))
		(define C0 (cat "((Q ∧ " after ") ∧ (" facts "))"))
		(define C1 (cat "(" C0 " ∧ (" exit-put " = " put " ∧ (" nats-2 ")))"))
		(define C2 (cat "(" C1 " ∧ " (is-nat "y" "nb") ")"))
		(define same (cat "((#22 = nj ∧ #0 = nn) ∧ #0 = na) ∧ ((c = nb ∧ #0 = nc) ∧ (#0 = nd ∧ #0 = nv))"))
		(define op-names '(n m a b c k l o q u s i w v wa wb e g h j))
		(define op-sets '(x f r t nj nn na nb nc nd nv set))
		# no `let` has the number K, which is that of NAME
		(define (no-let-theorems name k)
			(define (is-k x) (cat x " = #" (dec k)))
			(let ((not-binary (ops:not-these k ops:all-binary)) (not-other (ops:not-these k (cons 1 ops:number-list))))
				(list
					(apply lemma (append (list (sym "lc_binary_" name) 'local '((nj nn f nb nc n m set)) (cat (is-k "nj") " → ¬ br_binary nj nn f nb nc n m")) (cons ops:binary-unfold (append (car not-binary) (list (append '(by taut unf) (cdr not-binary)))))))
					(apply lemma (append (list (sym "lc_op_not_" name) 'local (list '(W G class) op-sets (append '(bound) (append op-names '(set)))) (cat ops:reads ops:is " → ¬ " (is-k "nj")))
						(append (car not-other)
							(list (list 'rd (cat ops:reads ops:is " → " ops:goal) (ilist '!! 'lc_op_reads op-names)) (list 'b1 (cat (is-k "nj") " → ¬ br_binary nj nn f nb nc n m") (sym "lc_binary_" name))
								(list 'l2 (cat ops:binary-is " → ¬ " (is-k "nj")) '(by taut b1)) (list 'l3 (cat "∃ n ∃ m " ops:binary-is " → ¬ " (is-k "nj")) '(!! eex n (!! eex m l2)))
								(append '(by taut rd l3) (cdr not-other))))))
					(lemma (sym "lc_let_not_" name) 'local
						(append (list '(Q R wff) kinds-classes at-sets (append '(bound) (append '(x f h r t u) (append vars (append (zs-to 20) '(set))))))
							(append small-reading (list (list 'at (cat "Q → " (is-k here))))))
						"Q → lc_reads_let O W Y F V N k g p d → R"
						(list 'le (cat "lc_reads_let O W Y F V N k g p d → ∃ x ∃ f ∃ h ∃ r ∃ t ∃ u (" let-body ")") 'Lid)
						(list 'rs (cat "br_record O p r mz u → ∃ nj ∃ nn ∃ na ∃ nb ∃ nc ∃ nd ∃ nv (" ops:is " ∧ (" nats-2 "))") (ilist '!! 'lc_record_some vars))
						(list 'c0 (cat ops:is " → (br_record O p r mz u ↔ br_record O p " put " #0 u)") '(by congr)) (list 'rc (cat Q2 " → br_record O p " put " #0 u") '(by taut c0))
						(list 'ws (cat Q2 " → " words) (ilist '!! 'lc_record_words (append (zs-to 15) (list 'src 'o 'i0 (lift 2 'rd) (lift 2 'np) 'rc))))
						(list 'j (cat here " = nj ∧ " (is-k here) " → " (is-k "nj")) '(mEqTrd (opsSym anl) anr)) (list 'rx (cat "br_op W g x f r t → " ops:is " → ¬ " (is-k "nj")) (ilist '!! (sym "lc_op_not_" name) (zs-to 20)))
						(list 'e6 (cat Q2 " → R") '(by taut ws j rx at))
						(list 'e7 (cat Q1 " → ∃ nj ∃ nn ∃ na ∃ nb ∃ nc ∃ nd ∃ nv (" ops:is " ∧ (" nats-2 ")) → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e6) vars))
						(list 'e8 (cat Q1 " → R") '(by taut e7 rs)) (list 'e9 (cat "Q → ∃ x ∃ f ∃ h ∃ r ∃ t ∃ u (" let-body ") → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e8) '(x f h r t u)))
						'(by taut le e9)))))
		(define F (add-decls F (no-let-theorems "exit" 22)))
		(define F
			(add-decls F
				(list
					(lemma 'lc_read_exit 'local
						(append (list '(Q R wff) kinds-classes at-sets (append '(bound) (append '(q c y) (append vars (append (zs-to 20) '(set))))))
							(append small-reading (list '(bd "Q → lc_body O W Y F V N k g p d") (list 'at (cat "Q → " number)) (list 'to (cat "Q ∧ (" (exit-at "V N") ") → R")))))
						"Q → R"
						(list 'l0 "Q → lc_reads_let O W Y F V N k g p d → R" (ilist '!! 'lc_let_not_exit (append '(z1 z2 z3 z4 z5 z6) (append vars (append '(q c y) (append '(z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 w1 w2 w3) '(src o i0 rd np at)))))))
						# its words
						(list 'rs (cat "br_record O p " exit-put " mz q → ∃ nj ∃ nn ∃ na ∃ nb ∃ nc ∃ nd ∃ nv (" exit-put " = " put " ∧ (" nats-2 "))") (ilist '!! 'lc_record_some vars))
						(list 'pa (cat exit-put " = " put " → " same) (cons 'lc_put_all (append (map ops:set-of exit-words) '(xSetS xSetS xSetS xSetS xSetS xSetS xSetS))))
						(list 'c0 (cat exit-put " = " put " → (br_record O p " exit-put " mz q ↔ br_record O p " put " #0 q)") '(by congr)) (list 'rc (cat C1 " → br_record O p " put " #0 q") '(by taut c0))
						(list 'ws (cat C1 " → " words-q) (ilist '!! 'lc_record_words (append (zs-to 15) (list 'src 'o 'i0 (lift 3 'rd) (lift 3 'np) 'rc))))
						# the name
						'(cn "c = nb ∧ natv y = nb → c = natv y" (mEqTrd anl (opsSym anr))) '(ck "c = natv y → (k = linux_amd64_exit c ↔ k = linux_amd64_exit (natv y))" (by congr)) (list 'c3 (cat (word-at R0 32) " = nb ∧ natv y = nb → " (word-at R0 32) " = natv y") '(mEqTrd anl (opsSym anr)))
						(list 'p1 (cat C2 " → (sx_isNat y ∧ k = (linux_amd64_exit (natv y))) ∧ (" (word-at R0 32) " = natv y ∧ " (word-at R0 16) " = mz)") '(by taut ws pa cn ck c3))
						(list 'p2 (cat C2 " → " after " ∧ (q = pAdd p #64 ∧ ¬ paLT Stop (pAdd " R0 " #64))") '(by taut ws)) (list 'p3 (cat C2 " → R") '(Lsyl to (iand (Lsyl (Lsyl (Lsyl anl anl) anl) anl) (iand p1 p2))))
						(list 'n1 "pNat nb → ∃ y (sx_isNat y ∧ natv y = nb)" '(!! abl_natOf y)) (list 'e1 (cat C1 " → ∃ y " (is-nat "y" "nb") " → R") '(!! opsElim y (exp p3))) (list 'e2 (cat C1 " → R") '(by taut e1 n1))
						(list 'e3 (cat C0 " → ∃ nj ∃ nn ∃ na ∃ nb ∃ nc ∃ nd ∃ nv (" exit-put " = " put " ∧ (" nats-2 ")) → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e2) vars)) (list 'e4 (cat C0 " → R") '(by taut e3 rs))
						(list 'e5 (cat "(Q ∧ " after ") → ∃ c (" facts ") → R") '(!! opsElim c (exp e4))) (list 'e6 (cat "Q ∧ (∃ c (" facts ") ∧ " after ") → R") '(by taut e5)) (list 'e7 (cat "Q → " exits " → R") '(!! opsElim q (exp e6)))
						(list 'ks (cat "Q → (lc_reads_let O W Y F V N k g p d ∨ ((" here " = #20 ∨ " here " = #21) ∨ (" number " ∧ " exits "))) ∨ (((" here " = #14 ∨ " here " = #15) ∨ " here " = #127) ∨ " here " = #19)") '(!! lc_kinds q c src o i0 rd np bd))
						(list 'd20 (cat number " → ¬ " here " = #20") (list 'lc_not_number (bkM-ne 22 20))) (list 'd21 (cat number " → ¬ " here " = #21") (list 'lc_not_number (bkM-ne 22 21))) (list 'd14 (cat number " → ¬ " here " = #14") (list 'lc_not_number (bkM-ne 22 14)))
						(list 'd15 (cat number " → ¬ " here " = #15") (list 'lc_not_number (bkM-ne 22 15))) (list 'd127 (cat number " → ¬ " here " = #127") (list 'lc_not_number (bkM-ne 22 127))) (list 'd19 (cat number " → ¬ " here " = #19") (list 'lc_not_number (bkM-ne 22 19)))
						'(by taut ks at l0 e7 d20 d21 d14 d15 d127 d19)))))
		))
