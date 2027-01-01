# The record of a branch at `next`
#
#   lc_read_branch             what follows from its name, its arms, and what is behind them follows
(define-library (backend baseline proof loop-parted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-kinds) at-sets here word-at kinds-classes small-reading is-nat nats-2 R0)
		(only (backend baseline proof loop-leave) no-let-theorems vars zs-to lift put words)
		(prefix (only (backend baseline proof loop-ops) set-of) ops:)
		(prefix (only (backend baseline proof loop-leave) F) backend/baseline/proof/loop-leave:))
	(export F branch-at body-sets)
	(begin
		(define F (unit "backend/baseline/proof/loop-parted"))
		(import-unit F backend/baseline/proof/loop-leave:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (first-of k) (cat "br_word O p mz #" (dec k)))
		(define (at-first k) (cat here " = #" (dec k)))
		(define number (at-first 19))
		(define at-p " O W Y F V N k g p d")
		(define (arms open) (cat "((lc_derives O W (br_is_body u d g k1 q1 d1) ∧ lc_derives O W (br_is_blocks q1 d1 q2 d2)) ∧ lc_body O W Y F " open " k2 g q2 d2)"))
		# the record is that of a branch on the name Y, and behind it there are the 1st arm K1, blocks, and the 2nd arm K2
		(define (branch-at open)
			(cat "((((sx_isNat y ∧ k = (yb_branch (natv y) k1 k2)) ∧ ((" (word-at R0 32) " = natv y ∧ " (word-at R0 16) " = mz) ∧ pr (natv y) (yb_bv u1) ∈ g)) ∧ " (arms open) ") ∧ (u = pAdd p #64 ∧ ¬ paLT Stop (pAdd " R0 " #64)))"))
		(define record-put "(br_put #19 #0 #0 x #0 #0 #0)")
		(define facts (cat "(k = yb_branch x k1 k2 ∧ (pr x (yb_bv u1) ∈ g ∧ br_record O p " record-put " mz u))"))
		(define body (cat "(" facts " ∧ " (arms "V N") ")"))
		(define C0 (cat "(Q ∧ " body ")"))
		(define C1 (cat "(" C0 " ∧ (" record-put " = " put " ∧ (" nats-2 ")))"))
		(define C2 (cat "(" C1 " ∧ " (is-nat "y" "nb") ")"))
		(define same "((#19 = nj ∧ #0 = nn) ∧ #0 = na) ∧ ((x = nb ∧ #0 = nc) ∧ (#0 = nd ∧ #0 = nv))")
		(define body-sets '(x k1 k2 u q1 d1 q2 d2))
		(define exit-case "∃ q (∃ c ((k = linux_amd64_exit c ∧ br_long g c) ∧ br_record O p (br_put #22 mz mz c mz mz mz) mz q) ∧ lc_after O W Y F V N q d)")
		(define others '(20 21 22 14 15 127))
		(define (some vars s) (foldr (λ (v r) (cat "∃ " (symbol->string v) " " r)) s vars))
		(define F (add-decls F (no-let-theorems "branch" 19)))
		(define F
			(add-decls F
				(list
					(lemma 'lc_record_cg 'local '((O P A B U class)) "A = B → (br_record O P A mz U ↔ br_record O P B #0 U)" '(by congr))
					(lemma 'lc_branch_cg 'local '((X Y K M N class)) "X = Y → (K = yb_branch X M N ↔ K = yb_branch Y M N)" '(by congr))
					(lemma 'lc_bit_cg 'local '((X Y G class)) "X = Y → (pr X (yb_bv u1) ∈ G ↔ pr Y (yb_bv u1) ∈ G)" '(by congr))
					(apply lemma
						(append
							(list 'lc_read_branch 'local
								(append (list '(Q R wff) kinds-classes at-sets (append '(bound) (append body-sets (append '(y q c) (append vars (append (zs-to 20) '(set)))))))
									(append small-reading (list (list 'bd (cat "Q → lc_body" at-p)) (list 'at (cat "Q → " number)) (list 'to (cat "Q ∧ " (branch-at "V N") " → R")))))
								"Q → R")
							(append
								(foldr append '()
									(map (λ (k) (list (list (sym "f" (dec k)) (cat "Q → " (first-of k) " → " (at-first k)) '(!! lc_at_next z1 z2 z3 z4 z5 z6 z7 src o i0 rd np)) (list (sym "d" (dec k)) (cat number " → ¬ " (at-first k)) (list 'lc_not_number (bkM-ne 19 k))))) others))
								(list
									# it is no other record
									(list 'rs (cat "lc_body" at-p " → (lc_reads_end" at-p " ∨ lc_reads_let" at-p ") ∨ (lc_reads_do" at-p " ∨ lc_reads_branch" at-p ")") 'lc_body_reads)
									(list 'dn (cat "lc_reads_do" at-p " → ((" (first-of 14) " ∨ " (first-of 15) ") ∨ " (first-of 127) ")") '(!! lc_reads_do_number z15 z16 z13 z14 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12))
									(list 'en (cat "lc_reads_end" at-p " → (" (first-of 20) " ∨ " (first-of 21) ") ∨ (" (first-of 22) " ∧ " exit-case ")") '(!! lc_reads_end_number q c z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12))
									(list 'ln (cat "Q → lc_reads_let" at-p " → R") (ilist '!! 'lc_let_not_branch (append (zs-to 6) (append vars (append '(z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 x k1 k2 u q1 d1) '(src o i0 rd np at))))))
									(list 'bu (cat "lc_reads_branch" at-p " → " (some body-sets body)) 'Lid)
									# its words
									(list 'rx (cat "br_record O p " record-put " mz u → " (some vars (cat "(" record-put " = " put " ∧ (" nats-2 "))"))) (ilist '!! 'lc_record_some vars))
									(list 'pa (cat record-put " = " put " → " same) (cons 'lc_put_all (append (map ops:set-of '("#19" "#0" "#0" "x" "#0" "#0" "#0")) '(xSetS xSetS xSetS xSetS xSetS xSetS xSetS))))
									(list 'c0 (cat record-put " = " put " → (br_record O p " record-put " mz u ↔ br_record O p " put " #0 u)") 'lc_record_cg) (list 'r0 (cat C0 " → br_record O p " record-put " mz u") '(Lsyl (Lsyl anr anr) (Lsyl anl anr))) (list 'rc (cat C1 " → br_record O p " put " #0 u") '(by taut r0 c0))
									(list 'ws (cat C1 " → " words) (ilist '!! 'lc_record_words (append (zs-to 15) (list 'src 'o 'i0 (lift 2 'rd) (lift 2 'np) 'rc))))
									# the name
									'(cn "x = nb ∧ natv y = nb → x = natv y" (mEqTrd anl (opsSym anr))) '(ck "x = natv y → (k = yb_branch x k1 k2 ↔ k = yb_branch (natv y) k1 k2)" lc_branch_cg) '(ct "x = natv y → (pr x (yb_bv u1) ∈ g ↔ pr (natv y) (yb_bv u1) ∈ g)" lc_bit_cg) (list 'c3 (cat (word-at R0 32) " = nb ∧ natv y = nb → " (word-at R0 32) " = natv y") '(mEqTrd anl (opsSym anr)))
									(list 'p1 (cat C2 " → (sx_isNat y ∧ k = (yb_branch (natv y) k1 k2)) ∧ ((" (word-at R0 32) " = natv y ∧ " (word-at R0 16) " = mz) ∧ pr (natv y) (yb_bv u1) ∈ g)") '(by taut ws pa cn ck ct c3))
									(list 'p2 (cat C2 " → u = pAdd p #64 ∧ ¬ paLT Stop (pAdd " R0 " #64)") '(by taut ws)) (list 'p3 (cat C2 " → " (arms "V N")) '(Lsyl (Lsyl anr anr) (Lsyl anl anl))) (list 'p4 (cat C2 " → R") '(Lsyl to (iand (Lsyl (Lsyl anl anl) anl) (iand (iand p1 p3) p2))))
									(list 'n1 "pNat nb → ∃ y (sx_isNat y ∧ natv y = nb)" '(!! abl_natOf y)) (list 'e1 (cat C1 " → ∃ y " (is-nat "y" "nb") " → R") '(!! opsElim y (exp p4))) (list 'e2 (cat C1 " → R") '(by taut e1 n1))
									(list 'e3 (cat C0 " → " (some vars (cat "(" record-put " = " put " ∧ (" nats-2 "))")) " → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e2) vars)) (list 'e4 (cat C0 " → R") '(by taut e3 rx r0))
									(list 'e5 (cat "Q → " (some body-sets body) " → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e4) body-sets))
									(append '(by taut bd at rs dn en ln bu e5) (foldr (λ (k r) (ilist (sym "f" (dec k)) (sym "d" (dec k)) r)) '() others)))))))))
		))
