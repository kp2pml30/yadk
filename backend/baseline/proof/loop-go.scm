# The invariant at `go` and at `flush`, where the record is read: `lc_go`
#
#   lc_record_same, lc_body_same   the words of any record in a memory with the input are those of the source, and it ends in the input
#   lc_go_from                 the way from `next` keeps what holds of an open body
#   lc_inside_case             what there is of `lc_next` in an open body
#   lc_taken_op, lc_taken_behind  the op of the record, and where the next one is behind a record without a list
#   lc_go_case                what an op has of `lc_go` where no comparison waits
(define-library (backend baseline proof loop-go)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-ne)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof regs-calls) field-at field-area outs)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(only (backend baseline proof states) sets variables-of)
		(only (backend baseline proof closed) block-of)
		(only (backend baseline proof loop-way) facts-at found bits-A)
		(only (backend baseline proof loop-body) state-text)
		(prefix (only (backend baseline proof loop-body) F) backend/baseline/proof/loop-body:))
	(export F go-state go-inside go-facts letters mine rename all-sets inside in-place)
	(begin
		# S with the words of TABLE replaced
		(define (rename table s)
			(define (out w) (let* ((x (list->string (reverse w))) (p (find (λ (p) (equal? (car p) x)) table))) (string->list (if p (cadr p) x))))
			(let loop ((cs (string->list s)) (w '()) (done '()))
				(cond
					((null? cs) (list->string (reverse (append (reverse (out w)) done))))
					((memq (car cs) (string->list " ()")) (loop (cdr cs) '() (cons (car cs) (append (reverse (out w)) done))))
					(else (loop (cdr cs) (cons (car cs) w) done)))))
		(define F (unit "backend/baseline/proof/loop-go"))
		(import-unit F backend/baseline/proof/loop-body:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (over vs s) (foldr (λ (v s) (list '!! 'opsElim v s)) (list 'exp s) vs))
		(define (out-of vs s) (foldr (λ (v s) (list '!! 'eex v s)) s vs))
		(define (some vs) (apply cat (map (λ (v) (cat "∃ " (symbol->string v) " ")) vs)))

		# --The definitions
		(define offsets '(0 8 16 24 32 40 48 56))
		(define (word-of m r k) (cat "(yw_get " m " " (if (= k 0) r (cat "(pAdd " r " #" (dec k) ")")) ")"))
		(define (source-word k) (word-of "Source" "(pAdd In p)" k))
		(define (item m s r) (cat "lc_item " m " A" (apply cat (map (λ (k) (cat " " (word-of s r k))) offsets)) " (pAdd " r " #64)"))
		(define (behind s p r) (cat "(pAdd (pAdd " p " #64) (pMul " (word-of s r 16) " #8))"))
		(define digits (map (λ (k) (list (cat "#" (dec k)) (cat "(" (term->text (num k)) ")"))) (append offsets '(64)))) # a definition has no decimal numerals
		(def F pub lc_taken ((S G M A P T class)) wff (rename digits (cat (item "M" "S" "(pAdd G P)") " ∧ T = " (behind "S" "P" "(pAdd G P)"))))
		(def F pub lc_go ((O W Y F Z G A H B C U J S M class) (dummy v n s d q i p k g l r x set)) wff
			"∃ v ∃ n ∃ s ∃ d ∃ q ∃ i ((lc_state O W Y F Z G A H B C U J M v n s d q i u1 ∧ paLT i (pAdd blc_most u1000)) ∧ ∃ p ∃ k ∃ g ∃ l ∃ r ∃ x (((pNat p ∧ lc_taken S G M A p q) ∧ (lc_body O W Y F v n k g p d ∧ lc_held M A k g l x)) ∧ ((rl_regs M A r ∧ rbe_Regs r) ∧ lc_open W M A H B C U Z s v d (single_class (rbe_node l r x i)))))")

		# --What layer 1 knows at `go`, in the letters of the invariant
		(define letters '(("K" "All") ("E" "Exit") ("J" "Ends") ("H" "Tr") ("Blocks" "C") ("Count" "(natv Z)") ("Opens" "U") ("Opens_end" "J") ("Out" "H")))
		(define (mine t) (rename letters (term->text t)))
		(define go-facts
			(let ((facts (facts-at 'go 'M '(A))))
				(list (list 'kn (cat "Q → " (mine facts)) (list 'Lsyl (list 'ax_mp 'l (ilist '!! 'lk_go (append (sets (variables-of (block-of 'go))) '(su sh)))) 'inn))
					'(m "Q → yi_memory M" (Lsyl anl kn)) (list 's (cat "Q → yv_state M A" run-text) '(Lsyl (Lsyl anl anr) kn)) (list 'b "Q → yb_bits u40 A" (list 'Lsyl (found facts bits-A) 'kn)))))

		# --Any record
		(define (R k) (if (= k 0) "(pAdd In P)" (cat "(pAdd (pAdd In P) #" (dec k) ")")))
		(define (of-8 x) (cat "((" (x 0) " ∧ " (x 1) ") ∧ (" (x 2) " ∧ " (x 3) ")) ∧ ((" (x 4) " ∧ " (x 5) ") ∧ (" (x 6) " ∧ " (x 7) "))"))
		(define (iand-8 x) (let ((two (λ (k) (list 'iand (x k) (x (+ k 1)))))) (list 'iand (list 'iand (two 0) (two 2)) (list 'iand (two 4) (two 6)))))
		(define (path-8 j from)
			(define (side x from) (list 'Lsyl (if x 'anr 'anl) from))
			(side (odd? j) (side (odd? (quotient j 2)) (side (odd? (quotient j 4)) from))))
		(define all-8 '(0 1 2 3 4 5 6 7))
		(define (same-word j) (cat (word-of "M" "(pAdd In P)" (* 8 j)) " = " (word-of "Source" "(pAdd In P)" (* 8 j))))
		(define in-place (cat "((" (of-8 same-word) ") ∧ (¬ paLT Stop (pAdd (pAdd In P) #64) ∧ pNat " (word-of "Source" "(pAdd In P)" 16) "))"))
		(define inner (cat "(X = br_put i n a b c d v ∧ (" (of-8 (λ (j) (cat "br_word O P #" (dec j) " " (list-ref '("i" "n" "E" "a" "b" "c" "d" "v") j)))) "))"))
		(define under (cat "(Q ∧ " inner ")"))
		(define reading '((src "yi_memory Source") (o "bytes_seq O Y") (i0 "lc_moved O In Source ∧ Stop = pAdd In Y") (rd "Q → yj_read Source M A In Stop") (np "Q → pNat In ∧ pNat P")))
		(define reading-classes '(M O In Stop Source A Y P class))
		(define seven '(i n a b c d v))

		(define F
			(add-decls F
				(list
					(lemma 'lc_read_self 'local '((Q wff) (Source A In Stop class)) "Q → yj_read Source Source A In Stop" '(iand (iand yv_alike_self (iand yv_alike_self (iand yv_alike_self yv_alike_self))) yv_alike_self))
					(lemma 'lc_word_same 'local
						(append (list '(Q wff) (append '(J X E) reading-classes) '(bound a v z k b c j set)) (append reading '((w "Q → br_word O P J X") (jn "pNat J") (e "Q → pAdd In (pAdd P (pMul u8 J)) = E"))))
						"Q → (yw_get M E = yw_get Source E ∧ ¬ paLT Stop (pAdd E u8)) ∧ pNat (yw_get Source E)"
						'(rs "Q → yj_read Source Source A In Stop" lc_read_self)
						'(g1 "Q → yw_get M E = X ∧ ¬ paLT Stop (pAdd E u8)" (!! lc_word_read a v z k b c j src o i0 rd np w jn e)) '(g2 "Q → yw_get Source E = X ∧ ¬ paLT Stop (pAdd E u8)" (!! lc_word_read a v z k b c j src o i0 rs np w jn e))
						'(d "br_word O P J X → (mem_raw_size u8 ∧ bytes_seq (bytes_slice O (pAdd P (pMul u8 J)) u8) u8) ∧ (yb_bits (pMul u8 u8) X ∧ bytes_slice O (pAdd P (pMul u8 J)) u8 = mem_raw_le u8 X)" Lid)
						'(nx "Q → pNat X" (yz_nat (Lsyl (Lsyl anl anr) (Lsyl d w)))) '(cg "yw_get Source E = X → (pNat (yw_get Source E) ↔ pNat X)" (by congr)) '(ns "Q → pNat (yw_get Source E)" (by taut g2 nx cg))
						'(iand (iand (mEqTrd (Lsyl anl g1) (opsSym (Lsyl anl g2))) (Lsyl anr g1)) ns))
					(apply lemma
						(append
							(list 'lc_record_same 'local (append (list '(Q wff) (append '(X E U) reading-classes) (list 'bound 'i 'n 'a 'b 'c 'd 'v 'e 'f 'g 'h 'j 'k 'm 'set)) reading) (cat "br_record O P X E U → Q → " in-place))
							(append
								(list
									(list 'unf (cat "br_record O P X E U → U = pAdd (pAdd P u40) (pMul u8 E) ∧ " (some seven) inner) 'Lid)
									(list 'ws (cat under " → " (of-8 (λ (j) (cat "br_word O P #" (dec j) " " (list-ref '("i" "n" "E" "a" "b" "c" "d" "v") j))))) '(Lsyl anr anr)))
								(append
									(foldr
										(λ (j r)
											(define (name s) (sym s (dec j)))
											(ilist
												(list (name "p") (cat "pNat In ∧ pNat P → pAdd In (pAdd P (pMul u8 #" (dec j) ")) = " (R (* 8 j))) '(by lia))
												(list (name "q") (cat under " → (" (same-word j) " ∧ ¬ paLT Stop (pAdd " (R (* 8 j)) " u8)) ∧ pNat " (word-of "Source" "(pAdd In P)" (* 8 j)))
													(list '!! 'lc_word_same 'e 'f 'g 'h 'j 'k 'm 'src 'o 'i0 '(yz_lift rd) '(yz_lift np) (path-8 j 'ws) (bkM-nat j) (list 'yz_lift (list 'Lsyl (name "p") 'np))))
												r))
										'() all-8)
									(list
										'(e1 "pNat In ∧ pNat P → pAdd (pAdd (pAdd In P) #56) u8 = pAdd (pAdd In P) #64" (by lia)) '(e2 "pAdd (pAdd (pAdd In P) #56) u8 = pAdd (pAdd In P) #64 → (paLT Stop (pAdd (pAdd (pAdd In P) #56) u8) ↔ paLT Stop (pAdd (pAdd In P) #64))" (by congr))
										(list 'en (cat under " → ¬ paLT Stop (pAdd (pAdd In P) #64)") '(by taut q7 np e1 e2))
										(list 'all (cat under " → " in-place) (list 'iand (iand-8 (λ (j) (list 'Lsyl '(Lsyl anl anl) (sym "q" (dec j))))) '(iand en (Lsyl anr q2))))
										(list 'l0 (cat inner " → Q → " in-place) '(exp (Lsyl all (iand anr anl))))
										(list 'l1 (cat (some seven) inner " → Q → " in-place) (out-of seven 'l0))
										'(by taut unf l1)))))))))

		# The record at the rest of a body, whatever it is
		(define (then-same record) (cat record " → Q → " in-place))
		(define one (append '(!! lc_record_same) (append '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14) '(src o i0 rd np))))
		(define jump-body "((K = yb_jump b a ∧ (pr b (pr s t) ∈ W ∧ br_goes G a s e)) ∧ br_record O P (br_put #20 mz mz b mz mz mz) e q)")
		(define ind-body "((K = yb_jumpInd c a ∧ (pr c (yb_code s) ∈ G ∧ br_goes G a s e)) ∧ br_record O P (br_put #21 mz mz c mz mz mz) e q)")
		(define exit-body "((K = linux_amd64_exit c ∧ br_long G c) ∧ br_record O P (br_put #22 mz mz c mz mz mz) mz q)")
		(define jumps (cat "((∃ b ∃ s ∃ t " jump-body " ∨ ∃ c ∃ s " ind-body ") ∧ br_names O P a e)"))
		(define let-case "((K = yb_let x f k ∧ (br_op W G x f r t ∧ br_record O P r mz u)) ∧ lc_body O W Y F V N k (yb_set G x t) u D)")
		(define do-case "((K = yb_do f k ∧ (br_do G f r ∧ br_record O P r mz u)) ∧ lc_body O W Y F V N k G u D)")
		(define branch-case
			"((K = yb_branch x k j ∧ (pr x (yb_bv u1) ∈ G ∧ br_record O P (br_put (Tb1 (Tb1 u4)) mz mz x mz mz mz) mz u)) ∧ ((lc_derives O W (br_is_body u D G k v c) ∧ lc_derives O W (br_is_blocks v c h b)) ∧ lc_body O W Y F V N j G h b))")
		(define body-sets '(K G P D set))
		(define (reads name theorem vars body record) # the steps for 1 case of `lc_body_reads`
			(list
				(list (sym name "_r") (cat record " → Q → " in-place) one)
				(list (sym name "_l") (cat body " → Q → " in-place) (list 'by 'taut (sym name "_r")))
				(list (sym name "_x") (cat (some vars) body " → Q → " in-place) (out-of vars (sym name "_l")))
				(list (sym name "_u") (cat theorem " O W Y F V N K G P D → " (some vars) body) 'Lid)))
		(define F
			(add-decls F
				(list
					(apply lemma
						(append
							(list 'lc_body_same 'local
								(append (list '(Q wff) '(M O In Stop Source A Y W F V N class) body-sets '(bound x f k r t u j v c h b q a e s y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 set)) (append reading '((bd "Q → lc_body O W Y F V N K G P D"))))
								(cat "Q → " in-place))
							(append (reads "let""lc_reads_let" '(x f k r t u) let-case "br_record O P r mz u")
								(append (reads "do""lc_reads_do" '(f k r u) do-case "br_record O P r mz u")
									(append (reads "branch""lc_reads_branch" '(x k j u v c h b) branch-case "br_record O P (br_put (Tb1 (Tb1 u4)) mz mz x mz mz mz) mz u")
										(list
											(list 'j1 (then-same "br_record O P (br_put #20 mz mz b mz mz mz) e q") one) (list 'j2 (then-same "br_record O P (br_put #21 mz mz c mz mz mz) e q") one) (list 'j3 (then-same "br_record O P (br_put #22 mz mz c mz mz mz) mz q") one)
											(list 'k1 (then-same jump-body) '(by taut j1)) (list 'k2 (then-same ind-body) '(by taut j2)) (list 'k3 (then-same exit-body) '(by taut j3))
											(list 'm1 (then-same (cat "∃ b ∃ s ∃ t " jump-body)) (out-of '(b s t) 'k1)) (list 'm2 (then-same (cat "∃ c ∃ s " ind-body)) (out-of '(c s) 'k2)) (list 'm3 (then-same (cat "∃ c " exit-body)) (out-of '(c) 'k3))
											(list 'm4 (then-same jumps) '(by taut m1 m2)) (list 'm5 (then-same (cat "∃ a ∃ e " jumps)) (out-of '(a e) 'm4))
											(list 'eu (cat "br_end O P W G K q → ∃ a ∃ e " jumps " ∨ ∃ c " exit-body) 'Lid) (list 'e1 (then-same "(br_end O P W G K q ∧ lc_after O W Y F V N q D)") '(by taut eu m5 m3))
											(list 'e2 (then-same "∃ q (br_end O P W G K q ∧ lc_after O W Y F V N q D)") (out-of '(q) 'e1)) '(e3 "lc_reads_end O W Y F V N K G P D → ∃ q (br_end O P W G K q ∧ lc_after O W Y F V N q D)" Lid)
											'(rs "lc_body O W Y F V N K G P D → (lc_reads_end O W Y F V N K G P D ∨ lc_reads_let O W Y F V N K G P D) ∨ (lc_reads_do O W Y F V N K G P D ∨ lc_reads_branch O W Y F V N K G P D)" lc_body_reads)
											(list 'b1 (then-same "lc_reads_end O W Y F V N K G P D") '(by taut e3 e2)) (list 'b2 (then-same "lc_reads_let O W Y F V N K G P D") '(by taut let_u let_x)) (list 'b3 (then-same "lc_reads_do O W Y F V N K G P D") '(by taut do_u do_x))
											(list 'b4 (then-same "lc_reads_branch O W Y F V N K G P D") '(by taut branch_u branch_x))
											'(by taut bd rs b1 b2 b3 b4))))))))))

		# --From `next` on. M is the memory there, N that where the record is read
		(define inside "((lc_body O W Y F v c k g p d ∧ lc_held M A k g s1 x) ∧ ((rl_regs M A r ∧ rbe_Regs r) ∧ lc_open W M A H B C U Z e v d (single_class (rbe_node s1 r x i))))")
		(define go-state "(lc_state O W Y F Z In A H B C U J M v c e d q i u1 ∧ paLT i (pAdd blc_most u1000))")
		(define (go-inside-of m held node) (cat "(((pNat p ∧ lc_taken Source In " m " A p q) ∧ (lc_body O W Y F v c k g p d ∧ " held ")) ∧ ((rl_regs " m " A r ∧ rbe_Regs r) ∧ lc_open W " m " A H B C U Z e v d (single_class (rbe_node " node " r x i))))"))
		(define go-inside (go-inside-of "M" "lc_types g x" "k")) # where no comparison waits
		(define waiting (go-inside-of "M" "lc_held M A k g s1 x" "s1"))
		(define ghosts '(v c e d p i k g s1 r x))
		(define zs '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16))
		(define way-written "(union_class (ym_window (pAdd A #8) #152) empty_class)")
		(define (kept x n) (list 'rl_get_same '(iand m mn) (field-area n 'ar 'nb) 'sw (outs (field-at n 'nb) (list (list 8 8 152 (list-ref (field-at 8 'nb) 3))) 'none)))
		(define (same x) (cat (f "N" x) " = " (f "M" x)))
		(define held-fields '(("held" . 12704) ("held_x" . 12712) ("held_y" . 12720) ("held_z" . 12728)))
		(define held-names (map car held-fields))
		(define (held-text m)
			(define (h x) (f m x))
			(cat "((" (h "held") " = mz ∧ (L = K ∧ lc_types G X)) ∨ ∃ x ∃ y ∃ z ∃ f ((((rbe_name x ∧ rbe_name y) ∧ rbe_name z) ∧ ((" (h "held_x") " = natv x ∧ " (h "held_y") " = natv y) ∧ " (h "held_z") " = natv z)) ∧ (((" (h "held") " = Tb1 u2 ∧ f = sx_bEq y z) ∨ ("
				(h "held") " = Tb0 (Tb1 u1) ∧ f = sx_bLtu y z)) ∧ ((L = yb_let (natv x) (sxd_op f) K ∧ sx_isList sxt_Bind X) ∧ lc_types G (sx_Cons (sx_bind x (sx_B1 sx_Z)) X)))))"))
		(define held-same (cat "((" (same "held") " ∧ " (same "held_x") ") ∧ (" (same "held_y") " ∧ " (same "held_z") "))"))
		(define read-hyps '((src "yi_memory Source") (ob "bytes_seq O Y") (i0 "lc_moved O In Source ∧ Stop = pAdd In Y")))
		(define rec "(yw_get M (pAdd A #8))")
		(define place (behind "Source" "p" "(pAdd In p)"))
		(define read-there (cat "(" (item "N" "Source" "(pAdd In p)") " ∧ (pNat q ∧ ¬ paLT q p)) ∧ yp_field N A blf_next = pAdd In q"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_held_cg_1 'local '((M N A K G L X class) (bound x y z f set)) (cat held-same " → lc_held M A K G L X → lc_held N A K G L X")
						(list 'u (cat "lc_held M A K G L X → " (held-text "M")) 'Lid) (list 'w (cat (held-text "N") " → lc_held N A K G L X") 'Lid)
						(list 'c (cat held-same " → (" (held-text "N") " ↔ " (held-text "M") ")") '(by congr)) '(by taut u w c))
					(lemma 'lc_open_moved 'local '((Q wff) (W M N A H B C U Z S V D P T class) (bound e l set) (o "Q → lc_open W M A H B C U Z S V D T") (le "Q → lc_less N S M S A H B C Z") (q "Q → lc_waiting V P ∧ lc_quads N M U P")) "Q → lc_open W N A H B C U Z S V D T"
						'(a "lc_waiting V P ∧ lc_quads N M U P → lc_arms_code W N H U Z V e l → lc_arms_code W M H U Z V e l" lc_arms_same)
						'(!! lc_open_step e l o le (iand (Lsyl (Lsyl anl anr) anr) (by taut q a))))
					(lemma 'lc_item_cg 'local '((M A E0 E1 E2 E3 E4 E5 E6 E7 E8 V0 V1 V2 V3 V4 V5 V6 V7 V8 class))
						"(((E0 = V0 ∧ E1 = V1) ∧ (E2 = V2 ∧ E3 = V3)) ∧ ((E4 = V4 ∧ E5 = V5) ∧ (E6 = V6 ∧ E7 = V7))) ∧ E8 = V8 → lc_item M A E0 E1 E2 E3 E4 E5 E6 E7 E8 → lc_item M A V0 V1 V2 V3 V4 V5 V6 V7 V8"
						'(c "(((E0 = V0 ∧ E1 = V1) ∧ (E2 = V2 ∧ E3 = V3)) ∧ ((E4 = V4 ∧ E5 = V5) ∧ (E6 = V6 ∧ E7 = V7))) ∧ E8 = V8 → (lc_item M A E0 E1 E2 E3 E4 E5 E6 E7 E8 ↔ lc_item M A V0 V1 V2 V3 V4 V5 V6 V7 V8)" (by congr)) '(by taut c))
					(lemma 'lc_place_behind 'local '((G P W class)) "(pNat G ∧ pNat P) ∧ pNat W → pAdd (pAdd (pAdd G P) #64) (pMul W #8) = pAdd G (pAdd (pAdd P #64) (pMul W #8))" '(by lia))
					(lemma 'lc_behind_nat 'local '((P W class)) "pNat P ∧ pNat W → pNat (pAdd (pAdd P #64) (pMul W #8)) ∧ ¬ paLT (pAdd (pAdd P #64) (pMul W #8)) P" '(iand (by lia) (by lia)))
					(lemma 'lc_short_go 'local '((I class)) "pNat I ∧ paLT I #2143289344 → paLT I (pAdd blc_most u1000)" '(l "pNat I ∧ paLT I #2143289344 → paLT I #2143293440" (by lia :cert ((0 1))))
						(list 'mo "pAdd blc_most u1000 = #2143293440" (bkM-add 2143289344 4096)) '(c "pAdd blc_most u1000 = #2143293440 → (paLT I (pAdd blc_most u1000) ↔ paLT I #2143293440)" (by congr)) '(by taut l mo c))
					# the record read from M, as the one in the source, and q the place behind it
					(apply lemma
						(append
							(list 'lc_go_record 'local
								(append '((O W Y F A In Stop Source M N class) (bound v c k g p d q set) (Q (wff v c k g p d q))) (cons (append '(bound) (append zs '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 set)))
									(append read-hyps
										(list '(rd "Q → yj_read Source M A In Stop") '(pin "Q → pNat In ∧ pNat p") '(bd "Q → lc_body O W Y F v c k g p d") (list 'nx (cat "Q → " rec " = pAdd In p"))
											(list 'it (cat "Q → " (item "N" "M" rec))) (list 'nn (cat "Q → " (f "N" "next") " = " (behind "M" rec rec))) (list 'qe (cat "Q → q = " (behind "Source" "p" "(pAdd In p)")))))))
								(cat "Q → " read-there)
								(list 'sa (cat "Q → " (rename '(("P" "p")) in-place)) (append '(!! lc_body_same) (append zs '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 src ob i0 rd pin bd)))))
							(append
								(append (map (λ (k) (list (sym "c" (dec k)) (cat rec " = pAdd In p → pAdd " rec " #" (dec k) " = pAdd (pAdd In p) #" (dec k)) '(by congr))) (cdr offsets))
									(map (λ (j)
											(define k (* 8 j))
											(list (sym "w" (dec k)) (cat "Q → " (word-of "M" rec k) " = " (source-word k)) (list 'mEqTrd (list 'yx_get_at (if (= k 0) 'nx (list 'Lsyl (sym "c" (dec k)) 'nx))) (list 'Lsyl (path-8 j '(Lsyl anl Lid)) 'sa))))
										all-8))
								(list
									(list 'nw (cat "Q → pNat " (source-word 16)) '(Lsyl (Lsyl anr anr) sa))
									(list 'e64 (cat rec " = pAdd In p → pAdd " rec " #64 = pAdd (pAdd In p) #64") '(by congr))
									(list 'ta (cat "Q → " (item "N" "Source" "(pAdd In p)")) (list 'sylc 'lc_item_cg (list 'iand (iand-8 (λ (j) (sym "w" (dec (* 8 j))))) '(Lsyl e64 nx)) 'it))
									(list 'bn (cat "pNat p ∧ pNat " (source-word 16) " → pNat " place " ∧ ¬ paLT " place " p") 'lc_behind_nat)
									(list 'cq (cat "q = " place " → (pNat q ∧ ¬ paLT q p ↔ pNat " place " ∧ ¬ paLT " place " p)") '(by congr)) '(pn "Q → pNat p" (Lsyl anr pin)) '(qn "Q → pNat q ∧ ¬ paLT q p" (by taut qe cq bn pn nw))
									(list 'c1 (cat rec " = pAdd In p ∧ " (word-of "M" rec 16) " = " (source-word 16) " → " (behind "M" rec rec) " = " (behind "Source" "(pAdd In p)" "(pAdd In p)")) '(by congr anl anr))
									(list 'lb (cat "(pNat In ∧ pNat p) ∧ pNat " (source-word 16) " → " (behind "Source" "(pAdd In p)" "(pAdd In p)") " = pAdd In " place) 'lc_place_behind)
									(list 'cr (cat "q = " place " → pAdd In " place " = pAdd In q") '(by congr (opsSym Lid)))
									'(nq "Q → yp_field N A blf_next = pAdd In q" (mEqTrd nn (mEqTrd (Lsyl c1 (iand nx w16)) (mEqTrd (Lsyl lb (iand pin nw)) (Lsyl cr qe)))))
									'(iand (iand ta qn) nq)))))
					(apply lemma
						(append
							(list 'lc_go_from 'local
								(append (list '(O W Y F Z B A In Stop C U J H End Source M N class) (append '(bound) (append ghosts '(q set))) (list 'Q (append '(wff) (append ghosts '(q)))) (append '(bound) (append zs '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 set))))
									(append (state-hyps "M")
										(append read-hyps
											(list (list 'rd "Q → yj_read Source M A In Stop") '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1")
												(list 'st (cat "Q → " state-text)) (list 'ins (cat "Q → " inside)) '(wy "Q → lc_way M N A") (list 'it (cat "Q → " (item "N" "M" rec))) (list 'nn (cat "Q → " (f "N" "next") " = " (behind "M" rec rec)))
												(list 'sn (cat "Q → yv_state N A" run-text)) (list 'lo (cat "Q → paLT (yw_sub u40 " (f "N" "pos") " " (f "N" "out") ") " (f "N" "longest"))) (list 'qe (cat "Q → q = " (behind "Source" "p" "(pAdd In p)")))))))
								"Q → lc_go O W Y F Z In A H B C U J Source N"
								(list 'sp "Q → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d p i u1)" 'st)
								'(ru "lc_rest O W Y F Z A C U J M v c e d p i u1 → ((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c p)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i u1 ∧ lc_first M A C d p i u1)))" Lid)
								'(rr "Q → lc_rest O W Y F Z A C U J M v c e d p i u1" (Lsyl (Lsyl anr anr) sp)) '(pn "Q → pNat p" (Lsyl (Lsyl anl (Lsyl anl anl)) sp)) (list 'nx (cat "Q → " rec " = pAdd In p") '(Lsyl (Lsyl anr (Lsyl anl anl)) sp))
								'(ni "Q → pNat i" (Lsyl (Lsyl anl (Lsyl anr anl)) sp)) '(pm "Q → yp_field M A blf_pos = pAdd H i" (Lsyl (Lsyl anr (Lsyl anr anl)) sp)) '(tl "Q → ll_state M A H B C (natv Z) e" (Lsyl (Lsyl anl anr) sp))
								'(om "Q → yp_field M A blf_open = lc_record_at U c" (Lsyl (Lsyl anl (Lsyl anl anl)) (Lsyl ru rr))) '(lg "Q → yp_field M A blf_longest = blc_most" (Lsyl (Lsyl anr (Lsyl anr anl)) (Lsyl ru rr))) '(wa "Q → lc_waiting v c" (Lsyl (Lsyl anl (Lsyl anl (Lsyl anl anr))) (Lsyl ru rr))) '(nc "Q → pNat c" (Lsyl lc_waiting_nat wa))
								(list 'lw (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) '(pin "Q → pNat In ∧ pNat p" (iand (lc_in_nat m b s) pn)) '(hn "Q → pNat H ∧ pNat i" (by taut lw ni)) '(nu "Q → pNat U ∧ pNat c" (by taut lw nc))
								(list 're (cat "Q → " read-there) (append '(!! lc_go_record v c k g p d q) (append zs '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 src ob i0 rd pin (Lsyl (Lsyl anl anl) ins) nx it nn qe)))))
							(append
								(list
									(list 'ta (cat "Q → " (item "N" "Source" "(pAdd In p)")) '(Lsyl (Lsyl anl anl) re)) '(qn "Q → pNat q ∧ ¬ paLT q p" (Lsyl (Lsyl anr anl) re)) '(nq "Q → yp_field N A blf_next = pAdd In q" (Lsyl anr re))
									# what stays
									'(wu "lc_way M N A → yi_memory N ∧ ya_same_but M N (ym_window (pAdd A #8) #152)" Lid) '(mn "Q → yi_memory N" (Lsyl (Lsyl anl wu) wy)) (list 'sw (cat "Q → ya_same_but M N " way-written) '(ya_same_wider (yz_always yp_left) (Lsyl (Lsyl anr wu) wy)))
									'(rl "Q → rl_regs M A r" (Lsyl (Lsyl anl (Lsyl anl anr)) ins))
									(list 'g1 (cat "Q → lc_gone M N A C U J Z c H B e e ∧ ((rl_regs N A r ∧ " (same "change") ") ∧ " (same "pos") ")") '(!! lc_quiet_way z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 m b s mn sw om nc tl rl))
									'(gu "lc_gone M N A C U J Z c H B e e → (lc_calm M N A C U Z c ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) e ∧ ll_less N (yp_field N A blf_pos) e M (yp_field M A blf_pos) e H B C (natv Z))" Lid) '(g2 "Q → (lc_calm M N A C U Z c ∧ lc_past M N A J) ∧ (ll_state N A H B C (natv Z) e ∧ ll_less N (yp_field N A blf_pos) e M (yp_field M A blf_pos) e H B C (natv Z))" (Lsyl gu (Lsyl anl g1)))
									'(ca "Q → lc_calm M N A C U Z c" (Lsyl (Lsyl anl anl) g2)) (list 'po (cat "Q → " (same "pos")) '(Lsyl (Lsyl anr anr) g1)) '(p2 "Q → yp_field N A blf_pos = pAdd H i" (mEqTrd po pm))
									'(ir "pNat i → ¬ paLT i i" ordIrrefl) '(ii "Q → (pNat i ∧ pNat i) ∧ ¬ paLT i i" (by taut ni ir)) '(pq "Q → (pNat p ∧ pNat q) ∧ ¬ paLT q p" (by taut pn qn))
									'(ns "Q → lc_state O W Y F Z In A H B C U J N v c e d q i u1"
										(!! lc_state_step z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 m b s mk ca (Lsyl (Lsyl anr anl) g2) bl pq ii rl_refl (La1i orl) st nq p2 (Lsyl (Lsyl anl anr) g2)))
									(list 'ho (cat "Q → " held-same) (list 'iand (list 'iand (kept "held" 12704) (kept "held_x" 12712)) (list 'iand (kept "held_y" 12720) (kept "held_z" 12728))))
									(list 'hc (cat held-same " → lc_held M A k g s1 x → lc_held N A k g s1 x") '(!! lc_held_cg_1 y1 y2 y3 y4)) '(he "Q → lc_held N A k g s1 x" (sylc hc ho (Lsyl (Lsyl anr anl) ins)))
									# the open statement
									(list 'c2 (cat (same "pos") " → (pNat (yp_field N A blf_pos) ↔ pNat (yp_field M A blf_pos))") '(by congr)) (list 'c3 (cat (same "pos") " → (paLT (yp_field N A blf_pos) (yp_field M A blf_pos) ↔ paLT (yp_field M A blf_pos) (yp_field M A blf_pos))") '(by congr)) '(i2 "pNat (yp_field M A blf_pos) → ¬ paLT (yp_field M A blf_pos) (yp_field M A blf_pos)" ordIrrefl)
									'(n1 "Q → (pNat H ∧ pNat (yp_field M A blf_pos)) ∧ pNat (yp_field N A blf_pos)" (by taut lw po c2)) '(n2 "Q → ¬ paLT (yp_field N A blf_pos) (yp_field M A blf_pos)" (by taut lw po c3 i2)) '(le "Q → lc_less N e M e A H B C Z" (lc_less_of n1 n2 (Lsyl (Lsyl anr anr) g2)))
									'(cu "lc_calm M N A C U Z c → ((yv_alike M N (pAdd A blf_blocks) (pAdd A blf_change) ∧ yv_alike M N (pAdd A blf_out) (pAdd A blf_pos)) ∧ (yv_alike M N (pAdd A blf_out_end) (pAdd A blf_order) ∧ yv_alike M N (pAdd A blf_entry_count) (pAdd A blf_next_entry))) ∧ (lc_seen M N C Z ∧ yv_alike M N U (lc_record_at U c))" Lid)
									'(qu "Q → lc_quads N M U c" (!! lc_quads_same z1 nu (Lsyl (Lsyl (Lsyl anr anr) cu) ca)))
									'(on "Q → lc_open W N A H B C U Z e v d (single_class (rbe_node s1 r x i))" (!! lc_open_moved z1 z2 (Lsyl (Lsyl anr anr) ins) le (iand wa qu)))
									# the output
									'(l2 "Q → yp_field N A blf_longest = blc_most" (mEqTrd (lc_kept_longest nb ca) lg)) '(l3 "Q → paLT i #2143289344" (lc_short_out mn b sn p2 hn l2 lo)) '(sh "Q → paLT i (pAdd blc_most u1000)" (Lsyl lc_short_go (iand ni l3)))
									# all of it
									'(rk "Q → rbe_Regs r" (Lsyl (Lsyl anr (Lsyl anl anr)) ins)) '(r2 "Q → rl_regs N A r" (Lsyl (Lsyl anl (Lsyl anl anr)) g1)) (list 'tk "Q → lc_taken Source In N A p q" '(iand ta qe))
									(list 'al (cat "Q → " (go-inside-of "N" "lc_held N A k g s1 x" "s1")) '(iand (iand (iand pn tk) (iand (Lsyl (Lsyl anl anl) ins) he)) (iand (iand r2 rk) on)))
									(list 'ex (cat "Q → ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " (go-inside-of "N" "lc_held N A k g s1 x" "s1")) '(Lsyl (!! iex p) (Lsyl (!! iex k) (Lsyl (!! iex g) (Lsyl (!! iex s1) (Lsyl (!! iex r) (Lsyl (!! iex x) al)))))))
									(list 'a2 (cat "Q → (lc_state O W Y F Z In A H B C U J N v c e d q i u1 ∧ paLT i (pAdd blc_most u1000)) ∧ ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " (go-inside-of "N" "lc_held N A k g s1 x" "s1")) '(iand (iand ns sh) ex))
									(list 'a3 (cat "Q → ∃ v ∃ c ∃ e ∃ d ∃ q ∃ i ((lc_state O W Y F Z In A H B C U J N v c e d q i u1 ∧ paLT i (pAdd blc_most u1000)) ∧ ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " (go-inside-of "N" "lc_held N A k g s1 x" "s1") ")")
										'(Lsyl (!! iex v) (Lsyl (!! iex c) (Lsyl (!! iex e) (Lsyl (!! iex d) (Lsyl (!! iex q) (Lsyl (!! iex i) a2)))))))
									'a3)))))))

		# the same without a name for the place behind the record
		(define from-hyps
			(append (state-hyps "M")
				(append read-hyps
					(list (list 'rd "Q → yj_read Source M A In Stop") '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1")
						(list 'st (cat "Q → " state-text)) (list 'ins (cat "Q → " inside)) '(wy "Q → lc_way M N A") (list 'it (cat "Q → " (item "N" "M" rec))) (list 'nn (cat "Q → " (f "N" "next") " = " (behind "M" rec rec)))
						(list 'sn (cat "Q → yv_state N A" run-text)) (list 'lo (cat "Q → paLT (yw_sub u40 " (f "N" "pos") " " (f "N" "out") ") " (f "N" "longest")))))))
		(define all-sets (append ghosts (append '(q) (append zs '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15)))))
		(define F
			(add-decls F
				(let ()
					(define (lifted h) (if (memq (car h) '(src ob i0)) (car h) (list 'yz_lift (car h))))
					(list
						(lemma 'lc_go_at 'local
							(append (list '(O W Y F Z B A In Stop C U J H End Source M N class) (append '(bound) (append ghosts '(set))) (list 'Q (append '(wff) ghosts)) (append '(bound q) (append zs '(y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 set)))) from-hyps)
							"Q → lc_go O W Y F Z In A H B C U J Source N"
							(list 'g0 (cat "Q ∧ q = " place " → lc_go O W Y F Z In A H B C U J Source N") (append '(!! lc_go_from) (append all-sets (append (map lifted from-hyps) '(anr)))))
							(list 'g1 (cat "q = " place " → Q → lc_go O W Y F Z In A H B C U J Source N") '(by taut g0)) '(ax_mp (!! lc_sum_set y1 y2 y3 y4) (!! yi_val0 q g1)))))))

		# --The cases
		(define between "lc_between O W Y F Z In A H B C U J M v c e d p i")
		(define within "lc_inside O W Y F Z In A H B C U J M v c e d p i")
		(define Q1 (cat "((Q ∧ " state-text ") ∧ " inside ")"))
		(define F
			(add-decls F
				(list
					(lemma 'lc_inside_case 'local
						(list '(Q R wff) '(O W Y F Z In A H B C U J M class) '(bound v c e d p i k g s1 r x set) '(iv "Q → lc_next O W Y F Z In A H B C U J M") '(bo "Q → yp_field M A blf_body = u1") (list 'to (cat Q1 " → R")))
						"Q → R"
						(list 'g3 (cat "(Q ∧ " state-text ") → ∃ k ∃ g ∃ s1 ∃ r ∃ x " inside " → R") (over '(k g s1 r x) 'to)) (list 'iu (cat within " → " state-text " ∧ ∃ k ∃ g ∃ s1 ∃ r ∃ x " inside) 'Lid)
						(list 'bu (cat between " → lc_state O W Y F Z In A H B C U J M v c e d p i mz ∧ (yp_field M A blf_held = mz ∧ (lc_after O W Y F v c p d ∧ lc_open W M A H B C U Z e v d empty_class))") 'Lid)
						'(bs "lc_state O W Y F Z In A H B C U J M v c e d p i mz → ((pNat p ∧ yp_field M A blf_next = pAdd In p) ∧ (pNat i ∧ yp_field M A blf_pos = pAdd H i)) ∧ (ll_state M A H B C (natv Z) e ∧ lc_rest O W Y F Z A C U J M v c e d p i mz)" Lid)
						'(br "lc_rest O W Y F Z A C U J M v c e d p i mz → ((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = mz) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting v c ∧ lc_arms_read O W Y F v) ∧ (lc_records M A U v ∧ lc_gens M A U J c p)) ∧ (lc_sites M U Z e c ∧ (lc_known W M C Z d i mz ∧ lc_first M A C d p i mz)))" Lid)
						(list 'b0 (cat between " → yp_field M A blf_body = mz") '(Lsyl (Lsyl anr (Lsyl anl anl)) (Lsyl br (Lsyl (Lsyl anr anr) (Lsyl bs (Lsyl anl bu))))))
						(list 'n1 "¬ u1 = mz" (bkM-ne 1 0)) '(c1 "yp_field M A blf_body = u1 → (yp_field M A blf_body = mz ↔ u1 = mz)" Teqeq1) (list 'nb (cat "Q → ¬ " between) '(by taut bo n1 c1 b0))
						(list 'g4 (cat "Q ∧ (" between " ∨ " within ") → R") '(by taut nb iu g3)) (list 'g5 (cat "Q → ∃ v ∃ c ∃ e ∃ d ∃ p ∃ i (" between " ∨ " within ") → R") (over '(v c e d p i) 'g4))
						(list 'iw (cat "lc_next O W Y F Z In A H B C U J M → ∃ v ∃ c ∃ e ∃ d ∃ p ∃ i (" between " ∨ " within ")") 'Lid) '(by taut iv iw g5))
					# what an op has of the record
					(lemma 'lc_item_op 'local '((M A X0 X1 X2 X3 X4 X5 X6 X7 X8 class)) "lc_item M A X0 X1 X2 X3 X4 X5 X6 X7 X8 → yw_get M (pAdd A #16) = pAdd A #24 ∧ yw_get M (pAdd A #24) = X0"
						'(by taut (lc_item M A X0 X1 X2 X3 X4 X5 X6 X7 X8)))
					(lemma 'lc_taken_is 'local '((M A In Source P T class)) (cat "lc_taken Source In M A P T → " (item "M" "Source" "(pAdd In P)") " ∧ T = " (behind "Source" "P" "(pAdd In P)")) 'Lid)
					(lemma 'lc_taken_op 'local '((M A In Source P T class)) "lc_taken Source In M A P T → yw_get M (pAdd A #16) = pAdd A #24 ∧ yw_get M (pAdd A #24) = yw_get Source (pAdd In P)" '(Lsyl lc_item_op (Lsyl anl lc_taken_is)))
					(lemma 'lc_taken_behind 'local '((M A In Source P T V class)) (cat "(pNat P ∧ lc_taken Source In M A P T) ∧ (" (word-of "Source" "(pAdd In P)" 16) " = mz ∧ V = pAdd P #64) → T = V")
						(list 'c (cat (word-of "Source" "(pAdd In P)" 16) " = mz → " (behind "Source" "P" "(pAdd In P)") " = pAdd (pAdd P #64) (pMul mz #8)") '(by congr)) '(z "pNat P → pAdd (pAdd P #64) (pMul mz #8) = pAdd P #64" (by lia))
						'(mEqTrd (Lsyl (Lsyl anr lc_taken_is) (Lsyl anr anl)) (mEqTrd (Lsyl c (Lsyl anl anr)) (mEqTrd (Lsyl z (Lsyl anl anl)) (opsSym (Lsyl anr anr))))))
					(lemma 'lc_go_short 'local '((I class)) "paLT I (pAdd blc_most u1000) → paLT I #2143293440"
						(list 'mo "pAdd blc_most u1000 = #2143293440" (bkM-add 2143289344 4096)) '(c "pAdd blc_most u1000 = #2143293440 → (paLT I (pAdd blc_most u1000) ↔ paLT I #2143293440)" (by congr)) '(by taut mo c))
					# an op has this where no comparison waits
					(lemma 'lc_go_case 'local
						(list '(Q R wff) '(O W Y F Z In A H B C U J Source M class) '(bound v c e d q i p k g s1 r x set) '(hm "Q → yp_field M A blf_held = mz") '(iv "Q → lc_go O W Y F Z In A H B C U J Source M") (list 'to (cat "(Q ∧ " go-state ") ∧ " go-inside " → R")))
						"Q → R"
						'(hx "lc_held M A k g s1 x → yp_field M A blf_held = mz → s1 = k ∧ lc_types g x" lc_held_free) (list 'hi (cat "((Q ∧ " go-state ") ∧ " waiting ") → lc_held M A k g s1 x") '(Lsyl (Lsyl anr (Lsyl anr anl)) anr)) (list 'hf (cat "((Q ∧ " go-state ") ∧ " waiting ") → s1 = k ∧ lc_types g x") '(by taut hi hx hm))
						(list 'op (cat "((Q ∧ " go-state ") ∧ " waiting ") → lc_open W M A H B C U Z e v d (single_class (rbe_node k r x i))") '(mpbid (Lsyl lc_node_as (Lsyl anl hf)) (Lsyl (Lsyl anr anr) anr)))
						(list 'g2 (cat "((Q ∧ " go-state ") ∧ " waiting ") → R") '(Lsyl to (iand anl (iand (iand (Lsyl (Lsyl anl anl) anr) (iand (Lsyl (Lsyl anl (Lsyl anr anl)) anr) (Lsyl anr hf))) (iand (Lsyl (Lsyl anl anr) anr) op)))))
						(list 'g3 (cat "(Q ∧ " go-state ") → ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " waiting " → R") (over '(p k g s1 r x) 'g2)) (list 'g4 (cat "Q ∧ (" go-state " ∧ ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " waiting ") → R") '(by taut g3))
						(list 'g5 (cat "Q → ∃ v ∃ c ∃ e ∃ d ∃ q ∃ i (" go-state " ∧ ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " waiting ") → R") (over '(v c e d q i) 'g4))
						(list 'iw (cat "lc_go O W Y F Z In A H B C U J Source M → ∃ v ∃ c ∃ e ∃ d ∃ q ∃ i (" go-state " ∧ ∃ p ∃ k ∃ g ∃ s1 ∃ r ∃ x " waiting ")") 'Lid) '(by taut iv iw g5)))))
		))
