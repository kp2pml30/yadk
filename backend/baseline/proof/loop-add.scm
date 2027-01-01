# An op of `sums` from `go` to `next`
#
#   lc_name_up, lc_width_fits  what the checks of the row say of a name and of the width
#   lc_row_start               what the walk of any row starts from
#   lc_NAME_walk               the whole row, from its 1st block to `next`
#   lc_NAME_done               `lc_next` behind it
#   lc_NAME_row, lc_NAME_at    from the row, and from `go`, with the record read
#   lc_NAME                    the theorem
(define-library (backend baseline proof loop-add)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof regs-calls) not-below)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-inside) keeps-All)
		(only (backend baseline proof loop-gone) laid-text state-hyps run-text)
		(only (backend baseline proof loop-does) lift-by)
		(only (backend baseline proof loop-ran) ran)
		(only (backend baseline proof loop-binary) binaries at-binary-in)
		(only (backend baseline proof loop-codes) sums wide?)
		(only (backend baseline proof loop-sum) names-text row-hyps ran-classes tail-bounds tail-code tail-most memories-of specs known goal at)
		(only (backend baseline proof loop-body) open-text)
		(only (backend baseline proof loop-go) go-state go-inside go-facts rename)
		(prefix (only (backend baseline proof loop-go) F) backend/baseline/proof/loop-go:))
	(export F Q1 at-go at-hyps bl go-hyps inn item-classes known-of next parts-of-state program public-hyps read-hyps record-step record-steps row-facts run-classes start-steps state to-row zs)
	(begin
		(define F (unit "backend/baseline/proof/loop-add"))
		(import-unit F backend/baseline/proof/loop-go:F)
		(define cat string-append)
		(define dec number->string)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (same x n m) (cat (f n x) " = " (f m x)))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define with-sets (λ (s) (rename '(("R" "r") ("NY" "y") ("NA" "a") ("NB" "b0")("NW" "w")) s)))
		(define name-of car)
		(define binary-of (λ (o) (find (λ (x) (equal? (cadr x) (name-of o))) binaries)))
		(define (here o m) (at (cat "sink_" (name-of o)) "(yp_1 A)" m))
		(define (next m) (at "next" "(yp_1 A)" m))
		(define (state m) (cat "yv_state " m " A" run-text))
		(define zs '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16))
		(define used '(v c e d p i k g r x y w a b0 h u f)) # `b` is a hypothesis
		(define (record-of o) (rename '(("b" "b0") ("M" "Source")) (at-binary-in (binary-of o) "v c")))

		# --The whole row
		(define (word k) (cat "(yw_get D (pAdd (yw_get D (pAdd A #16)) #" (dec k) "))"))
		(define walk-facts (list '(su "is_set D") '(m "Q → yi_memory D") (list 's (cat "Q → " (state "D"))) (list 'rn (cat "Q → " (ran "D" "sx_Nil" "mz" "R"))) '(xr "Q → abl_num (sx_arg1 (rl_head_of R))")))
		(define (whole-code o) (let ((ss (specs o))) (tail-code ss (length ss))))
		(define (last-memory o) (let loop ((ms (memories-of o))) (if (null? (cdr ms)) (car ms) (loop (cdr ms)))))
		(define (walk-end o) (define m (last-memory o)) (list 'to (cat "Q ∧ (" names-text " ∧ (" (known m) " ∧ (" (ran m (whole-code o) (tail-most o) "(bl_take R NY)") " ∧ " (next m) " ∈ All))) → " (next m) " ∈ " goal)))
		(define wide '(wi "Q → yb_wide (natv NW)")) # the width of an op that isn't in its record
		(define nats '(nt "Q → (sx_isNat NW ∧ sx_isNat NY) ∧ (sx_isNat NA ∧ sx_isNat NB)"))
		(define (walk-known o) (list 'kn (cat "Q → yi_memory D ∧ (" (state "D") " ∧ (yv_at_sink_" (name-of o) " D A" run-text " ∧ yb_bits u40 A))")))
		(define (walk-row o) (filter (λ (h) (not (eq? (car h) 'nm))) (row-hyps o)))
		(define (walk-theorem o)
			(define name (name-of o))
			(define (up k) (if (= k 1) 'anl (of (up (- k 1)) 'anl)))
			(define refusals (if (wide? o) '(4 3 2) '(5 4 3 2))) # the names, and the width if it's in the record
			(define by (up (+ 2 (length refusals))))
			(define (lifted h) (of h by))
			(define to-g '(Lsyl anl anl))
			(define (named-by y n c) (list 'Lsyl 'lc_name_up (list 'iand (list 'iand (lifted y) (lifted n)) (of c to-g))))
			# the check of the name K, of 3, in the context behind them all
			(define (check k) (let ((behind (+ (- 3 k) (if (wide? o) 0 1)))) (if (= behind 0) 'anr (of 'anr (up behind)))))
			(define nat-w (lifted '(Lsyl (Lsyl anl anl) nt))) (define nat-a '(Lsyl (Lsyl anl anr) nt))
			(define names
				(list 'iand (list 'iand (named-by 'y24 '(Lsyl (Lsyl anr anl) nt) (check 1)) (list 'iand (named-by 'y32 nat-a (check 2)) (named-by 'y40 '(Lsyl (Lsyl anr anr) nt) (check 3))))
					(if (wide? o) (list 'iand nat-w (list 'Lsyl 'anr (list 'Lsyl 'lc_wide_is (lifted 'wi))))
						(list 'Lsyl 'lc_width_fits (list 'iand (list 'iand (lifted 'y8) nat-w) (list 'iand (of 'anr to-g) '(Lsyl (Lsyl anr anr) (Lsyl (Lsyl anr anr) anr))))))))
			(define (tail octet)
				(ilist '!! (sym "lc_" name "_tail")
					(append (tail-bounds o)
						(append (map (λ (h) (if (eq? (car h) 'nm) names (lift-by by h))) (row-hyps o))
							(append (list 'su (lifted 'm) (lifted 's) (lifted 'rn) (lifted 'xr) (list 'iand (lifted 'm) 'anr))
								(append (if (wide? o) (list octet) '())
									(list (of 'to (list 'iand (of by 'anl) (list 'iand (of names 'anl) 'anr))))))))))
			(define from-place (list 'lc_octet_at (lifted 'm) (list 'lw_arena (lifted 's) (lifted 'b)) (list 'iand (list 'Lsyl 'lc_word_up (list 'iand (lifted 'y32) (lifted nat-a))) (of (check 2) to-g))))
			(define from-none (list 'La1i (list 'ax_mp (list 'iani 'pZeroNat (bkM-lt 0 65536)) 'lc_octet)))
			(define (refusal k) (list 'lw_refused 'has 'keeps (of 'links (up k)) 'refuses '(La1i (iani su sh)) (list 'iand (of 'm (up k)) 'anr)))
			(define (word-step k e) (list (sym "y" (dec k)) (cat "Q → " (word k) " = natv " (list-ref '("" "NW" "" "NY" "NA" "NB") (quotient k 8))) (list 'mEqTrd (list (sym "lc_later_" (dec k)) 'nb 'it 'yv_alike_self) e)))
			(apply lemma
				(append
					(list (sym "lc_" name "_walk") 'local
						(append (list '(Q wff) (append ran-classes '(R class)) (list 'bound (sym (last-memory o)) 'set)) (append (walk-row o) (cons nats (append (if (wide? o) (list wide) '()) (append walk-facts (list (walk-known o) (walk-end o)))))))
						(cat "Q → " (here o "D") " ∈ " goal)
						'(nb "Q → pNat A" (yz_nat b)))
					(append (if (wide? o) '() (list (word-step 8 'e1)))
						(list (word-step 24 'e3) (word-step 32 'e4) (word-step 40 'e5)
							(append (list '!! (sym "yu_sink_" name) 'n8 'has 'keeps 'links '(La1i (iani su sh)) 'kn (tail from-place) (tail from-none)) (map refusal refusals)))))))

		# --Behind the row: M is the memory at its block, where the state stands at f, behind the record at p; E is that at `next`
		(define names (with-sets names-text))
		(define (code-of o) (with-sets (whole-code o)))
		(define (ran-to o) (rename '(("D" "M") ("K" "c") ("X0" "e") ("I" "i")) (ran "E" "G9" (tail-most o) "(bl_take r y)")))
		(define (ran-text o) (rename (list (list "G9" (code-of o))) (ran-to o)))
		(define go-hyps (list '(st "Q → lc_state O W Y F Z In A H B C U J M v c e d f i u1") '(li "Q → paLT i (pAdd blc_most u1000)") '(hm "Q → yp_field M A blf_held = mz") (list 'ot (cat "Q → " open-text))))
		(define (here-hyps o) (append go-hyps (list (list 'ab (cat "Q → " (record-of o))) '(pu "Q → f = u"))))
		(define bl '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1"))
		(define (done-hyps o)
			(append (state-hyps "M") (cons bl (append (here-hyps o)
				(list '(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End")
					'(me"Q → yi_memory E") (list 'se (cat "Q → " (state "E"))) (list 'rn (cat "Q → " (ran-text o))) (list 'nm (cat "Q → " names)))))))
		(define nats-of '(Lsyl (Lsyl anl anl) ab)) (define words-of '(Lsyl (Lsyl anr anl) ab))
		(define nat-y (of '(Lsyl anl anl) nats-of)) (define nat-w (of '(Lsyl anr anl) nats-of)) (define nat-a (of '(Lsyl anl anr) nats-of)) (define nat-b (of '(Lsyl anr anr) nats-of))
		(define (lift s) (list 'yz_lift s))
		(define open-rl '(Lsyl (Lsyl anl (Lsyl anl anr)) ot)) (define open-rr '(Lsyl (Lsyl anr (Lsyl anl anr)) ot))
		(define (parts-of-state)
			(define S '(Lsyl lc_state_is st))
			(list (list 'pn "Q → pNat f" (of (path 'anl 'anl 'anl) S)) (list 'nx "Q → yp_field M A blf_next = pAdd In f"(of (path 'anr 'anl 'anl) S)) (list 'ni "Q → pNat i" (of (path 'anl 'anr 'anl) S)) (list 'pm "Q → yp_field M A blf_pos = pAdd H i" (of (path 'anr 'anr 'anl) S))
				(list 'tl "Q → ll_state M A H B C (natv Z) e" (of (path 'anl 'anr) S)) (list 'om "Q → yp_field M A blf_open = lc_record_at U c" (of (path 'anl 'anl 'anl 'anr 'anr) S))
				(list 'nc "Q → pNat c" (of 'lc_waiting_nat (of (path 'anl 'anl 'anl 'anr 'anr 'anr) S)))))
		(define (done-theorem o)
			(define name (name-of o))
			(define form (cat "(sx_b" (cadr o) (if (wide? o) "" " w") " a b0)"))
			(define most (tail-most o))
			(define term (cat "(yb_" name " (natv a) (natv b0))"))
			(define G (code-of o))
			(define piece (cat "lc_piece M E A C U J Z c H B e o " G " i j " most))
			(define Q2 (cat "(Q ∧ " piece ")"))
			(define let-k (cat "(yb_let (natv y) " term " h)"))
			(define (pc . ps) (of (apply path ps) 'pi))
			(apply lemma
				(append
					(list (sym "lc_" name "_done") 'local
						(append (list '(O W Y F A In Stop C Z U J H End Source B M E class) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound o j) (append zs '(set)))) (done-hyps o))
						"Q → lc_next O W Y F Z In A H B C U J E")
					(append (parts-of-state)
						(list
							(list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) '(nh "Q → pNat H" (by taut w1))
							(list 'hf "Q → ((sx_isNat (sx_arg1 (rl_head_of r)) ∧ sx_isNat (sx_arg2 (rl_head_of r))) ∧ abl_num (sx_arg1 (rl_head_of r))) ∧ ((sx_isPlaces (sx_arg1 r) ∧ sx_isPlaces (sx_arg1 (rl_freed r))) ∧ ¬ sx_head (sx_arg2 r) = sym_Nil)" (list 'lc_head_facts 'm 'ar open-rl open-rr))
							# the op
							(list 'oe (cat "Q → bl_op r " form " = " G) (list (sym "lc_code_" name) '(Lsyl (Lsyl anr anr) hf) '(Lsyl (Lsyl anl anr) hf) '(Lsyl (Lsyl anl anl) hf) (list 'iand (list 'iand nat-w nat-a) nat-b)))
							(list 'fb (cat (if (wide? o) "" "sx_isNat w → ") "sx_isNat a → sx_isNat b0 → sx_isBOp " form) (sym "sx_isBOp_b" (cadr o))) (list 'n3 "Q → (sx_isNat w ∧ sx_isNat a) ∧ sx_isNat b0" (list 'iand (list 'iand nat-w nat-a) nat-b)) (list 'fi (cat "Q → sx_isBOp " form) '(by taut fb n3))
							(list 'gt (cat "sx_isRegs r → sx_isBOp " form " → sx_isList abs_ins (bl_op r " form ")") 'abl_opIns) (list 'rs "rl_regs M A r → sx_isRegs r" 'anl) (list 'g0 (cat "Q → sx_isList abs_ins (bl_op r " form ")") (list 'sylc 'gt (of 'rs open-rl) 'fi))
							(list 'gi (cat "Q → sx_isList abs_ins " G) '(mpbid (Lsyl sx_indCong oe) g0))
							(list 'wa "Q → natv w = natv (ab_width x a)" (list '!! 'lc_width_at 'z1 'z2 'z3 'z4 'z5 'z6 '(Lsyl (Lsyl anr anl) ot) (list 'iand nat-a nat-w) '(Lsyl (Lsyl anl (Lsyl anl (Lsyl anl anr))) ab)))
							'(lx "lc_types g x → sx_isList sxt_Bind x" (!! lc_types_list z1 z2 z3)) '(xl "Q → sx_isList sxt_Bind x" (Lsyl lx (Lsyl (Lsyl anr anl) ot)))
							(list 'fo (cat "Q → rbe_letOp W (lc_layout z5 Z) z5 Z x " form " " term) (list 'Lsyl (sym "lc_form_" name) '(iand (iand (Lsyl (Lsyl anr anl) nm) (Lsyl anr nm)) (iand xl wa))))
							'(ys "Q → rbe_name y" (Lsyl (Lsyl anl anl) nm))
							(list 't2 "Q → lc_types (yb_set g (natv y) (yb_bv (natv w))) (sx_Cons (sx_bind y w) x)" (list 'Lsyl '(!! lc_types_let z1 z2 z3) (list 'iand (list 'iand 'ys nat-w) '(Lsyl (Lsyl anr anl) ot))))
							'(l2 "lc_types (yb_set g (natv y) (yb_bv (natv w))) (sx_Cons (sx_bind y w) x) → sx_isList sxt_Bind (sx_Cons (sx_bind y w) x)" (!! lc_types_list z1 z2 z3)) '(sl "sx_isList sxt_Bind (sx_Cons (sx_bind y w) x) → is_set (sx_Cons (sx_bind y w) x)" sx_indSet)
							(list 'ae (cat "bl_after r y " form " = bl_take r y") (sym "abl_after" (cadr o))) (list 't0 (cat "ab_ty " form " x = " (if (wide? o) "ab_width x a" "w")) (sym "abl_ty" (cadr o)))
							'(w4 "sx_isList sxt_Bind x → sx_isNat a → sx_isNat (ab_width x a)" ab_widthTy) '(w5 "sx_isNat w → sx_isNat (ab_width x a) → natv w = natv (ab_width x a) → w = ab_width x a" natvInj) '(wq "Q → w = ab_width x a" (by taut w4 w5 xl n3 wa))
							(list 'te (cat "Q → ab_ty " form " x = w") (if (wide? o) '(mEqTrd (La1i t0) (opsSym wq)) '(La1i t0)))
							# the registers
							(list 'ru (cat (ran-text o) " → (rl_regs E A (bl_take r y) ∧ sx_isList sxt_Ins " G ") ∧ ∃ o ∃ j " piece) '(!! lc_ran_is o j)) '(rg "Q → rl_regs E A (bl_take r y)" (Lsyl (Lsyl (Lsyl anl anl) ru) rn))
							(list 'rk "Q → rbe_Regs (bl_take r y)" (list 'Lsyl 'lc_regs_take (list 'iand open-rr 'ys))) '(r1 "rl_regs E A (bl_take r y) → sx_isRegs (bl_take r y)" anl) '(r2 "sx_isRegs (bl_take r y) → is_set (bl_take r y)" sx_indSet)
							# what the calls wrote
							(list 'pi (cat Q2 " → ((lc_gone M E A C U J Z c H B e o ∧ (e ⊆ o ∧ ∀ z1 ∀ z2 ∀ z3 (pair z1 (pair z2 z3) ∈ o → pair z1 (pair z2 z3) ∈ e ∨ paLT z2 (natv Z)))) ∧ (yv_alike M E (pAdd A #8) (pAdd A #128) ∧ (yp_field M A blf_pos = pAdd H i ∧ yp_field E A blf_pos = pAdd H j))) ∧ (((pNat i ∧ pNat j) ∧ (¬ paLT j i ∧ ¬ paLT (pAdd i " most ") j)) ∧ lc_puts E o A H B C Z i " G " j)") '(Lsyl (!! lc_piece_is z1 z2 z3) anr))
							'(cf "f = u → pAdd In f = pAdd In u" (by congr)) '(nn "Q → yp_field M A blf_next = pAdd In u" (mEqTrd nx (Lsyl cf pu)))
							'(i8 "pNat A → yv_inside (pAdd A #8) #8 (pAdd A #8) (pAdd A #128)" lc_ahead_8) (list 'ne (cat Q2 " → yp_field E A blf_next = pAdd In u") (list 'mEqTrd (list 'yv_alike_at (pc 'anl 'anr 'anl) '(Lsyl i8 (yz_lift nb))) '(yz_lift nn)))
							'(pl "Q → (pNat f ∧ pNat u) ∧ ¬ paLT u f" (Lsyl lc_same_place (iand pn pu)))
							(list 'op (cat "Q → lc_open W M A H B C U Z e v d (single_class (rbe_node " let-k " r x i))") '(mpbid (Lsyl lc_node_as (Lsyl (Lsyl anr (Lsyl anl anr)) ab)) (Lsyl (Lsyl anr anr) ot)))
							(list 'cd (cat Q2 " → lc_code E o A H B C Z i " G " j") (list '!! 'lc_puts_code 'z1 'z2 'z3 'z4 'z5 'z6 'z7 'z8 'z9 'z10 (pc 'anr 'anr) (list 'iand '(yz_lift nh) (pc 'anr 'anl 'anl 'anr)) (pc 'anr 'anr 'anr 'anl) '(yz_lift gi)))
							(list 'z (cat Q2 " → lc_next O W Y F Z In A H B C U J E")
								(append '(!! lc_let_sites y h v c e d u j o) (append zs
									(list '(yz_lift m) '(yz_lift b) '(yz_lift s) '(yz_lift mk) '(yz_lift bl) '(yz_lift st) '(yz_lift hm) (pc 'anl 'anl 'anl) (pc 'anl 'anr 'anl 'anl) '(!! lc_piece_at z2 z3 z4 anr) 'ne (pc 'anr 'anr 'anr 'anl) '(yz_lift pl) (list 'iand (pc 'anl 'anl 'anr) (pc 'anl 'anr 'anl 'anr)) '(yz_lift op) 'cd
										(list 'yz_lift (list 'iand (list 'iand open-rr 'xl) 'ys)) '(yz_lift oe) '(La1i ae) '(yz_lift te) '(yz_lift (yz_lift fo)) '(yz_lift (Lsyl sx_indSet fi)) '(La1i ym_pair_set) '(yz_lift (Lsyl (Lsyl anl (Lsyl anr anr)) ab)) '(yz_lift t2) '(yz_lift (iand rg rk)) '(La1i (ax_mp set_is_set yn_set_set))
										'(yz_lift (Lsyl r2 (Lsyl r1 rg))) '(yz_lift (Lsyl sl (Lsyl l2 t2)))))))
							(list 'zz (cat "Q → ∃ o ∃ j " piece " → lc_next O W Y F Z In A H B C U J E") '(!! opsElim o (!! opsElim j (exp z)))) '(by taut ru rn zz))))))

		# --From the row
		(define run-classes '(P L Exit All Ends Tr O W Y F A In Stop C Z U J H End Source B))
		(define program (list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(refuses "lc_refuses Exit") '(su "is_set M") '(sh "is_set Tr") (list 'l (cat "lc_layer All L A" run-text))))
		(define at-go (at "go" "(yp_1 A)" "M"))
		(define inn (list 'inn (cat "Q → " at-go " ∈ All")))
		(define (known-of m) (cat "(yi_memory " m " ∧ " (state m) ")"))
		(define to (list 'to (cat "Q ∧ (" (known-of "q") " ∧ (lc_next O W Y F Z In A H B C U J q ∧ " (next "q") " ∈ All)) → " (next "q") " ∈ " goal)))
		(define item-classes '(V0 V1 V2 V3 V4 V5 V6 V7 V8 (class p)))
		(define (row-facts name) (list (list 'kn (cat "Q → yi_memory M ∧ (" (state "M") " ∧ (yv_at_sink_" name " M A" run-text " ∧ yb_bits u40 A))")) '(it "Q → lc_item M A V0 V1 V2 V3 V4 V5 V6 V7 V8")))
		(define (words-hyps o) (append (if (wide? o) '() '((e1 "Q → V1 = natv w"))) '((e3 "Q → V3 = natv y") (e4 "Q → V4 = natv a") (e5 "Q → V5 = natv b0"))))
		# what each row starts from: nothing is written, and the output is short enough
		(define start-parts
			(list (list 'rn (rename '(("D" "M") ("K" "c") ("X0" "e") ("I" "i")) (ran "M" "sx_Nil" "mz" "r")) '(Lsyl anl anl)) '(ls "(pNat i ∧ ¬ paLT i #168) ∧ paLT i #2143293440" (Lsyl anr anl)) '(dn "pNat (yp_field M A blf_change)" (Lsyl anl anr)) '(mk "yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End" (Lsyl anr anr))))
		(define start-hyps (append (state-hyps "M") (append '((su "is_set M") (sh "is_set Tr")) (list (list 'l (cat "lc_layer All L A" run-text)) inn (car go-hyps) (cadr go-hyps) '(rl "Q → rl_regs M A r")))))
		(define start-text (let ((part (λ (k) (cadr (list-ref start-parts k))))) (cat "((" (part 0) ") ∧ (" (part 1) ")) ∧ ((" (part 2) ") ∧ (" (part 3) "))")))
		(define start-steps
			(append (parts-of-state)
				(ilist '(nb "Q → pNat A" (yz_nat b)) '(ar "Q → ya_area M A blc_size_arena" (lw_arena s b)) (list 'sa (cat "Q → " start-text) (append '(!! lc_row_start z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 m b s su sh l inn st li) (list open-rl)))
					(map (λ (part) (list (car part) (cat "Q → " (cadr part)) (of (caddr part) 'sa))) start-parts))))
		(define (start-theorem)
			(apply lemma
				(append
					(list 'lc_row_start 'local (append (list '(Q wff) '(L All Tr O W Y F A In Stop C Z U J H End Source B M class) '(v c e d f i r set) '(bound z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 set)) start-hyps) (cat "Q → " start-text))
					(append (parts-of-state)
						(list (list 'w1 (cat "Q → " (laid-text "M")) '(lc_laid_where m b s)) '(hi "Q → pNat H ∧ pNat i" (by taut w1 ni)) '(dn "Q → pNat (yp_field M A blf_change)" (by taut w1))
							(list 'g (cat "Q → lc_gone M M A C U J Z c H B e e ∧ ((rl_regs M A r ∧ " (same "change" "M" "M") ") ∧ " (same "pos" "M" "M") ")") '(!! lc_quiet_way z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 m b s m rl_same_self om nc tl rl))
							(list 'rn (cat "Q → " (cadr (car start-parts))) '(!! lc_ran_start z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 hi pm (Lsyl anl g) rl))
							'(l1 "Q → ¬ paLT i #168" (Lsyl lc_code_low (iand hi (iand pm (lc_code_start m b s)))))
							'(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End" (lc_marks_go (yz_set_from1 (yz_set_cons ym_pair_set (ax_mp pZeroNat yn_number))) su sh (La1i l) inn om))
							'(iand (iand rn (iand (iand ni l1) (Lsyl lc_go_short li))) (iand dn mk)))))))
		(define (row-theorem o)
			(define name (name-of o))
			(define ctx (cat "(Q ∧ (" names " ∧ (" (known-of "q") " ∧ (" (rename '(("E" "q")) (ran-text o)) " ∧ " (next "q") " ∈ All))))"))
			(apply lemma
				(append
					(list (sym "lc_" name "_row") 'local
						(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) item-classes (append '(bound q o j) (append zs '(set))))
							(append program (append (state-hyps "M") (cons bl (cons inn (append (here-hyps o) (append (row-facts name) (append (words-hyps o) (list to)))))))))
						(cat "Q → " (here o "M") " ∈ " goal))
					(append start-steps
						(list
							(list 'xr "Q → abl_num (sx_arg1 (rl_head_of r))" (list 'Lsyl '(Lsyl anr anl) (list 'lc_head_facts 'm 'ar open-rl open-rr)))
							(list 'dd (cat ctx " → lc_next O W Y F Z In A H B C U J q")
								(append (ilist '!! (sym "lc_" name "_done") (append used (ilist 'o 'j zs)))
									(map (λ (h) (case (car h) ((me) (path 'anl 'anl 'anr 'anr)) ((se) (path 'anr 'anl 'anr 'anr)) ((rn) (path 'anl 'anr 'anr 'anr)) ((nm) (path 'anl 'anr)) (else (lift (car h))))) (done-hyps o))))
							(list 'tt (cat ctx " → " (next "q") " ∈ " goal) (list 'Lsyl 'to (list 'iand 'anl (list 'iand (path 'anl 'anr 'anr) (list 'iand 'dd (path 'anr 'anr 'anr 'anr))))))
							(append (list '!! (sym "lc_" name "_walk") 'q 'has 'keeps 'links 'alone 'refuses 'sh 'l 'b 'dn 'om 'nc 'ls 'it)
								(append (if (wide? o) '() '(e1))
									(append (list 'e3 'e4 'e5 (list 'iand (list 'iand nat-w nat-y) (list 'iand nat-a nat-b)))
										(append (if (wide? o) (list (of (path 'anr 'anl 'anl) words-of)) '()) '(su m s rn xr kn tt))))))))))

		# --From `go`. K is the number of the op
		(define (hd k) (list 'hd (cat "Q → yw_get M (pAdd A #24) = #" (dec k))))
		(define rows '(rows "yj_rows L Source A"))
		(define (at-hyps k here) (append program (append (list rows bl inn (hd k)) (append here '((tk "Q → lc_taken Source In M A p f"))))))
		# from `go` to the row of NAME, whose theorem has the SETS and, of the item, the WORDS
		(define (to-row name sets words)
			(list (sym "lw_row_sink_" name) 'has 'keeps 'links 'alone 'su 'sh 'l 'rows 'kn (path 'anl 'lc_taken_op 'tk) 'hd
				(append (ilist '!! (sym "lc_" name "_row") sets)
					(append '(has keeps (yz_lift links) (yz_lift alone) refuses su sh l) (append (map lift '(m b s bl inn st li hm ot ab pu)) (append (list 'anr (lift (path 'anl 'lc_taken_is 'tk))) (append (map lift words) '((Lsyl to (iand (Lsyl anl anl) anr))))))))))
		(define (number-of o) (car (binary-of o)))
		(define (at-theorem o)
			(define name (name-of o))
			(apply lemma
				(append
					(list (sym "lc_" name "_at") 'local
						(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound q o j) (append zs '(set))))
							(append (at-hyps (number-of o) (here-hyps o)) (list to)))
						(cat "Q → " at-go " ∈ " goal))
					(append go-facts
						(list
							(to-row name (append used (ilist 'q 'o 'j zs))
								(append (if (wide? o) '() (list (of (path 'anr 'anl 'anl) words-of))) (list (of (path 'anl 'anl 'anl) words-of) (of (path 'anl 'anr 'anl) words-of) (of (path 'anr 'anr 'anl) words-of)))))))))

		# --With the record read
		(define Q1 (rename '(("q" "f")) (cat "((Q ∧ " go-state ") ∧ " go-inside ")")))
		(define reading-hyps '((src "yi_memory Source") (ob "bytes_seq O Y") (i0 "lc_moved O In Source ∧ Stop = pAdd In Y")))
		(define (public-hyps k) (append program (append (list rows) (append reading-hyps (list bl inn '(hm "Q → yp_field M A blf_held = mz") (hd k) '(iv "Q → lc_go O W Y F Z In A H B C U J Source M") to)))))
		(define (record-steps k)
			(append go-facts
				(list (list 'rd (cat Q1 " → yj_read Source Source A In Stop") 'lc_read_self) (list 'pt (cat Q1 " → pNat p ∧ lc_taken Source In M A p f") (path 'anl 'anl 'anr))
					(list 'ho (cat Q1 " → yw_get Source (pAdd In p) = #" (dec k)) (list 'mEqTrd (list 'opsSym (path 'anr 'lc_taken_op 'anr 'pt)) '(yz_lift (yz_lift hd)))))))
		(define read-hyps (list 'src 'ob 'i0 'rd '(iand (yz_lift (yz_lift (lc_in_nat m b s))) (Lsyl anl pt)) (path 'anl 'anr 'anl 'anr) 'ho)) # of `lc_read_NAME`
		# the step to the theorem THEOREM of `at-hyps` if the record is HERE, where NEXT is behind it; LIST and BEHIND are the proofs that it has no list and ends there
		(define (record-step tag theorem here next list-0 behind)
			(define C (cat Q1 " ∧ (" here ")"))
			(define (up3 s) (lift (lift (lift s))))
			(list
				(list 'ab (cat C " → " here) 'anr)
				(list 'pu (cat C " → f = " next) (list 'Lsyl 'lc_taken_behind (list 'iand (lift 'pt) (list 'iand list-0 behind))))
				(list tag (cat C " → " at-go " ∈ " goal)
					(append theorem
						(append (list 'has 'keeps (up3 'links) (up3 'alone) 'refuses 'su 'sh 'l 'rows (up3 'bl) (up3 'inn) (up3 'hd) (path 'anl 'anr 'anl 'anl) (path 'anr 'anr 'anl 'anl) (up3 'hm) (list 'iand (path 'anr 'anl 'anr 'anl) (path 'anr 'anr 'anl)))
							'(ab pu (Lsyl anr (yz_lift pt)) (Lsyl to (iand (Lsyl (Lsyl anl (Lsyl anl anl)) anl) anr))))))))
		(define (public-theorem o)
			(define name (name-of o))
			(apply lemma
				(append
					(list (sym "lc_" name) 'pub (cons '(Q wff) (cons (append run-classes '(M class)) (cons '(bound z1 z3 q set) (public-hyps (number-of o))))) (cat "Q → " at-go " ∈ " goal))
					(append (record-steps (number-of o))
						(append (record-step 'go (ilist '!! (sym "lc_" name "_at") (append used (ilist 'q 'o0 'j0 zs))) (record-of o) "u" (of 'anr words-of) '(Lsyl (Lsyl anl (Lsyl anr (Lsyl anr anr))) ab))
							(list
								(list 'rr (cat Q1 " → " at-go " ∈ " goal)
									(append (list '!! (sym "lc_read_" name) 'x2 'f2 'r2 't2 'nj 'nn 'na 'nb 'nc 'nd 'nv 'y 'w 'a 'b0 'h 'u) (append zs (append '(n0 q o0 j0) (append read-hyps '(go))))))
								'(!! lc_go_case v c e d f i p k g s1 r x hm iv rr)))))))
		(define F
			(add-decls F
				(append
					(list
						(lemma 'lc_ahead_8 'local '((A class)) "pNat A → yv_inside (pAdd A #8) #8 (pAdd A #8) (pAdd A #128)"
							(list 'z "pNat A → pNat (pAdd A #8) ∧ (¬ paLT (pAdd A #8) (pAdd A #8) ∧ ¬ paLT (pAdd A #128) (pAdd (pAdd A #8) #8))" (list 'iand (list 'lc_add_nat (bkM-nat 8)) '(iand (by lia) (by lia)))) '(out "pNat A → yv_inside (pAdd A #8) #8 (pAdd A #8) (pAdd A #128)" z) 'out)
						(lemma 'lc_name_up 'local '((X N class)) "(X = natv N ∧ sx_isNat N) ∧ paLT X #4096 → rbe_name N" '(c "X = natv N → (paLT X #4096 ↔ paLT (natv N) #4096)" (by congr)) '(n "sx_isNat N ∧ paLT (natv N) #4096 → rbe_name N" Lid) '(by taut c n))
						(lemma 'lc_width_fits 'local '((X N class)) "(X = natv N ∧ sx_isNat N) ∧ (paLT (yw_sub u40 X u1) #64 ∧ yb_bits u40 X) → sx_isNat N ∧ (paLT mz (natv N) ∧ ¬ paLT u40 (natv N))"
							'(w "yb_bits u40 X ∧ paLT (yw_sub u40 X u1) #64 → paLT mz X ∧ ¬ paLT u40 X" lc_width_up) '(c "X = natv N → (paLT mz X ↔ paLT mz (natv N))" (by congr)) '(c2 "X = natv N → (paLT u40 X ↔ paLT u40 (natv N))" (by congr)) '(by taut w c c2)))
					(let* ((x "(yw_trunc u40 u10 (yw_get M (yp_place_of A V)))") (octet (λ (x) (cat "pNat (yw_lshr u40 u8 " x ") ∧ paLT (yw_lshr u40 u8 " x ") u100")))
							(octets-of "(pNat (yw_lshr u40 u8 X) ∧ pNat (yw_trunc u40 u8 X)) ∧ (pAdd (pMul (yw_lshr u40 u8 X) u100) (yw_trunc u40 u8 X) = X ∧ paLT X #65536)"))
						(list
							(lemma 'lc_word_up 'local '((X N class)) "X = natv N ∧ sx_isNat N → pNat X" '(c "X = natv N → (pNat X ↔ pNat (natv N))" (by congr)) '(n "sx_isNat N → pNat (natv N)" natvNat) '(by taut c n))
							# a word of 16 bits holds the width as an octet
							(lemma 'lc_octet 'local '((X class)) (cat "pNat X ∧ paLT X #65536 → " (octet "X"))
								'(b "pNat X ∧ paLT X #65536 → paLT X #18446744073709551616" (by lia :cert ((0 1)))) '(w "pNat X ∧ paLT X #18446744073709551616 → yb_bits u40 X" rl_word)
								'(h "yb_bits u40 X → (pNat (yw_lshr u40 u8 X) ∧ pNat (yw_trunc u40 u8 X)) ∧ (paLT (yw_trunc u40 u8 X) u100 ∧ pAdd (pMul (yw_lshr u40 u8 X) u100) (yw_trunc u40 u8 X) = X)" rl_whole_8)
								(list 'l (cat octets-of " → paLT (pMul (yw_lshr u40 u8 X) u100) (pMul (pAdd #255 u1) u100)") '(by lia :cert ((0 1) (1 1)))) (list 'n (cat octets-of " → pNat (yw_lshr u40 u8 X)") '(Lsyl anl anl))
								(list 's (cat octets-of " → ¬ paLT #255 (yw_lshr u40 u8 X)") (list 'yx_shifted_8 'n (bkM-nat 255) 'l)) '(t "pNat (yw_lshr u40 u8 X) ∧ ¬ paLT #255 (yw_lshr u40 u8 X) → paLT (yw_lshr u40 u8 X) #256" (by lia :cert ((0 1)))) '(by taut b w h s t))
							(lemma 'lc_octet_at 'local '((Q wff) (M A V class) (m "Q → yi_memory M") (ar "Q → ya_area M A blc_size_arena") (v "Q → pNat V ∧ paLT V #4096")) (cat "Q → " (octet x))
								'(b "pNat V ∧ paLT V #4096 → paLT V #18446744073709551616" (by lia :cert ((0 1)))) '(w "pNat V ∧ paLT V #18446744073709551616 → yb_bits u40 V" rl_word) '(vb "Q → yb_bits u40 V ∧ paLT V u1000" (by taut v b w))
								'(a "Q → ya_area M (yp_place_of A V) u8" (Lsyl (Lsyl anl anr) (Lsyl yp_place_area (iand ar (Lsyl yp_place_in (iand (Lsyl yp_base ar) vb))))))
								(list 'z "yb_bits u10 mz" (list 'iani (list 'iani (list 'iani (bkM-nat 16) (bkM-lt 0 16)) (not-below 64 16)) (list 'iani 'pZeroNat (list 'mpbir (list 'ordLtCongR (pow2-num 16)) (bkM-lt 0 65536)))))
								(list 't (cat "Q → yb_bits u10 " x) (list 'yx_trunc_bits 'z (not-below 64 16) '(yz_word_bits (yz_get m a)))) (list 'u (cat "yb_bits u10 " x " → pNat " x " ∧ paLT " x " (pow2 u10)") 'anr)
								(list 'p (cat "paLT " x " (pow2 u10) ↔ paLT " x " #65536") (list 'ordLtCongR (pow2-num 16))) (list 'g (cat "Q → pNat " x " ∧ paLT " x " #65536") '(by taut t u p)) '(Lsyl lc_octet g))))
					(list (start-theorem))
					(foldr append '() (map (λ (o) (list (walk-theorem o) (done-theorem o) (row-theorem o) (at-theorem o) (public-theorem o))) sums)))))
		))
