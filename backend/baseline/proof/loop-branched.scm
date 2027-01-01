# The invariant behind a branch that isn't fused, with its 1st arm open: M is the memory at the record, E that at `first-arm`, and N that at `next`
#
#   lc_less_trans, lc_code_less   what each file that fits has, and what fitted before
#   lc_own_record              the record of the branch has the registers of now
#   lc_branched_state          the state, with the 2nd arm among those that wait
(define-library (backend baseline proof loop-branched)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-gone) laid-text run-text)
		(prefix (only (backend baseline proof loop-stays) F) backend/baseline/proof/loop-stays:)
		(prefix (only (backend baseline proof loop-split) F) backend/baseline/proof/loop-split:)
		(prefix (only (backend baseline proof loop-fresh) F) backend/baseline/proof/loop-fresh:)
		(prefix (only (backend baseline proof loop-after) F) backend/baseline/proof/loop-after:))
	(export F more X6)
	(begin
		(define F (unit "backend/baseline/proof/loop-branched"))
		(import-unit F backend/baseline/proof/loop-after:F)
		(import-unit F backend/baseline/proof/loop-split:F)
		(import-unit F backend/baseline/proof/loop-fresh:F)
		(import-unit F backend/baseline/proof/loop-stays:F)
		(define cat string-append)
		(define (f m x) (cat "(yp_field " m " A blf_" x ")"))
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define T (f "E" "open"))
		(define own "(lc_record_at U c)")
		(define more "(adjoin_class V (pair c (lc_arm m n b h q f)))")
		(define X6 "(pAdd X (Tb0 (Tb1 u1)))")
		(define G "(pAdd (natv Z) c)")
		(define sites (cat "(lc_arm_sites R H X " G ")"))
		(define (file m r) (cat "lc_file " m " A H B C Z " r " e l"))
		(define (word t x) (cat "(yw_get N (pAdd " t " blf_branch_" x "))"))
		(define (turn t) (cat "(pNat i ∧ paLT i (Tb0 (Tb0 (Tb1 u1))) → ∃ j ((pNat j ∧ rl_turn (yp_field N A blf_head) i j) ∧ yw_get N (pAdd (pAdd " t " blf_branch_ring) (pMul i u8)) = yw_get N (pAdd (pAdd A blf_ring) (pMul j u8))))"))
		(define kept-fields '("next" "blocks" "body" "last_block" "gen" "opens" "change" "longest" "held" "entry_count"))
		(define (same x m n) (cat (f n x) " = " (f m x)))
		(define kept-text (let loop ((xs kept-fields)) (if (null? (cdr xs)) (same (car xs) "E" "N") (cat "(" (same (car xs) "E" "N") " ∧ " (loop (cdr xs)) ")"))))
		(define (sym . s) (string->symbol (apply cat s)))
		(define (kept x) (list (sym "k_" x) (cat "Q → " (same x "E" "N")) '(by taut ss)))
		(define (from-e x) (list (sym "j_" x) (cat "Q → " (same x "M" "N")) (list 'mEqTrd (sym "k_" x) (list (sym "lc_kept_" x) 'nb 'ca))))
		(define ends "(pAdd C (pMul (natv Z) u8))")

		(define F
			(add-decls F
				(list
					(lemma 'lc_less_trans 'local '((N O P M R S A H B C Z class) (bound e l set)) "lc_less N P O R A H B C Z ∧ lc_less O R M S A H B C Z → lc_less N P M S A H B C Z"
						(list 'a (cat "lc_less N P O R A H B C Z → (" (file "N" "P") " → " (file "O" "R") ")") 'lc_less_at) (list 'd (cat "lc_less O R M S A H B C Z → (" (file "O" "R") " → " (file "M" "S") ")") 'lc_less_at)
						(list 'k (cat "lc_less N P O R A H B C Z ∧ lc_less O R M S A H B C Z → (" (file "N" "P") " → " (file "M" "S") ")") '(by taut a d))
						(list 'z (cat "lc_less N P O R A H B C Z ∧ lc_less O R M S A H B C Z → ∀ e ∀ l (" (file "N" "P") " → " (file "M" "S") ")") '(!! iald e (!! iald l k))) '(y "lc_less N P O R A H B C Z ∧ lc_less O R M S A H B C Z → lc_less N P M S A H B C Z" z) 'y)
					(lemma 'lc_code_less 'local '((N O P R A H B C Z I G J class) (bound e l set)) "lc_less N P O R A H B C Z ∧ lc_code O R A H B C Z I G J → lc_code N P A H B C Z I G J"
						(list 'a (cat "lc_less N P O R A H B C Z → (" (file "N" "P") " → " (file "O" "R") ")") 'lc_less_at) (list 'u (cat "lc_code O R A H B C Z I G J → ∀ e ∀ l (" (file "O" "R") " → rbe_Chunk e l I G J)") 'Lid) (list 'd (cat "lc_code O R A H B C Z I G J → (" (file "O" "R") " → rbe_Chunk e l I G J)") '(Lsyl (Lsyl (!! eal l) (!! eal e)) u))
						(list 'k (cat "lc_less N P O R A H B C Z ∧ lc_code O R A H B C Z I G J → (" (file "N" "P") " → rbe_Chunk e l I G J)") '(by taut a d))
						(list 'z (cat "lc_less N P O R A H B C Z ∧ lc_code O R A H B C Z I G J → ∀ e ∀ l (" (file "N" "P") " → rbe_Chunk e l I G J)") '(!! iald e (!! iald l k))) '(y "lc_less N P O R A H B C Z ∧ lc_code O R A H B C Z I G J → lc_code N P A H B C Z I G J" z) 'y)
					(lemma 'lc_record_end_1 'local '((U C class)) "pNat U ∧ pNat C → pAdd (pAdd U (pMul C #160)) #160 = pAdd U (pMul (ms C) #160)" '(by lia))
					(lemma 'lc_record_end 'local '((U C class)) "pNat U ∧ pNat C → pAdd (lc_record_at U C) blc_size_branch = lc_record_at U (ms C)" 'lc_record_end_1)
					(lemma 'lc_own_record 'local
						(list '(Q wff) '(N A T G class) '(b set) '(bound i j s r x set) (list 'nc (cat "Q → pNat " (f "N" "change"))) '(rg "Q → rl_regs N A b ∧ rbe_Regs b") (list 'mk (cat "Q → yw_get N T = " (f "N" "change"))) (list 'ge (cat "Q → " (word "T" "gen") " = " (f "N" "gen")))
							(list 'fu (cat "Q → " (word "T" "fused") " = mz")) '(sv "Q → lc_saved N A T (Tb0 (Tb0 (Tb1 u1)))") '(te "Q → T = G"))
						"Q → lc_record N A G b"
						(list 'u (cat "lc_saved N A T (Tb0 (Tb0 (Tb1 u1))) → " (turn "T")) '(by inst (lc_saved N A T (Tb0 (Tb0 (Tb1 u1)))) i)) (list 'v (cat "Q → " (turn "T")) '(Lsyl u sv))
						'(z "Q → lc_record N A T b" (!! lc_fresh_record i j s r x nc rg mk ge fu v)) '(c "T = G → (lc_record N A T b ↔ lc_record N A G b)" (by congr)) '(by taut z c te)))))

		# --The state
		(define state-of-M (cat "((pNat P ∧ yp_field M A blf_next = pAdd In P) ∧ (pNat I ∧ yp_field M A blf_pos = pAdd H I)) ∧ (ll_state M A H B C (natv Z) S ∧ lc_rest O W Y F Z A C U J M V c S D P I u1)"))
		(define rest-of-M "((yp_field M A blf_open = lc_record_at U c ∧ yp_field M A blf_body = u1) ∧ (yp_field M A blf_entry_count = mz ∧ yp_field M A blf_longest = blc_most)) ∧ (((lc_waiting V c ∧ lc_arms_read O W Y F V) ∧ (lc_records M A U V ∧ lc_gens M A U J c P)) ∧ (lc_sites M U Z S c ∧ (lc_known W M C Z D I u1 ∧ lc_first M A C D P I u1)))")
		(define opened (cat "lc_opened E N A H B C Z R " T " " G " X"))
		(define (run m) (cat "yv_state " m " A" run-text))
		(define F
			(add-decls F
				(list
					(lemma 'lc_branched_state 'local
						(list '(Q wff) '(O W Y F A In Stop C Z U J H End Source B M E N V S R D P L I X class) '(c m n b h q f set) '(bound l v x y p k i g r d o t j s e w a z1 z2 z3 z4 set)
							'(ma "Q → yi_memory M") '(ba "Q → yb_bits u40 A") (list 'sa (cat "Q → " (run "M"))) '(me "Q → yi_memory E") (list 'se (cat "Q → " (run "E"))) '(mn "Q → yi_memory N") (list 'sn (cat "Q → " (run "N"))) (list 'od (cat "Q → " opened))
							'(mk "Q → yj_branches M U (lc_record_at U c) J (yp_field M A blf_change) H End") '(bl "Q → pr l x ∈ W → word_below (natv Z) l") '(st "Q → lc_state O W Y F Z In A H B C U J M V c S D P I u1") '(hm "Q → yp_field M A blf_held = mz")
							'(go "Q → lc_gone M E A C U J Z c H B S R") '(s1 "Q → S ⊆ R") '(s2 "Q → pair p (pair l k) ∈ R → pair p (pair l k) ∈ S ∨ paLT l (natv Z)")
							'(nx "Q → yp_field E A blf_next = pAdd In L") '(px "Q → yp_field E A blf_pos = pAdd H X") '(pl "Q → (pNat P ∧ pNat L) ∧ ¬ paLT L P") '(iy "Q → (pNat I ∧ pNat X) ∧ ¬ paLT X I")
							'(rg "Q → rl_regs E A b ∧ rbe_Regs b") '(ty "Q → lc_types n h") '(bd "Q → lc_body O W Y F V c m n q f"))
						(cat "Q → lc_state O W Y F Z In A H B C U J N " more " (ms c) " sites " D L " X6 " u1 ∧ (((yp_field N A blf_held = mz ∧ rl_regs N A b) ∧ (lc_less N " sites " E R A H B C Z ∧ lc_less E R M S A H B C Z)) ∧ (lc_quads N M U c ∧ " (word own "quad") " = pAdd H (pAdd X u2)))")
						(list 'wa (cat "Q → " (laid-text "M")) '(lc_laid_where ma ba sa)) (list 'we (cat "Q → " (laid-text "E")) '(lc_laid_where me ba se)) '(nb "Q → pNat A" (yz_nat ba)) (list 'ss0 (cat "Q → " state-of-M) 'st)
						(list 'ru (cat "Q → " rest-of-M) '(Lsyl (Lsyl anr anr) ss0)) '(wt "Q → lc_waiting V c" (by taut ru)) '(nc "Q → pNat c" (Lsyl lc_waiting_nat wt))
						(list 'gg (cat "Q → (lc_calm M E A C U Z c ∧ lc_past M E A J) ∧ (ll_state E A H B C (natv Z) R ∧ ll_less E (yp_field E A blf_pos) R M (yp_field M A blf_pos) S H B C (natv Z))") 'go) '(ca "Q → lc_calm M E A C U Z c" (Lsyl (Lsyl anl anl) gg))
						'(oe "Q → yp_field E A blf_open = lc_record_at U c" (mEqTrd (lc_kept_open nb ca) (by taut ru)))
						# what the blocks left
						(list 'ss (cat "Q → ((yv_alike E N U (lc_record_at U c) ∧ yv_alike E N C " ends ") ∧ lc_past E N A J) ∧ " kept-text) '(!! lc_opened_stays k a t x v g e w r me ba se mn sn oe nc od))
						(list 'op (cat "Q → (" (f "N" "open") " = pAdd " T " blc_size_branch ∧ " (f "N" "pos") " = pAdd H " X6 ") ∧ (((yw_get N " T " = " (f "E" "change") " ∧ " (word T "gen") " = " (f "E" "gen") ") ∧ (" (word T "quad") " = pAdd H (pAdd X u2) ∧ " (word T "fused") " = mz)) ∧ (lc_saved N A " T " (Tb0 (Tb0 (Tb1 u1))) ∧ (ll_state N A H B C (natv Z) " sites " ∧ lc_less N " sites " E R A H B C Z)))")
							(list 'by 'taut 'od (list 'lc_opened 'E 'N 'A 'H 'B 'C 'Z 'R '(yp_field E A blf_open) '(pAdd (natv Z) c) 'X)))
						(kept "next") (kept "change") (kept "body") (kept "last_block") (kept "gen") (kept "entry_count") (kept "longest") (kept "held")
						(from-e "body") (from-e "last_block") (from-e "gen") (from-e "entry_count") (from-e "longest") (from-e "held")
						(list 'cu (cat "Q → ((yv_alike M E (pAdd A blf_blocks) (pAdd A blf_change) ∧ yv_alike M E (pAdd A blf_out) (pAdd A blf_pos)) ∧ (yv_alike M E (pAdd A blf_out_end) (pAdd A blf_order) ∧ yv_alike M E (pAdd A blf_entry_count) (pAdd A blf_next_entry))) ∧ (lc_seen M E C Z ∧ yv_alike M E U (lc_record_at U c))") 'ca)
						'(al "Q → yv_alike M N U (lc_record_at U c)" (yv_alike_then (Lsyl (Lsyl anr anr) cu) (Lsyl (Lsyl anl (Lsyl anl anl)) ss))) '(sy "Q → lc_seen M N C Z" (!! lc_seen_then l v (Lsyl (Lsyl anl anr) cu) (!! lc_seen_of l v (by taut wa) (Lsyl (Lsyl anr (Lsyl anl anl)) ss))))
						'(e3 "Q → (yp_open E A ↔ yp_open M A)" (Lsyl rl_open_is (iand (lc_kept_open nb ca) (lc_kept_opens nb ca)))) '(c1 "yp_field N A blf_change = yp_field E A blf_change → (pNat (yp_field N A blf_change) ↔ pNat (yp_field E A blf_change))" (by congr))
						'(nn "Q → (pNat J ∧ pNat (yp_field M A blf_change)) ∧ (pNat (yp_field E A blf_change) ∧ pNat (yp_field N A blf_change))" (by taut wa we ss c1))
						'(pa "Q → lc_past M N A J" (!! lc_past_then t x k v g j (Lsyl (Lsyl anr anl) gg) (Lsyl (Lsyl anr anl) ss) nn (lc_kept_gen nb ca) (by taut e3)))
						# the record
						'(rr "Q → rl_regs N A b" (!! lc_opened_keeps_regs k a i x z1 z2 me ba se mn sn oe nc od (Lsyl anl rg)))
						(list 'mo (cat "Q → yw_get N " T " = " (f "E" "change")) '(by taut op)) (list 'go0 (cat "Q → " (word T "gen") " = " (f "E" "gen")) '(by taut op)) (list 'qo (cat "Q → " (word T "quad") " = pAdd H (pAdd X u2)") '(by taut op)) (list 'on (cat "Q → " (f "N" "open") " = pAdd " T " blc_size_branch") '(by taut op))
						(list 'mw (cat "Q → yw_get N " T " = " (f "N" "change")) '(mEqTrd mo (opsSym k_change))) (list 'gw (cat "Q → " (word T "gen") " = " (f "N" "gen")) '(mEqTrd go0 (opsSym k_gen)))
						'(rc "Q → lc_record N A (lc_record_at U c) b" (!! lc_own_record i j s r x (by taut nn) (iand rr (Lsyl anr rg)) mw gw (by taut op) (by taut op) oe))
						(list 'c2 (cat T " = lc_record_at U c → " (word T "gen") " = " (word own "gen")) '(by congr)) (list 'c3 (cat T " = lc_record_at U c → " (word T "quad") " = " (word own "quad")) '(by congr))
						(list 'g1 (cat "Q → " (word own "gen") " = " (f "M" "gen")) '(mEqTrd (opsSym (Lsyl c2 oe)) (mEqTrd gw j_gen))) (list 'q1 (cat "Q → " (word own "quad") " = pAdd H (pAdd X u2)") '(mEqTrd (opsSym (Lsyl c3 oe)) qo))
						(list 'n2 "pNat u2" (bkM-nat 2)) '(a2 "pNat X → pNat u2 → pNat (pAdd X u2)" pAddNat) '(a3 "pNat H → pNat (pAdd X u2) → pNat (pAdd H (pAdd X u2))" pAddNat) (list 'c4 (cat (word own "quad") " = pAdd H (pAdd X u2) → (pNat " (word own "quad") " ↔ pNat (pAdd H (pAdd X u2)))") '(by congr)) (list 'qn (cat "Q → pNat " (word own "quad")) '(by taut wa iy n2 a2 a3 c4 q1))
						# where the input and the output are
						'(nu "Q → pNat U ∧ pNat c" (by taut wa nc)) (list 'te (cat T " = lc_record_at U c → pAdd " T " blc_size_branch = pAdd (lc_record_at U c) blc_size_branch") '(by congr)) '(oo "Q → yp_field N A blf_open = lc_record_at U (ms c)" (mEqTrd on (mEqTrd (Lsyl te oe) (Lsyl lc_record_end nu))))
						(list 'n6 "pNat (Tb0 (Tb1 u1))" (bkM-nat 6)) (list 'a6 (cat "pNat X → pNat (Tb0 (Tb1 u1)) → pNat " X6) 'pAddNat) (list 'u6 (cat "pNat X ∧ pNat (Tb0 (Tb1 u1)) → ¬ paLT " X6 " X") 'lc_add_up) (list 'l6 (cat "((pNat I ∧ pNat X) ∧ pNat " X6 ") ∧ (¬ paLT X I ∧ ¬ paLT " X6 " X) → ¬ paLT " X6 " I") 'lc_le)
						(list 'i6 (cat "Q → (pNat I ∧ pNat " X6 ") ∧ ¬ paLT " X6 " I") '(by taut iy n6 a6 u6 l6))
						'(nq "Q → ((pNat A ∧ pNat U) ∧ (pNat J ∧ pNat c)) ∧ pNat (yp_field M A blf_last_block)" (by taut wa nc))
						(list 're (cat "Q → lc_rest O W Y F Z A C U J N " more " (ms c) (adjoin_class R (pair " (word own "quad") " (pair (pAdd (natv Z) c) mz))) D L " X6 " u1")
							'(!! lc_rest_split l v x y p k i g r d o t j s e w nq al sy pa (by taut wa) mk bl pl i6 s1 s2 oo j_body j_entry_count j_longest (iand j_last_block j_gen) (by taut wa) (iand rc ty) bd g1 qn (by taut ss0)))
						(list 'c5 (cat (word own "quad") " = pAdd H (pAdd X u2) → (lc_rest O W Y F Z A C U J N " more " (ms c) (adjoin_class R (pair " (word own "quad") " (pair (pAdd (natv Z) c) mz))) D L " X6 " u1 ↔ lc_rest O W Y F Z A C U J N " more " (ms c) (adjoin_class R (pair (pAdd H (pAdd X u2)) (pair (pAdd (natv Z) c) mz))) D L " X6 " u1)") '(by congr))
						(list 'r5 (cat "Q → lc_rest O W Y F Z A C U J N " more " (ms c) (adjoin_class R (pair (pAdd H (pAdd X u2)) (pair (pAdd (natv Z) c) mz))) D L " X6 " u1") '(by taut re c5 q1)) (list 'r6 (cat "Q → lc_rest O W Y F Z A C U J N " more " (ms c) " sites " D L " X6 " u1") 'r5)
						(list 's0 (cat "Q → ((pNat L ∧ yp_field N A blf_next = pAdd In L) ∧ (pNat " X6 " ∧ yp_field N A blf_pos = pAdd H " X6 ")) ∧ (ll_state N A H B C (natv Z) " sites " ∧ lc_rest O W Y F Z A C U J N " more " (ms c) " sites " D L " X6 " u1)")
							'(iand (iand (iand (Lsyl (Lsyl anr anl) pl) (mEqTrd k_next nx)) (iand (Lsyl (Lsyl anr anl) i6) (by taut op))) (iand (by taut op) r6)))
						(list 's3 (cat "Q → lc_state O W Y F Z In A H B C U J N " more " (ms c) " sites " D L " X6 " u1") 's0)
						# what fitted before
						(list 'm1 (cat (f "E" "pos") " = pAdd H X ∧ " (f "M" "pos") " = pAdd H I → (paLT " (f "E" "pos") " " (f "M" "pos") " ↔ paLT (pAdd H X) (pAdd H I))") '(by congr)) '(m2 "((pNat H ∧ pNat I) ∧ pNat X) ∧ ¬ paLT X I → ¬ paLT (pAdd H X) (pAdd H I)" lc_up_same)
						(list 'up (cat "Q → ¬ paLT " (f "E" "pos") " " (f "M" "pos")) '(by taut wa iy px ss0 m1 m2))
						'(le "Q → lc_less E R M S A H B C Z" (lc_less_of (by taut wa we) up (Lsyl (Lsyl anr anr) gg)))
						'(iand s3 (iand (iand (iand (mEqTrd j_held hm) rr) (iand (by taut op) le)) (iand (!! lc_quads_same i nu al) q1)))))))
		))
