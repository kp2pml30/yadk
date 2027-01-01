# `yj_J2`: the states where the open branches and the changes are as `yj_log` of log.scm says, with what the blocks need that write or undo them.
# For `goes-theorems`: `logged-end` proves the ends of a block, and `logged-given` its hypothesis `g`
(define-library (backend baseline proof logged)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof formulas) add-decls decls-text run-names all-of)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof states) name-with name-of number-of-block parts-of parameters-of as-sets)
		(only (backend baseline proof closed) state-class end-parts set-of-block set-of-list set-proof picked list-proof member-proof list-terms block-of)
		(only (backend baseline proof record-forms) at open change ends-of more-of more-wff same-term)
		(only (backend baseline proof log) say lemma definition set-and-all)
		(prefix (only (backend baseline proof log) F) backend/baseline/proof/log:)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:))
	(export F mm0 fine-at in-J2 J2 logged-end logged-given from-start-of)
	(begin
		(define F (unit "backend/baseline/proof/logged"))
		(import-unit F backend/baseline/proof/log:F)
		(import-unit F backend/baseline/proof/members:F)
		(define str string-append)
		(define text term->text)
		(define run '(A Count Opens Opens_end Out End))
		(define run-of " A Count Opens Opens_end Out End")
		(define (bln name) (str "bln_" (symbol->string name)))
		# formulas are text here, and so is the memory M in them
		(define (open-at m) (str "(" (text (at (string->symbol m) open)) ")"))
		(define (change-at m) (str "(" (text (at (string->symbol m) change)) ")"))
		(define (log m t c) (str "yj_log " m " A Count Opens " t " Opens_end " c " Out End"))
		(define (branch m r k) (str "yj_branch " m " " r " " k " Out End"))
		(define (all m) (str "yj_all " m run-of))
		(define (saving m t i) (str "yj_saving " m run-of " " t " " i))
		(define all-body (log "M" (open-at "M") (change-at "M")))
		(define (saving-body m t i) (str "(" (open-at m) " = pAdd " t " #160 ∧ yw_get " m " " t " = " (change-at m) ") ∧ (" (log m t (change-at m)) " ∧ " (branch m t i) ")"))

		# --The class
		(define F
			(add-decls F
				(list
					(definition 'yj_all (cons 'M run) '() all-body)
					# the branch T is behind the last open one, and the first I words of its ring are there
					(definition 'yj_saving (cons 'M (append run '(T I))) '() (saving-body "M" "T" "I")))))
		# the blocks with more to say than `yj_all`: #(NAME PREDICATE VARIABLES PARAMETERS BODY), where BODY is of the arguments with these numbers
		(define specials
			(list
				(vector 'save 'yj_at_save '(i t) '(1 4) (λ (i t) (saving "M" t i)))
				(vector 'first_arm_82 'yj_at_put '(k i t) '(1 5 4) (λ (k i t) (str (saving "M" t i) " ∧ ¬ paLT #11 " k)))
				(vector 'undo 'yj_at_undo '(f c) '(3 4) (λ (f c) (str c " = yw_get M " f)))
				(vector 'restore 'yj_at_restore '(f) '(3) (λ (f) (branch "M" f "#12")))
				(vector 'sink_arm 'yj_at_sink '() '() (λ () (branch "M" (open-at "M") "#12")))))
		(define names (map (λ (s) (vector-ref s 0)) specials))
		(define predicate (ilist 'X 'M run))
		(define (body-with s xs) (apply (vector-ref s 4) xs))
		(define (joined xs) (if (null? (cdr xs)) (car xs) (str (car xs) " ∧ (" (joined (cdr xs)) ")")))
		(define (guard-of vs ks) (joined (zip (λ (v k) (str "yb_at X #" (number->string k) " (yb_bv #64) " v)) vs ks)))
		(define (small v) (symbol->string v))
		(define (upper v) (cdr (assq v '((i . "I") (t . "T") (k . "K") (f . "R") (c . "C")))))
		(define (at-text s b m) (if (null? (vector-ref s 2)) (body-with s '()) (str (symbol->string (vector-ref s 1)) " " b " " m run-of)))
		# the definition of a special block, its `set-and-all`, and NAME_in: it holds of a list where the arguments have the values
		(define (special-decls s)
			(define name (vector-ref s 1))
			(define prefix (symbol->string name))
			(define vs (vector-ref s 2))
			(define ks (vector-ref s 3))
			(define ws (map small vs))
			(define Vs (map upper vs))
			(define n (length vs))
			(define body (body-with s ws))
			(define guard (guard-of ws ks))
			(define es (map (λ (v) (name-with "e_" v)) vs))
			(define as (map (λ (v) (name-with "a_" v)) vs))
			(define ns (map (λ (v) (name-with "n_" v)) vs))
			(define name0 (name-with prefix "_in0"))
			(define statement (str "Q → " (at-text s "X" "M")))
			(define binders
				(append (zip (λ (a p) (list a (str "Q → yb_at X #" (number->string (cdr p)) " (yb_bv #64) " (car p)))) as (zip cons Vs ks))
					(append (zip (λ (n V) (list n (str "Q → is_set " V))) ns Vs) (list (list 'h (str "Q → " (body-with s Vs)))))))
			(define classes (list '(Q wff) (append predicate (append (map string->symbol Vs) '(class)))))
			(define env '((e "Q → yi_env X")))
			(define (part i n h) (cond ((= n 1) h) ((= i 0) (list 'Lsyl 'anl h)) (else (part (- i 1) (- n 1) (list 'Lsyl 'anr h)))))
			(cons (definition name predicate vs (foldr (λ (v r) (str "∀ " v " " r)) (str "(" guard " → " body ")") ws))
				(append (set-and-all (cons name predicate) vs guard body)
					(list
						(apply lemma
							(ilist name0 'local (append classes (cons (cons 'bound (append vs '(x y set))) (append env binders))) statement
								(append
									(map
										(λ (i)
											(list (list-ref es i) (str "Q ∧ (" guard ") → " (list-ref Vs i) " = " (list-ref ws i))
												(list '!! 'yj_one0 'x 'y (list 'ax_mp (bkM-nat (list-ref ks i)) 'yn_number) 'yr_pr_set (list 'Lsyl (list-ref ns i) 'anl) '(Lsyl e anl) (list 'Lsyl (list-ref as i) 'anl) (part i n 'anr))))
										(iota 0 1 n))
									(list
										(list 'q (str (joined (zip (λ (V v) (str V " = " v)) Vs ws)) " → ((" (body-with s Vs) ") ↔ (" body "))") '(by congr))
										(list 'z (str "Q ∧ (" guard ") → " body) (append '(by taut q h) es))
										(append (cons '!! (cons (name-with prefix "_all") vs)) '(z))))))
						(lemma (name-with prefix "_in") 'pub (append classes (append env binders)) statement (append (list '!! name0) (append vs (append '(x y e) (append as (append ns '(h)))))))
						(lemma (name-with prefix "_out") 'pub
							(append (list '(Q wff) (append predicate '(class)) (append vs '(set)) (list 'h statement))
								(zip (λ (a p) (list a (str "Q → yb_at X #" (number->string (cdr p)) " (yb_bv #64) " (car p)))) as (zip cons ws ks)))
							(str "Q → " body) (list 'z (str (at-text s "X" "M") " → " guard " → " body) (name-with prefix "_set")) (append '(by taut z h) as))))))
		(define F
			(add-decls F
				(list
					(lemma 'yj_arg 'local '((Q wff) (G N W R class) (h "pr N (pr W R) ∈ G")) "Q → yb_at G N W R" '(g "yb_at G N W R ↔ pr N (pr W R) ∈ G" Lbiid) '(by taut g h))
					# a name has 1 value
					(lemma 'yj_one0 'local
						'((Q wff) (G N W R class) (t set) (bound x r set) (s "is_set N") (w "is_set W") (u "Q → is_set R") (e "Q → yi_env G") (a "Q → yb_at G N W R") (b "Q → yb_at G N W t")) "Q → R = t"
						'(p "yi_env G ∧ (is_set (pr W r) ∧ is_set (pr W t)) → pr x (pr W r) ∈ G ∧ pr x (pr W t) ∈ G → pr W r = pr W t" yi_env_eq)
						'(z "is_set (pr W r) ∧ is_set (pr W t)" (iani yr_pr_set yr_pr_set))
						'(i0 "pr W t = pr W r → t = r" (yg_same_body w set_is_set)) '(i "pr W r = pr W t → r = t" (opsSym (Lsyl i0 (opsSym Lid))))
						'(ra "yb_at G N W r ↔ pr N (pr W r) ∈ G" Lbiid) '(rb "yb_at G N W t ↔ pr N (pr W t) ∈ G" Lbiid)
						'(c "x = N → (pr x (pr W r) ∈ G ↔ pr N (pr W r) ∈ G)" (by congr)) '(d "x = N → (pr x (pr W t) ∈ G ↔ pr N (pr W t) ∈ G)" (by congr))
						'(k "x = N → yi_env G → yb_at G N W r → yb_at G N W t → r = t" (by taut p z i ra rb c d))
						'(f "yi_env G → yb_at G N W r → yb_at G N W t → r = t" (ax_mp s (!! yi_val0 x k)))
						'(g "r = R → (yb_at G N W r ↔ yb_at G N W R)" (by congr)) '(h "r = R ∧ r = t → R = t" (mEqTrd (opsSym anl) anr))
						'(j "r = R → yi_env G → yb_at G N W R → yb_at G N W t → R = t" (by taut f g h))
						'(l "is_set R → yi_env G → yb_at G N W R → yb_at G N W t → R = t" (!! yi_val0 r j))
						'(by taut l u e a b)))))
		(define F
			(fold
				(λ (F s) (if (null? (vector-ref s 2)) F (add-decls F (special-decls s))))
				F specials))

		# what holds of a state at the start of B with the arguments X
		(define (fine b x m) (str "yj_fine " b " " x " " m run-of))
		(define fine-body
			(str "(B = bln_save ∨ (B = bln_first_arm_82 ∨ " (all "M") ")) ∧ (" (joined (map (λ (s) (str "(B = " (bln (vector-ref s 0)) " → " (at-text s "X" "M") ")")) specials)) ")"))
		(define F (add-decls F (list (definition 'yj_fine (ilist 'B 'X 'M run) '() fine-body))))
		(define fine-is (list 'd (str (fine "B" "X" "M") " ↔ " fine-body) 'Lbiid))
		(define (not-in xs) (map (λ (n) (list (name-with "n_" n) (str "¬ B = " (bln n)))) xs))
		(define F
			(add-decls F
				(list
					(lemma 'yj_fine_same 'local (list (append '(B C X Y M N) (append run '(class)))) (str "B = C ∧ (X = Y ∧ M = N) → (" (fine "B" "X" "M") " ↔ " (fine "C" "Y" "N") ")") '(by congr)))))
		(define F
			(add-decls F
				(cons
					(apply lemma (list 'yj_fine_all 'pub (append (list '(Q wff) (append '(B X M) (append run '(class)))) (append (not-in '(save first_arm_82)) (list (list 'h (str "Q → " (fine "B" "X" "M")))))) (str "Q → " (all "M"))
						fine-is '(by taut d h n_save n_first_arm_82)))
					(cons
						(apply lemma (list 'yj_fine_else 'pub (append (list '(Q wff) (append '(B X M) (append run '(class)))) (append (not-in names) (list (list 'h (str "Q → " (all "M")))))) (str "Q → " (fine "B" "X" "M"))
							fine-is (append '(by taut d h) (map (λ (n) (name-with "n_" n)) names))))
						(foldr
							(λ (s r)
								(define name (vector-ref s 0))
								(define alone? (memq name '(save first_arm_82)))
								(define others (filter (λ (n) (not (eq? n name))) names))
								(define b (bln name))
								(define classes (append '(X M) (append run '(class))))
								(define is (list 'd (str (fine b "X" "M") " ↔ (" b " = bln_save ∨ (" b " = bln_first_arm_82 ∨ " (all "M") ")) ∧ (" (joined (map (λ (s) (str "(" b " = " (bln (vector-ref s 0)) " → " (at-text s "X" "M") ")")) specials)) ")") 'Lbiid))
								(define same (list 'r (str b " = " b) 'mEqId))
								(define at-start (str "Q → " (at-text s "X" "M")))
								(ilist
									(apply lemma
										(append (list (name-with "yj_fine_in_" name) 'pub (append (list '(Q wff) classes) (append (if alone? '() (list (list 'a (str "Q → " (all "M"))))) (list (list 'h at-start)))) (str "Q → " (fine b "X" "M")) is same)
											(append (map (λ (n) (list (name-with "n_" n) (str "¬ " b " = " (bln n)) (bkM-ne (number-of-block name) (number-of-block n)))) others)
												(list (append '(by taut d r h) (append (if alone? '() '(a)) (map (λ (n) (name-with "n_" n)) others)))))))
									(lemma (name-with "yj_fine_of_" name) 'pub (list '(Q wff) classes (list 'h (str "Q → " (fine b "X" "M")))) at-start is same '(by taut d r h))
									r))
							'() specials)))))
		(define F (add-decls F (state-class 'yj_J2 run (λ (b a m _) (fine b a m)))))
		(define J2 (cons 'yj_J2 run))
		(define (fine-at b x mem) (ilist 'yj_fine b x mem run))
		(define in-J2 (list (str "(" (text J2) ")") 'yj_J2_on (text (fine-at '(cv q) '(cv y) '(cv v)))))

		# --Numbers of the run and of the blocks
		(define Open (at 'M open))
		(define Change (at 'M change))
		(define (nat x) (list 'pNat x))
		(define (ge x y) (list 'wn (list 'paLT x y)))
		(define (plus x n) (list 'pAdd x (num n)))
		(define (div k p x) (list 'yl_div (num k) p x))
		(define (minus x n) (list 'yw_sub (num 64) x (num n)))
		(define (words . xs) (zip (λ (i x) (list i x 64)) (iota 1 1 (+ 1 (length xs))) xs))
		(define bounds
			(append (map nat (list 'A 'Opens 'Opens_end 'Out Open Change))
				(list (ge Open 'Opens) (ge 'Opens_end Open) (ge Change 'Opens_end) (ge 'Out Change) (ge 'Out 'Opens_end) (ge 'Out Open) (ge Change 'Opens) (ge 'Opens_end 'Opens) (div 160 'Opens Open) (div 24 'Opens_end Change))))
		(define entry (list 'pAdd (plus 'X4 64) (list 'pMul 'X5 (num 8))))
		(define last (minus 'X1 24))
		(define top (minus Open 160))
		(define place (list 'yw_add (num 64) (at 'M (field "head")) 'X1)) # in the ring, before it wraps
		(define more (list 'yw_add (num 64) 'X5 (num 1)))
		# NAME BLOCK PARAMETERS MORE GOALS
		(define facts
			(list
				(list 'yj_bounds 'finish_34 (words 'A) '() bounds)
				(list 'yj_save_facts 'save (words 'X1 'A 'X3 'X4) '() (list (nat 'X1) (nat place) (nat (minus place 12)) (nat 'X4)(ge 'X4 'Opens) (ge 'Opens_end (plus 'X4 160)) (div 160 'Opens 'X4)))
				(list 'yj_put_facts 'first_arm_82 (words 'X1 'A 'X3 'X4 'X5 'X6 'X7) '()
					(list (nat 'X4) (nat 'X5) (nat more) (nat entry) (nat (plus entry 8)) (ge 'X4 'Opens) (ge 'Opens_end (plus 'X4 160)) (ge entry 'Opens) (ge entry 'X4) (ge entry (plus 'X4 8)) (ge entry entry) (ge 'Opens_end (plus entry 8))
						(list 'wceq more (plus 'X5 1))))
				(list 'yj_undo_facts 'undo (words 'X1 'A 'X3 'X4) '()
					(list (nat 'X1) (nat 'X3) (nat 'X4) (ge 'X3 'Opens) (ge Open (plus 'X3 160)) (ge 'Opens_end (plus 'X3 160)) (div 160 'Opens 'X3) (ge 'X4 'Opens_end) (ge 'X1 'X4) (ge Change 'X1) (ge Change 'X4) (div 24 'Opens_end 'X1)
						(div 24 'Opens_end 'X4)))
				(list 'yj_undo_last 'undo (words 'X1 'A 'X3 'X4) (list (list #false (ge 'X1 (plus 'X4 24)))) (list (nat last) (ge last 'X4) (ge last 'Opens_end) (ge Change (plus last 24)) (div 24 'Opens_end last)))
				(list 'yj_second_facts 'second_arm (words 'A) '() (list (nat top) (nat (list 'yw_get 'M top)) (ge top 'Opens) (ge Open (plus top 160)) (div 160 'Opens top)))
				(list 'yj_sink_facts 'sink_arm (words 'A) '() (list (ge 'Opens_end (plus Open 160))))
				(list 'yj_restore_facts 'restore (words 'X1 'A 'X3) '() (list (nat 'X1) (nat 'X3) (ge 'X3 'Opens) (ge 'Opens_end (plus 'X3 160))))
				(list 'yj_assign_facts 'assign (words 'A 'X2 'X3 'X4) '() (list (nat 'X2) (ge 'X2 (list 'pAdd 'A (num 82504))) (ge (list 'pAdd 'A (num 148040)) (plus 'X2 16)) (div 16 (list 'pAdd 'A (num 82504)) 'X2)))))
		(define made (map (λ (f) (cons (car f) (fact-theorem (car f) (cadr f) (caddr f) (cadddr f) (list-ref f 4)))) facts))
		(define F (add-decls F (map cdr made)))
		(define (binders-of name) (cdr (list-ref (cdr (assq name made)) 4)))
		(define (goals-of name) (str "Q → " (text (all-of (list-ref (assq name facts) 4)))))
		(define (hyps-of name) (map car (cddr (binders-of name))))
		# a theorem at a block, from FACTS: the steps `f0` with these, and `b0` with `yj_bounds`, A being the hypothesis PA
		(define (at-block-of name facts-name pa classes more statement . steps)
			(define bs (binders-of facts-name))
			(apply lemma
				(ilist name 'pub (append (take bs 2) (append (if (null? classes) '() (list (append classes '(class)))) (append (cddr bs) more))) statement
					(list 'f0 (goals-of facts-name) (cons facts-name (hyps-of facts-name))) (list 'b0 (goals-of 'yj_bounds) (list 'yj_bounds 'm pa 's)) steps)))
		(define (is-all m) (str (all m) " ↔ " (log m (open-at m) (change-at m))))
		(define (is-saving m t i) (str (saving m t i) " ↔ " (saving-body m t i)))
		(define (is-branch m r k) (str (branch m r k) " ↔ (¬ paLT (yw_get " m " (pAdd " r " #48)) Out ∧ ¬ paLT End (pAdd (yw_get " m " (pAdd " r " #48)) #8)) ∧ (¬ paLT #4096 (yw_get " m " (pAdd " r " #56)) ∧ yj_ring " m " " r " " k ")"))
		(define (is-log m t c) (str (log m t c) " ↔ yj_branches " m " Opens " t " Opens_end " c " Out End ∧ (yj_rising " m " Opens " t " ∧ yj_changes " m " A Count Opens_end " c ")"))
		(define (word-at m r n) (str "(yw_get " m " " (if (= n 0) r (str "(pAdd " r " #" (number->string n) ")")) ")"))
		# what `yj_change` says, of the place P and what goes back there
		(define (entry-body p what value) (str "(¬ paLT " p " (pAdd A #82504) ∧ ¬ paLT (pAdd A #148040) (pAdd " p " #16)) ∧ (yl_div #16 (pAdd A #82504) " p " ∧ yv_kind " what " " value " Count)"))
		(define (change-body m r) (entry-body (word-at m r 0) (word-at m r 8) (word-at m r 16)))
		(define opened (open-at "M"))
		(define changed (change-at "M"))
		(define opened-n (open-at "N"))
		(define changed-n (change-at "N"))
		(define same-text (text (same-term 'N)))
		(define same-is
			(list 'y0 (str same-text " → yj_tables M N A ∧ (" opened-n " = " opened " ∧ (" changed-n " = " changed " ∧ yv_alike M N Opens Out))") 'Lid))
		(define (ends name to args) (str "Q → " (text (all-of (cdr (ends-of name 'N to args))))))
		(define (closed x) (str "(" (text x) ")"))
		(define Entry (closed entry))
		(define Behind (closed (plus entry 8)))
		(define Top (closed top))
		(define Last (closed last))
		(define F
			(add-decls F
				(list
					(lemma 'yj_places_of 'local '((M A In Stop Blocks Count Opens Opens_end Out End Source class)) "yv_state M A In Stop Blocks Count Opens Opens_end Out End Source → yv_places M (pAdd A #82504) (pAdd A #148040) Count"
						'(a "yv_state M A In Stop Blocks Count Opens Opens_end Out End Source → yv_tables M A In Stop Blocks Count Opens Opens_end Out End Source" (Lsyl anr (Lsyl anr (Lsyl anr anr))))
						'(b "yv_tables M A In Stop Blocks Count Opens Opens_end Out End Source → yv_places M (pAdd A #82504) (pAdd A #148040) Count" (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anr anr)))))) '(Lsyl b a))
					(lemma 'yj_bits_A 'local '((M A In Stop Blocks Count Opens Opens_end Out End Source class)) "yv_state M A In Stop Blocks Count Opens Opens_end Out End Source → yb_bits #64 A"
						'(a "yv_state M A In Stop Blocks Count Opens Opens_end Out End Source → yv_run A In Stop Blocks Count Opens Opens_end Out End" (Lsyl anl anr))
						'(b "yv_run A In Stop Blocks Count Opens Opens_end Out End → yb_bits #64 A" anl) '(Lsyl b a))
					# where both tables are as they were
					(at-block-of 'yj_all_next 'yj_bounds 'p1 '(N) (list (list 'h (str "Q → " (all "M"))) (list 'y (str "Q → " same-text))) (str "Q → " (all "N"))
						same-is (list 'h1 (is-all "M") 'Lbiid) (list 'h2 (is-all "N") 'Lbiid) '(a "Q → yv_alike M N Opens Out" (by taut y0 y))
						(list 'n1 (str "Q → (pNat Opens ∧ pNat Out) ∧ (pNat Opens ∧ pNat " opened ")") '(by taut b0)) (list 'n2 (str "Q → (pNat Opens ∧ pNat Out) ∧ (pNat Opens_end ∧ pNat " changed ")") '(by taut b0))
						'(z "pNat Opens → ¬ paLT Opens Opens" (by lia)) '(l1 "Q → ¬ paLT Opens Opens" (by taut z b0)) (list 'l2 (str "Q → ¬ paLT Out " opened) '(by taut b0)) '(l3 "Q → ¬ paLT Opens_end Opens" (by taut b0))
						(list 'l4 (str "Q → ¬ paLT Out " changed) '(by taut b0))
						(list 'a1 (str "Q → yv_alike M N Opens " opened) '(yv_alike_in n1 a l1 l2)) (list 'a2 (str "Q → yv_alike M N Opens_end " changed) '(yv_alike_in n2 a l3 l4))
						(list 'n (str "Q → (pNat Opens ∧ pNat " opened ") ∧ (pNat Opens_end ∧ pNat " changed ")") '(by taut b0))
						(list 'g (str "Q → " (log "N" opened changed)) '(yj_log_same n a1 a2 (by taut h h1)))
						(list 'c (str opened-n " = " opened " ∧ " changed-n " = " changed " → (" (log "N" opened-n changed-n) " ↔ " (log "N" opened changed) ")") '(by congr))
						'(by taut c g y0 y h2)))))
		# the hypothesis r: what the walk of FROM says of its end at TO
		(define (written from to args) (list 'r (ends from to args)))
		(define (alike p j) (str "yv_alike M N " p " " j))
		(define (stated name x . by) (list name (str "Q → " x) (append '(by taut) by)))
		(define nats-of (λ (t) (str "(pNat Opens ∧ pNat " t ") ∧ (pNat Opens_end ∧ pNat " changed ")")))
		# the steps for the part from P to J of the part from X to Y, which is alike by the step H
		(define (inside name x y p j h . by)
			(define (named s) (name-with (symbol->string name) s))
			(list
				(apply stated (ilist (named "n") (str "(pNat " x " ∧ pNat " y ") ∧ (pNat " p " ∧ pNat " j ")") 'b0 'f0 by))
				(apply stated (ilist (named "l") (str "¬ paLT " p " " x) 'b0 'f0 by))
				(apply stated (ilist (named "u") (str "¬ paLT " y " " j) 'b0 'f0 by))
				(list name (str "Q → " (alike p j)) (list 'yv_alike_in (named "n") h (named "l") (named "u")))))
		(define self-ge '((oo "pNat Opens → ¬ paLT Opens Opens" (by lia)) (ee "pNat Opens_end → ¬ paLT Opens_end Opens_end" (by lia)) (ww "pNat Out → ¬ paLT Out Out" (by lia))))
		(define (steps-at name facts-name pa classes more statement . groups) (apply at-block-of (ilist name facts-name pa classes more statement (foldr append '() groups))))
		(define F
			(add-decls F
				(list
					(steps-at 'yj_first_next 'yj_bounds 'p1 '(N) (list (written 'first_arm 'save '()) (list 'h (str "Q → " (all "M")))) (str "Q → " (saving "N" opened "mz"))
						self-ge
						(list (list 'h1 (is-all "M") 'Lbiid) (stated 'a1 (alike "Opens" opened) 'r) (stated 'a0 (alike "Opens_end" "Out") 'r))
						(inside 'a2 "Opens_end" "Out" "Opens_end" changed 'a0 'ee)
						(list
							(stated 'n (nats-of opened) 'b0) (list 'g (str "Q → " (log "N" opened changed)) '(yj_log_same n a1 a2 (by taut h h1)))
							(list 'c (str changed-n " = " changed " → (" (log "N" opened changed-n) " ↔ " (log "N" opened changed) ")") '(by congr))
							(list 'e (str "yw_get N " opened " = " changed " ∧ " changed-n " = " changed " → yw_get N " opened " = " changed-n) '(mEqTrd anl (opsSym anr)))
							(list 'i (str "Q → yj_ring N " opened " mz") 'yj_ring_none) (list 'd (is-branch "N" opened "mz") 'Lbiid) (list 's0 (is-saving "N" opened "mz") 'Lbiid)
							'(by taut r g c e i d s0)))
					# with 12 words in its ring the branch is open
					(steps-at 'yj_save_next 'yj_save_facts 'p2 '(N) (list (list 'v (str "Q → " (saving "M" "X4" "X1"))) '(k "Q → ¬ paLT X1 #12") (list 'y (str "Q → " same-text))) (str "Q → " (all "N"))
						(list
							(list 's0 (is-saving "M" "X4" "X1") 'Lbiid) (list 'd (is-branch "M" "X4" "X1") 'Lbiid) (list 'd2 (is-branch "M" "X4" "#12") 'Lbiid) (list 't "pNat #12" (bkM-nat 12))
							(stated 'i0 "yj_ring M X4 X1" 'v 's0 'd) (stated 'n12 "pNat #12 ∧ pNat X1" 't 'f0) '(i "Q → yj_ring M X4 #12" (yj_ring_part n12 k i0)) (stated 'br (branch "M" "X4" "#12") 'v 's0 'd 'd2 'i)
							(stated 'n (nats-of "X4") 'b0 'f0) (stated 'o1 "yl_div #160 Opens X4" 'f0) (stated 'o2 (str "¬ paLT " changed " Opens_end") 'b0) (stated 'o3 (str "yl_div #24 Opens_end " changed) 'b0)
							(stated 'o4 (str "yw_get M X4 = " changed) 'v 's0) (stated 'lg (log "M" "X4" changed) 'v 's0)
							(list 'g (str "Q → " (log "M" "(pAdd X4 #160)" changed)) '(yj_log_branch n o1 o2 o3 o4 br lg))
							(list 'c (str opened " = pAdd X4 #160 → (" (log "M" opened changed) " ↔ " (log "M" "(pAdd X4 #160)" changed) ")") '(by congr)) (list 'h1 (is-all "M") 'Lbiid)
							(stated 'h (all "M") 'g 'c 'h1 'v 's0) '(yj_all_next m p2 s h y)))
					# 1 word more in its ring
					(steps-at 'yj_put_next 'yj_put_facts 'p2 '(N) (list (list 'r (ends 'first_arm_82 'save '())) (list 'v (str "Q → " (saving "M" "X4" "X5")))) (str "Q → " (saving "N" "X4" "(yw_add #64 X5 #1)"))
						self-ge
						(list '(xx "pNat X4 → ¬ paLT X4 X4" (by lia)) (list 's0 (is-saving "M" "X4" "X5") 'Lbiid) (stated 'a0 (alike "Opens" Entry) 'r) (stated 'a9 (alike Behind "Out") 'r))
						(inside 'a1 "Opens" Entry "Opens" "X4" 'a0 'oo)
						(inside 'a3 "Opens" Entry "X4" Entry 'a0)
						(inside 'a2 Behind "Out" "Opens_end" changed 'a9)
						(list
							(stated 'n (nats-of "X4") 'b0 'f0) (stated 'lg (log "M" "X4" changed) 'v 's0) (list 'g (str "Q → " (log "N" "X4" changed)) '(yj_log_same n a1 a2 lg))
							(stated 'w1 (str "pNat X4 ∧ pNat " Entry) 'f0) (stated 'w2 (str "¬ paLT " Entry " (pAdd X4 #8)") 'f0) '(w "Q → yw_get N X4 = yw_get M X4" (yj_word_0 w1 w2 a3))
							(stated 'bn (str "(pNat X4 ∧ pNat X5) ∧ pNat " Entry) 'f0) (stated 'bl (str "¬ paLT " Entry " " Entry) 'f0) (stated 'bm (branch "M" "X4" "X5") 'v 's0)
							(list 'b (str "Q → " (branch "N" "X4" "X5")) '(yj_branch_same bn bl a3 bm)) (list 'd (is-branch "N" "X4" "X5") 'Lbiid) (stated 'i0 "yj_ring N X4 X5" 'b 'd)
							(stated 'x5 "pNat X5" 'f0) (stated 'val (str "¬ paLT #65535 (yw_get N " Entry ")") 'r) '(i "Q → yj_ring N X4 (pAdd X5 #1)" (yj_ring_more x5 val i0))
							(list 'd2 (is-branch "N" "X4" "(pAdd X5 #1)") 'Lbiid) (list 'q (str "yw_add #64 X5 #1 = pAdd X5 #1 → (" (branch "N" "X4" "(yw_add #64 X5 #1)") " ↔ " (branch "N" "X4" "(pAdd X5 #1)") ")") '(by congr))
							(stated 'b2 (branch "N" "X4" "(yw_add #64 X5 #1)") 'b 'd 'd2 'i 'q 'f0) (list 's9 (is-saving "N" "X4" "(yw_add #64 X5 #1)") 'Lbiid)
							(list 'c (str changed-n " = " changed " → (" (log "N" "X4" changed-n) " ↔ " (log "N" "X4" changed) ")") '(by congr))
							(list 'e1 (str opened-n " = " opened " ∧ " opened " = pAdd X4 #160 → " opened-n " = pAdd X4 #160") '(mEqTrd anl anr))
							(list 'e2 (str "yw_get N X4 = yw_get M X4 ∧ yw_get M X4 = " changed " → yw_get N X4 = " changed) '(mEqTrd anl anr))
							(list 'e3 (str "yw_get N X4 = " changed " ∧ " changed-n " = " changed " → yw_get N X4 = " changed-n) '(mEqTrd anl (opsSym anr)))
							'(by taut r v s0 g w b2 s9 c e1 e2 e3)))
					# the old value of a name behind the changes
					(steps-at 'yj_assign_next 'yj_assign_facts 'p1 '(N) (list (written 'assign 'assign_14 '()) (list 'h (str "Q → " (all "M")))) (str "Q → " (all "N"))
						self-ge
						(list (stated 'a0 (alike "Opens" changed) 'r) (list 'h1 (is-all "M") 'Lbiid) (list 'h2 (is-all "N") 'Lbiid) (list 'cc (str "pNat " changed " → ¬ paLT " changed " " changed) '(by lia))
							(list 'co (str "((pNat " opened " ∧ pNat Opens_end) ∧ pNat " changed ") ∧ (¬ paLT Opens_end " opened " ∧ ¬ paLT " changed " Opens_end) → ¬ paLT " changed " " opened) '(by lia :cert ((0 1) (1 1)))))
						(inside 'a1 "Opens" changed "Opens" opened 'a0 'oo 'co)
						(inside 'a2 "Opens" changed "Opens_end" changed 'a0 'cc)
						(list
							(stated 'x "pNat X2" 'f0) (stated 'xl "¬ paLT X2 (pAdd A #82504)" 'f0) (stated 'xu "¬ paLT (pAdd A #148040) (pAdd X2 #16)" 'f0) (stated 'xd "yl_div #16 (pAdd A #82504) X2" 'f0)
							'(kd "Q → yv_kind (yw_get M X2) (yw_get M (pAdd X2 #8)) Count" (yv_places_at (Lsyl yj_places_of s) (yv_inside_is x xl xu) xd))
							(list 'q
								(str (word-at "N" changed 0) " = X2 ∧ (" (word-at "N" changed 8) " = yw_get M X2 ∧ " (word-at "N" changed 16) " = yw_get M (pAdd X2 #8)) → ("
									(change-body "N" changed) " ↔ " (entry-body "X2" "(yw_get M X2)" "(yw_get M (pAdd X2 #8))") ")")
								'(by congr))
							(list 'd (str "yj_change N A Count " changed " ↔ " (change-body "N" changed)) 'Lbiid)
							(stated 'v (str "yj_change N A Count " changed) 'q 'd 'r 'kd 'xl 'xu 'xd)
							(stated 'n (nats-of opened) 'b0) (stated 'dv (str "yl_div #24 Opens_end " changed) 'b0) (stated 'lg (log "M" opened changed) 'h 'h1)
							(list 'g (str "Q → " (log "N" opened (str "(pAdd " changed " #24)"))) '(yj_log_change n dv a1 a2 v lg))
							(list 'c (str opened-n " = " opened " ∧ " changed-n " = pAdd " changed " #24 → (" (log "N" opened-n changed-n) " ↔ " (log "N" opened (str "(pAdd " changed " #24)")) ")") '(by congr))
							'(by taut c g r h2)))
					# the mark of the branch that is undone is as it was
					(steps-at 'yj_undo_next 'yj_undo_facts 'p2 '(N) (list '(v "Q → X4 = yw_get M X3") (list 'y (str "Q → " same-text))) "Q → X4 = yw_get N X3"
						self-ge
						(list same-is (stated 'a0 (alike "Opens" "Out") 'y0 'y) (stated 'xn "pNat X3 ∧ pNat Out" 'f0 'b0)
							'(lu "((pNat X3 ∧ pNat Opens_end) ∧ pNat Out) ∧ (¬ paLT Opens_end (pAdd X3 #160) ∧ ¬ paLT Out Opens_end) → ¬ paLT Out (pAdd X3 #8)" (by lia :cert ((0 1) (1 1)))) (stated 'xu "¬ paLT Out (pAdd X3 #8)" 'lu 'f0 'b0))
						(inside 'a1 "Opens" "Out" "X3" "Out" 'a0 'ww)
						(list '(w "Q → yw_get N X3 = yw_get M X3" (yj_word_0 xn xu a1)) '(mEqTrd v (opsSym w))))
					# those in front of it stay, up to its mark
					(steps-at 'yj_undo_cut 'yj_undo_facts 'p2 '() (list '(v "Q → X4 = yw_get M X3") (list 'h (str "Q → " (all "M")))) (str "Q → " (log "M" "X3" "X4") " ∧ " (branch "M" "X3" "#12"))
						(list (list 'h1 (is-all "M") 'Lbiid) (stated 'lg (log "M" opened changed) 'h 'h1) (list 'd (is-log "M" opened changed) 'Lbiid) (stated 'bs (str "yj_branches M Opens " opened " Opens_end " changed " Out End") 'lg 'd)
							(stated 'x "pNat X3" 'f0) (stated 'xl "¬ paLT X3 Opens" 'f0) (stated 'xu (str "¬ paLT " opened " (pAdd X3 #160)") 'f0) (stated 'xd "yl_div #160 Opens X3" 'f0)
							'(q "X4 = yw_get M X3 → (pNat X4 ↔ pNat (yw_get M X3))" (by congr)) (stated 'n (str "((pNat Opens ∧ pNat " opened ") ∧ pNat X3) ∧ ((pNat Opens_end ∧ pNat " changed ") ∧ pNat (yw_get M X3))") 'f0 'b0 'v 'q)
							(list 'g (str "Q → " (log "M" "X3" "(yw_get M X3)")) '(yj_log_cut n (yv_inside_is x xl xu) xd lg)) (list 'c (str "X4 = yw_get M X3 → (" (log "M" "X3" "X4") " ↔ " (log "M" "X3" "(yw_get M X3)") ")") '(by congr))
							(list 'b (str "Q → yj_mark (yw_get M X3) Opens_end " changed " ∧ " (branch "M" "X3" "#12")) '(yj_branches_at (yv_inside_is x xl xu) xd bs)) '(by taut c g v b)))
					(steps-at 'yj_undo_sink 'yj_undo_facts 'p2 '(N) (list (list 'r (ends 'undo 'sink_arm '())) (list 'v (str "Q → " (log "M" "X3" "X4") " ∧ " (branch "M" "X3" "#12")))) (str "Q → " (all "N") " ∧ " (branch "N" opened-n "#12"))
						self-ge
						(list (stated 'a0 (alike "Opens" "Out") 'r) (list 'h2 (is-all "N") 'Lbiid) '(xp "pNat X3 → pNat (pAdd X3 #160) ∧ ¬ paLT (pAdd X3 #160) (pAdd (pAdd X3 #64) (pMul #12 #8))" (by lia)) (list 't "pNat #12" (bkM-nat 12))
							'(lo "(((pNat X3 ∧ pNat Opens_end) ∧ pNat Out) ∧ pNat X4) ∧ (¬ paLT Opens_end (pAdd X3 #160) ∧ ¬ paLT Out Opens_end) → ¬ paLT Out X3" (by lia :cert ((0 1) (1 1))))
							'(lp "(((pNat X3 ∧ pNat Opens_end) ∧ pNat Out) ∧ pNat X4) ∧ (¬ paLT Opens_end (pAdd X3 #160) ∧ ¬ paLT Out Opens_end) → ¬ paLT Out (pAdd X3 #160)" (by lia :cert ((0 1) (1 1))))
							(list 'lq (str "((pNat X4 ∧ pNat " changed ") ∧ pNat Out) ∧ (¬ paLT " changed " X4 ∧ ¬ paLT Out " changed ") → ¬ paLT Out X4") '(by lia :cert ((0 1) (1 1)))) '(xx "pNat X3 → ¬ paLT X3 X3" (by lia)))
						(inside 'a1 "Opens" "Out" "Opens" "X3" 'a0 'oo 'lo)
						(inside 'a2 "Opens" "Out" "Opens_end" "X4" 'a0 'lq)
						(inside 'a3 "Opens" "Out" "X3" "(pAdd X3 #160)" 'a0 'lp 'xp)
						(list (stated 'n "(pNat Opens ∧ pNat X3) ∧ (pNat Opens_end ∧ pNat X4)" 'b0 'f0) (stated 'lg (log "M" "X3" "X4") 'v) (list 'g (str "Q → " (log "N" "X3" "X4")) '(yj_log_same n a1 a2 lg))
							(stated 'bn "(pNat X3 ∧ pNat #12) ∧ pNat (pAdd X3 #160)" 'f0 'xp 't) (stated 'bl "¬ paLT (pAdd X3 #160) (pAdd (pAdd X3 #64) (pMul #12 #8))" 'f0 'xp) (stated 'bm (branch "M" "X3" "#12") 'v)
							(list 'b (str "Q → " (branch "N" "X3" "#12")) '(yj_branch_same bn bl a3 bm))
							(list 'c (str opened-n " = X3 ∧ " changed-n " = X4 → (" (log "N" opened-n changed-n) " ↔ " (log "N" "X3" "X4") ")") '(by congr))
							(list 'c2 (str opened-n " = X3 → (" (branch "N" opened-n "#12") " ↔ " (branch "N" "X3" "#12") ")") '(by congr)) '(by taut c c2 g b h2 r)))
					# a branch in front of Opens_end stays as it is
					(steps-at 'yj_keep_branch 'yj_bounds 'p1 '(N R)
						(list '(rn "Q → pNat R") '(rl "Q → ¬ paLT R Opens") '(ru "Q → ¬ paLT Opens_end (pAdd R #160)") (list 'v (str "Q → " (branch "M" "R" "#12"))) (list 'y (str "Q → " same-text))) (str "Q → " (branch "N" "R" "#12"))
						(list same-is (stated 'a0 (alike "Opens" "Out") 'y0 'y) '(xp "pNat R → pNat (pAdd R #160) ∧ ¬ paLT (pAdd R #160) (pAdd (pAdd R #64) (pMul #12 #8))" (by lia)) (list 't "pNat #12" (bkM-nat 12))
							'(lp "((pNat R ∧ pNat Opens_end) ∧ pNat Out) ∧ (¬ paLT Opens_end (pAdd R #160) ∧ ¬ paLT Out Opens_end) → ¬ paLT Out (pAdd R #160)" (by lia :cert ((0 1) (1 1)))))
						(inside 'a3 "Opens" "Out" "R" "(pAdd R #160)" 'a0 'lp 'xp 'rn 'rl 'ru)
						(list (stated 'bn "(pNat R ∧ pNat #12) ∧ pNat (pAdd R #160)" 'rn 'xp 't) (stated 'bl "¬ paLT (pAdd R #160) (pAdd (pAdd R #64) (pMul #12 #8))" 'rn 'xp) '(yj_branch_same bn bl a3 v)))
					(steps-at 'yj_sink_next 'yj_sink_facts 'p1 '(N) (list (list 'v (str "Q → " (branch "M" opened "#12"))) (list 'y (str "Q → " same-text))) (str "Q → " (branch "N" opened "#12"))
						(list (stated 'rn (str "pNat " opened) 'b0) (stated 'rl (str "¬ paLT " opened " Opens") 'b0) (stated 'ru (str "¬ paLT Opens_end (pAdd " opened " #160)") 'f0) '(yj_keep_branch m p1 s rn rl ru v y)))
					(steps-at 'yj_restore_next 'yj_restore_facts 'p2 '(N) (list (list 'v (str "Q → " (branch "M" "X3" "#12"))) (list 'y (str "Q → " same-text))) (str "Q → " (branch "N" "X3" "#12"))
						(list (stated 'rn "pNat X3" 'f0) (stated 'rl "¬ paLT X3 Opens" 'f0) (stated 'ru "¬ paLT Opens_end (pAdd X3 #160)" 'f0) '(yj_keep_branch m p2 s rn rl ru v y))))))

		# --What the blocks need
		(define (needs name) (str "Q → " (text (more-wff (more-of name)))))
		(define F
			(add-decls F
				(list
					(steps-at 'yj_second_given 'yj_second_facts 'p1 '() (list (list 'h (str "Q → " (all "M")))) (needs 'second_arm)
						(list (list 'h1 (is-all "M") 'Lbiid) (list 'd (is-log "M" opened changed) 'Lbiid) (stated 'bs (str "yj_branches M Opens " opened " Opens_end " changed " Out End") 'h 'h1 'd)
							(stated 'x (str "pNat " Top) 'f0) (stated 'xl (str "¬ paLT " Top " Opens") 'f0) (stated 'xu (str "¬ paLT " opened " (pAdd " Top " #160)") 'f0) (stated 'xd (str "yl_div #160 Opens " Top) 'f0)
							(list 'b (str "Q → yj_mark (yw_get M " Top ") Opens_end " changed " ∧ " (branch "M" Top "#12")) '(yj_branches_at (yv_inside_is x xl xu) xd bs))
							(list 'k (str "yj_mark (yw_get M " Top ") Opens_end " changed " ↔ (¬ paLT (yw_get M " Top ") Opens_end ∧ ¬ paLT " changed " (yw_get M " Top ")) ∧ (pNat (yw_get M " Top ") ∧ yl_div #24 Opens_end (yw_get M " Top "))") 'Lbiid)
							'(by taut b k)))
					# the last change behind the mark
					(steps-at 'yj_undo_change 'yj_undo_last 'p2 '() (list (list 'h (str "Q → " (all "M")))) (str "Q → ¬ paLT " Last " X4 ∧ yj_change M A Count " Last)
						(list (list 'h1 (is-all "M") 'Lbiid) (list 'd (is-log "M" opened changed) 'Lbiid) (stated 'cs (str "yj_changes M A Count Opens_end " changed) 'h 'h1 'd)
							(stated 'x (str "pNat " Last) 'f0) (stated 'xl (str "¬ paLT " Last " Opens_end") 'f0) (stated 'xu (str "¬ paLT " changed " (pAdd " Last " #24)") 'f0) (stated 'xd (str "yl_div #24 Opens_end " Last) 'f0)
							(list 'v (str "Q → yj_change M A Count " Last) '(yj_changes_at (yv_inside_is x xl xu) xd cs)) '(by taut v f0)))
					(let ((bs (binders-of 'yj_undo_facts)) (weak (map (λ (h) (list 'Lsyl h 'anl)) (hyps-of 'yj_undo_facts))) (h (list 'h (str "Q → " (all "M")))))
						(apply lemma
							(list 'yj_undo_given0 'local (append (take bs 2) (append '((bound k j set)) (append (cddr bs) (list h)))) (needs 'undo)
								(list 'f0 (goals-of 'yj_undo_facts) (cons 'yj_undo_facts (hyps-of 'yj_undo_facts))) (list 'b0 (goals-of 'yj_bounds) '(yj_bounds m p2 s))
								'(ap "pNat Opens_end → yl_div #24 Opens_end X4 → yl_div #24 Opens_end X1 → ¬ paLT X1 (pAdd X4 #24) ∨ (¬ paLT X4 (pAdd X1 #24) ∨ X1 = X4)" (!! yj_apart_24 k j))
								'(l "(pNat X1 ∧ pNat X4) ∧ ¬ paLT X1 X4 → paLT X4 (pAdd X1 #24)" (by lia :cert ((0 1)))) '(g1 "Q ∧ ¬ X1 = X4 → ¬ paLT X1 (pAdd X4 #24)" (by taut ap l f0 b0))
								(list 'v (str "Q ∧ ¬ X1 = X4 → ¬ paLT " Last " X4 ∧ yj_change M A Count " Last) (cons 'yj_undo_change (append weak '(g1 (Lsyl h anl)))))
								(list 'd (str "yj_change M A Count " Last " ↔ " (change-body "M" Last)) 'Lbiid) '(by taut v d))))
					(let ((bs (binders-of 'yj_undo_facts)) (h (list 'h (str "Q → " (all "M")))))
						(lemma 'yj_undo_given 'pub (append bs (list h)) (needs 'undo) (append '(!! yj_undo_given0 k j) (append (hyps-of 'yj_undo_facts) '(h)))))
					(steps-at 'yj_sink_given 'yj_bounds 'p1 '() (list (list 'h (str "Q → " (branch "M" opened "#12")))) (needs 'sink_arm) (list (list 'd (is-branch "M" opened "#12") 'Lbiid) '(by taut d h)))
					(steps-at 'yj_restore_given 'yj_restore_facts 'p2 '() (list (list 'h (str "Q → " (branch "M" "X3" "#12")))) (needs 'restore)
						(list (list 'd (is-branch "M" "X3" "#12") 'Lbiid) (stated 'i "yj_ring M X3 #12" 'd 'h) (stated 'x "pNat X1" 'f0)
							'(v "Q ∧ paLT X1 #12 → ¬ paLT #65535 (yw_get M (pAdd (pAdd X3 #64) (pMul X1 #8)))" (yj_ring_at (Lsyl x anl) anr (Lsyl i anl))) '(by taut d h v))))))

		# --For `goes-theorems`. FROM gives what the block NAME has at its start, WANTED? being of the part; in an end it is without what holds there
		(define (from-start-of name) (λ (wanted?) (list 'Lsyl (picked (all-of (map as-sets (parts-of (block-of name)))) wanted?) '(Lsyl o (Lsyl anl anl)))))
		(define (is? head) (λ (t) (and (pair? t) (eq? (car t) head))))
		(define (starts? t s) (and (pair? t) (let loop ((a (string->list s)) (b (string->list (symbol->string (car t))))) (or (null? a) (and (pair? b) (eqv? (car a) (car b)) (loop (cdr a) (cdr b)))))))
		# LEMMA with its hypotheses at the start of the block, which are those of FACTS-NAME, and the proofs MORE
		(define (used from name lemma-name facts-name more)
			(define ps (parameters-of (block-of name)))
			(define (bits x) (from (λ (t) (equal? t (list 'yb_bits (num 64) (as-sets x))))))
			(define A-bits # of a parameter or else of the run
				(if (find (λ (p) (eq? (cadr p) 'A)) ps) (bits 'A) (list 'Lsyl 'yj_bits_A (from (is? 'yv_state)))))
			(define (hyp h)
				(case h
					((m) (from (is? 'yi_memory)))
					((s) (from (is? 'yv_state)))
					((f) (from (is? (name-with "yv_at_" name))))
					((b) (from (λ (t) (starts? t "yv_back_"))))
					(else (if (eq? facts-name 'yj_bounds) A-bits (bits (cadr (find (λ (p) (eq? h (name-with "p" (car p)))) ps)))))))
			(cons lemma-name (append (map hyp (hyps-of facts-name)) more)))
		(define (ne a b) (bkM-ne (number-of-block a) (number-of-block b)))
		# what the block NAME, one of `specials`, has at its start by the proof FINE of `yj_fine`, and `yj_all` of any other but `save` and `first_arm_82`
		(define (special-from name fine)
			(define s (find (λ (s) (eq? (vector-ref s 0) name)) specials))
			(define at-start (list (name-with "yj_fine_of_" name) fine))
			(if (null? (vector-ref s 2)) at-start (ilist (name-with (symbol->string (vector-ref s 1)) "_out") at-start (map (λ (k) (list 'yj_arg (member-proof k))) (vector-ref s 3)))))
		(define (all-from name fine) (list 'yj_fine_all (ne name 'save) (ne name 'first_arm_82) fine))
		(define (logged-given fine)
			(λ (h name from)
				(cond
					((not (eq? h 'g)) #false)
					((eq? name 'second_arm) (used from name 'yj_second_given 'yj_second_facts (list (all-from name fine))))
					((eq? name 'undo) (used from name 'yj_undo_given 'yj_undo_facts (list (all-from name fine))))
					((eq? name 'sink_arm) (used from name 'yj_sink_given 'yj_bounds (list (special-from name fine))))
					((eq? name 'restore) (used from name 'yj_restore_given 'yj_restore_facts (list (special-from name fine))))
					((eq? name 'first_arm_82) (list 'Lsyl 'anr (special-from name fine)))
					(else #false))))
		# the proof of an end, where FINE is that of `yj_fine` from what holds at the start
		(define (logged-end fine)
			(λ (x name)
				(define e (end-parts x))
				(define to (vector-ref e 1))
				(define xs (list-terms (vector-ref e 2)))
				(define says (caddr (caddr (vector-ref e 0))))
				(define (from wanted?) (list 'Lsyl ((from-start-of name) wanted?) 'anl))
				(define (said wanted?) (let ((p (picked says wanted?))) (and p (list 'Lsyl p '(Lsyl anr anr)))))
				(define here (list 'Lsyl fine 'anl))
				(define r '(Lsyl anr (Lsyl anr anr))) # all but that on the op
				(define same (said (is? 'yj_same)))
				(define (use lemma-name facts-name . more) (used from name lemma-name facts-name more))
				(define (here-special) (special-from name here))
				(define (here-all) (all-from name here))
				(define (all-there)
					(cond
						((eq? name 'save) (use 'yj_save_next 'yj_save_facts (here-special) (said (is? 'wn)) same))
						(same (use 'yj_all_next 'yj_bounds (here-all) same))
						((eq? name 'assign) (use 'yj_assign_next 'yj_assign_facts r (here-all)))
						(else (error "logged: no proof for the end " (list name to)))))
				# that an argument is a set: a variable, 0, or a number by the facts of the block
				(define (set-by-facts x)
					(case (car x)
						((cv) '(La1i set_is_set))
						((mz) '(La1i (ax_mp pZeroNat yn_number)))
						(else
							(let*
								((found
									(foldr
										(λ (f r) (let ((p (picked (all-of (map as-sets (list-ref f 4))) (λ (t) (equal? t (list 'pNat x)))))) (if p (cons (car f) p) r)))
										#false (filter (λ (f) (and (or (eq? (cadr f) name) (eq? (car f) 'yj_bounds)) (null? (cadddr f)))) facts)))
									(found (or found (error "logged: no number " (list name to x)))))
								(list 'Lsyl 'yn_number (list 'Lsyl (cdr found) (use (car found) (car found))))))))
				(define (special proof) # of the target, by what holds of its arguments
					(define s (find (λ (s) (eq? (vector-ref s 0) to)) specials))
					(define ks (vector-ref s 3))
					(append (list (name-with (symbol->string (vector-ref s 1)) "_in") (list 'yg_env (list-proof xs)))
						(append (map (λ (k) (list 'yj_arg (member-proof k))) ks) (append (map (λ (k) (set-by-facts (list-ref xs (- k 1)))) ks) (list proof)))))
				(define there
					(case to
						((save)
							(list 'yj_fine_in_save
								(special (if (eq? name 'first_arm) (use 'yj_first_next 'yj_bounds r (here-all)) (use 'yj_put_next 'yj_put_facts r (list 'Lsyl 'anl (here-special)))))))
						((first_arm_82) (list 'yj_fine_in_first_arm_82 (special (list 'iand (here-special) (said (is? 'wn))))))
						((undo) (list 'yj_fine_in_undo (all-there) (special (if (eq? name 'undo) (use 'yj_undo_next 'yj_undo_facts (here-special) same) '(La1i mEqId)))))
						((sink_arm)
							(let ((both (use 'yj_undo_sink 'yj_undo_facts r (use 'yj_undo_cut 'yj_undo_facts (here-special) (here-all)))))
								(list 'yj_fine_in_sink_arm (list 'Lsyl 'anl both) (list 'Lsyl 'anr both))))
						((restore)
							(list 'yj_fine_in_restore (all-there)
								(special (if (eq? name 'sink_arm) (use 'yj_sink_next 'yj_sink_facts (here-special) same) (use 'yj_restore_next 'yj_restore_facts (here-special) same)))))
						(else (cons 'yj_fine_else (append (map (λ (n) (ne to n)) names) (list (all-there)))))))
				(list 'yj_J2_in (set-of-block to) (set-of-list (vector-ref e 2)) (set-proof (vector-ref e 3)) (set-proof (vector-ref e 4)) there)))
		(define mm0 (decls-text F '("log.mm0" "members.mm0") "Written by `../tests/safe.sh`: `yj_J2`, the states where the records of the open branches and of the changes are right"))
))
