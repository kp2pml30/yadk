# `ob_K`: the states where `resolve`, `sink_block_246` and `free_43` have what they need beside `yr_R`, and that are at no block for images or floats.
# From their states in `yj_J1`, `yj_J2` and `ob_K` these 3 blocks go only to states of `yr_R`, `yj_J1` and `yj_J2`
(define-library (backend baseline proof open-blocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof formulas) add-decls decls-text)
		(only (backend baseline proof safe) replaced)
		(only (backend baseline proof states) name-with name-of members groups-of tree-of number-of-block)
		(backend baseline proof closed)
		(only (backend baseline proof read) good-at in-J1 read-end)
		(only (backend baseline proof logged) fine-at in-J2 J2 logged-end)
		(only (backend baseline proof record-forms) more-of more-wff)
		(only (backend baseline proof log) lemma definition set-and-all)
		(prefix (only (model yair raw compose) F) model/yair/raw/compose:)
		(prefix (only (backend baseline proof read) F) backend/baseline/proof/read:)
		(prefix (only (backend baseline proof logged) F) backend/baseline/proof/logged:)
		(prefix (only (backend baseline proof open-walks) F) backend/baseline/proof/open-walks:))
	(export F mm0 in-K beyond)
	(begin
		(define F (unit "backend/baseline/proof/open-blocks"))
		(import-unit F model/yair/raw/compose:F)
		(import-unit F backend/baseline/proof/read:F)
		(import-unit F backend/baseline/proof/logged:F)
		(import-unit F backend/baseline/proof/open-walks:F)
		(define str string-append)
		(define text term->text)
		(define (bln name) (str "bln_" (symbol->string name)))

		# --What they need of their arguments X and the memory M
		# #(BLOCK PREDICATE PARAMETERS), where a parameter is (NAME VARIABLE NUMBER WIDTH)
		(define specials
			(list
				(vector 'resolve 'ob_at_resolve '((X1 i 1 64)))
				(vector 'sink_block_246 'ob_at_entry '((X2 i 2 64)))
				(vector 'free_43 'ob_at_spare '((X1 c 1 1) (X3 k 3 64) (X4 i 4 64)))))
		(define run '(A Out End))
		(define predicate (ilist 'X 'M run))
		(define run-of " A Out End")
		(define (joined xs) (if (null? (cdr xs)) (car xs) (str (car xs) " ∧ (" (joined (cdr xs)) ")")))
		(define (at-text s x m) (str (symbol->string (vector-ref s 1)) " " x " " m run-of))
		(define (body-with s of) (text (replaced (more-wff (more-of (vector-ref s 0))) (map (λ (p) (cons (car p) (of p))) (vector-ref s 2)))))
		(define (arg p v) (str "yb_at X #" (number->string (caddr p)) " (yb_bv #" (number->string (cadddr p)) ") " v))
		(define small (λ (p) (symbol->string (cadr p))))
		(define upper (λ (p) (symbol->string (car p))))
		# the definition of a special block, its `set-and-all`, NAME_out for arguments that are variables, and NAME_in
		(define (special-decls s)
			(define name (vector-ref s 1))
			(define prefix (symbol->string name))
			(define ps (vector-ref s 2))
			(define vs (map cadr ps))
			(define Vs (map car ps))
			(define n (length ps))
			(define body (body-with s (λ (p) (list 'cv (cadr p)))))
			(define guard (joined (map (λ (p) (arg p (small p))) ps)))
			(define (names before) (map (λ (p) (name-with before (car p))) ps))
			(define statement (str "Q → " (at-text s "X" "M")))
			(define (part i n h) (cond ((= n 1) h) ((= i 0) (list 'Lsyl 'anl h)) (else (part (- i 1) (- n 1) (list 'Lsyl 'anr h)))))
			(define classes (list '(Q wff) (append predicate (append Vs '(class)))))
			(define hyps
				(append '((e "Q → yi_env X")) (append (zip (λ (a p) (list a (str "Q → " (arg p (upper p))))) (names "a_") ps)
					(append (zip (λ (s p) (list s (str "Q → is_set " (upper p)))) (names "n_") ps) (list (list 'h (str "Q → " (body-with s car))))))))
			(define name0 (name-with prefix "_in0"))
			(cons (definition name predicate vs (foldr (λ (v r) (str "∀ " (symbol->string v) " " r)) (str "(" guard " → " body ")") vs))
				(append (set-and-all (cons name predicate) vs guard body)
					(list
						(lemma (name-with prefix "_out") 'pub
							(append (list '(Q wff) (append predicate '(class)) (append vs '(set)) (list 'h statement)) (zip (λ (a p) (list a (str "Q → " (arg p (small p))))) (names "a_") ps))
							(str "Q → " body) (list 'z (str (at-text s "X" "M") " → " guard " → " body) (name-with prefix "_set")) (append '(by taut z h) (names "a_")))
						(apply lemma
							(ilist name0 'local (append classes (cons (cons 'bound (append vs '(x y set))) hyps)) statement
								(append
									(map
										(λ (i)
											(define p (list-ref ps i))
											(list (list-ref (names "e_") i) (str "Q ∧ (" guard ") → " (upper p) " = " (small p))
												(list '!! 'yj_one0 'x 'y (list 'ax_mp (bkM-nat (caddr p)) 'yn_number) 'yr_pr_set (list 'Lsyl (list-ref (names "n_") i) 'anl) '(Lsyl e anl)
													(list 'Lsyl (list-ref (names "a_") i) 'anl) (part i n 'anr))))
										(iota 0 1 n))
									(list
										(list 'q (str (joined (map (λ (p) (str (upper p) " = " (small p))) ps)) " → ((" (body-with s car) ") ↔ (" body "))") '(by congr))
										(list 'z (str "Q ∧ (" guard ") → " body) (append '(by taut q h) (names "e_")))
										(append (cons '!! (cons (name-with prefix "_all") vs)) '(z))))))
						(lemma (name-with prefix "_in") 'pub (append classes hyps) statement
							(append (list '!! name0) (append vs (append '(x y e) (append (names "a_") (append (names "n_") '(h)))))))))))
		(define F (fold (λ (F s) (add-decls F (special-decls s))) F specials))

		# --The class
		(define beyond '(to_a_page sink_image sink_float_1 sink_float_2 sink_float_compare sink_float_to))
		(define (any xs) (if (null? (cdr xs)) (car xs) (str (car xs) " ∨ (" (any (cdr xs)) ")")))
		(define (needs b x m) (str "ob_needs " b " " x " " m run-of))
		(define (needs-body b x m) (str "¬ ob_beyond " b " ∧ (" (joined (map (λ (s) (str "(" b " = " (bln (vector-ref s 0)) " → " (at-text s x m) ")")) specials)) ")"))
		(define names (map (λ (s) (vector-ref s 0)) specials))
		(define (ne a b) (bkM-ne (number-of-block a) (number-of-block b)))
		(define classes (append '(X M) (append run '(class))))
		(define F
			(add-decls F
				(list
					(definition 'ob_beyond '(B) '() (any (map (λ (n) (str "B = " (bln n))) beyond)))
					(definition 'ob_needs (ilist 'B 'X 'M run) '() (needs-body "B" "X" "M"))
					(lemma 'ob_needs_else 'pub
						(append (list '(Q wff) (cons 'B classes) '(b "¬ ob_beyond B")) (map (λ (n) (list (name-with "n_" n) (str "¬ B = " (bln n)))) names))
						(str "Q → " (needs "B" "X" "M"))
						(list 'd (str (needs "B" "X" "M") " ↔ " (needs-body "B" "X" "M")) 'Lbiid) (append '(by taut d b) (map (λ (n) (name-with "n_" n)) names))))))
		(define F
			(add-decls F
				(foldr
					(λ (s r)
						(define name (vector-ref s 0))
						(define b (bln name))
						(define is (list 'd (str (needs b "X" "M") " ↔ " (needs-body b "X" "M")) 'Lbiid))
						(define same (list 'r (str b " = " b) 'mEqId))
						(define others (filter (λ (n) (not (eq? n name))) names))
						(define there (str "Q → " (at-text s "X" "M")))
						(define (nots before ns) (map (λ (n) (list (name-with before n) (str "¬ " b " = " (bln n)) (ne name n))) ns))
						(define (names-of steps) (map car steps))
						(ilist
							(lemma (name-with "ob_needs_of_" name) 'pub (list '(Q wff) classes (list 'h (str "Q → " (needs b "X" "M")))) there is same '(by taut d r h))
							(apply lemma
								(append (list (name-with "ob_needs_in_" name) 'pub (list '(Q wff) classes (list 'h there)) (str "Q → " (needs b "X" "M")) is same
										(list 'o (str "ob_beyond " b " → " (any (map (λ (n) (str b " = " (bln n))) beyond))) 'Lid))
									(append (nots "b_" beyond) (append (nots "n_" others)
										(list (append '(by taut d r h o) (append (names-of (nots "b_" beyond)) (names-of (nots "n_" others)))))))))
							r))
					'() specials)))
		(define F (add-decls F (list (lemma 'ob_needs_same 'local (list (append '(B C X Y M N) (append run '(class)))) (str "B = C ∧ (X = Y ∧ M = N) → (" (needs "B" "X" "M") " ↔ " (needs "C" "Y" "N") ")") '(by congr)))))
		(define F (add-decls F (state-class 'ob_K run (λ (b a m _) (needs b a m)))))
		(define (needs-at b x mem) (ilist 'ob_needs b x mem run))
		(define in-K (list "(ob_K A Out End)" 'ob_K_on (text (needs-at '(cv q) '(cv y) '(cv v)))))

		# --The blocks
		(define opened (filter (λ (b) (memq (name-of b) names)) members))
		(define (premise name b args mem) (list 'wa (good-at b mem) (list 'wa (fine-at b args mem) (needs-at b args mem))))
		(define (premise-of b x m) (text (premise #false b x m)))
		(define F
			(add-decls F
				(list
					(lemma 'ob_open_same 'local '((B C X Y M N A Count Opens Opens_end Out End Source class)) (str "B = C ∧ (X = Y ∧ M = N) → (" (premise-of 'B 'X 'M) " ↔ " (premise-of 'C 'Y 'N) ")")
						(list 'a (str "B = C ∧ (X = Y ∧ M = N) → (" (text (good-at 'B 'M)) " ↔ " (text (good-at 'C 'N)) ")") 'yj_good_same)
						(list 'b (str "B = C ∧ (X = Y ∧ M = N) → (" (text (fine-at 'B 'X 'M)) " ↔ " (text (fine-at 'C 'Y 'N)) ")") 'yj_fine_same)
						(list 'c (str "B = C ∧ (X = Y ∧ M = N) → (" (needs "B" "X" "M") " ↔ " (needs "C" "Y" "N") ")") 'ob_needs_same) '(by taut a b c)))))
		(define good '(Lsyl anl anr))
		(define fine '(Lsyl anl (Lsyl anr anr)))
		(define (given h name from)
			(define s (find (λ (s) (eq? (vector-ref s 0) name)) specials))
			(and (eq? h 'g)
				(ilist (name-with (symbol->string (vector-ref s 1)) "_out") (list (name-with "ob_needs_of_" name) '(Lsyl anr (Lsyl anr anr))) (map (λ (p) (list 'yj_arg (member-proof (caddr p)))) (vector-ref s 2)))))
		(define kind-of-state (vector "yr" '(J) '(yr_R L J A In Stop Blocks Count Opens Opens_end Out End Source) premise given state-end '(ob_open_same)))
		(define kind-of-read (vector "yj" '() '(yj_J1 A Source) premise given (read-end good) '(ob_open_same)))
		(define kind-of-log (vector "yh" '() J2 premise given (logged-end fine) '(ob_open_same)))
		(define groups (groups-of "ob_open_" opened))
		(define F (add-decls F (tree-of 'ob_opened groups)))
		(define F (add-decls F (class-of-tree 'ob_G 'ob_opened)))
		(define (goes F kind prefix)
			(define (of b) (let ((name (name-with prefix (name-of b)))) (find (λ (d) (and (eq? (car d) 'theorem) (eq? (cadr d) name))) (get backend/baseline/proof/open-walks:F 'decls '()))))
			(add-decls (add-decls F (foldr (λ (b r) (append (goes-theorems kind (of b) b) r)) '() opened)) (joined-goes kind 'ob_opened groups)))
		(define F (goes F kind-of-state "yv_"))
		(define F (goes F kind-of-read "yj_"))
		(define F (goes F kind-of-log "yj_"))
		(define in-all (list in-J1 in-J2 in-K))
		(define F (add-decls F (keeps-theorem 'yr_keeps_opened kind-of-state 'ob_G 'ob_opened in-all '())))
		(define F (add-decls F (keeps-theorem 'yj_keeps_opened kind-of-read 'ob_G 'ob_opened in-all '())))
		(define F (add-decls F (keeps-theorem 'yh_keeps_opened kind-of-log 'ob_G 'ob_opened in-all '())))
		(define mm0
			(decls-text F '("../../../model/yair/raw/compose.mm0" "read.mm0" "logged.mm0" "open-walks.mm0")
				"Written by `../tests/safe.sh`: what `resolve`, `sink_block_246` and `free_43` need of the sites and of `ring`, `ob_K`, and that they are right where it holds"))
))
