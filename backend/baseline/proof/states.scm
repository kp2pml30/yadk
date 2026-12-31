# The states at the start of each block as definitions, and the theorems that a state is one of them. `members.scm` has the unit
#
# For the block B: `yr_ok_B` is all that `invariant.scm` says of its start, and of the widths of its parameters; `yr_is_B L B Z` that Z has such parameters and
# such a memory. `yr_to_B` and `yr_any_B` lead to `yr_at_B`: from what an end gives (`yv_` theorems) to that it is in `yr_I`
(define-library (backend baseline proof states)
	(import (owl toplevel)
		(only (core form) assert-text def-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof terms) mm0-name)
		(only (backend baseline proof code) compiler-blocks)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text arena-parameters)
		(only (backend baseline proof safe) replaced names-of)
		(only (backend baseline proof shape-facts) shape-facts)
		(backend baseline proof formulas))
	(export members name-of parameters-of number-of-block name-with all-of any-of set-of sets as-sets variables-of arguments-of types-of ok-of parts-of block-name state-pair
		theorem definitions parts-to-congr left reached groups-of tree-of placed joined-up member)
	(begin
		(define str string-append)
		(define text term->text)
		(define (all-of ts) (if (null? (cdr ts)) (car ts) (list 'wa (car ts) (all-of (cdr ts)))))
		(define (any-of ts) (if (null? (cdr ts)) (car ts) (list 'or (car ts) (any-of (cdr ts)))))
		(define (name-with prefix x) (string->symbol (str prefix (cond ((symbol? x) (symbol->string x)) ((number? x) (number->string x)) (else x)))))
		(define (theorem name kind binders statement proof) (list 'theorem name kind (assert-text "theorem" name binders statement) (cons proof binders)))
		(define (definition name binders wff) (list 'def name 'pub (def-text name binders 'wff wff) #false))

		# --Blocks: #(NAME PARAMETERS), where a parameter is (NUMBER NAME WIDTH), as the walks call them
		(define blocks (fold (λ (ff b) (put ff (string->symbol (mm0-name (car b))) b)) empty compiler-blocks))
		(define arena? (arena-parameters compiler-blocks))
		(define members
			(map
				(λ (b)
					(define block (get blocks (car b) #false))
					(vector (car b) (zip (λ (i t) (list i (if (arena? (cadr block) i) 'A (name-with "X" i)) (cadr t))) (iota 1 1 (+ 1 (length (caddr block)))) (caddr block))))
				shape-facts))
		(define (number-of-block name) (cadr (get blocks name #false)))
		(define (name-of b) (vector-ref b 0))
		(define (parameters-of b) (vector-ref b 1))

		# --Terms. The variables of a state, and what they are called as sets
		(define set-of
			(append '((M cv vm) (H cv vh) (A cv va) (In cv vi) (Stop cv vs) (Blocks cv vb) (Count cv vc) (Opens cv vo) (Opens_end cv ve) (Out cv vu) (End cv vz) (Source cv vr) (Octets cv vg) (Changes cv vk))
				(map (λ (i) (list (name-with "X" i) 'cv (name-with "v" i))) (iota 1 1 10))))
		(define (own-of b) (filter (λ (x) (not (eq? x 'A))) (map cadr (parameters-of b))))
		(define (state-of b) (cons 'M (append run-names (append (ghost-words (name-of b)) (own-of b)))))
		(define (variables-of b) (ilist 'M 'H (cdr (state-of b))))
		(define (ok-of b) (ilist (name-with "yr_ok_" (name-of b)) 'L (state-of b)))
		(define (back-of p) (back-term p (ghosted (atom-term 'M '()) 'Octets 'Changes)))
		(define (parts-of b)
			(define name (name-of b))
			(define ps (parameters-of b))
			(define p (procedure-of name))
			(ilist '(yi_memory M) (state-term 'M)
				(append (if (null? (block-facts name)) '() (list (facts-term name 'M (ghost-words name) (names-of ps))))
					(append (if p (list (back-of p)) '()) (map (λ (x) (list 'yb_bits (num (caddr x)) (cadr x))) ps)))))
		(define (listed xs) (list 'sxd_from1 (foldr (λ (x r) (list 'sxd_cons x r)) '(mz) xs)))
		(define (types-of b) (listed (map (λ (x) (list 'yb_bv (num (caddr x)))) (parameters-of b))))
		(define (arguments-of b) (listed (map (λ (x) (list 'pr (list 'yb_bv (num (caddr x))) (cadr x))) (parameters-of b))))
		(define (state-pair b) (list 'pair (arguments-of b) '(pair M H)))
		(define (block-name b) (list (name-with "bln_" (name-of b))))
		(define (sets xs) (map (λ (x) (caddr (assq x set-of))) xs))
		(define (as-sets t) (replaced t set-of))
		(define (is-term b z) (list (name-with "yr_is_" (name-of b)) 'L (block-name b) z))
		(define (is-any b) (list (name-with "yr_is_" (name-of b)) 'L 'B 'Z))

		# --The definitions
		(define (definitions b)
			(define vars (sets (variables-of b)))
			(list
				(definition (car (ok-of b)) (list (append (cdr (ok-of b)) '(class))) (text (all-of (parts-of b))))
				(definition (name-with "yr_is_" (name-of b)) (list '(L B Z class) (cons 'dummy (append vars '(set))))
					(str "B = " (text (block-name b)) " ∧ " (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) (str "(Z = " (text (as-sets (state-pair b))) " ∧ " (text (as-sets (ok-of b))) ")") vars)))))
		# what `yr_ok_B` is made of, for `congr-lemmas`: else each block unfolds all of the state again
		(define parts-to-congr
			(append '((yw_get 2 #false) (yb_bits 2 #true) (yw_eq 3 #false) (yw_ltu 3 #false) (yw_trunc 3 #false) (yl_m 3 #false) (yl_le 2 #true) (yv_kind 3 #true) (yv_table 4 #true) (yl_div 3 #true) (yv_op 1 #true) (yv_state 11 #true))
				(map (λ (p) (list (back-name p) (- (length (back-of p)) 1) #true)) the-procedures)))
		# yr_left_P: what is left has 64 bits
		(define (left p)
			(define back (back-of p))
			(define words (map (λ (i) (name-with "V" i)) (iota 1 1 (- (length back) (+ 3 (length run-names))))))
			(define t (ilist (car back) 'L (append words (append run-names '(Octets Changes)))))
			(theorem (name-with "yr_left_" p) 'local (list (append (cdr t) '(class))) (str (text t) " → yb_bits u40 Octets ∧ yb_bits u40 Changes") (list ':steps (list 'by 'taut t))))
		(define run-hypotheses (map (λ (x) (list (name-with "r" x) (str "is_set " (symbol->string x)))) run-names))
		# what a theorem on any state of B has: M, H and the run are sets, and K has the parts
		(define (state-binders b classes)
			(ilist '(Q wff) (append classes (append (variables-of b) '(class))) (list 'm "is_set M") (list 'h "is_set H")
				(append run-hypotheses (list (list 'k (text (list 'wi 'Q (all-of (parts-of b)))))))))
		# yr_to_B: such a state, by 1 `yg_put` for each variable
		(define (reached b)
			(define xs (variables-of b))
			(define equations (map (λ (x) (list 'wceq (cdr (assq x set-of)) x)) xs))
			(define all (text (all-of equations)))
			(define context (text (fold (λ (c e) (list 'wa c e)) 'Q equations)))
			(define same (list 'wceq (state-pair b) (as-sets (state-pair b))))
			(define inner (list 'wa same (as-sets (ok-of b))))
			(define p (procedure-of (name-of b)))
			(define widths (map cdr (parameters-of b)))
			(define back (and p (back-of p)))
			(define (bits-step x)
				(define w (assq x widths))
				(if w (list (name-with "b" x) (text (list 'wi 'Q (list 'yb_bits (num (cadr w)) x))) '(by taut k)) (list (name-with "b" x) (str "Q → yb_bits u40 " (text x)) '(by taut l j))))
			(define (set-step x)
				(list (name-with "s" x) (str "Q → is_set " (text x))
					(cond ((eq? x 'M) '(La1i m)) ((eq? x 'H) '(La1i h)) ((memq x run-names) (list 'La1i (name-with "r" x))) (else (list 'yg_bits_set (name-with "b" x))))))
			(define put # for each variable, where the proof Q gives the first context by those so far
				(let loop ((xs xs) (q 'Lid))
					(if (null? xs) 'in (list '!! 'yg_put (car (sets (list (car xs)))) q (name-with "s" (car xs)) (loop (cdr xs) (list 'Lsyl q 'anl))))))
			(theorem (name-with "yr_to_" (name-of b)) 'local (cons (cons 'bound (append (sets xs) '(set))) (state-binders b '(L))) (text (list 'wi 'Q (is-term b (state-pair b))))
				(cons ':steps
					(append
						(if p (list (list 'l (str (text back) " → yb_bits u40 Octets ∧ yb_bits u40 Changes") (name-with "yr_left_" p)) (list 'j (text (list 'wi 'Q back)) '(by taut k))) '())
						(append (map bits-step (filter (λ (x) (not (memq x (ilist 'M 'H run-names)))) xs))
							(append (map set-step xs)
								(list
									(list 'c (str all " → (" (text (as-sets (ok-of b))) " ↔ " (text (ok-of b)) ")") '(by congr))
									(list 'y (str all " → " (text (list 'wceq (as-sets (state-pair b)) (state-pair b)))) '(by congr))
									(list 'e (str context " → " all) '(by taut))
									(list 'o (text (list 'wi 'Q (ok-of b))) 'k)
									(list 'z (str all " → " (text same)) '(opsSym y))
									(list 'in (str context " → " (text inner)) '(by taut e c z o))
									(list 'u (str "Q → " (text (list 'wceq (block-name b) (block-name b))) " ∧ " (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) (str "(" (text inner) ")") (sets xs)))
										(list 'iand '(La1i mEqId) put))
									'u)))))))

		# --A tree TOP: groups of blocks, each (NAME BLOCK ...), where the names start with PREFIX
		(define size 19)
		(define (groups-of prefix members)
			(let loop ((bs members) (i 0) (r '()))
				(if (null? bs) (reverse r)
					(let ((k (min size (length bs)))) (loop (drop bs k) (+ i 1) (cons (cons (name-with prefix i) (take bs k)) r))))))
		(define (tree-of top groups)
			(append (map (λ (g) (definition (car g) '((L B Z class)) (text (any-of (map is-any (cdr g)))))) groups)
				(list (definition top '((L B Z class)) (text (any-of (map (λ (g) (list (car g) 'L 'B 'Z)) groups)))))))
		(define (sym-of a b c) (string->symbol (list->string (string->list (str (symbol->string a) b (symbol->string c))))))
		# TOP_B: a state of B is in the tree
		(define (placed top groups b)
			(define group (list (car (find (λ (g) (memq b (cdr g))) groups)) 'L 'B 'Z))
			(define any (list top 'L 'B 'Z))
			(theorem (sym-of top "_" (name-of b)) 'local '((L B Z class)) (str (text (is-any b)) " → " (text any))
				(list ':steps (list 'a (str (text (is-any b)) " → " (text group)) (list 'by 'taut group)) (list 'b (str (text group) " → " (text any)) (list 'by 'taut any)) '(Lsyl b a))))
		# PREFIX_GROUP and PREFIX_TOP: what is so of the states of each block, by the theorem PREFIX_B with the hypotheses HAS, is so of the group, and of all of the tree
		(define (joined-up prefix binders has state says top groups)
			(define (names xs) (map (λ (i) (name-with "h" i)) (iota 1 1 (+ 1 (length xs)))))
			(define (joined name from)
				(define hs (names from))
				(theorem (sym-of prefix "_" name) 'local binders (str (text (cons name state)) " → " says)
					(cons ':steps
						(append (zip (λ (h x) (list h (str (text (cons (cdr x) state)) " → " says) (let ((p (sym-of prefix "_" (car x)))) (if (null? has) p (cons p has))))) hs from)
							(list (append '(by taut) (append hs (list (cons name state)))))))))
			(append (map (λ (g) (joined (car g) (map (λ (b) (cons (name-of b) (name-with "yr_is_" (name-of b)))) (cdr g)))) groups)
				(list (joined top (map (λ (g) (cons (car g) (car g))) groups)))))
		# yr_at_B
		(define (member b)
			(define z (state-pair b))
			(theorem (name-with "yr_at_" (name-of b)) 'pub (state-binders b '(L J)) (str "Q → " (text (list 'wcel (list 'pair (block-name b) z) '(yr_I L J))))
				(list ':steps
					(list 'n (str "is_set " (text (block-name b))) (list 'ax_mp (bkM-nat (number-of-block (name-of b))) 'yn_number))
					(list 't (text (list 'wi 'Q (is-term b z))) (append (list '!! (name-with "yr_to_" (name-of b))) (append (sets (variables-of b)) (ilist 'm 'h (append (map car run-hypotheses) '(k))))))
					(list 'a (text (list 'wi (is-term b z) (list 'yr_any 'L (block-name b) z))) (name-with "yr_any_" (name-of b)))
					'(yr_I_in n ym_pair_set (Lsyl a t)))))
))
