# What holds at the start of each block as formulas, from the tables of shape.scm, shape-facts.scm and shape-calls.scm
#
#   (define F (invariant-defs F))     yv_state, yv_at_BLOCK for each block with facts of its own, and yv_back_PROCEDURE
#
# A procedure stores the word of the block to return to in its frame. `yv_back_P L WORDS .. RUN .. Octets Changes` says that this is one of the blocks that call it, and that what
# it needs holds if so many octets and changes are left when P is done: a disjunction over these blocks. It is on the words that it needs of the memory, not on the memory, so a
# store elsewhere keeps it by equations. A caller in another procedure has the `yv_back_` of that too, with what is left for it
(define-library (backend baseline proof formulas)
	(import (owl toplevel)
		(only (core form) assert-text def-text)
		(only (backend baseline proof walk) in-lines joined term->text)
		(only (backend baseline proof number-proofs) num)
		(backend baseline proof certificates)
		(backend baseline proof facts)
		(only (backend baseline proof shape) run-facts core-facts fixed-fields the-tables the-pointers)
		(only (backend baseline proof shape-facts) shape-facts)
		(only (backend baseline proof shape-calls) shape-calls)
		(only (backend baseline proof start-shape) start? start-shapes start-pointers start-splits))
	(export sym dec run-words run-names the-lists the-places arena-size most
		mm0-of parameter? index-of difference op-names op-term atom-term fact->wff kind-body all-of any-of bits-of pieces the-fixed fixed-wffs moving-wffs table-wffs state-parts part-term state-wffs state-term
		start-parts parts-of-state state-body state-at pointers-of def-of facts-def block-facts block-count facts-name facts-term facts-wffs op-wff
		procedure-of the-procedure returns-of back-words back-name back-term back-bits back-cases back-body case-facts budgets-of-return entry-budgets ghosts-of ghosted ghost-words word-names word-term
		the-procedures gap-theorems invariant-defs add-decls decls-text)
	(begin
		(define str string-append)
		# from a copy: a library with a symbol made from a string of another one isn't cached (#222)
		(define (sym . parts) (string->symbol (list->string (string->list (foldr str "" parts)))))
		(define dec number->string)
		(define run-words '(A In Stop Blocks Count Opens Opens_end Out End))
		# and Source, a memory whose input is that of the run: what is known of the input is said of it, so no store has to keep that
		(define run-names (append run-words '(Source)))
		(define arena-size (number-of "blc_size_arena"))
		(define most (- (expt 2 64) 1))
		(define (pointers-of name) (get (if (start? name) start-pointers the-pointers) name '()))
		# first what the parameters are that are addresses
		(define facts-of-block
			(fold
				(λ (ff b)
					(put ff (car b)
						(foldr (λ (p r) (ilist (list 'le (sorted (sum- (car p) (cdr p)))) (list 'le (sorted (sum- (cdr p) (car p)))) r)) (cdr b) (pointers-of (car b)))))
				empty (append shape-facts start-shapes)))

		# --Terms and formulas
		(define (block-word? a) (let ((cs (string->list (symbol->string a)))) (and (> (length cs) 4) (equal? (take cs 4) '(#\b #\l #\n #\_)))))
		(define (result? a) (eqv? #\i (car (string->list (symbol->string a))))) # what Linux gave: a set variable of a walk
		(define (mm0-of a)
			(case a ((Opens-end) 'Opens_end) ((octets) 'Octets) ((changes) 'Changes) (else (cond ((block-word? a) (list 'yw_word 'L (list a))) ((result? a) (list 'cv a)) (else a)))))
		(define (parameter? a) (and (symbol? a) (eqv? #\X (car (string->list (symbol->string a))))))
		(define (index-of a) (string->number (list->string (cdr (string->list (symbol->string a))))))
		# the term of a sum, which may be a difference
		(define (difference term s) (lets ((n p (sides (sorted s)))) (if (equal? n '(0)) (side-term term p) (list 'yx_less (side-term term n) (side-term term p)))))
		(define op-names '((add . yw_add) (sub . yw_sub) (shl . yw_shl) (lshr . yw_lshr) (trunc . yw_trunc) (eq . yw_eq) (lt . yw_ltu)))
		(define (op-term term a)
			(define name (or (assq (car a) op-names) (error "formulas: no term for " a)))
			(cons (cdr name)
				(cond
					((memq (car a) '(add sub)) (cons (num (cadr a)) (map (λ (s) (difference term s)) (cddr a))))
					((memq (car a) '(eq lt)) (cons (num 64) (map (λ (s) (difference term s)) (cddr a))))
					(else (list (num 64) (num (cadr a)) (difference term (caddr a)))))))
		# the terms of the fields at the start, each made 1 time, as proofs have them often
		(define field-terms (fold (λ (ff n) (put ff n (list 'yw_get 'M (side-term (λ (a) a) (list n '(A . 1)))))) empty (iota 0 8 16384)))
		(define (field-term a) (and (word-atom? a) (pair? (cddr a)) (null? (cdddr a)) (equal? (caddr a) '(A . 1)) (get field-terms (cadr a) #false)))
		# the term of an atom, where MEM is the memory and XS has the values of the parameters
		(define (atom-term mem xs)
			(define (term a)
				(cond
					((parameter? a) (list-ref xs (- (index-of a) 1)))
					((symbol? a) (mm0-of a))
					((and (eq? mem 'M) (field-term a)) => (λ (t) t))
					((word-atom? a) (list 'yw_get mem (difference term (cdr a))))
					(else (op-term term a))))
			term)
		(define (in-arena n) (list 'pAdd 'A (num n)))
		# (le S) is a formula by the sides of S
		(define (fact->wff term f)
			(define (of s) (side-term term (sorted s)))
			(define (condition s) (list 'wceq (of s) '(mz)))
			(define (memory) (cadr (term '(W 0)))) # that of TERM
			(case (car f)
				((is) (let ((v (sorted (caddr f)))) (list 'wceq (term (caadr (cadr f))) (if (and (pair? (cdr v)) (symbol? (caadr v)) (block-word? (caadr v))) (term (caadr v)) (side-term term v)))))
				((table) (list 'yv_table (memory) (in-arena (cadr f)) (in-arena (caddr f)) (num (cadddr f))))
				((rows) (list 'yj_rows 'L (memory) 'A))
				((le) (lets ((n p (sides (sorted (cadr f))))) (list 'yl_le (side-term term n) (side-term term p))))
				((op) (list 'yv_op (of (cadr f))))
				((kind) (list 'yv_kind (of (cadr f)) (of (caddr f)) 'Count))
				((names) (list 'yv_table 'Source (of (cadr f)) (of (sum+ (cadr f) (sum* (caddr f) 8))) (num 4095)))
				((div) (lets ((n p (sides (sorted (caddr f))))) (list 'yl_div (num (cadr f)) (side-term term n) (side-term term p))))
				((unless) (list 'wi (condition (cadr f)) (fact->wff term (caddr f))))
				((when) (list 'wi (list 'wn (condition (cadr f))) (fact->wff term (caddr f))))
				(else (error "formulas: none for " f))))
		(define (kind-body k v) # that of yv_kind K V Count
			(define low (list 'yw_trunc (num 64) (num 8) k))
			(define (when-not-0 a x) (list 'wi (list 'wn (list 'wceq a '(mz))) x))
			(list 'wa (when-not-0 (list 'yw_eq (num 64) low (num 1)) (list 'yl_le v (num 15))) (when-not-0 (list 'yw_ltu (num 64) (num 2) low) (list 'yl_le (list 'pAdd v (num 1)) 'Count))))
		(define (all-of ws) (if (null? (cdr ws)) (car ws) (list 'wa (car ws) (all-of (cdr ws)))))
		(define (any-of ws) # a balanced tree
			(if (null? (cdr ws)) (car ws) (let ((n (quotient (length ws) 2))) (list 'or (any-of (take ws n)) (any-of (drop ws n))))))

		# --The state: (NAME PARAMETERS FORMULAS) for each part, where FORMULAS is by the memory
		(define (pieces mem)
			(list (list 'yv_piece mem 'A (list 'pAdd 'A (num arena-size))) (list 'yv_piece mem 'Blocks 'End) (list 'yv_piece mem 'In 'Stop)))
		(define the-fixed (sort (λ (a b) (< (car a) (car b))) (ff-fold (λ (r n v) (cons (cons n (sorted v)) r)) '() fixed-fields)))
		(define (bits-of x) (list 'yb_bits (num 64) x))
		(define plain (atom-term 'M '()))
		(define (run-wffs) (append (map bits-of run-words) (append (map (λ (f) (fact->wff plain f)) run-facts) '((yv_beside A End In Stop)))))
		(define (fixed-wffs mem) (map (λ (p) (list 'wceq (list 'yw_get mem (side-term plain (list (car p) '(A . 1)))) (side-term plain (cdr p)))) the-fixed))
		(define (moving-wffs mem) (map (λ (f) (fact->wff (atom-term mem '()) f)) core-facts))
		(define the-lists (foldr (λ (t r) (let ((b (last t #false))) (if (number? b) (cons (list (car t) (cadr t) b) r) r))) '() the-tables)) # (START END LARGEST) of each table of numbers
		(define the-places (find (λ (t) (eq? 'place (caddr t))) the-tables))
		(define (table-wffs mem)
			(append (map (λ (t) (list 'yv_table mem (in-arena (car t)) (in-arena (cadr t)) (num (caddr t)))) the-lists)
				(list (list 'yv_places mem (in-arena (car the-places)) (in-arena (cadr the-places)) 'Count) (list 'yv_alike 'Source mem 'In 'Stop))))
		(define state-parts
			(list
				(list 'yv_parts (cons 'M run-words) pieces) (list 'yv_run run-words (λ (mem) (run-wffs))) (list 'yv_fixed (cons 'M run-words) fixed-wffs) (list 'yv_moving (cons 'M run-words) moving-wffs)
				(list 'yv_tables (cons 'M run-names) table-wffs)))
		(define (part-term p mem) (cons (car p) (map (λ (x) (if (eq? x 'M) mem x)) (cadr p))))
		(define (state-wffs mem) (map (λ (p) (part-term p mem)) state-parts))
		(define (state-term mem) (ilist 'yv_state mem run-names))
		# from `compile` to the first `next` the fields aren't as in `yv_fixed` and `yv_moving` yet: each block says which are written
		(define start-parts (list (car state-parts) (cadr state-parts) (list 'ys_split run-words (λ (mem) (map (λ (f) (fact->wff plain f)) start-splits))) (last state-parts #false)))
		# of the block NAME
		(define (parts-of-state name) (if (start? name) start-parts state-parts))
		(define (state-body name mem) (map (λ (p) (part-term p mem)) (parts-of-state name)))
		(define (state-at name mem) (ilist (if (start? name) 'ys_state 'yv_state) mem run-names))

		# --Procedures
		(define calls-of (fold (λ (ff p) (put ff (car p) p)) empty shape-calls))
		(define procedures-of (fold (λ (ff p) (fold (λ (ff n) (put ff n (car p))) ff (caddr p))) empty shape-calls))
		(define (procedure-of block) (get procedures-of block #false))
		(define (the-procedure p) (get calls-of p #false))
		(define (returns-of p) (map car (cadddr (the-procedure p))))
		(define (frame-of p) (list 'W (cadr (the-procedure p)) '(A . 1)))
		(define (back-name p) (sym "yv_back_" (symbol->string p)))
		# the names of what is left: (GHOST END WORD), where the end minus the word is the room
		(define ghosts (list (list 'octets 'End (list 'W (field "pos") '(A . 1))) (list 'changes 'Out (list 'W (field "change") '(A . 1)))))
		(define (coefficient s a) (let ((p (find (λ (p) (equal? (car p) a)) (cdr s)))) (if p (cdr p) 0)))
		(define (bare f) (if (memq (car f) '(when unless)) (bare (caddr f)) f))
		(define (with-bare f g) (if (memq (car f) '(when unless)) (list (car f) (cadr f) (with-bare (caddr f) g)) g))
		(define (block-facts name) (get facts-of-block name '()))
		(define (budgets-of block g) # the facts on the room of the ghost G
			(filter (λ (f) (let ((x (bare f))) (and (eq? (car x) 'le) (let ((s (sorted (cadr x)))) (and (= 1 (coefficient s (cadr g))) (= -1 (coefficient s (caddr g)))))))) (block-facts block)))
		(define (needed-by g f) (sorted (sum- (sum- (the-atom (cadr g)) (the-atom (caddr g))) (cadr (bare f))))) # what a budget says is needed
		(define (budgets-of-return r ghost) (let ((g (assq ghost ghosts))) (map (λ (f) (needed-by g f)) (budgets-of r g))))
		# what is left of GHOST at the start of BLOCK, a sum for each fact that says it
		(define (entry-budgets block ghost)
			(foldr (λ (f r) (let ((s (sorted (cadr (bare f))))) (if (= -1 (coefficient s ghost)) (cons (sorted (sum+ s (the-atom ghost))) r) r))) '() (budgets-of block (assq ghost ghosts))))
		# for the return block R of P the sums that are left of each ghost for the procedure that R is in, if there is one: (GHOST . SUM)
		(define (ghosts-of r)
			(map
				(λ (g)
					(define own (filter (λ (s) (= 1 (coefficient s (car g)))) (map (λ (f) (needed-by g f)) (filter (λ (f) (eq? (car f) 'le)) (budgets-of r g)))))
					(define more (map (λ (s) (sorted (sum- s (the-atom (car g))))) own))
					(if (null? more) (error "formulas: no room for the caller of " r)
						(cons (car g) (sorted (sum- (the-atom (car g)) (fold (λ (m s) (if (> (car (sum- s m)) 0) s m)) (car more) (cdr more)))))))
				ghosts))
		(define (case-facts p r)
			(define inner (if (procedure-of r) (ghosts-of r) '()))
			(define kept (cdr (assq r (cadddr (the-procedure p)))))
			(define (value a) (let ((x (assq a inner))) (if x (cdr x) (the-atom a))))
			(append kept
				(append (map (λ (x) (list 'le (cdr x))) inner)
					(filter (λ (f) (not (and (eq? (car f) 'le) (null? (cdr (cadr f))) (>= (car (cadr f)) 0))))
						(foldr
							(λ (g r2)
								(append
									(map
										(λ (f) (let ((s (needed-by g f))) (with-bare f (list 'le (sorted (sum- (the-atom (car g)) (sum+ (sum- s (sum* (the-atom (car g)) (coefficient s (car g)))) (sum* (value (car g)) (coefficient s (car g))))))))))
										(budgets-of r g))
									r2))
							'() ghosts)))))
		# the words of the memory that `yv_back_P` is on
		(define (words-of-sum s) (foldr (λ (p r) (let ((a (car p))) (cond ((symbol? a) r) ((word-atom? a) (cons (cons 'W (sorted (cdr a))) r)) (else (foldr (λ (s r) (append (words-of-sum s) r)) r (cddr a)))))) '() (cdr s)))
		(define (words-in f)
			(cond
				((memq (car f) '(when unless)) (append (words-of-sum (cadr f)) (words-in (caddr f))))
				((eq? (car f) 'div) (words-of-sum (caddr f)))
				(else (foldr (λ (s r) (append (words-of-sum s) r)) '() (cdr f)))))
		(define back-words
			(let ((of (λ (words p)
							(fold (λ (ws w) (if (any (λ (v) (equal? v w)) ws) ws (append ws (list w)))) (list (frame-of p))
								(foldr (λ (r ws) (append (foldr (λ (f ws) (append (words-in f) ws)) '() (case-facts p r)) (append (let ((q (procedure-of r))) (if q (words words q) '())) ws))) '() (returns-of p))))))
				(define table (fold (λ (ff p) (put ff (car p) (of of (car p)))) empty shape-calls))
				(λ (p) (get table p '()))))
		(define (ghosted term o c) (λ (a) (case a ((octets) o) ((changes) c) (else (term a)))))
		(define (back-term p term) (ilist (back-name p) 'L (append (map term (back-words p)) (append run-names (list (term 'octets) (term 'changes))))))
		(define (back-bits p term) (map bits-of (append (map term (back-words p)) (list (term 'octets) (term 'changes)))))
		# the formulas for the return to each block: (BLOCK FORMULA ...), first that it is the one
		(define (back-cases p term)
			(map
				(λ (r)
					(define q (procedure-of r))
					(ilist r (list 'wceq (term (frame-of p)) (mm0-of (sym "bln_" (symbol->string r))))
						(append (map (λ (f) (fact->wff term f)) (case-facts p r))
							(if q (let ((gs (ghosts-of r))) (list (back-term q (ghosted term (difference term (cdr (assq 'octets gs))) (difference term (cdr (assq 'changes gs))))))) '()))))
				(returns-of p)))
		(define (ghost-words block) (if (procedure-of block) '(Octets Changes) '()))

		# --The definitions
		(define (def-of name parameters wff) (list 'def name 'pub (def-text name (list (append parameters '(class))) 'wff (term->text wff)) #false))
		(define (block-count name) # the largest number of a parameter in the facts
			(define (largest x) (cond ((pair? x) (max (largest (car x)) (largest (cdr x)))) ((parameter? x) (index-of x)) (else 0)))
			(largest (block-facts name)))
		(define (facts-name name) (sym "yv_at_" (symbol->string name)))
		# GHOSTS has the terms for what is left, of a block in a procedure
		(define (facts-term name mem ghosts xs) (cons (facts-name name) (append (if (start? name) '(L) '()) (cons mem (append run-names (append ghosts (take xs (block-count name))))))))
		(define (facts-wffs name mem ghosts xs)
			(define term (atom-term mem xs))
			(map (λ (f) (fact->wff (if (null? ghosts) term (ghosted term (car ghosts) (cadr ghosts))) f)) (block-facts name)))
		(define (own-parameters name) (map (λ (i) (sym "X" (dec i))) (iota 1 1 (+ 1 (block-count name)))))
		(define (facts-def name) (def-of (facts-name name) (cdr (facts-term name 'M (ghost-words name) (own-parameters name))) (all-of (facts-wffs name 'M (ghost-words name) (own-parameters name)))))
		(define (add-decls F ds) (put F 'decls (append (reverse ds) (get F 'decls '()))))
		(define (op-wff x ranges) # whether X is in one of these
			(define (one r) (list 'wa (list 'yl_le (num (car r)) x) (list 'yl_le x (num (cdr r)))))
			(if (null? (cdr ranges)) (one (car ranges)) (list 'or (one (car ranges)) (op-wff x (cdr ranges)))))
		# yv_op_over_I and yv_op_under_I: an op above the end of the range I is at least the start of the next one, and one below that start is at most this end
		(define (gap-theorems ranges)
			(define (theorem i kind given proved steps)
				(define name (sym "yv_op_" kind "_" (dec i)))
				(define binders (list '(Q wff) '(X class) (list 'h "Q → yv_op X") (list 'l (str "Q → " given))))
				(list 'theorem name 'pub (assert-text "theorem" name binders (str "Q → " proved)) (cons (cons ':steps steps) binders)))
			(define (gap i)
				(define hi (num (cdr (list-ref ranges i))))
				(define lo (num (car (list-ref ranges (+ i 1)))))
				(define below (list 'yl_le 'X hi))
				(define above (list 'yl_le lo 'X))
				(define moved # each other range is on 1 side of the gap
					(foldr
						(λ (j r)
							(define x (list-ref ranges j))
							(cond
								((< j i) (cons (list (sym "a" (dec j)) (term->text (list 'wi (list 'yl_le 'X (num (cdr x))) below)) '(yv_up n (by lia))) r))
								((> j (+ i 1)) (cons (list (sym "a" (dec j)) (term->text (list 'wi (list 'yl_le (num (car x)) 'X) above)) '(yv_down m (by lia))) r))
								(else r)))
						'() (iota 0 1 (length ranges))))
				(define steps
					(append (list (list 'n (term->text (list 'pNat hi)) '(by lia)) (list 'm (term->text (list 'pNat lo)) '(by lia)))
						(append moved (list (append '(by taut h l) (append (map car moved) (list '(yv_op X) below above)))))))
				(define over (term->text (list 'paLT hi 'X)))
				(define under (term->text (list 'paLT 'X lo)))
				(list (theorem i "over" over (str "¬ " under) steps) (theorem i "under" under (str "¬ " over) steps)))
			(foldr (λ (i r) (append (gap i) r)) '() (iota 0 1 (- (length ranges) 1))))
		# each behind those that its callers are in
		(define the-procedures
			(reverse
				(let visit ((ps (map car shape-calls)) (done '()))
					(fold (λ (done p) (if (memq p done) done (cons p (visit (filter (λ (q) q) (map procedure-of (returns-of p))) done)))) done ps))))
		(define (word-names p prefix) (map (λ (i) (sym prefix (dec i))) (iota 1 1 (+ 1 (length (back-words p))))))
		# the terms of atoms in `yv_back_P`, where its words are NAMES
		(define (word-term p names)
			(define words (zip cons (back-words p) names))
			(define (term a) (cond ((find (λ (w) (equal? (car w) a)) words) => cdr) ((word-atom? a) (error "formulas: another word in " p)) ((symbol? a) (mm0-of a)) (else (op-term term a))))
			term)
		(define (back-body p term) (list 'wa (all-of (back-bits p term)) (any-of (map (λ (c) (all-of (cdr c))) (back-cases p term)))))
		(define (back-def p) (def-of (back-name p) (cons 'L (append (word-names p "V") (append run-names '(Octets Changes)))) (back-body p (word-term p (word-names p "V")))))
		(define (invariant-defs F)
			(add-decls F
				(append (cons (list 'def 'yv_op 'pub (def-text 'yv_op '((X class)) 'wff (term->text (op-wff 'X ops))) #false) (map (λ (p) (def-of (car p) (cadr p) (all-of ((caddr p) 'M)))) state-parts))
					(cons (def-of 'yv_state (cons 'M run-names) (all-of (state-wffs 'M)))
						(append (map back-def the-procedures)
							(foldr (λ (b r) (if (null? (block-facts (car b))) r (cons (facts-def (car b)) r))) '() shape-facts))))))
		# the text of the declarations of F as an .mm0
		(define (decls-text F imports comment)
			(joined
				(append (map (λ (i) (str "import \"" i "\";\n")) imports)
					(cons (str "\n--| " comment "\n") (foldr (λ (d r) (if (or (eq? (car d) 'def) (and (eq? (car d) 'theorem) (eq? (caddr d) 'pub))) (ilist (if (eq? (car d) 'theorem) (in-lines (list-ref d 3)) (list-ref d 3)) "\n" r) r)) '() (reverse (get F 'decls '())))))))
))
