(define-library (model yair raw values)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw bodies) stated classed renamed)
(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:)
		(prefix (only (model yair raw cases) F) model/yair/raw/cases:)
		(prefix (only (logic word arith unique) F) logic/word/arith/unique:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/values"))
		(import-unit F model/yair/raw/bodies:F)
		(import-unit F model/yair/raw/cases:F)
		(import-unit F logic/word/arith/unique:F)
		(def F yv_add ((W X Y Z class)) wff
			#"paRem (pAdd X Y) (pow2 W) Z")
		(def F yv_sub ((W X Y Z class)) wff
			#"paRem (pAdd Z Y) (pow2 W) X")
		(def F yv_eq ((W X Y Z class)) wff
			#"X = Y ∧ Z = u1 ∨ ¬ X = Y ∧ Z = mz")
		(def F yv_ltu ((W X Y Z class)) wff
			#"paLT X Y ∧ Z = u1 ∨ ¬ paLT X Y ∧ Z = mz")
		(def F yv_mul ((W X Y Z class)) wff
			#"paRem (pMul X Y) (pow2 W) Z")
		(def F yv_divu ((W X Y Z class)) wff
			#"word_div X Y Z")
		(def F yv_remu ((W X Y Z class)) wff
			#"paRem X Y Z")
		(def F yv_and ((W X Y Z class) (dummy i set)) wff
			#"∀ i (word_below W i → (yb_bit Z i ↔ yb_bit X i ∧ yb_bit Y i))")
		(def F yv_or ((W X Y Z class) (dummy i set)) wff
			#"∀ i (word_below W i → (yb_bit Z i ↔ yb_bit X i ∨ yb_bit Y i))")
		(def F yv_xor ((W X Y Z class) (dummy i set)) wff
			#"∀ i (word_below W i → (yb_bit Z i ↔ ¬ (yb_bit X i ↔ yb_bit Y i)))")
		(def F yv_shlBy ((W X Y Z class) (dummy k set)) wff
			#"∃ k ((pNat k ∧ paRem Y W k) ∧ paRem (pMul X (pow2 k)) (pow2 W) Z)")
		(def F yv_lshrBy ((W X Y Z class) (dummy k set)) wff
			#"∃ k ((pNat k ∧ paRem Y W k) ∧ word_div X (pow2 k) Z)")
		(def F yv_ashrBy ((W X Y Z class) (dummy k set)) wff
			#"∃ k ((pNat k ∧ paRem Y W k) ∧ yb_sar W k X Z)")
		(def F yv_lts ((W X Y Z class)) wff
			#"yb_below W X Y ∧ Z = u1 ∨ ¬ yb_below W X Y ∧ Z = mz")
		(def F yv_divs ((W X Y Z class)) wff
			#"¬ yb_overflows W X Y ∧ yb_quos W X Y Z")
		(def F yv_rems ((W X Y Z class)) wff
			#"¬ yb_overflows W X Y ∧ yb_rests W X Y Z")
		(def F yv_zext ((W K X Z class)) wff
			#"¬ paLT K W ∧ Z = X")
		(def F yv_trunc ((W K X Z class)) wff
			#"¬ paLT W K ∧ paRem X (pow2 K) Z")
		(def F yv_shl ((W K X Z class)) wff
			#"paRem (pMul X (pow2 K)) (pow2 W) Z")
		(def F yv_lshr ((W K X Z class)) wff
			#"word_div X (pow2 K) Z")
		(def F yv_ashr ((W K X Z class)) wff
			#"yb_sar W K X Z")
		(def F yv_sext ((W K X Z class)) wff
			#"(W = u20 ∧ K = u40) ∧ (¬ yb_neg W X ∧ Z = X ∨ yb_neg W X ∧ pAdd Z (pow2 W) = pAdd X (pow2 K))")
		# What `yb_int2` and the 3 others say, op by op: (OP TAG WIDTH), the tag in `pr u1 (pr TAG ..)`, and the width of the result: that of the operands, u1, or the constant
		(define two '(("add" "mz" "w") ("sub" "u1" "w") ("eq" "u2" "u1") ("ltu" "Tb1 u1" "u1") ("mul" "u8" "w") ("divu" "Tb1 u4" "w") ("remu" "Tb0 (Tb1 u2)" "w")))
		(define one '(("zext" "u4" "k") ("trunc" "Tb1 u2" "k") ("shl" "Tb0 (Tb1 u1)" "w") ("lshr" "Tb1 (Tb1 u1)" "w")))
		(define wide-two
			'(("and" "Tb1 (Tb1 u2)" "w") ("or" "Tb0 (Tb0 (Tb1 u1))" "w") ("xor" "Tb1 (Tb0 (Tb1 u1))" "w") ("shlBy" "Tb0 (Tb1 (Tb1 u1))" "w")
				("lshrBy" "Tb1 (Tb1 (Tb1 u1))" "w") ("ashrBy" "u10" "w") ("lts" "Tb1 u8" "u1") ("divs" "Tb0 (Tb1 u4)" "w") ("rems" "Tb1 (Tb1 u4)" "w")))
		(define wide-one '(("ashr" "Tb0 (Tb0 (Tb1 u2))" "w") ("sext" "Tb1 (Tb0 (Tb1 u2))" "k")))
		# (RELATION OF-32-AND-64-BITS? 2-OPERANDS? OPS)
		(define all-ops (list (list "yb_int2" #f #t two) (list "yb_int1" #f #f one) (list "yb_wide2" #t #t wide-two) (list "yb_wide1" #t #f wide-one)))
		(define op-name car)
		(define op-tag cadr)
		(define op-width caddr)
		(define (cat . xs) (fold string-append "" xs))
		# what the op says of its result n, z with the operands (A B), or (K A) with a constant, of W bits and the values X, Y
		(define (says o two? a b w x y)
			(define rel (if two? (cat w " " x " " y " z") (cat w " " a " " x " z")))
			(define width (if (string=? (op-width o) "w") w (if (string=? (op-width o) "k") a (op-width o))))
			(cond
				# these 2 are associated in another way
				((string=? (op-name o) "zext") (cat "n = " width " ∧ ¬ paLT " width " " w " ∧ z = " x))
				((string=? (op-name o) "trunc") (cat "n = " width " ∧ ¬ paLT " w " " width " ∧ paRem " x " (pow2 " width ") z"))
				(else (cat "n = " width " ∧ yv_" (op-name o) " " rel))))
		(define (choice f o two?) (cat f " = yb_" (op-name o) " c1 d1 ∧ (" (says o two? "c1" "d1" "w1" "x1" "y1") ")"))
		(define (operands wide? two? a b w x y)
			(define at (if two? (cat "yb_at g " a " (yb_bv " w ") " x " ∧ yb_at g " b " (yb_bv " w ") " y) (cat "yb_at g " b " (yb_bv " w ") " x)))
			(if wide? (cat "yb_wide " w " ∧ (" at ")") at))
		(define (opened two?) (if two? '(c1 d1 w1 x1 y1) '(c1 d1 w1 x1)))
		(define (order-of two?) (if two? '(c1 d1 w1 x1 y1) '(d1 c1 w1 x1)))
		(define (some vars s) (foldr (λ (v s) (cat "∃ " (symbol->string v) " (" s ")")) s vars))
		(define (ors xs) (fold (λ (s x) (cat s " ∨ " x)) (car xs) (cdr xs)))
		(theorem F yv_with_env ((P L I F K class) (g m h set) (bound k set) (hk #"is_set K")) #"(yi_env g ∧ yi_memory m → yi_body P L I F g K m h) → yi_body P L I F g K m h"
			(proof
				(a #"(yi_env g ∧ yi_memory m → yi_body P L I F g k m h) → yi_body P L I F g k m h" yi_with_env)
				(c #"k = K → (yi_body P L I F g k m h ↔ yi_body P L I F g K m h)" (by congr))
				(d #"k = K → (yi_env g ∧ yi_memory m → yi_body P L I F g K m h) → yi_body P L I F g K m h" (by taut a c))
				(ax_mp hk (!! yi_val0 k d))))
		# --What an op gives, and that it gives it
		(define (rel-of o two? a b w x y) (if two? (cat "yv_" (op-name o) " " w " " x " " y " z") (cat "yv_" (op-name o) " " w " " a " " x " z")))
		(define (width-of o a w) (if (string=? (op-width o) "w") w (if (string=? (op-width o) "k") a (op-width o))))
		(define (name . xs) (string->symbol (fold string-append "" xs)))
		(define (under vars p) (foldr (λ (v p) `(!! eex ,v ,p)) p vars))
		(define (witnesses vars s) (foldr (λ (v p) (if p `(syl (!! iex ,v) ,p) `(!! iex ,v))) #f vars))
		(define got "v = pr (yb_bv n) z ∧ yb_bits n z")
		(define (family-body fam op)
			(cat "(" (operands (cadr fam) (caddr fam) "c1" "d1" "w1" "x1" "y1") ") ∧ (" (ors (map (λ (o) (choice op o (caddr fam))) (cadddr fam))) ")"))
		(define (family fam op) (some (order-of (caddr fam)) (family-body fam op)))
		(define (with-op F o fam)
			(define wide? (cadr fam))
			(define two? (caddr fam))
			(define op (cat "(yb_" (op-name o) " a b)"))
			(define N (width-of o "a" "w"))
			(define rel (rel-of o two? "a" "b" "w" "x" "y"))
			(define at-w (operands wide? two? "a" "b" "w" "x" "y"))
			(define names (if two? '(g a b w x y) '(g a b w x)))
			(define res (cat "v = pr (yb_bv (" N ")) z ∧ yb_bits (" N ") z"))
			(define hyp (list 'h (cat "(" res ") ∧ " rel " → Q")))
			(define env (cat "yi_env g ∧ (" at-w ")"))
			(define body1 (cat "(" got ") ∧ ((" (operands wide? two? "c1" "d1" "w1" "x1" "y1") ") ∧ (" (choice op o two?) "))"))
			(define steps
			(append
				(list
					(list 's1 (cat op " = yb_" (op-name o) " c1 d1 → c1 = a ∧ d1 = b") '(by cases)))
				(if two?
					(list
						(list 's2 "c1 = a → (yb_at g c1 (yb_bv w1) x1 ↔ yb_at g a (yb_bv w1) x1)" '(by congr))
						(list 's3 "d1 = b → (yb_at g d1 (yb_bv w1) y1 ↔ yb_at g b (yb_bv w1) y1)" '(by congr))
						(list 's4 "yi_env g → yb_at g a (yb_bv w) x ∧ yb_at g a (yb_bv w1) x1 → w1 = w ∧ x1 = x" 'yi_at_bits)
						(list 's5 "yi_env g → yb_at g b (yb_bv w) y ∧ yb_at g b (yb_bv w1) y1 → w1 = w ∧ y1 = y" 'yi_at_bits)
						(list 's6 (cat "w1 = w ∧ (x1 = x ∧ y1 = y) → (" (rel-of o two? "a" "b" "w1" "x1" "y1") " ↔ " rel ")") '(by congr))
						(list 's8 (cat "yv_" (op-name o) " w1 x1 y1 z → yv_" (op-name o) " w1 x1 y1 z") 'Lid))
					(list
						(list 's3 "d1 = b → (yb_at g d1 (yb_bv w1) x1 ↔ yb_at g b (yb_bv w1) x1)" '(by congr))
						(list 's5 "yi_env g → yb_at g b (yb_bv w) x ∧ yb_at g b (yb_bv w1) x1 → w1 = w ∧ x1 = x" 'yi_at_bits)
						(list 's6 (cat "w1 = w ∧ (c1 = a ∧ x1 = x) → (yv_" (op-name o) " w1 c1 x1 z ↔ " rel ")") '(by congr))
						(list 's8
							(cond
								((string=? (op-name o) "zext") "¬ paLT c1 w1 ∧ z = x1 → yv_zext w1 c1 x1 z")
								((string=? (op-name o) "trunc") "¬ paLT w1 c1 ∧ paRem x1 (pow2 c1) z → yv_trunc w1 c1 x1 z")
								(else (cat "yv_" (op-name o) " w1 c1 x1 z → yv_" (op-name o) " w1 c1 x1 z")))
							'Lid)))
				(cond
					((string=? (op-width o) "w") (list (list 's7 "n = w1 ∧ w1 = w → n = w" '(mEqTrd anl anr))))
					((string=? (op-width o) "k") (list (list 's7 "n = c1 ∧ c1 = a → n = a" '(mEqTrd anl anr))))
					(else '()))
				(list
					(list 's9 (cat "n = " N " → (" got " ↔ " res ")") '(by congr))
					)))
			(define F1
				(stated F 'local (name "yv_" (op-name o) "_own") `((,@names ,@(opened two?) v n z set) (Q wff) ,hyp)
					(cat env " → " body1 " → Q")
					(append steps (list `(by taut ,@(map car steps) h)))))
			(define others (filter (λ (p) (not (string=? (op-name p) (op-name o)))) (fold append '() (map cadddr all-ops))))
			(define nos (map (λ (p) (name "no_" (op-name p))) others))
			(define fams
				(fold append '()
					(map
						(λ (f)
							(define (nm x) (name x (car f)))
							(define goal (cat env " → " got " → Q"))
							(list
								(list (nm "a") (cat (family-body f op) " → " goal) `(by taut own ,@nos))
								(list (nm "b") (cat "(" (family f op) ") → " goal) (under (order-of (caddr f)) (nm "a")))
								(list (nm "c") (cat (car f) " " op " g n z → " (family f op)) 'Lid)))
						all-ops)))
			(define inside (cat got " ∧ (" (ors (map (λ (f) (cat (car f) " " op " g n z")) all-ops)) ")"))
			(define any (some (list (quote n) (quote z)) inside))
			(define F2
				(stated F1 'local (name "yv_" (op-name o) "_gives") `((,@names v set) (bound n z ,@(opened #t) set) (Q wff) ,hyp)
					(cat "yb_int " op " g v → " env " → Q")
					(append (list (list 'own (cat env " → " body1 " → Q") (list (name "yv_" (op-name o) "_own") 'h)))
						(map (λ (p) (list (name "no_" (op-name p)) (cat op " = yb_" (op-name p) " c1 d1 → ¬ T.") '(by cases))) others)
						fams
						(list
							(list 'f1 (cat inside " → " env " → Q") `(by taut ,@(fold append '() (map (λ (f) (list (name "b" (car f)) (name "c" (car f)))) all-ops))))
							(list 'f2 (cat "(" any ") → " env " → Q") (under '(n z) 'f1))
							'f2))))
			(define said (says o two? "a" "b" "w" "x" "y"))
			(define set-of (if (string=? (op-width o) "u1") 'yi_set1 'set_is_set))
			(define F3
				(stated F2 'local (name "yv_" (op-name o) "_makes") `((,@names v set) (bound z n ,@(opened #t) set))
					(cat "v = pr (yb_bv (" N ")) z → (" at-w ") ∧ (yb_bits (" N ") z ∧ " rel ") → yb_int " op " g v")
					(list
						(list (quote m0) (cat rel " → " (cond ((string=? (op-name o) "zext") "¬ paLT a w ∧ z = x") ((string=? (op-name o) "trunc") "¬ paLT w a ∧ paRem x (pow2 a) z") (else rel))) (quote Lid))
						(list 'm1 (cat "((" at-w ") ∧ (" said ")) ∧ n = " N " → " (family fam op)) '(by builds))
						(list 'm2 (cat "(" (family fam op) ") → " (car fam) " " op " g n z") 'Lid)
						(list 'm3 (cat "n = " N " → (" got " ↔ " res ")") '(by congr))
						(list 'm4 (cat "n = " N " → (v = pr (yb_bv (" N ")) z ∧ ((" at-w ") ∧ (yb_bits (" N ") z ∧ " rel "))) → " inside) '(by taut m0 m1 m2 m3))
						(list 'm5 (cat inside " → ∃ z (" inside ")") '(!! iex z))
						(list 'm6 (cat "(∃ z (" inside ")) → " any) '(!! iex n))
						(list 'm7 (cat "(" any ") → yb_int " op " g v") 'Lid)
						(list 'm8 (cat "n = " N " → (v = pr (yb_bv (" N ")) z ∧ ((" at-w ") ∧ (yb_bits (" N ") z ∧ " rel "))) → yb_int " op " g v") '(by taut m4 m5 m6 m7))
						(list 'm9 (cat "(v = pr (yb_bv (" N ")) z ∧ ((" at-w ") ∧ (yb_bits (" N ") z ∧ " rel "))) → yb_int " op " g v") `(ax_mp ,set-of (!! yi_val0 n m8)))
						'(exp m9))))
			# the rule, for sets; a bound variable of the goal can't be one of a lemma, so u stands for z there
			(define (at-z z s) (renamed s (list (cons 'z z))))
			(define fits (cat "yb_bits (" N ") z ∧ " rel))
			(define (after v) (cat "yi_body P L I F (yb_set g q " v ") j m h"))
			(define (some-z z) (cat "(∃ " (symbol->string z) " (" (at-z z fits) "))"))
			(define all-z (cat "∀ z (" fits " → " (after (cat "(pr (yb_bv (" N ")) z)")) ")"))
			(define bare (cat "(pr u1 (pr (" (op-tag o) ") (pr a b)))"))
			(define F4
				(stated F3 'local (name "yv_" (op-name o) "_at") `((P L I F class) (,@names q j m h set) (bound z set))
					(cat at-w " → " (some-z 'z) " → " all-z " → yi_body P L I F g (yb_let q " op " j) m h")
					(list
						(list 'r1 (cat "v = pr (yb_bv (" N ")) u → (" at-w ") ∧ (" (at-z 'u fits) ") → yb_int " op " g v") `(!! ,(name "yv_" (op-name o) "_makes") u n c1 d1 w1 x1 y1))
						(list 'r2 (cat "(" at-w ") ∧ (" (at-z 'u fits) ") → ∃ v yb_int " op " g v") '(!! yi_made v ym_pair_set r1))
						(list 'r3 (cat (at-z 'u fits) " → " at-w " → ∃ v yb_int " op " g v") '(by taut r2))
						(list 'r4 (cat (some-z 'u) " → " at-w " → ∃ v yb_int " op " g v") '(!! eex u r3))
						(list 'r5 (cat fits " → " fits) 'Lid)
						(list 'r7 (cat fits " → " (some-z 'u)) '(by exi r5 z))
						(list 'r6 (cat (some-z 'z) " → " (some-z 'u)) '(!! eex z r7))
						(list 'a0 (cat all-z " → " all-z) 'Lid)
						(list 'a1 (cat all-z " → " (at-z 'u fits) " → " (after (cat "(pr (yb_bv (" N ")) u)"))) '(by inst a0 u))
						(list 'a2 (cat "v = pr (yb_bv (" N ")) u → (" (after "v") " ↔ " (after (cat "(pr (yb_bv (" N ")) u)")) ")") '(by congr))
						(list 'a3 (cat "(" (at-z 'u res) ") ∧ " (at-z 'u rel) " → " all-z " → " (after "v")) '(by taut a1 a2))
						(list 'a4 (cat "yb_int " op " g v → " env " → " all-z " → " (after "v")) `(!! ,(name "yv_" (op-name o) "_gives") n u c1 d1 w1 x1 y1 a3))
						(list 'a5 (cat env " ∧ " all-z " → yb_int " op " g v → " (after "v")) '(by taut a4))
						(list 'a6 (cat env " ∧ " all-z " → ∀ v (yb_int " op " g v → " (after "v") ")") '(!! iald v a5))
						(list 'b1 (cat "(∃ v yb_int " bare " g v) → ∀ v (yb_int " bare " g v → " (after "v") ") → yi_body P L I F g (yb_let q " bare " j) m h") '(!! yi_int v set_is_set set_is_set ym_pair_set))
						(list 'b2 (cat "(∃ v yb_int " op " g v) → ∀ v (yb_int " op " g v → " (after "v") ") → yi_body P L I F g (yb_let q " op " j) m h") 'b1)
						(list 'b3 (cat "(" at-w ") ∧ (" (some-z 'z) " ∧ " all-z ") → yi_env g ∧ yi_memory m → yi_body P L I F g (yb_let q " op " j) m h") '(by taut r4 r6 a6 b2))
						(list 'b4 (cat "(yi_env g ∧ yi_memory m → yi_body P L I F g (yb_let q " op " j) m h) → yi_body P L I F g (yb_let q " op " j) m h") '(!! yv_with_env k ym_pair_set))
						'(by taut b3 b4))))
			F4)
		# The rule for classes, as those of `bodies`; `K` is the constant of an op that has one
		(define (rule F o fam)
			(define two? (caddr fam))
			(define N (width-of o "a" "w"))
			(define fits (cat "yb_bits (" N ") z ∧ " (rel-of o two? "a" "b" "w" "x" "y")))
			(define names (append '((q . X) (j . J)) (if two? '((a . A) (b . B)) '((a . K) (b . A)))))
			(define vals (append '((w . W) (x . R)) (if two? '((y . S)) '())))
			(define s
				(cat (operands (cadr fam) two? "a" "b" "w" "x" "y") " → (∃ z (" fits ")) → ∀ z (" fits " → yi_body P L I F (yb_set g q (pr (yb_bv (" N ")) z)) j m h) → yi_body P L I F g (yb_let q (yb_"
					(op-name o) " a b) j) m h"))
			(classed F (name "yi_" (op-name o)) (name "yv_" (op-name o) "_at") names vals '(P L I F (bound z set)) (renamed s (append names vals '((g . G) (m . M) (h . H))))))
		(define F
			(fold
				(λ (F fam) (fold (λ (F o) (rule (with-op F o fam) o fam)) F (cadddr fam)))
				F all-ops))
		# --An op with a known result
		(define (ends-of o)
			(define (is names) (find (λ (n) (string=? n (op-name o))) names))
			(define divisor
				(cond ((is '("add" "mul" "shl")) "pow2 w") ((is '("trunc")) "pow2 a") (else "y")))
			(define total
				(cond ((is '("add")) "pAdd x y") ((is '("mul")) "pMul x y") ((is '("shl")) "pMul x (pow2 a)") (else "x")))
			(cond
				((is '("add" "mul" "shl" "trunc" "remu"))
					(list
						(list 'n1 (cat "pNat (" divisor ") → pNat z → pNat u → paRem (" total ") (" divisor ") z → paRem (" total ") (" divisor ") u → z = u") 'word_remUnique)))
				((is '("sub"))
					(list
						'(n1 #"((pNat x ∧ pNat y) ∧ (pNat z ∧ pNat u)) ∧ ((paLT z (pow2 w) ∧ paLT u (pow2 w)) ∧ (paRem (pAdd z y) (pow2 w) x ∧ paRem (pAdd u y) (pow2 w) x)) → z = u"
							(word_subUniqueD (La1i word_powNat) (Lsyl anl anll) (Lsyl anl anlr) (Lsyl anr anlr) (Lsyl anr anll) (Lsyl anl anrl) (Lsyl anr anrl) (Lsyl anl anrr) (Lsyl anr anrr)))))
				((is '("divu" "lshr"))
					(define by (if (is '("divu")) "y" "pow2 a"))
					(list
						(list 'n1 (cat "(pNat (" by ") ∧ (pNat z ∧ pNat u)) ∧ (word_div x (" by ") z ∧ word_div x (" by ") u) → z = u")
							'(!! word_quoUniqueD r s anll (Lsyl anl anlr) (Lsyl anr anlr) anrl anrr))))
				((is '("eq" "ltu"))
					'((n1 #"z = u1 ∧ u = u1 → z = u" (mEqTrd anl (opsSym anr))) (n2 #"z = mz ∧ u = mz → z = u" (mEqTrd anl (opsSym anr)))))
				(else '((n1 #"z = x ∧ u = x → z = u" (mEqTrd anl (opsSym anr)))))))
		# the value of `yv_add` and the others
		(define (body-of o z)
			(cdr (find (λ (p) (string=? (car p) (op-name o)))
				(list
					(cons "add" (cat "paRem (pAdd x y) (pow2 w) " z))
					(cons "sub" (cat "paRem (pAdd " z " y) (pow2 w) x"))
					(cons "eq" (cat "x = y ∧ " z " = u1 ∨ ¬ x = y ∧ " z " = mz"))
					(cons "ltu" (cat "paLT x y ∧ " z " = u1 ∨ ¬ paLT x y ∧ " z " = mz"))
					(cons "mul" (cat "paRem (pMul x y) (pow2 w) " z))
					(cons "divu" (cat "word_div x y " z))
					(cons "remu" (cat "paRem x y " z))
					(cons "zext" (cat "¬ paLT a w ∧ " z " = x"))
					(cons "trunc" (cat "¬ paLT w a ∧ paRem x (pow2 a) " z))
					(cons "shl" (cat "paRem (pMul x (pow2 a)) (pow2 w) " z))
					(cons "lshr" (cat "word_div x (pow2 a) " z))))))
		(define (known F o fam)
			(define two? (caddr fam))
			(define N (width-of o "a" "w"))
			(define rel (rel-of o two? "a" "b" "w" "x" "y"))
			(define fits (cat "yb_bits (" N ") z ∧ " rel))
			(define (at-u s) (renamed s '((z . u))))
			(define nats (if two? "pNat x ∧ pNat y" "pNat x"))
			(define at-w (operands (cadr fam) two? "a" "b" "w" "x" "y"))
			(define op (cat "(yb_" (op-name o) " a b)"))
			(define rest (cat "yi_body P L I F (yb_set g q (pr (yb_bv (" N ")) z)) j m h"))
			(define ends (ends-of o))
			(define vars (if two? '(g a b w x y) '(g a b w x)))
			(define F1
				(stated F 'local (name "yv_" (op-name o) "_one") `((,@(if two? (quote (y)) (quote (a))) w x z u set) (bound r s set))
					(cat "(" nats ") ∧ ((" fits ") ∧ (" (at-u fits) ")) → z = u")
					(append
						(list
							(list 'b1 (cat "yb_bits (" N ") z → pNat z ∧ paLT z (pow2 (" N "))") 'anr)
							(list 'b2 (cat "yb_bits (" N ") u → pNat u ∧ paLT u (pow2 (" N "))") 'anr)
							(list 'p1 "pNat (pow2 w)" 'word_powNat)
							(list (quote p2) (if two? "pNat (pow2 w)" "pNat (pow2 a)") 'word_powNat)
							(list (quote d1) (cat rel " → " (body-of o "z")) (quote Lid))
							(list (quote d2) (cat (at-u rel) " → " (body-of o "u")) (quote Lid)))
						ends
						(list `(by taut b1 b2 p1 p2 d1 d2 ,@(map car ends))))))
			(define all-u (cat "∀ u (" (at-u fits) " → " (at-u rest) ")"))
			(define term (cat "yi_body P L I F g (yb_let q " op " j) m h"))
			(define F2
				(stated F1 'local (name "yv_" (op-name o) "_is_at") `((P L I F class) (,@vars z q j m h set) (bound u set))
					(cat "(" at-w ") ∧ (" nats ") → " fits " → " rest " → " term)
					(list
						(list 'k1 (cat "(" nats ") ∧ ((" fits ") ∧ (" (at-u fits) ")) → z = u") `(!! ,(name "yv_" (op-name o) "_one") r s))
						(list 'k2 (cat "z = u → (" rest " ↔ " (at-u rest) ")") '(by congr))
						(list 'k3 (cat "((" nats ") ∧ (" fits ")) ∧ " rest " → " (at-u fits) " → " (at-u rest)) '(by taut k1 k2))
						(list 'k4 (cat "((" nats ") ∧ (" fits ")) ∧ " rest " → " all-u) '(!! iald u k3))
						(list 'k5 (cat fits " → " fits) 'Lid)
						(list 'k6 (cat fits " → ∃ u (" (at-u fits) ")") '(by exi k5 z))
						(list 'k7 (cat at-w " → (∃ u (" (at-u fits) ")) → " all-u " → " term) `(!! ,(name "yv_" (op-name o) "_at") u))
						'(by taut k4 k6 k7))))
			(define names (append '((q . X) (j . J)) (if two? '((a . A) (b . B)) '((a . K) (b . A)))))
			(define vals (append '((w . W) (x . R)) (if two? '((y . S)) '()) '((z . Z))))
			(classed F2 (name "yi_" (op-name o) "_is") `(!! ,(name "yv_" (op-name o) "_is_at") u) names vals '(P L I F)
				(renamed (cat "(" at-w ") ∧ (" nats ") → " fits " → " rest " → " term) (append names vals '((g . G) (m . M) (h . H))))))
		(define F
			(fold
				(λ (F fam) (fold (λ (F o) (known F o fam)) F (cadddr fam)))
				F (take all-ops 2)))
		))
