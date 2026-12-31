# The open branches and the changes as tables of records: what holds of each, that the marks don't fall, and how both tables grow and shrink
(define-library (backend baseline proof log)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof formulas) add-decls decls-text)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof kept) F) backend/baseline/proof/kept:))
	(export F mm0 say lemma definition set-and-all)
	(begin
		(define F (unit "backend/baseline/proof/log"))
		(import-unit F backend/baseline/proof/kept:F)
		(define str string-append)
		# the text S, where `#N` is the numeral of N
		(define (say s)
			(let loop ((cs (string->list s)) (r '()))
				(cond
					((null? cs) (list->string (reverse r)))
					((eq? (car cs) #\#)
						(let digits ((cs (cdr cs)) (n 0))
							(if (and (pair? cs) (<= #\0 (car cs)) (<= (car cs) #\9)) (digits (cdr cs) (+ (* n 10) (- (car cs) #\0)))
								(loop cs (append (reverse (string->list (str "(" (term->text (num n)) ")"))) r)))))
					(else (loop (cdr cs) (cons (car cs) r))))))
		# a theorem by STEPS, with `say` for the text of each and of the hypotheses
		(define (lemma name kind binders statement . steps)
			(define (said b) (if (and (pair? b) (pair? (cdr b)) (string? (cadr b))) (cons (car b) (cons (say (cadr b)) (cddr b))) b))
			(define bs (map said binders))
			(list 'theorem name kind (assert-text "theorem" name bs (say statement)) (cons (cons ':steps (map said steps)) bs)))
		(define (definition name args dummies body) (list 'def name 'pub (def-text name (cons (append args '(class)) (if (null? dummies) '() (list (cons 'dummy (append dummies '(set)))))) 'wff (say body)) #false))

		# --Two records of a table are the same or apart
		(define (apart k)
			(define K (number->string k))
			(define (name s) (string->symbol (str "yj_" s "_" K)))
			(define at (str "(pNat P ∧ (finiteNat j ∧ pAdd P (pMul j #" K ") = X)) ∧ (finiteNat k ∧ pAdd P (pMul k #" K ") = R)"))
			(define goal (str "¬ paLT R (pAdd X #" K ") ∨ (¬ paLT X (pAdd R #" K ") ∨ R = X)"))
			(define (inside r j) (str "yv_inside " r " #" K " P " j))
			(define (unfolded r j) (str "pNat " r " ∧ (¬ paLT " r " P ∧ ¬ paLT " j " (pAdd " r " #" K "))"))
			(list
				(lemma (name "index") 'local '((P k j class)) (str "((pNat P ∧ pNat k) ∧ pNat j) ∧ paLT k j → ¬ paLT (pAdd P (pMul j #" K ")) (pAdd (pAdd P (pMul k #" K ")) #" K ")") (list 'by 'lia ':cert (list (list 0 k))))
				(lemma (name "apart_at") 'local '((P R X class) (k j set)) (str at " → " goal)
					(list 'a (str "((pNat P ∧ pNat k) ∧ pNat j) ∧ paLT k j → ¬ paLT (pAdd P (pMul j #" K ")) (pAdd (pAdd P (pMul k #" K ")) #" K ")") (name "index"))
					(list 'b (str "((pNat P ∧ pNat j) ∧ pNat k) ∧ paLT j k → ¬ paLT (pAdd P (pMul k #" K ")) (pAdd (pAdd P (pMul j #" K ")) #" K ")") (name "index"))
					'(s "(finiteNat k ∧ finiteNat j) ∧ (¬ paLT k j ∧ ¬ paLT j k) → k = j" yv_index_same)
					'(f "finiteNat k → pNat k" indNatCv) '(g "finiteNat j → pNat j" indNatCv)
					(list 'c (str "k = j → pAdd P (pMul k #" K ") = pAdd P (pMul j #" K ")") '(by congr))
					(list 'c1 (str "pAdd P (pMul k #" K ") = R ∧ pAdd P (pMul j #" K ") = X → (paLT (pAdd P (pMul j #" K ")) (pAdd (pAdd P (pMul k #" K ")) #" K ") ↔ paLT X (pAdd R #" K "))") '(by congr))
					(list 'c2 (str "pAdd P (pMul k #" K ") = R ∧ pAdd P (pMul j #" K ") = X → (paLT (pAdd P (pMul k #" K ")) (pAdd (pAdd P (pMul j #" K ")) #" K ") ↔ paLT R (pAdd X #" K "))") '(by congr))
					(list 'c3 (str "pAdd P (pMul k #" K ") = R ∧ pAdd P (pMul j #" K ") = X → (pAdd P (pMul k #" K ") = pAdd P (pMul j #" K ") ↔ R = X)") '(by congr))
					'(by taut a b s f g c c1 c2 c3))
				(lemma (name "apart") 'pub '((P R X class) (bound k j set)) (str "pNat P → yl_div #" K " P X → yl_div #" K " P R → " goal)
					(list 'a (str at " → " goal) (name "apart_at"))
					(list 'b (str "pNat P ∧ (finiteNat j ∧ pAdd P (pMul j #" K ") = X) → (∃ k (finiteNat k ∧ pAdd P (pMul k #" K ") = R)) → " goal) '(!! opsElim k (exp a)))
					(list 'c (str "pNat P → (∃ j (finiteNat j ∧ pAdd P (pMul j #" K ") = X)) → (∃ k (finiteNat k ∧ pAdd P (pMul k #" K ") = R)) → " goal) '(!! opsElim j (exp b)))
					'c)
				# a record below the end of X is X or below it
				(lemma (name "last") 'local '((P R X class) (bound k j set)) (str "(pNat P ∧ pNat X) ∧ (yl_div #" K " P X ∧ (" (inside "R" (str "(pAdd X #" K ")")) " ∧ yl_div #" K " P R)) → " (inside "R" "X") " ∨ R = X")
					(list 'e (str (inside "R" (str "(pAdd X #" K ")")) " ↔ " (unfolded "R" (str "(pAdd X #" K ")"))) 'Lbiid)
					(list 'g (str (inside "R" "X") " ↔ " (unfolded "R" "X")) 'Lbiid)
					(list 'l (str "(pNat X ∧ pNat R) ∧ ¬ paLT R (pAdd X #" K ") → paLT (pAdd X #" K ") (pAdd R #" K ")") '(by lia :cert ((0 1))))
					(list 's (str "pNat P → yl_div #" K " P X → yl_div #" K " P R → " goal) (list '!! (name "apart") 'k 'j))
					'(by taut e g l s))))
		(define F (add-decls F (apart 24)))
		(define F (add-decls F (apart 160)))

		# --What holds of 1 record
		(define (change m)
			(define (w x) (str "(yw_get " m " " x ")"))
			(str "(¬ paLT " (w "R") " (pAdd A #82504) ∧ ¬ paLT (pAdd A #148040) (pAdd " (w "R") " #16)) ∧ (yl_div #16 (pAdd A #82504) " (w "R") " ∧ yv_kind " (w "(pAdd R #8)") " " (w "(pAdd R #16)") " Count)"))
		(define F
			(add-decls F
				(list
					# the place of a change is an entry of `places`, and what goes back is right there
					(definition 'yj_change '(M A Count R) '() (change "M"))
					# the first K of the 12 words of a ring
					(definition 'yj_ring '(M R K) '(i) "∀ i (finiteNat i ∧ paLT i K → ¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul i #8))))")
					# the place of the length of the 1st arm, the name that was compared, and the first K words of the ring
					(definition 'yj_branch '(M R K Out End) '() "(¬ paLT (yw_get M (pAdd R #48)) Out ∧ ¬ paLT End (pAdd (yw_get M (pAdd R #48)) #8)) ∧ (¬ paLT #4096 (yw_get M (pAdd R #56)) ∧ yj_ring M R K)")
					# the mark T is a change below C, or C
					(definition 'yj_mark '(T Oe C) '() "(¬ paLT T Oe ∧ ¬ paLT C T) ∧ (pNat T ∧ yl_div #24 Oe T)"))))
		(define branches "yv_inside r #160 O T ∧ yl_div #160 O r")
		(define changes "yv_inside r #24 Oe C ∧ yl_div #24 Oe r")
		(define pairs "(yv_inside r #160 O T ∧ yl_div #160 O r) ∧ ((yv_inside s #160 O T ∧ yl_div #160 O s) ∧ ¬ paLT s r)")
		(define F
			(add-decls F
				(list
					# the open branches from O to T, where C is behind the last change
					(definition 'yj_branches '(M O T Oe C Out End) '(r) (str "∀ r (" branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End)"))
					(definition 'yj_rising '(M O T) '(r s) (str "∀ r ∀ s (" pairs " → ¬ paLT (yw_get M s) (yw_get M r))"))
					(definition 'yj_changes '(M A Count Oe C) '(r) (str "∀ r (" changes " → yj_change M A Count r)"))
					(definition 'yj_log '(M A Count O T Oe C Out End) '() "yj_branches M O T Oe C Out End ∧ (yj_rising M O T ∧ yj_changes M A Count Oe C)"))))
		# NAME_set and NAME_all: from `∀` to 1 and back, of (NAME ARGUMENT ...), which is ∀ V ... (GUARD → BODY)
		(define (set-and-all t vars guard body)
			(define (named s) (string->symbol (str (symbol->string (car t)) s)))
			(define args (append (cdr t) '(class)))
			(define rule (str guard " → " body))
			(list
				(lemma (named "_set") 'local (list args (append vars '(set))) (str (term->text t) " → " rule) (ilist 'by 'inst t vars))
				(lemma (named "_all") 'local (list '(Q wff) args (cons 'bound (append vars '(set))) (list 'h (str "Q ∧ (" guard ") → " body))) (str "Q → " (term->text t))
					(list 'g (str "Q → " rule) '(exp h))
					(list 'e (str "Q → " (foldr (λ (v r) (str "∀ " (symbol->string v) " " r)) "" vars) "(" rule ")") (foldr (λ (v r) (list '!! 'iald v r)) 'g vars)) 'e)))
		(define ring-at "¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul i #8)))")
		(define F (add-decls F (set-and-all '(yj_ring M R K) '(i) "finiteNat i ∧ paLT i K" ring-at)))
		(define F (add-decls F (set-and-all '(yj_branches M O T Oe C Out End) '(r) branches "yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End")))
		(define F (add-decls F (set-and-all '(yj_rising M O T) '(r s) pairs "¬ paLT (yw_get M s) (yw_get M r)")))
		(define F (add-decls F (set-and-all '(yj_changes M A Count Oe C) '(r) changes "yj_change M A Count r")))

		# --A record in another memory
		(define word "(pAdd (pAdd R #64) (pMul i #8))")
		(define old-ring "((pNat R ∧ pNat K) ∧ pNat J) ∧ ¬ paLT J (pAdd (pAdd R #64) (pMul K #8))")
		(define F
			(add-decls F
				(list
					# the word at D of a record that starts at R, in a part up to J
					(lemma 'yj_word 'local '((Q wff) (M N R J D class) (d "pNat D") (n "Q → pNat R ∧ pNat J") (l "Q → ¬ paLT J (pAdd (pAdd R D) #8)") (a "Q → yv_alike M N R J")) "Q → yw_get N (pAdd R D) = yw_get M (pAdd R D)"
						'(p "pNat R ∧ pNat D → pNat (pAdd R D)" (by lia)) '(b "pNat R ∧ pNat D → ¬ paLT (pAdd R D) R" (by lia))
						'(p1 "Q → pNat (pAdd R D)" (by taut p n d)) '(b1 "Q → ¬ paLT (pAdd R D) R" (by taut b n d))
						'(yv_alike_at a (yv_inside_is p1 b1 l)))
					(lemma 'yj_word_0 'local '((Q wff) (M N R J class) (n "Q → pNat R ∧ pNat J") (l "Q → ¬ paLT J (pAdd R #8)") (a "Q → yv_alike M N R J")) "Q → yw_get N R = yw_get M R"
						'(b "pNat R → ¬ paLT R R" (by lia)) '(b1 "Q → ¬ paLT R R" (Lsyl b (Lsyl anl n))) '(yv_alike_at a (yv_inside_is (Lsyl anl n) b1 l)))
					(lemma 'yj_ring_same0 'local '((Q wff) (M N R K J class) (bound i set) (n "Q → (pNat R ∧ pNat K) ∧ pNat J") (l "Q → ¬ paLT J (pAdd (pAdd R #64) (pMul K #8))") (a "Q → yv_alike M N R J") (h "Q → yj_ring M R K"))
						"Q → yj_ring N R K"
						'(f "finiteNat i → pNat i" indNatCv)
						(list 't (str "yj_ring M R K → finiteNat i ∧ paLT i K → " ring-at) 'yj_ring_set)
						(list 'p (str "pNat R ∧ pNat i → pNat " word) '(by lia)) (list 'b (str "pNat R ∧ pNat i → ¬ paLT " word " R") '(by lia))
						(list 'u (str "(" old-ring ") ∧ (pNat i ∧ paLT i K) → ¬ paLT J (pAdd " word " #8)") '(by lia :cert ((0 1) (1 8))))
						(list 'p1 (str "Q ∧ (finiteNat i ∧ paLT i K) → pNat " word) '(by taut p f n)) (list 'b1 (str "Q ∧ (finiteNat i ∧ paLT i K) → ¬ paLT " word " R") '(by taut b f n))
						(list 'u1 (str "Q ∧ (finiteNat i ∧ paLT i K) → ¬ paLT J (pAdd " word " #8)") '(by taut u f n l))
						(list 'e (str "Q ∧ (finiteNat i ∧ paLT i K) → yw_get N " word " = yw_get M " word) '(yv_alike_at (Lsyl a anl) (yv_inside_is p1 b1 u1)))
						(list 'c (str "yw_get N " word " = yw_get M " word " → (paLT #65535 (yw_get N " word ") ↔ paLT #65535 (yw_get M " word "))") '(by congr))
						(list 'k (str "Q ∧ (finiteNat i ∧ paLT i K) → ¬ paLT #65535 (yw_get N " word ")") '(by taut e c t h))
						'(!! yj_ring_all i k))
					(lemma 'yj_ring_same 'pub '((Q wff) (M N R K J class) (n "Q → (pNat R ∧ pNat K) ∧ pNat J") (l "Q → ¬ paLT J (pAdd (pAdd R #64) (pMul K #8))") (a "Q → yv_alike M N R J") (h "Q → yj_ring M R K")) "Q → yj_ring N R K"
						'(!! yj_ring_same0 i n l a h))
					(lemma 'yj_ring_none0 'local '((Q wff) (M R class) (bound i set)) "Q → yj_ring M R mz"
						'(f "finiteNat i → pNat i" indNatCv) '(z "pNat i → ¬ paLT i mz" (by lia)) (list 'k (str "Q ∧ (finiteNat i ∧ paLT i mz) → " ring-at) '(by taut f z)) '(!! yj_ring_all i k))
					(lemma 'yj_ring_none 'pub '((Q wff) (M R class)) "Q → yj_ring M R mz" '(!! yj_ring_none0 i))
					(lemma 'yj_ring_more0 'local '((Q wff) (M R K class) (bound i set) (n "Q → pNat K") (v "Q → ¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul K #8)))") (h "Q → yj_ring M R K")) "Q → yj_ring M R (pAdd K #1)"
						'(f "finiteNat i → pNat i" indNatCv) (list 't (str "yj_ring M R K → finiteNat i ∧ paLT i K → " ring-at) 'yj_ring_set)
						'(l "(pNat i ∧ pNat K) ∧ paLT i (pAdd K #1) → ¬ paLT K i" (by lia :cert ((0 1)))) '(p "(pNat i ∧ pNat K) ∧ (¬ paLT i K ∧ ¬ paLT K i) → i = K" yz_point)
						(list 'c (str "i = K → (paLT #65535 (yw_get M " word ") ↔ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul K #8))))") '(by congr))
						(list 'k (str "Q ∧ (finiteNat i ∧ paLT i (pAdd K #1)) → " ring-at) '(by taut f t l p c n v h)) '(!! yj_ring_all i k))
					(lemma 'yj_ring_more 'pub '((Q wff) (M R K class) (n "Q → pNat K") (v "Q → ¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul K #8)))") (h "Q → yj_ring M R K")) "Q → yj_ring M R (pAdd K #1)" '(!! yj_ring_more0 i n v h))
					(lemma 'yj_ring_at0 'local '((Q wff) (M R K I class) (bound i set) (n "Q → pNat I") (l "Q → paLT I K") (h "Q → yj_ring M R K")) "Q → ¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul I #8)))"
						(list 't (str "yj_ring M R K → finiteNat i ∧ paLT i K → " ring-at) 'yj_ring_set)
						(list 'c (str "i = I → (paLT #65535 (yw_get M " word ") ↔ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul I #8))))") '(by congr)) '(c2 "i = I → (paLT i K ↔ paLT I K)" (by congr))
						'(k "Q ∧ (finiteNat i ∧ i = I) → ¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul I #8)))" (by taut t c c2 l h)) '(!! opsUseNat i n k))
					(lemma 'yj_ring_at 'pub '((Q wff) (M R K I class) (n "Q → pNat I") (l "Q → paLT I K") (h "Q → yj_ring M R K")) "Q → ¬ paLT #65535 (yw_get M (pAdd (pAdd R #64) (pMul I #8)))" '(!! yj_ring_at0 i n l h))
					(lemma 'yj_ring_part0 'local '((Q wff) (M R K I class) (bound i set) (n "Q → pNat I ∧ pNat K") (l "Q → ¬ paLT K I") (h "Q → yj_ring M R K")) "Q → yj_ring M R I"
						'(f "finiteNat i → pNat i" indNatCv) (list 't (str "yj_ring M R K → finiteNat i ∧ paLT i K → " ring-at) 'yj_ring_set)
						'(w "((pNat I ∧ pNat K) ∧ pNat i) ∧ (¬ paLT K I ∧ paLT i I) → paLT i K" (by lia :cert ((0 1) (1 1)))) (list 'k (str "Q ∧ (finiteNat i ∧ paLT i I) → " ring-at) '(by taut f t w n l h)) '(!! yj_ring_all i k))
					(lemma 'yj_ring_part 'pub '((Q wff) (M R K I class) (n "Q → pNat I ∧ pNat K") (l "Q → ¬ paLT K I") (h "Q → yj_ring M R K")) "Q → yj_ring M R I" '(!! yj_ring_part0 i n l h))
					# J is where the memories stop to be alike: behind the K words of the ring
					(lemma 'yj_branch_same 'pub '((Q wff) (M N R K J Out End class) (n "Q → (pNat R ∧ pNat K) ∧ pNat J") (l "Q → ¬ paLT J (pAdd (pAdd R #64) (pMul K #8))") (a "Q → yv_alike M N R J") (h "Q → yj_branch M R K Out End"))
						"Q → yj_branch N R K Out End"
						'(l1 "((pNat R ∧ pNat K) ∧ pNat J) ∧ ¬ paLT J (pAdd (pAdd R #64) (pMul K #8)) → ¬ paLT J (pAdd (pAdd R #48) #8)" (by lia :cert ((0 1))))
						'(l2 "((pNat R ∧ pNat K) ∧ pNat J) ∧ ¬ paLT J (pAdd (pAdd R #64) (pMul K #8)) → ¬ paLT J (pAdd (pAdd R #56) #8)" (by lia :cert ((0 1))))
						'(m1 "Q → ¬ paLT J (pAdd (pAdd R #48) #8)" (by taut l1 n l)) '(m2 "Q → ¬ paLT J (pAdd (pAdd R #56) #8)" (by taut l2 n l)) '(n1 "Q → pNat R ∧ pNat J" (by taut n))
						(list 'e1 "Q → yw_get N (pAdd R #48) = yw_get M (pAdd R #48)" (list 'yj_word (bkM-nat 48) 'n1 'm1 'a)) (list 'e2 "Q → yw_get N (pAdd R #56) = yw_get M (pAdd R #56)" (list 'yj_word (bkM-nat 56) 'n1 'm2 'a))
						'(dm "yj_branch M R K Out End ↔ (¬ paLT (yw_get M (pAdd R #48)) Out ∧ ¬ paLT End (pAdd (yw_get M (pAdd R #48)) #8)) ∧ (¬ paLT #4096 (yw_get M (pAdd R #56)) ∧ yj_ring M R K)" Lbiid)
						'(dn "yj_branch N R K Out End ↔ (¬ paLT (yw_get N (pAdd R #48)) Out ∧ ¬ paLT End (pAdd (yw_get N (pAdd R #48)) #8)) ∧ (¬ paLT #4096 (yw_get N (pAdd R #56)) ∧ yj_ring N R K)" Lbiid)
						'(r "Q → yj_ring M R K" (by taut h dm)) '(r1 "Q → yj_ring N R K" (yj_ring_same n l a r))
						'(c1 "yw_get N (pAdd R #48) = yw_get M (pAdd R #48) → (paLT (yw_get N (pAdd R #48)) Out ↔ paLT (yw_get M (pAdd R #48)) Out)" (by congr))
						'(c2 "yw_get N (pAdd R #48) = yw_get M (pAdd R #48) → (paLT End (pAdd (yw_get N (pAdd R #48)) #8) ↔ paLT End (pAdd (yw_get M (pAdd R #48)) #8))" (by congr))
						'(c3 "yw_get N (pAdd R #56) = yw_get M (pAdd R #56) → (paLT #4096 (yw_get N (pAdd R #56)) ↔ paLT #4096 (yw_get M (pAdd R #56)))" (by congr))
						'(by taut h dm dn r1 e1 e2 c1 c2 c3)))))

		# --The tables in another memory, or a part of them
		(define in-T "yv_inside r #160 O T ↔ pNat r ∧ (¬ paLT r O ∧ ¬ paLT T (pAdd r #160))")
		(define in-I "yv_inside r #160 O I ↔ pNat r ∧ (¬ paLT r O ∧ ¬ paLT I (pAdd r #160))")
		(define of-I "yv_inside r #160 O I ∧ yl_div #160 O r")
		(define F
			(add-decls F
				(list
					# a record below I in the memory N, which is as M there
					(lemma 'yj_record_160 'local '((Q wff) (M N O I class) (r set) (n "Q → pNat O ∧ pNat I") (a "Q → yv_alike M N O I")) (str "Q ∧ yv_inside r #160 O I → yv_alike M N r (pAdd r #160) ∧ yw_get N r = yw_get M r")
						(list 'e in-I 'Lbiid) '(p "pNat r → pNat (pAdd r #160)" (by lia)) '(l "pNat r → ¬ paLT (pAdd r #160) (pAdd r #8)" (by lia))
						'(n1 "Q ∧ yv_inside r #160 O I → (pNat O ∧ pNat I) ∧ (pNat r ∧ pNat (pAdd r #160))" (by taut n e p))
						'(l1 "Q ∧ yv_inside r #160 O I → ¬ paLT r O" (by taut e)) '(l2 "Q ∧ yv_inside r #160 O I → ¬ paLT I (pAdd r #160)" (by taut e))
						'(g "Q ∧ yv_inside r #160 O I → yv_alike M N r (pAdd r #160)" (yv_alike_in n1 (Lsyl a anl) l1 l2))
						'(l3 "Q ∧ yv_inside r #160 O I → ¬ paLT (pAdd r #160) (pAdd r #8)" (by taut e l)) '(iand g (yj_word_0 (Lsyl anr n1) l3 g)))
					(lemma 'yj_branches_to0 'local
						(list '(Q wff) '(M N O T I Oe C D Out End class) '(bound r set) '(n "Q → (pNat O ∧ pNat T) ∧ pNat I") '(l "Q → ¬ paLT T I") '(a "Q → yv_alike M N O I")
							(list 'u (str "Q ∧ (" of-I ") → ¬ paLT D (yw_get M r)")) '(h "Q → yj_branches M O T Oe C Out End"))
						"Q → yj_branches N O I Oe D Out End"
						(list 'e in-T 'Lbiid) (list 'g in-I 'Lbiid) '(w "((pNat O ∧ pNat T) ∧ (pNat I ∧ pNat r)) ∧ (¬ paLT T I ∧ ¬ paLT I (pAdd r #160)) → ¬ paLT T (pAdd r #160)" (by lia :cert ((0 1) (1 1))))
						(list 't (str "yj_branches M O T Oe C Out End → " branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") 'yj_branches_set)
						(list 'k (str "Q ∧ (" of-I ") → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") '(by taut t h e g w n l))
						'(z "Q ∧ yv_inside r #160 O I → yv_alike M N r (pAdd r #160) ∧ yw_get N r = yw_get M r" (yj_record_160 (by taut n) a))
						(list 'z1 (str "Q ∧ (" of-I ") → yv_alike M N r (pAdd r #160)") '(by taut z)) (list 'z2 (str "Q ∧ (" of-I ") → yw_get N r = yw_get M r") '(by taut z))
						(list 'p "pNat #12" (bkM-nat 12)) '(p1 "pNat r → pNat (pAdd r #160)" (by lia)) (list 'n1 (str "Q ∧ (" of-I ") → (pNat r ∧ pNat #12) ∧ pNat (pAdd r #160)") '(by taut g p p1))
						'(l1 "pNat r → ¬ paLT (pAdd r #160) (pAdd (pAdd r #64) (pMul #12 #8))" (by lia)) (list 'l2 (str "Q ∧ (" of-I ") → ¬ paLT (pAdd r #160) (pAdd (pAdd r #64) (pMul #12 #8))") '(by taut g l1))
						(list 'b (str "Q ∧ (" of-I ") → yj_branch N r #12 Out End") '(yj_branch_same n1 l2 z1 (Lsyl anr k)))
						'(dm "yj_mark (yw_get M r) Oe C ↔ (¬ paLT (yw_get M r) Oe ∧ ¬ paLT C (yw_get M r)) ∧ (pNat (yw_get M r) ∧ yl_div #24 Oe (yw_get M r))" Lbiid)
						'(dn "yj_mark (yw_get M r) Oe D ↔ (¬ paLT (yw_get M r) Oe ∧ ¬ paLT D (yw_get M r)) ∧ (pNat (yw_get M r) ∧ yl_div #24 Oe (yw_get M r))" Lbiid)
						'(c "yw_get N r = yw_get M r → (yj_mark (yw_get N r) Oe D ↔ yj_mark (yw_get M r) Oe D)" (by congr))
						(list 'v (str "Q ∧ (" of-I ") → yj_mark (yw_get N r) Oe D ∧ yj_branch N r #12 Out End") '(by taut b k dm dn c z2 u)) '(!! yj_branches_all r v))
					(lemma 'yj_rising_to0 'local '((Q wff) (M N O T I class) (bound r s set) (n "Q → (pNat O ∧ pNat T) ∧ pNat I") (l "Q → ¬ paLT T I") (a "Q → yv_alike M N O I") (h "Q → yj_rising M O T")) "Q → yj_rising N O I"
						(list 't (str "yj_rising M O T → " pairs " → ¬ paLT (yw_get M s) (yw_get M r)") 'yj_rising_set)
						(list 'e in-T 'Lbiid) (list 'g in-I 'Lbiid) '(w "((pNat O ∧ pNat T) ∧ (pNat I ∧ pNat r)) ∧ (¬ paLT T I ∧ ¬ paLT I (pAdd r #160)) → ¬ paLT T (pAdd r #160)" (by lia :cert ((0 1) (1 1))))
						'(e1 "yv_inside s #160 O T ↔ pNat s ∧ (¬ paLT s O ∧ ¬ paLT T (pAdd s #160))" Lbiid) '(g1 "yv_inside s #160 O I ↔ pNat s ∧ (¬ paLT s O ∧ ¬ paLT I (pAdd s #160))" Lbiid)
						'(w1 "((pNat O ∧ pNat T) ∧ (pNat I ∧ pNat s)) ∧ (¬ paLT T I ∧ ¬ paLT I (pAdd s #160)) → ¬ paLT T (pAdd s #160)" (by lia :cert ((0 1) (1 1))))
						'(z "Q ∧ yv_inside r #160 O I → yv_alike M N r (pAdd r #160) ∧ yw_get N r = yw_get M r" (yj_record_160 (by taut n) a))
						'(z1 "Q ∧ yv_inside s #160 O I → yv_alike M N s (pAdd s #160) ∧ yw_get N s = yw_get M s" (yj_record_160 (by taut n) a))
						'(c "yw_get N r = yw_get M r ∧ yw_get N s = yw_get M s → (paLT (yw_get N s) (yw_get N r) ↔ paLT (yw_get M s) (yw_get M r))" (by congr))
						'(k "Q ∧ ((yv_inside r #160 O I ∧ yl_div #160 O r) ∧ ((yv_inside s #160 O I ∧ yl_div #160 O s) ∧ ¬ paLT s r)) → ¬ paLT (yw_get N s) (yw_get N r)" (by taut t e g w e1 g1 w1 z z1 c n l h))
						'(!! yj_rising_all r s k))
					(lemma 'yj_change_same 'local '((Q wff) (M N A Count R J class) (n "Q → pNat R ∧ pNat J") (l "Q → ¬ paLT J (pAdd R #24)") (a "Q → yv_alike M N R J") (h "Q → yj_change M A Count R")) "Q → yj_change N A Count R"
						'(l0 "(pNat R ∧ pNat J) ∧ ¬ paLT J (pAdd R #24) → ¬ paLT J (pAdd R #8)" (by lia :cert ((0 1)))) '(l1 "(pNat R ∧ pNat J) ∧ ¬ paLT J (pAdd R #24) → ¬ paLT J (pAdd (pAdd R #8) #8)" (by lia :cert ((0 1))))
						'(l2 "(pNat R ∧ pNat J) ∧ ¬ paLT J (pAdd R #24) → ¬ paLT J (pAdd (pAdd R #16) #8)" (by lia :cert ((0 1))))
						'(m0 "Q → ¬ paLT J (pAdd R #8)" (by taut l0 n l)) '(m1 "Q → ¬ paLT J (pAdd (pAdd R #8) #8)" (by taut l1 n l)) '(m2 "Q → ¬ paLT J (pAdd (pAdd R #16) #8)" (by taut l2 n l))
						'(e0 "Q → yw_get N R = yw_get M R" (yj_word_0 n m0 a))
						(list 'e1 "Q → yw_get N (pAdd R #8) = yw_get M (pAdd R #8)" (list 'yj_word (bkM-nat 8) 'n 'm1 'a)) (list 'e2 "Q → yw_get N (pAdd R #16) = yw_get M (pAdd R #16)" (list 'yj_word (bkM-nat 16) 'n 'm2 'a))
						(list 'c (str "yw_get N R = yw_get M R ∧ (yw_get N (pAdd R #8) = yw_get M (pAdd R #8) ∧ yw_get N (pAdd R #16) = yw_get M (pAdd R #16)) → (" (change "N") " ↔ " (change "M") ")") '(by congr))
						(list 'dn (str "yj_change N A Count R ↔ " (change "N")) 'Lbiid) (list 'dm (str "yj_change M A Count R ↔ " (change "M")) 'Lbiid) '(by taut e0 e1 e2 c dn dm h))
					(lemma 'yj_changes_to0 'local '((Q wff) (M N A Count Oe C D class) (bound r set) (n "Q → (pNat Oe ∧ pNat C) ∧ pNat D") (l "Q → ¬ paLT C D") (a "Q → yv_alike M N Oe D") (h "Q → yj_changes M A Count Oe C")) "Q → yj_changes N A Count Oe D"
						(list 't (str "yj_changes M A Count Oe C → " changes " → yj_change M A Count r") 'yj_changes_set)
						'(e "yv_inside r #24 Oe C ↔ pNat r ∧ (¬ paLT r Oe ∧ ¬ paLT C (pAdd r #24))" Lbiid) '(g "yv_inside r #24 Oe D ↔ pNat r ∧ (¬ paLT r Oe ∧ ¬ paLT D (pAdd r #24))" Lbiid)
						'(w "((pNat Oe ∧ pNat C) ∧ (pNat D ∧ pNat r)) ∧ (¬ paLT C D ∧ ¬ paLT D (pAdd r #24)) → ¬ paLT C (pAdd r #24)" (by lia :cert ((0 1) (1 1))))
						'(x "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → yj_change M A Count r" (by taut t e g w n l h)) '(n1 "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → pNat r ∧ pNat D" (by taut g n))
						'(l1 "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → ¬ paLT D (pAdd r #24)" (by taut g))
						'(l2 "pNat D → ¬ paLT D D" (by lia)) '(n2 "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → (pNat Oe ∧ pNat D) ∧ (pNat r ∧ pNat D)" (by taut g n))
						'(l3 "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → ¬ paLT r Oe" (by taut g)) '(l4 "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → ¬ paLT D D" (by taut l2 n))
						'(b "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → yv_alike M N r D" (yv_alike_in n2 (Lsyl a anl) l3 l4))
						'(k "Q ∧ (yv_inside r #24 Oe D ∧ yl_div #24 Oe r) → yj_change N A Count r" (yj_change_same n1 l1 b x)) '(!! yj_changes_all r k)))))

		# --One record more
		(define F
			(add-decls F
				(list
					(lemma 'yj_changes_more0 'local
						'((Q wff) (M A Count Oe C class) (bound r k j set) (n "Q → pNat Oe ∧ pNat C") (d "Q → yl_div #24 Oe C") (v "Q → yj_change M A Count C") (h "Q → yj_changes M A Count Oe C")) "Q → yj_changes M A Count Oe (pAdd C #24)"
						(list 't (str "yj_changes M A Count Oe C → " changes " → yj_change M A Count r") 'yj_changes_set)
						'(s "(pNat Oe ∧ pNat C) ∧ (yl_div #24 Oe C ∧ (yv_inside r #24 Oe (pAdd C #24) ∧ yl_div #24 Oe r)) → yv_inside r #24 Oe C ∨ r = C" (!! yj_last_24 k j))
						'(c "r = C → (yj_change M A Count r ↔ yj_change M A Count C)" (by congr))
						'(z "Q ∧ (yv_inside r #24 Oe (pAdd C #24) ∧ yl_div #24 Oe r) → yj_change M A Count r" (by taut t s c n d v h)) '(!! yj_changes_all r z))
					(lemma 'yj_branches_more0 'local
						'((Q wff) (M O T Oe C Out End class) (bound r k j set) (n "Q → pNat O ∧ pNat T") (d "Q → yl_div #160 O T") (m "Q → yj_mark (yw_get M T) Oe C") (v "Q → yj_branch M T #12 Out End") (h "Q → yj_branches M O T Oe C Out End"))
						"Q → yj_branches M O (pAdd T #160) Oe C Out End"
						(list 't (str "yj_branches M O T Oe C Out End → " branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") 'yj_branches_set)
						'(s "(pNat O ∧ pNat T) ∧ (yl_div #160 O T ∧ (yv_inside r #160 O (pAdd T #160) ∧ yl_div #160 O r)) → yv_inside r #160 O T ∨ r = T" (!! yj_last_160 k j))
						'(c "r = T → (yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End ↔ yj_mark (yw_get M T) Oe C ∧ yj_branch M T #12 Out End)" (by congr))
						'(z "Q ∧ (yv_inside r #160 O (pAdd T #160) ∧ yl_div #160 O r) → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End" (by taut t s c n d m v h)) '(!! yj_branches_all r z))
					# where the mark of the new one is C, no other is above it
					(lemma 'yj_rising_more0 'local
						'((Q wff) (M O T Oe C Out End class) (bound r s k j set) (n "Q → (pNat O ∧ pNat T) ∧ pNat C") (d "Q → yl_div #160 O T") (m "Q → yw_get M T = C") (b "Q → yj_branches M O T Oe C Out End") (h "Q → yj_rising M O T"))
						"Q → yj_rising M O (pAdd T #160)"
						(list 't (str "yj_rising M O T → " pairs " → ¬ paLT (yw_get M s) (yw_get M r)") 'yj_rising_set)
						(list 'u (str "yj_branches M O T Oe C Out End → " branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") 'yj_branches_set)
						'(x "yj_mark (yw_get M r) Oe C ↔ (¬ paLT (yw_get M r) Oe ∧ ¬ paLT C (yw_get M r)) ∧ (pNat (yw_get M r) ∧ yl_div #24 Oe (yw_get M r))" Lbiid)
						'(s1 "(pNat O ∧ pNat T) ∧ (yl_div #160 O T ∧ (yv_inside r #160 O (pAdd T #160) ∧ yl_div #160 O r)) → yv_inside r #160 O T ∨ r = T" (!! yj_last_160 k j))
						'(s2 "(pNat O ∧ pNat T) ∧ (yl_div #160 O T ∧ (yv_inside s #160 O (pAdd T #160) ∧ yl_div #160 O s)) → yv_inside s #160 O T ∨ s = T" (!! yj_last_160 k j))
						'(e "yv_inside s #160 O T ↔ pNat s ∧ (¬ paLT s O ∧ ¬ paLT T (pAdd s #160))" Lbiid) '(w "(pNat s ∧ pNat T) ∧ ¬ paLT T (pAdd s #160) → paLT s T" (by lia :cert ((0 1)))) '(c0 "r = T → (paLT s r ↔ paLT s T)" (by congr))
						'(c4 "s = T → (paLT (yw_get M s) (yw_get M r) ↔ paLT (yw_get M T) (yw_get M r))" (by congr)) '(c1 "yw_get M T = C → (paLT (yw_get M T) (yw_get M r) ↔ paLT C (yw_get M r))" (by congr)) '(c2 "r = T ∧ s = T → (paLT (yw_get M s) (yw_get M r) ↔ paLT (yw_get M T) (yw_get M T))" (by congr))
						'(c3 "yw_get M T = C → (paLT (yw_get M T) (yw_get M T) ↔ paLT C C)" (by congr)) '(z "pNat C → ¬ paLT C C" (by lia))
						'(v "Q ∧ ((yv_inside r #160 O (pAdd T #160) ∧ yl_div #160 O r) ∧ ((yv_inside s #160 O (pAdd T #160) ∧ yl_div #160 O s) ∧ ¬ paLT s r)) → ¬ paLT (yw_get M s) (yw_get M r)" (by taut t u x s1 s2 e w c0 c4 c1 c2 c3 z n d m b h))
						'(!! yj_rising_all r s v)))))

		# --1 record of the tables
		(define F
			(add-decls F
				(list
					(lemma 'yj_branches_at0 'local '((Q wff) (M O T Oe C Out End R class) (bound r set) (i "Q → yv_inside R #160 O T") (d "Q → yl_div #160 O R") (h "Q → yj_branches M O T Oe C Out End"))
						"Q → yj_mark (yw_get M R) Oe C ∧ yj_branch M R #12 Out End"
						'(e "yv_inside R #160 O T ↔ pNat R ∧ (¬ paLT R O ∧ ¬ paLT T (pAdd R #160))" Lbiid) '(n "Q → pNat R" (by taut e i))
						(list 't (str "yj_branches M O T Oe C Out End → " branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") 'yj_branches_set)
						(list 'c1 (str "r = R → (" branches " ↔ yv_inside R #160 O T ∧ yl_div #160 O R)") '(by congr))
						'(c2 "r = R → (yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End ↔ yj_mark (yw_get M R) Oe C ∧ yj_branch M R #12 Out End)" (by congr))
						'(k "Q ∧ (finiteNat r ∧ r = R) → yj_mark (yw_get M R) Oe C ∧ yj_branch M R #12 Out End" (by taut t c1 c2 i d h)) '(!! opsUseNat r n k))
					(lemma 'yj_branches_at 'pub '((Q wff) (M O T Oe C Out End R class) (i "Q → yv_inside R #160 O T") (d "Q → yl_div #160 O R") (h "Q → yj_branches M O T Oe C Out End"))
						"Q → yj_mark (yw_get M R) Oe C ∧ yj_branch M R #12 Out End" '(!! yj_branches_at0 r i d h))
					(lemma 'yj_changes_at0 'local '((Q wff) (M A Count Oe C R class) (bound r set) (i "Q → yv_inside R #24 Oe C") (d "Q → yl_div #24 Oe R") (h "Q → yj_changes M A Count Oe C")) "Q → yj_change M A Count R"
						'(e "yv_inside R #24 Oe C ↔ pNat R ∧ (¬ paLT R Oe ∧ ¬ paLT C (pAdd R #24))" Lbiid) '(n "Q → pNat R" (by taut e i))
						(list 't (str "yj_changes M A Count Oe C → " changes " → yj_change M A Count r") 'yj_changes_set)
						(list 'c1 (str "r = R → (" changes " ↔ yv_inside R #24 Oe C ∧ yl_div #24 Oe R)") '(by congr)) '(c2 "r = R → (yj_change M A Count r ↔ yj_change M A Count R)" (by congr))
						'(k "Q ∧ (finiteNat r ∧ r = R) → yj_change M A Count R" (by taut t c1 c2 i d h)) '(!! opsUseNat r n k))
					(lemma 'yj_changes_at 'pub '((Q wff) (M A Count Oe C R class) (i "Q → yv_inside R #24 Oe C") (d "Q → yl_div #24 Oe R") (h "Q → yj_changes M A Count Oe C")) "Q → yj_change M A Count R" '(!! yj_changes_at0 r i d h))
					# the marks of those in front of the record S are at most that of S
					(lemma 'yj_rising_at0 'local '((Q wff) (M O T S class) (r set) (bound s set) (n "Q → pNat O ∧ pNat T") (i "Q → yv_inside S #160 O T") (d "Q → yl_div #160 O S") (h "Q → yj_rising M O T"))
						"Q ∧ (yv_inside r #160 O S ∧ yl_div #160 O r) → ¬ paLT (yw_get M S) (yw_get M r)"
						(list 't (str "yj_rising M O T → " pairs " → ¬ paLT (yw_get M s) (yw_get M r)") 'yj_rising_set) '(e "yv_inside S #160 O T ↔ pNat S ∧ (¬ paLT S O ∧ ¬ paLT T (pAdd S #160))" Lbiid)
						(list 'e1 in-T 'Lbiid) '(e2 "yv_inside r #160 O S ↔ pNat r ∧ (¬ paLT r O ∧ ¬ paLT S (pAdd r #160))" Lbiid)
						'(w "((pNat O ∧ pNat T) ∧ (pNat S ∧ pNat r)) ∧ (¬ paLT T (pAdd S #160) ∧ ¬ paLT S (pAdd r #160)) → ¬ paLT T (pAdd r #160)" (by lia :cert ((0 1) (1 1))))
						'(w1 "((pNat O ∧ pNat T) ∧ (pNat S ∧ pNat r)) ∧ (¬ paLT T (pAdd S #160) ∧ ¬ paLT S (pAdd r #160)) → ¬ paLT S r" (by lia :cert ((1 1))))
						'(c1 "s = S → (yv_inside s #160 O T ∧ yl_div #160 O s ↔ yv_inside S #160 O T ∧ yl_div #160 O S)" (by congr)) '(c2 "s = S → (paLT s r ↔ paLT S r)" (by congr))
						'(c3 "s = S → (paLT (yw_get M s) (yw_get M r) ↔ paLT (yw_get M S) (yw_get M r))" (by congr)) '(g "Q ∧ (yv_inside r #160 O S ∧ yl_div #160 O r) → pNat S" (by taut e i))
						'(k "(Q ∧ (yv_inside r #160 O S ∧ yl_div #160 O r)) ∧ (finiteNat s ∧ s = S) → ¬ paLT (yw_get M S) (yw_get M r)" (by taut t e e1 e2 w w1 c1 c2 c3 n i d h)) '(!! opsUseNat s g k)))))

		# --Both tables
		(define all-n "Q → ((pNat O ∧ pNat T) ∧ pNat I) ∧ ((pNat Oe ∧ pNat C) ∧ pNat D)")
		(define F
			(add-decls F
				(list
					(lemma 'yj_log_to0 'local
						(list '(Q wff) '(M N A Count O T I Oe C D Out End class) '(bound r set) (list 'n all-n) '(l "Q → ¬ paLT T I") '(m "Q → ¬ paLT C D") '(a "Q → yv_alike M N O I") '(b "Q → yv_alike M N Oe D")
							(list 'u (str "Q ∧ (" of-I ") → ¬ paLT D (yw_get M r)")) '(h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log N A Count O I Oe D Out End"
						'(e "yj_log M A Count O T Oe C Out End ↔ yj_branches M O T Oe C Out End ∧ (yj_rising M O T ∧ yj_changes M A Count Oe C)" Lbiid)
						'(h1 "Q → yj_branches M O T Oe C Out End" (by taut e h)) '(h2 "Q → yj_rising M O T" (by taut e h)) '(h3 "Q → yj_changes M A Count Oe C" (by taut e h))
						'(iand (!! yj_branches_to0 r (Lsyl anl n) l a u h1) (iand (!! yj_rising_to0 r s (Lsyl anl n) l a h2) (!! yj_changes_to0 r (Lsyl anr n) m b h3))))
					# the same in another memory
					(lemma 'yj_log_same0 'local
						'((Q wff) (M N A Count O T Oe C Out End class) (bound r set) (n "Q → (pNat O ∧ pNat T) ∧ (pNat Oe ∧ pNat C)") (a "Q → yv_alike M N O T") (b "Q → yv_alike M N Oe C") (h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log N A Count O T Oe C Out End"
						'(e "yj_log M A Count O T Oe C Out End ↔ yj_branches M O T Oe C Out End ∧ (yj_rising M O T ∧ yj_changes M A Count Oe C)" Lbiid)
						(list 't (str "yj_branches M O T Oe C Out End → " branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") 'yj_branches_set)
						'(x "yj_mark (yw_get M r) Oe C ↔ (¬ paLT (yw_get M r) Oe ∧ ¬ paLT C (yw_get M r)) ∧ (pNat (yw_get M r) ∧ yl_div #24 Oe (yw_get M r))" Lbiid)
						(list 'u (str "Q ∧ (" branches ") → ¬ paLT C (yw_get M r)") '(by taut e t x h)) '(l "pNat T → ¬ paLT T T" (by lia)) '(l1 "Q → ¬ paLT T T" (by taut l n)) '(m "pNat C → ¬ paLT C C" (by lia)) '(m1 "Q → ¬ paLT C C" (by taut m n))
						'(n1 "Q → ((pNat O ∧ pNat T) ∧ pNat T) ∧ ((pNat Oe ∧ pNat C) ∧ pNat C)" (by taut n)) '(!! yj_log_to0 r n1 l1 m1 a b u h))
					(lemma 'yj_log_same 'pub '((Q wff) (M N A Count O T Oe C Out End class) (n "Q → (pNat O ∧ pNat T) ∧ (pNat Oe ∧ pNat C)") (a "Q → yv_alike M N O T") (b "Q → yv_alike M N Oe C") (h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log N A Count O T Oe C Out End" '(!! yj_log_same0 r n a b h))
					# those in front of the branch S, and the changes in front of its mark
					(lemma 'yj_log_cut0 'local
						'((Q wff) (M A Count O T S Oe C Out End class) (bound r set) (n "Q → ((pNat O ∧ pNat T) ∧ pNat S) ∧ ((pNat Oe ∧ pNat C) ∧ pNat (yw_get M S))") (i "Q → yv_inside S #160 O T") (d "Q → yl_div #160 O S")
							(h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log M A Count O S Oe (yw_get M S) Out End"
						'(e "yj_log M A Count O T Oe C Out End ↔ yj_branches M O T Oe C Out End ∧ (yj_rising M O T ∧ yj_changes M A Count Oe C)" Lbiid)
						'(h1 "Q → yj_branches M O T Oe C Out End" (by taut e h)) '(h2 "Q → yj_rising M O T" (by taut e h)) '(k "Q → yj_mark (yw_get M S) Oe C ∧ yj_branch M S #12 Out End" (yj_branches_at i d h1))
						'(x "yj_mark (yw_get M S) Oe C ↔ (¬ paLT (yw_get M S) Oe ∧ ¬ paLT C (yw_get M S)) ∧ (pNat (yw_get M S) ∧ yl_div #24 Oe (yw_get M S))" Lbiid) '(m "Q → ¬ paLT C (yw_get M S)" (by taut k x))
						'(g "yv_inside S #160 O T ↔ pNat S ∧ (¬ paLT S O ∧ ¬ paLT T (pAdd S #160))" Lbiid) '(w "(pNat S ∧ pNat T) ∧ ¬ paLT T (pAdd S #160) → ¬ paLT T S" (by lia :cert ((0 1)))) '(l "Q → ¬ paLT T S" (by taut g w n i))
						'(n1 "Q → pNat O ∧ pNat T" (by taut n)) '(u "Q ∧ (yv_inside r #160 O S ∧ yl_div #160 O r) → ¬ paLT (yw_get M S) (yw_get M r)" (!! yj_rising_at0 s n1 i d h2)) '(!! yj_log_to0 r n l m yv_alike_self yv_alike_self u h))
					(lemma 'yj_log_cut 'pub
						'((Q wff) (M A Count O T S Oe C Out End class) (n "Q → ((pNat O ∧ pNat T) ∧ pNat S) ∧ ((pNat Oe ∧ pNat C) ∧ pNat (yw_get M S))") (i "Q → yv_inside S #160 O T") (d "Q → yl_div #160 O S")
							(h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log M A Count O S Oe (yw_get M S) Out End" '(!! yj_log_cut0 r n i d h))
					# 1 branch more, with the mark C
					(lemma 'yj_log_branch 'pub
						'((Q wff) (M A Count O T Oe C Out End class) (n "Q → (pNat O ∧ pNat T) ∧ (pNat Oe ∧ pNat C)") (d "Q → yl_div #160 O T") (g "Q → ¬ paLT C Oe") (f "Q → yl_div #24 Oe C") (m "Q → yw_get M T = C")
							(v "Q → yj_branch M T #12 Out End") (h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log M A Count O (pAdd T #160) Oe C Out End"
						'(e "yj_log M A Count O T Oe C Out End ↔ yj_branches M O T Oe C Out End ∧ (yj_rising M O T ∧ yj_changes M A Count Oe C)" Lbiid)
						'(h1 "Q → yj_branches M O T Oe C Out End" (by taut e h)) '(h2 "Q → yj_rising M O T" (by taut e h)) '(h3 "Q → yj_changes M A Count Oe C" (by taut e h))
						'(x "yj_mark C Oe C ↔ (¬ paLT C Oe ∧ ¬ paLT C C) ∧ (pNat C ∧ yl_div #24 Oe C)" Lbiid) '(z "pNat C → ¬ paLT C C" (by lia)) '(c "yw_get M T = C → (yj_mark (yw_get M T) Oe C ↔ yj_mark C Oe C)" (by congr))
						'(k "Q → yj_mark (yw_get M T) Oe C" (by taut x z c n g f m)) '(n1 "Q → (pNat O ∧ pNat T) ∧ pNat C" (by taut n))
						'(iand (!! yj_branches_more0 r i j (Lsyl anl n) d k v h1) (iand (!! yj_rising_more0 r s i j n1 d m h1 h2) h3)))
					# 1 change more, in another memory
					(lemma 'yj_log_change0 'local
						'((Q wff) (M N A Count O T Oe C Out End class) (bound r set) (n "Q → (pNat O ∧ pNat T) ∧ (pNat Oe ∧ pNat C)")
							(d "Q → yl_div #24 Oe C") (a "Q → yv_alike M N O T") (b "Q → yv_alike M N Oe C") (v "Q → yj_change N A Count C") (h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log N A Count O T Oe (pAdd C #24) Out End"
						'(e "yj_log M A Count O T Oe C Out End ↔ yj_branches M O T Oe C Out End ∧ (yj_rising M O T ∧ yj_changes M A Count Oe C)" Lbiid)
						'(h1 "Q → yj_branches M O T Oe C Out End" (by taut e h)) '(h2 "Q → yj_rising M O T" (by taut e h)) '(h3 "Q → yj_changes M A Count Oe C" (by taut e h))
						(list 't (str "yj_branches M O T Oe C Out End → " branches " → yj_mark (yw_get M r) Oe C ∧ yj_branch M r #12 Out End") 'yj_branches_set)
						'(x "yj_mark (yw_get M r) Oe C ↔ (¬ paLT (yw_get M r) Oe ∧ ¬ paLT C (yw_get M r)) ∧ (pNat (yw_get M r) ∧ yl_div #24 Oe (yw_get M r))" Lbiid)
						'(w "(pNat C ∧ pNat (yw_get M r)) ∧ ¬ paLT C (yw_get M r) → ¬ paLT (pAdd C #24) (yw_get M r)" (by lia :cert ((0 1))))
						(list 'u (str "Q ∧ (" branches ") → ¬ paLT (pAdd C #24) (yw_get M r)") '(by taut t x w n h1)) '(l "pNat T → ¬ paLT T T" (by lia)) '(l1 "Q → ¬ paLT T T" (by taut l n)) '(m "pNat C → ¬ paLT C C" (by lia)) '(m1 "Q → ¬ paLT C C" (by taut m n))
						'(n1 "Q → (pNat O ∧ pNat T) ∧ pNat T" (by taut n)) '(n2 "Q → (pNat Oe ∧ pNat C) ∧ pNat C" (by taut n))
						'(iand (!! yj_branches_to0 r n1 l1 a u h1) (iand (!! yj_rising_to0 r s n1 l1 a h2) (!! yj_changes_more0 r i j (Lsyl anr n) d v (!! yj_changes_to0 r n2 m1 b h3)))))
					(lemma 'yj_log_change 'pub
						'((Q wff) (M N A Count O T Oe C Out End class) (n "Q → (pNat O ∧ pNat T) ∧ (pNat Oe ∧ pNat C)") (d "Q → yl_div #24 Oe C") (a "Q → yv_alike M N O T") (b "Q → yv_alike M N Oe C")
							(v "Q → yj_change N A Count C") (h "Q → yj_log M A Count O T Oe C Out End"))
						"Q → yj_log N A Count O T Oe (pAdd C #24) Out End" '(!! yj_log_change0 r n d a b v h)))))
		(define mm0 (decls-text F '("kept.mm0") "Written by `../tests/safe.sh`: the open branches and the changes as tables of records"))
))
