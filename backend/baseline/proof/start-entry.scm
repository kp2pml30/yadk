# What `compile` is started with: an input of rank 0 whose output is an ELF, and an arena of zeros that is large enough. From these `ys_state` and `yv_at_compile`, where the run is made of the 4 arguments
(define-library (backend baseline proof start-entry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-suc)
		(only (model yair raw area) pow2-num)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof regs-calls) not-below word-bits)
		(only (backend baseline proof formulas) start-parts facts-wffs run-names arena-size kind-body all-of add-decls decls-text)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(prefix (only (model wasm core pair) F) model/wasm/core/pair:)
		(prefix (only (backend baseline proof start-state) F) backend/baseline/proof/start-state:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-entry"))
		(import-unit F model/wasm/core/pair:F)
		(import-unit F backend/baseline/proof/start-state:F)
		(define str string-append)
		(define text term->text)
		(define u64 (num 64))
		(define (spelled t) (str "(" (text t) ")")) # as an argument
		(define (n x) (spelled (num x)))

		# --The run
		(define shift (num 6))
		(define records (list 'yw_lshr u64 shift 'N)) # the input has at most so many
		(define (behind-arena c k) (list 'pAdd (list 'pAdd 'A (num (+ arena-size c))) (list 'pMul 'R (num k))))
		(define need-octets (+ arena-size 21261))
		(define need-records 6672)
		(define run
			(list (cons 'A 'A) (cons 'In 'In) (cons 'Stop '(pAdd In N)) (cons 'Blocks (list 'pAdd 'A (num arena-size))) (cons 'Count 'Count) (cons 'Opens (behind-arena 48 16))
				(cons 'Opens_end (behind-arena 880 528)) (cons 'Out (behind-arena 5792 4624)) (cons 'End '(pAdd A Room)) (cons 'Source 'M)))
		(define (replaced t ps) (cond ((symbol? t) (let ((p (assq t ps))) (if p (cdr p) t))) ((pair? t) (cons (car t) (map (λ (x) (replaced x ps)) (cdr t)))) (else t)))
		(define header-blocks (list 'yw_get 'M (list 'pAdd 'In (num 8))))
		(define counted (list 'yw_ltu u64 (list 'yw_sub u64 'W (num 1)) 'R)) # whether the header may have that number of blocks
		(define (def-as name parameters kind body) (list 'def name 'pub (def-text name (list (append parameters '(class))) kind body) #false))
		(define zeros-body (str "∀ r (yv_inside r u8 A (pAdd A " (n arena-size) ") → yw_get M r = mz)"))
		(define F
			(add-decls F
				(list
					(list 'def 'ys_zeros 'pub (def-text 'ys_zeros '((M A class) (dummy r set)) 'wff zeros-body) #false)
					(def-as 'ys_need '(N) 'class (str "pAdd (pMul " (spelled records) " "(n need-records) ") " (n need-octets)))
					(def-as 'ys_records '(N) 'class (text records))
					(def-as 'ys_count '(M In N) 'class
						(str "ws_if (paLT (yw_sub u40 " (spelled header-blocks) " u1) " (spelled records) ") " (spelled header-blocks) " u1"))
					(def-as 'ys_opens '(A N) 'class (text (replaced (cdr (assq 'Opens run)) (list (cons 'R records)))))
					(def-as 'ys_opens_end '(A N) 'class (text (replaced (cdr (assq 'Opens_end run)) (list (cons 'R records)))))
					(def-as 'ys_out '(A N) 'class (text (replaced (cdr (assq 'Out run)) (list (cons 'R records)))))
					# the arguments of `compile`: A, In, N and Room
					(def-as 'ys_given '(M A In N Room) 'wff
						(str "((yi_memory M ∧ (ya_area M A Room ∧ ya_area M In N)) ∧ (yv_beside A (pAdd A Room) In (pAdd In N) ∧ ys_zeros M A)) ∧ "
							"((¬ paLT u800000000000 (pAdd A Room) ∧ ¬ paLT u800000000000 (pAdd In N)) ∧ "
							"(((¬ paLT N u40 ∧ ¬ paLT u100000000 N) ∧ ¬ paLT Room (ys_need N)) ∧ (yw_get M (pAdd In u10) = mz ∧ yw_get M (pAdd In (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = mz)))")))))

		# --Terms without `yl_m`
		(theorem F ys_m_is ((Q wff) (K X B R S class) (n #"Q → pNat B") (e #"Q → X = B") (r #"Q → R = S")) #"Q → yl_m K X R = pAdd (pMul K B) S"
			(proof
				(p #"pNat B → yl_n B = B" (!! yl_n_is t))
				(c #"X = B → yl_n X = yl_n B" (by congr))
				(q #"Q → yl_n X = B" (mEqTrd (Lsyl c e) (Lsyl p n)))
				(d #"yl_n X = B ∧ R = S → pAdd (pMul K (yl_n X)) R = pAdd (pMul K B) S" (by congr))
				(Lsyl d (iand q r))))
		(theorem F ys_m1_is ((Q wff) (X B R S class) (n #"Q → pNat B") (m #"Q → pNat S") (e #"Q → X = B") (r #"Q → R = S")) #"Q → yl_m u1 X R = pAdd B S"
			(proof
				(a #"Q → yl_m u1 X R = pAdd (pMul u1 B) S" (ys_m_is n e r))
				(l #"pNat B ∧ pNat S → pAdd (pMul u1 B) S = pAdd B S" (by lia))
				(mEqTrd a (Lsyl l (iand n m)))))
		(theorem F ys_m0_is ((Q wff) (X B class) (n #"Q → pNat B") (e #"Q → X = B")) #"Q → yl_m u1 X mz = B"
			(proof
				(a #"Q → yl_m u1 X mz = pAdd (pMul u1 B) mz" (ys_m_is n e (La1i mEqId)))
				(l #"pNat B → pAdd (pMul u1 B) mz = B" (by lia))
				(mEqTrd a (Lsyl l n))))
		(theorem F ys_nat_add ((Q wff) (X Y class) (a #"Q → pNat X") (b #"Q → pNat Y")) #"Q → pNat (pAdd X Y)" (proof (l #"pNat X ∧ pNat Y → pNat (pAdd X Y)" (by lia)) (Lsyl l (iand a b))))
		(theorem F ys_nat_times ((Q wff) (X Y class) (a #"Q → pNat X") (b #"Q → pNat Y")) #"Q → pNat (pMul X Y)" (proof (l #"pNat X ∧ pNat Y → pNat (pMul X Y)" yx_mul) (Lsyl l (iand a b))))
		(theorem F ys_nat_ltu ((Q wff) (W X Y class)) #"Q → pNat (yw_ltu W X Y)" (proof (b #"Q → yb_bits u1 (yw_ltu W X Y)" yx_ltu_bits) (yl_word_nat b)))
		(theorem F ys_le_is ((Q wff) (X Y B C class) (x #"Q → X = B") (y #"Q → Y = C") (n #"Q → pNat B") (m #"Q → pNat C") (h #"Q → ¬ paLT C B")) #"Q → yl_le X Y"
			(proof (c #"X = B ∧ Y = C → (yl_le X Y ↔ yl_le B C)" (by congr)) (d #"yl_le B C ↔ (pNat B ∧ pNat C) ∧ ¬ paLT C B" Lbiid) (by taut x y n m h c d)))

		# --What holds in the arena and the input
		(theorem F ys_small ((Q wff) (X class) (n #"Q → pNat X") (h #"Q → ¬ paLT u800000000000 X")) #"Q → yb_bits u40 X"
			`(:steps
				(l #"pNat X ∧ ¬ paLT u800000000000 X → paLT X u10000000000000000" (by lia :cert ((0 1))))
				(p "paLT X (pow2 u40) ↔ paLT X u10000000000000000" (ordLtCongR ,(pow2-num 64)))
				(w "(pNat u40 ∧ paLT mz u40) ∧ ¬ paLT u40 u40" (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))))
				(t "Q → paLT X (pow2 u40)" (by taut l p n h))
				(iand (La1i w) (iand n t))))
		(theorem F ys_piece_of ((bound k j set) (Q wff) (M X N Y class) (h #"Q → ya_area M X N") (n #"Q → pNat N") (e #"Q → pAdd X N = Y")) #"Q → yv_piece M X Y"
			(proof
				(c #"k = N → (ya_area M X k ∧ pAdd X k = Y ↔ ya_area M X N ∧ pAdd X N = Y)" (by congr))
				(t #"Q ∧ (finiteNat k ∧ k = N) → ya_area M X k ∧ pAdd X k = Y" (by taut h e c))
				(t1 #"Q ∧ (finiteNat k ∧ k = N) → ∃ j (ya_area M X j ∧ pAdd X j = Y)" (by exi t k))
				(t2 #"Q → ∃ j (ya_area M X j ∧ pAdd X j = Y)" (!! opsUseNat k n t1))
				t2))
		(theorem F ys_piece_at ((bound k j x set) (Q wff) (M P K X Y class) (h #"Q → ya_area M P K") (k0 #"Q → pNat K") (a #"Q → pNat X") (b #"Q → pNat Y") (l #"Q → ¬ paLT X P") (m #"Q → ¬ paLT Y X") (u #"Q → ¬ paLT (pAdd P K) Y"))
			#"Q → yv_piece M X Y"
			(proof
				(e #"Q → yv_piece M P (pAdd P K)" (!! ys_piece_of k j h k0 (La1i mEqId)))
				(w #"(pNat Y ∧ pNat X) ∧ ¬ paLT Y X → ∃ k (finiteNat k ∧ pAdd X k = Y)" (!! ya_behind k))
				(f #"finiteNat k → pNat k" indNatCv)
				(c #"pAdd X k = Y → (¬ paLT (pAdd P K) (pAdd X k) ↔ ¬ paLT (pAdd P K) Y)" (by congr))
				(u1 #"Q ∧ (finiteNat k ∧ pAdd X k = Y) → ¬ paLT (pAdd P K) (pAdd X k)" (by taut c u))
				(g #"Q ∧ (finiteNat k ∧ pAdd X k = Y) → ya_area M X k" (yv_piece_by (Lsyl f (Lsyl anl anr)) (Lsyl e anl) (Lsyl a anl) (Lsyl l anl) u1))
				(g1 #"Q ∧ (finiteNat k ∧ pAdd X k = Y) → yv_piece M X Y" (!! ys_piece_of x j g (Lsyl f (Lsyl anl anr)) (Lsyl anr anr)))
				(g2 #"Q → (∃ k (finiteNat k ∧ pAdd X k = Y)) → yv_piece M X Y" (!! opsElim k (exp g1)))
				(by taut g2 w a b m)))
		(theorem F ys_get_as ((Q wff) (M X Y V class) (e #"Q → X = Y") (h #"Q → yw_get M Y = V")) #"Q → yw_get M X = V" (proof (mEqTrd (yx_get_at e) h)))
		(define (piece-of-arena r) (str "yv_inside " r " u8 A (pAdd A " (n arena-size) ")"))
		(define F
			(add-decls F
				(list
					(named 'ys_zeros_set 'local '((M A class) (r set)) (str "ys_zeros M A → " (piece-of-arena "r") " → yw_get M r = mz") '(:steps (by inst (ys_zeros M A) r)))
					(named 'ys_zero_at0 'local
						(list '(Q wff) '(M A R class) '(bound r set) '(z "Q → ys_zeros M A") '(m "Q → pNat R") '(l "Q → ¬ paLT R A") (list 'u (str "Q → ¬ paLT (pAdd A " (n arena-size) ") (pAdd R u8)")))
						"Q → yw_get M R = mz"
						(list ':steps
							(list 'i (str "Q → " (piece-of-arena "R")) '(yv_inside_is m l u))
							(list 'a (str "ys_zeros M A → " (piece-of-arena "r") " → yw_get M r = mz") 'ys_zeros_set)
							(list 'c1 (str "r = R → (" (piece-of-arena "r") " ↔ " (piece-of-arena "R") ")") '(by congr))
							'(c2 "r = R → (yw_get M r = mz ↔ yw_get M R = mz)" (by congr))
							'(k "Q ∧ (finiteNat r ∧ r = R) → yw_get M R = mz" (by taut a z i c1 c2))
							'(!! opsUseNat r m k)))
					(named 'ys_zero_at 'pub
						(list '(Q wff) '(M A R class) '(z "Q → ys_zeros M A") '(m "Q → pNat R") '(l "Q → ¬ paLT R A") (list 'u (str "Q → ¬ paLT (pAdd A " (n arena-size) ") (pAdd R u8)")))
						"Q → yw_get M R = mz" '(:steps (!! ys_zero_at0 r z m l u)))
					# a table that is a part of the arena
					(named 'ys_table_none0 'local
						(list '(Q wff) '(M A P J B class) '(bound r set) '(z "Q → ys_zeros M A") '(a "Q → pNat A") '(p "Q → pNat P") '(j "Q → pNat J") '(l "Q → ¬ paLT P A") (list 'u (str "Q → ¬ paLT (pAdd A " (n arena-size) ") J"))
							'(b "pNat B"))
						"Q → yv_table M P J B"
						(list ':steps
							'(i "yv_inside r u8 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u8))" Lbiid)
							(list 's (str "(((pNat A ∧ pNat P) ∧ (pNat J ∧ pNat r)) ∧ (¬ paLT P A ∧ ¬ paLT r P)) ∧ (¬ paLT (pAdd A " (n arena-size) ") J ∧ ¬ paLT J (pAdd r u8)) → ¬ paLT r A ∧ ¬ paLT (pAdd A " (n arena-size) ") (pAdd r u8)")
								'(by lia :cert (((0 1) (1 1)) ((3 1) (2 1)))))
							(list 'g "Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → pNat r" '(by taut i))
							(list 'g1 "Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT r A" '(by taut i s a p j l u))
							(list 'g2 (str "Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT (pAdd A " (n arena-size) ") (pAdd r u8)") '(by taut i s a p j l u))
							'(e "Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → yw_get M r = mz" (ys_zero_at (Lsyl z anl) g g1 g2))
							'(c "yw_get M r = mz → (paLT B (yw_get M r) ↔ paLT B mz)" (by congr))
							'(o "pNat B → ¬ paLT B mz" (by lia))
							'(k1 "Q ∧ (yv_inside r u8 P J ∧ yl_div u8 P r) → ¬ paLT B (yw_get M r)" (by taut e c o b))
							'(!! yv_table_all r k1)))
					(named 'ys_table_none 'pub
						(list '(Q wff) '(M A P J B class) '(z "Q → ys_zeros M A") '(a "Q → pNat A") '(p "Q → pNat P") '(j "Q → pNat J") '(l "Q → ¬ paLT P A") (list 'u (str "Q → ¬ paLT (pAdd A " (n arena-size) ") J"))
							'(b "pNat B"))
						"Q → yv_table M P J B" '(:steps (!! ys_table_none0 r z a p j l u b)))
					(named 'ys_low_none 'local '((K class)) "K = mz → yw_trunc u40 u8 K = mz"
						(list ':steps
							(list 'b "yb_bits u8 mz" (list 'iani (list 'iani (list 'iani (bkM-nat 8) (bkM-lt 0 8)) (not-below 64 8)) (list 'iani (bkM-nat 0) (list 'mpbir (list 'ordLtCongR (pow2-num 8)) (bkM-lt 0 256)))))
							(list 'e "K = mz → yw_trunc u40 u8 mz = mz" (list 'yx_trunc_none 'b (not-below 64 8) (pow2-num 8) (list 'La1i (word-bits 0)) (list 'La1i (bkM-lt 0 256))))
							'(c "K = mz → yw_trunc u40 u8 K = yw_trunc u40 u8 mz" (by congr))
							'(mEqTrd c e)))
					(named 'ys_kind_none 'local '((K V Count class)) "K = mz → yv_kind K V Count"
						(list ':steps
							'(t "K = mz → yw_trunc u40 u8 K = mz" ys_low_none)
							'(c0 "yw_trunc u40 u8 K = mz → (pNat (yw_trunc u40 u8 K) ↔ pNat mz)" (by congr)) '(p0 "pNat mz" pZeroNat)
							'(c1 "yw_trunc u40 u8 K = mz → (paLT (yw_trunc u40 u8 K) u1 ↔ paLT mz u1)" (by congr)) (list 'p1 "paLT mz u1" (bkM-lt 0 1))
							'(c2 "yw_trunc u40 u8 K = mz → (paLT u2 (yw_trunc u40 u8 K) ↔ paLT u2 mz)" (by congr)) (list 'p2 "¬ paLT u2 mz" (not-below 2 0))
							'(n0 "K = mz → pNat (yw_trunc u40 u8 K)" (by taut t c0 p0)) '(n1 "K = mz → paLT (yw_trunc u40 u8 K) u1" (by taut t c1 p1)) '(n2 "K = mz → ¬ paLT u2 (yw_trunc u40 u8 K)" (by taut t c2 p2))
							'(f1 "K = mz → yw_eq u40 (yw_trunc u40 u8 K) u1 = mz" (yx_eq_no (yl_ne_lt n0 n1)))
							'(f2 "K = mz → yw_ltu u40 u2 (yw_trunc u40 u8 K) = mz" (yx_ltu_no n2))
							(list 'k (str "K = mz → " (text (kind-body 'K 'V))) '(by taut f1 f2))
							'k))
					(named 'ys_places_none0 'local
						(list '(Q wff) '(M A P J C class) '(bound r set) '(z "Q → ys_zeros M A") '(a "Q → pNat A") '(p "Q → pNat P") '(j "Q → pNat J") '(l "Q → ¬ paLT P A") (list 'u (str "Q → ¬ paLT (pAdd A " (n arena-size) ") J")))
						"Q → yv_places M P J C"
						(list ':steps
							'(i "yv_inside r u10 P J ↔ pNat r ∧ (¬ paLT r P ∧ ¬ paLT J (pAdd r u10))" Lbiid)
							(list 's (str "(((pNat A ∧ pNat P) ∧ (pNat J ∧ pNat r)) ∧ (¬ paLT P A ∧ ¬ paLT r P)) ∧ (¬ paLT (pAdd A " (n arena-size) ") J ∧ ¬ paLT J (pAdd r u10)) → ¬ paLT r A ∧ ¬ paLT (pAdd A " (n arena-size) ") (pAdd r u8)")
								'(by lia :cert (((0 1) (1 1)) ((3 1) (2 1)))))
							'(g "Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → pNat r" (by taut i))
							'(g1 "Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → ¬ paLT r A" (by taut i s a p j l u))
							(list 'g2 (str "Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → ¬ paLT (pAdd A " (n arena-size) ") (pAdd r u8)") '(by taut i s a p j l u))
							'(e "Q ∧ (yv_inside r u10 P J ∧ yl_div u10 P r) → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C" (Lsyl ys_kind_none (ys_zero_at (Lsyl z anl) g g1 g2)))
							'(k "Q → ∀ r (yv_inside r u10 P J ∧ yl_div u10 P r → yv_kind (yw_get M r) (yw_get M (pAdd r u8)) C)" (!! iald r (exp e)))
							'k))
					(named 'ys_places_none 'pub
						(list '(Q wff) '(M A P J C class) '(z "Q → ys_zeros M A") '(a "Q → pNat A") '(p "Q → pNat P") '(j "Q → pNat J") '(l "Q → ¬ paLT P A") (list 'u (str "Q → ¬ paLT (pAdd A " (n arena-size) ") J")))
						"Q → yv_places M P J C" '(:steps (!! ys_places_none0 r z a p j l u))))))

		# --Proofs of what `ys_state` and `yv_at_compile` say, by their form
		(define (linear . xs) (foldr (λ (x r) (if r (str "(" x " ∧ " r ")") x)) #false xs))
		(define (numbers-of Count R)
			(linear (str "((pNat A ∧ pNat In) ∧ ((pNat Room ∧ pNat N) ∧ (pNat " Count " ∧ pNat " R ")))") "(¬ paLT u800000000000 (pAdd A Room) ∧ ¬ paLT u800000000000 (pAdd In N))"
				(str "((¬ paLT N u40 ∧ ¬ paLT u100000000 N) ∧ ¬ paLT Room (pAdd (pMul " R " " (n need-records) ") " (n need-octets) "))") (str "((¬ paLT " Count " u1 ∧ ¬ paLT " R " " Count ") ∧ ¬ paLT N (pMul " R " u40))")))
		(define known-numbers (numbers-of "Count" "R"))
		(define same '(La1i mEqId))
		(define (by-numbers goal) (list 'Lsyl (list 'LIA goal) 'w)) # LIA becomes a step
		(define (numeral-value t) # or #false
			(cond
				((not (null? (cdr t))) (let ((v (and (memq (car t) '(Tb0 Tb1)) (pair? (cadr t)) (numeral-value (cadr t))))) (and v (+ (* 2 v) (if (eq? (car t) 'Tb1) 1 0)))))
				((eq? (car t) 'mz) 0)
				(else (let ((cs (string->list (symbol->string (car t))))) (and (eqv? (car cs) #\u) (string->number (list->string (cdr cs)) 16))))))
		(define (nat t) # that T, a plain term, is a number
			(cond
				((symbol? t) (cdr (assq t '((A . nA) (In . nI) (N . nN) (Room . nM) (Count . nC) (R . nR) (W . nW)))))
				((numeral-value t) => (λ (v) (list 'La1i (bkM-nat v))))
				(else
					(case (car t)
						((pAdd) (list 'ys_nat_add (nat (cadr t)) (nat (caddr t))))
						((pMul) (list 'ys_nat_times (nat (cadr t)) (nat (caddr t))))
						((yw_ltu) 'ys_nat_ltu)
						((yw_sub) 'nS)
						(else (error "start-entry: no number " t))))))
		(define difference (list 'yx_less '(yl_m (u1) In (mz)) '(yl_m (u1) (pAdd In N) (mz))))
		# (TERM . PROOF), where PROOF is that T is TERM, which is without `yl_m`
		(define (plain t)
			(define (at i) (plain (list-ref t i)))
			(cond
				((or (symbol? t) (numeral-value t)) (cons t same))
				((equal? t header-blocks) (cons 'W 'isW))
				((equal? t difference) (cons 'N 'isN))
				(else
					(case (car t)
						((yl_m)
							(lets ((k (cadr t)) (b (at 2)) (s (at 3)) (one? (equal? (numeral-value k) 1)))
								(cond
									((and one? (equal? (car s) '(mz))) (cons (car b) (list 'ys_m0_is (nat (car b)) (cdr b))))
									(one? (cons (list 'pAdd (car b) (car s)) (list 'ys_m1_is (nat (car b)) (nat (car s)) (cdr b) (cdr s))))
									(else (cons (list 'pAdd (list 'pMul k (car b)) (car s)) (list 'ys_m_is (nat (car b)) (cdr b) (cdr s)))))))
						((yw_lshr) (let ((x (at 3))) (if (equal? (car x) 'N) (cons 'R (list 'mEqTrd (list 'yx_lshr_at (cdr x)) 'isR)) (error "start-entry: a shift " t))))
						((yw_sub) (lets ((a (at 2)) (b (at 3))) (cons (list 'yw_sub u64 (car a) (car b)) (list 'yx_sub_at (cdr a) (cdr b)))))
						((yw_ltu) (lets ((a (at 2)) (b (at 3))) (cons (list 'yw_ltu u64 (car a) (car b)) (list 'yx_ltu_at (cdr a) (cdr b)))))
						((yw_get)
							(let ((x (at 2)))
								(if (equal? (car x) (caddr header-blocks)) (cons 'W (list 'mEqTrd (list 'yx_get_at (cdr x)) 'isW)) (cons (list 'yw_get (cadr t) (car x)) (list 'yx_get_at (cdr x))))))
						(else (cons t same))))))
		(define (not-less x y) (list 'wn (list 'paLT x y)))
		(define whole (list 'pAdd 'A (num arena-size)))
		(define (holds t) # the proof of Q → T
			(case (car t)
				((wa) (list 'iand (holds (cadr t)) (holds (caddr t))))
				((yb_bits) (list 'ys_small (nat (caddr t)) (by-numbers (not-less (num (expt 2 47)) (caddr t)))))
				((yl_le) (lets ((x (plain (cadr t))) (y (plain (caddr t)))) (list 'ys_le_is (cdr x) (cdr y) (nat (car x)) (nat (car y)) (by-numbers (not-less (car y) (car x))))))
				((yv_beside) 'b)
				((yv_piece)
					(lets ((x (caddr t)) (y (cadddr t)) (in? (eq? x 'In)))
						(list '!! 'ys_piece_at 'x1 'x2 'x3 (if in? 'aI 'aA) (nat (if in? 'N 'Room)) (nat x) (nat y) (by-numbers (not-less x (if in? 'In 'A))) (by-numbers (not-less y x))
							(by-numbers (not-less (if in? '(pAdd In N) '(pAdd A Room)) y)))))
				((wceq)
					(lets ((x (plain (caddr (cadr t)))) (r (car x)))
						(cond
							((equal? r (list 'pAdd 'In (num 16))) (list 'ys_get_as (cdr x) 'h2))
							((equal? r (list 'pAdd 'In (num 24))) (list 'ys_get_as (cdr x) 'h3))
							(else (list 'ys_get_as (cdr x) (list 'ys_zero_at 'z (nat r) (by-numbers (not-less r 'A)) (by-numbers (not-less whole (list 'pAdd r (num 8))))))))))
				((yv_table yv_places)
					(lets ((p (caddr t)) (j (cadddr t)) (args (list 'z 'nA (nat p) (nat j) (by-numbers (not-less p 'A)) (by-numbers (not-less whole j)))))
						(if (eq? (car t) 'yv_places) (cons 'ys_places_none args) (cons 'ys_table_none (append args (list (bkM-nat (numeral-value (list-ref t 4)))))))))
				((yv_alike) 'yv_alike_self)
				((wi)
					(lets ((c (cadr (cadr (cadr t)))) (le (caddr t)) (d (plain c)) (x (plain (cadr le))) (y (plain (caddr le))))
						(list (if (eq? (car x) 'W) 'ys_when_ge 'ys_when_le) (cdr d) 'cnt (cdr x) (cdr y) 'nC 'nW)))
				(else (error "start-entry: no proof for " t))))
		(define factors # the certificates of the steps of `gathered` that need one
			'((ys_entry_parts (2 (4 1)))
				(ys_entry_run (0 (0 1)) (1 (1 1)) (2 (1 1)) (3 (0 1) (4 1)) (4 (6 1) (4 1) (0 1)) (5 (4 1) (0 1)) (6 (4 1) (0 1)) (7 (4 1) (0 1)) (8 (0 1)) (10 (5 1)) (11 (6 8)) (14 (4 1)) (15 (2 1)) (16 (3 1)))
				(ys_entry_split (7 (4 1)))))
		(define (by-lia name k)
			(lets ((of (assq name factors)) (f (and of (assv k (cdr of)))))
				(if f (list 'by 'lia ':cert (cdr f)) '(by lia))))
		# the steps for the LIA in PROOF, that of theorem THEOREM, and PROOF with their names
		(define (gathered theorem proof)
			(let loop ((p proof) (st '()))
				(cond
					((not (pair? p)) (values p st))
					((eq? (car p) 'LIA)
						(lets ((s (str known-numbers " → " (text (cadr p)))) (old (find (λ (x) (string=? (cadr x) s)) st)))
							(if old (values (car old) st)
								(let ((name (string->symbol (str "l" (number->string (length st)))))) (values name (cons (list name s (by-lia theorem (length st))) st))))))
					(else (lets ((a st (loop (car p) st)) (b st (loop (cdr p) st))) (values (cons a b) st))))))

		(theorem F ys_when_le ((Q wff) (C D X Y Z V class) (c #"Q → C = D") (e #"Q → ¬ D = mz → Z = V") (x #"Q → X = Z") (y #"Q → Y = V") (n #"Q → pNat Z") (m #"Q → pNat V")) #"Q → ¬ C = mz → yl_le X Y"
			(proof
				(d #"C = D → (C = mz ↔ D = mz)" (by congr)) (f #"X = Z ∧ Y = V → (yl_le X Y ↔ yl_le Z V)" (by congr)) (g #"Z = V → (yl_le Z V ↔ yl_le V V)" (by congr))
				(o #"yl_le V V ↔ (pNat V ∧ pNat V) ∧ ¬ paLT V V" Lbiid) (l #"pNat V → ¬ paLT V V" (by lia))
				(by taut c e x y m d f g o l)))
		(theorem F ys_when_ge ((Q wff) (C D X Y Z V class) (c #"Q → C = D") (e #"Q → ¬ D = mz → Z = V") (x #"Q → X = V") (y #"Q → Y = Z") (n #"Q → pNat Z") (m #"Q → pNat V")) #"Q → ¬ C = mz → yl_le X Y"
			(proof
				(d #"C = D → (C = mz ↔ D = mz)" (by congr)) (f #"X = V ∧ Y = Z → (yl_le X Y ↔ yl_le V Z)" (by congr)) (g #"Z = V → (yl_le V Z ↔ yl_le V V)" (by congr))
				(o #"yl_le V V ↔ (pNat V ∧ pNat V) ∧ ¬ paLT V V" Lbiid) (l #"pNat V → ¬ paLT V V" (by lia))
				(by taut c e x y m d f g o l)))
		(define (of-run t) (replaced t run))
		(define run-terms (map (λ (x) (cdr (assq x run))) run-names))
		(define parts (map (λ (p) (cons (cons (car p) (map of-run (cadr p))) (map of-run ((caddr p) 'M)))) start-parts))
		(define state (ilist 'ys_state 'M run-terms))
		(define at-compile (ilist 'yv_at_compile 'L 'M (append run-terms '(A In N Room))))
		(define at-wffs (map of-run (map (λ (f) (replaced f '((X1 . A) (X2 . In) (X3 . N) (X4 . Room)))) (facts-wffs 'compile 'M '() '(X1 X2 X3 X4)))))
		(define (given more) # with the classes MORE
			(ilist '(Q wff) (append more '(M A In N Room Count R W class)) '(bound x1 x2 x3 set) '(m "Q → yi_memory M") '(aA "Q → ya_area M A Room") '(aI "Q → ya_area M In N") '(b "Q → yv_beside A (pAdd A Room) In (pAdd In N)") '(z "Q → ys_zeros M A")
				(list 'w (str "Q → " known-numbers)) (list 'isR0 (str "Q → " (text records) " = R")) '(isW0 "Q → W = W")
				(list 'cnt (str "Q → ¬ " (text counted) " = mz → Count = W")) (list 'isW (str "Q → " (text header-blocks) " = W")) '(bW "Q → yb_bits u40 W")
				'((h2 "Q → yw_get M (pAdd In u10) = mz") (h3 "Q → yw_get M (pAdd In (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = mz"))))
		(define names '(m aA aI b z w isR0 isW0 cnt isW bW h2 h3))
		(define numbers # what is known of each atom, and the length of the input as `ys_split` has it
			(append (map (λ (p) (list (car p) (str "Q → pNat " (cadr p)) '(by taut w))) '((nA "A") (nI "In") (nN "N") (nM "Room") (nC "Count") (nR "R")))
				(list '(nW "Q → pNat W" (yl_word_nat bW)) (list 'nS "Q → pNat (yw_sub u40 W u1)" (list 'yl_word_nat (list 'yx_sub_bits 'bW (list 'La1i (word-bits 1))))) '(isR "Q → yw_lshr u40 (Tb0 (Tb1 u1)) N = R" isR0))))
		(define (part-theorem name more goal wffs)
			(lets ((p steps (gathered name (holds (all-of wffs)))))
				(named name 'local (given more) (str "Q → " (text goal))
					(cons ':steps
						(append numbers
							(append
								(list
									'(sI "Q → yl_m u1 In mz = In" (ys_m0_is nI (La1i mEqId))) '(sN "Q → yl_m u1 (pAdd In N) mz = pAdd In N" (ys_m0_is (ys_nat_add nI nN) (La1i mEqId)))
									'(l "pNat In ∧ pNat N → yl_le In (pAdd In N)" ys_le_sum) '(c "yl_m u1 In mz = In ∧ yl_m u1 (pAdd In N) mz = pAdd In N → (yl_le (yl_m u1 In mz) (yl_m u1 (pAdd In N) mz) ↔ yl_le In (pAdd In N))" (by congr))
									'(le "Q → yl_le (yl_m u1 In mz) (yl_m u1 (pAdd In N) mz)" (by taut nI nN sI sN l c))
									'(ls "Q → yl_is (yx_less (yl_m u1 In mz) (yl_m u1 (pAdd In N) mz)) (yl_m u1 In mz) (yl_m u1 (pAdd In N) mz)" (yx_less_is le))
									'(isN "Q → yx_less (yl_m u1 In mz) (yl_m u1 (pAdd In N) mz) = N" (ys_less_is ls sI sN nN)))
								(append (reverse steps) (list (list 'end (str "Q → " (text (all-of wffs))) p) 'end))))))))
		(theorem F ys_le_sum ((X Y class)) #"pNat X ∧ pNat Y → yl_le X (pAdd X Y)" (proof (l #"pNat X ∧ pNat Y → (pNat X ∧ pNat (pAdd X Y)) ∧ ¬ paLT (pAdd X Y) X" (by lia)) l))
		(theorem F ys_less_is ((Q wff) (T X Y B N class) (h #"Q → yl_is T X Y") (x #"Q → X = B") (y #"Q → Y = pAdd B N") (n #"Q → pNat N")) #"Q → T = N"
			(proof
				(c #"X = B ∧ Y = pAdd B N → (yl_is T X Y ↔ yl_is T B (pAdd B N))" (by congr)) (d #"yl_is T B (pAdd B N) ↔ (pNat T ∧ (pNat B ∧ pNat (pAdd B N))) ∧ pAdd T B = pAdd B N" Lbiid)
				(l #"((pNat T ∧ pNat B) ∧ pNat N) ∧ pAdd T B = pAdd B N → T = N" (by lia :cert ((0 1))))
				(by taut h x y n c d l)))
		(define part-names '(ys_entry_parts ys_entry_run ys_entry_split ys_entry_tables))
		(define F (add-decls F (append (zip (λ (name p) (part-theorem name '() (car p) (cdr p))) part-names parts) (list (part-theorem 'ys_entry_at '(L) at-compile at-wffs)))))

		# --The number of blocks
		(theorem F ys_counted ((Q wff) (W R class) (b #"Q → yb_bits u40 W") (n #"Q → pNat R") (l #"Q → ¬ paLT R u1") (u #"Q → ¬ paLT u4000000 R"))
			#"Q → ((¬ paLT (ws_if (paLT (yw_sub u40 W u1) R) W u1) u1 ∧ ¬ paLT R (ws_if (paLT (yw_sub u40 W u1) R) W u1)) ∧ pNat (ws_if (paLT (yw_sub u40 W u1) R) W u1)) ∧ (¬ yw_ltu u40 (yw_sub u40 W u1) R = mz → ws_if (paLT (yw_sub u40 W u1) R) W u1 = W)"
			(let ((c "(ws_if (paLT (yw_sub u40 W u1) R) W u1)"))
				`(:steps
					(one "Q → yb_bits u40 u1" (La1i ,(word-bits 1)))
					(nw "Q → pNat W" (yl_word_nat b)) (sb "Q → yb_bits u40 (yw_sub u40 W u1)" (yx_sub_bits b one)) (ns "Q → pNat (yw_sub u40 W u1)" (yl_word_nat sb))
					(a0 #"((pNat (yw_sub u40 W u1) ∧ pNat R) ∧ paLT (yw_sub u40 W u1) R) ∧ ¬ paLT u4000000 R → ¬ paLT u4000000 (yw_sub u40 W u1)" (by lia :cert ((0 1) (1 1))))
					(a "Q ∧ paLT (yw_sub u40 W u1) R → ¬ paLT u4000000 (yw_sub u40 W u1)" (by taut a0 ns n u))
					(top ,(str "pow2 u40 = ms " (n (- (expt 2 64) 1))) (mEqTr ,(pow2-num 64) (ax_mp ,(bkM-suc (- (expt 2 64) 1)) Teqcom)))
					(near0 ,(str "¬ paLT " (n (- (expt 2 64) 1)) " (pAdd u1 u4000000)") (by lia))
					(near #"Q ∧ paLT (yw_sub u40 W u1) R → ¬ paLT W u1 ∧ ¬ paLT (pAdd u1 u4000000) W" (yx_sub_near ,(bkM-nat (- (expt 2 64) 1)) top ,(bkM-nat (expt 2 26)) (La1i near0) (Lsyl b anl) (Lsyl one anl) a))
					(m0 "Q → yl_m u1 W mz = W" (ys_m0_is nw (La1i mEqId)))
					(le "Q ∧ paLT (yw_sub u40 W u1) R → yl_le u1 (yl_m u1 W mz)" (ys_le_is (La1i mEqId) (Lsyl m0 anl) (La1i ,(bkM-nat 1)) (Lsyl nw anl) (Lsyl anl near)))
					(is "Q ∧ paLT (yw_sub u40 W u1) R → yl_is (yw_sub u40 W u1) u1 (yl_m u1 W mz)"
						(yl_word_sub (yl_sum_n pZeroNat ,(bkM-nat 1) ,(bkM-add 0 1)) (yl_sum_left ,(bkM-nat 1) (yl_sum_n pZeroNat pZeroNat ,(bkM-add 0 0))) (Lsyl b anl) (Lsyl one anl) (yl_is_atom (Lsyl nw anl)) (yl_is_num ,(bkM-nat 1)) le))
					(c1 "yl_m u1 W mz = W → (yl_is (yw_sub u40 W u1) u1 (yl_m u1 W mz) ↔ yl_is (yw_sub u40 W u1) u1 W)" (by congr))
					(c2 #"yl_is (yw_sub u40 W u1) u1 W ↔ (pNat (yw_sub u40 W u1) ∧ (pNat u1 ∧ pNat W)) ∧ pAdd (yw_sub u40 W u1) u1 = W" Lbiid)
					(s "Q ∧ paLT (yw_sub u40 W u1) R → pAdd (yw_sub u40 W u1) u1 = W" (by taut is m0 c1 c2))
					(g0 #"((pNat (yw_sub u40 W u1) ∧ pNat R) ∧ pNat W) ∧ (paLT (yw_sub u40 W u1) R ∧ pAdd (yw_sub u40 W u1) u1 = W) → ¬ paLT R W" (by lia :cert ((0 -1) (2 1))))
					(t ,(str "paLT (yw_sub u40 W u1) R → " c " = W") ws_ifT) (f ,(str "¬ paLT (yw_sub u40 W u1) R → " c " = u1") ws_ifF)
					(d1 ,(str c " = W → (((¬ paLT " c " u1 ∧ ¬ paLT R " c ") ∧ pNat " c ") ↔ ((¬ paLT W u1 ∧ ¬ paLT R W) ∧ pNat W))") (by congr))
					(d2 ,(str c " = u1 → (((¬ paLT " c " u1 ∧ ¬ paLT R " c ") ∧ pNat " c ") ↔ ((¬ paLT u1 u1 ∧ ¬ paLT R u1) ∧ pNat u1))") (by congr))
					(o "¬ paLT u1 u1 ∧ pNat u1" (iani ,(not-below 1 1) ,(bkM-nat 1)))
					(x1 "Q ∧ paLT (yw_sub u40 W u1) R → (¬ paLT W u1 ∧ ¬ paLT R W) ∧ pNat W" (by taut near s g0 ns n nw))
					(y1 ,(str "Q → (¬ paLT " c " u1 ∧ ¬ paLT R " c ") ∧ pNat " c) (by taut x1 t f d1 d2 o l))
					(v "¬ yw_ltu u40 (yw_sub u40 W u1) R = mz → paLT (yw_sub u40 W u1) R" (yx_ltu_on Lid))
					(y2 ,(str "Q → ¬ yw_ltu u40 (yw_sub u40 W u1) R = mz → " c " = W") (La1i (Lsyl t v)))
					(iand y1 y2))))

		# --Together
		(theorem F ys_sum_small ((X Y class)) #"(pNat X ∧ pNat Y) ∧ ¬ paLT u800000000000 (pAdd X Y) → ¬ paLT u800000000000 X ∧ ¬ paLT u800000000000 Y" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F ys_records_near ((N R class))
			#"((pNat N ∧ pNat R) ∧ (¬ paLT u100000000 N ∧ ¬ paLT N u40)) ∧ (¬ paLT N (pMul R u40) ∧ ¬ paLT (pAdd (pMul R u40) (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) N) → ¬ paLT R u1 ∧ ¬ paLT u4000000 R"
			(proof
				(a #"((pNat N ∧ pNat R) ∧ paLT R u1) ∧ ¬ paLT (pAdd (pMul R u40) (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) N → paLT N u40" (by lia :cert ((0 64) (1 1))))
				(b #"((pNat N ∧ pNat R) ∧ paLT u4000000 R) ∧ ¬ paLT N (pMul R u40) → paLT u100000000 N" (by lia :cert ((0 64) (1 1))))
				(by taut a b)))
		(define run-of-given "A In (pAdd In N) (pAdd A blc_size_arena) (ys_count M In N) (ys_opens A N) (ys_opens_end A N) (ys_out A N) (pAdd A Room) M")
		(define count-text "(ys_count M In N)")
		(define records-text (spelled records))
		(define word-text (spelled header-blocks))
		(define F
			(add-decls F
				(list
					(named 'ys_given_bits 'pub '((Q wff) (M A In N Room class) (g "Q → ys_given M A In N Room")) "Q → yb_bits u40 A ∧ (yb_bits u40 In ∧ (yb_bits u40 N ∧ yb_bits u40 Room))"
						(list ':steps
							'(sA "ya_area M A Room → (pNat A ∧ pNat Room) ∧ paLT (pAdd A Room) word_mod64" ya_area_size)
							'(sI "ya_area M In N → (pNat In ∧ pNat N) ∧ paLT (pAdd In N) word_mod64" ya_area_size)
							'(sizes "Q → (pNat A ∧ pNat Room) ∧ (pNat In ∧ pNat N)" (iand (Lsyl (Lsyl anl sA) (Lsyl (Lsyl anl (Lsyl anr (Lsyl anl anl))) g)) (Lsyl (Lsyl anl sI) (Lsyl (Lsyl anr (Lsyl anr (Lsyl anl anl))) g))))
							'(t "Q → ¬ paLT u800000000000 (pAdd A Room) ∧ ¬ paLT u800000000000 (pAdd In N)" (Lsyl (Lsyl anl anr) g))
							'(a "Q → ¬ paLT u800000000000 A ∧ ¬ paLT u800000000000 Room" (Lsyl ys_sum_small (iand (Lsyl anl sizes) (Lsyl anl t))))
							'(i "Q → ¬ paLT u800000000000 In ∧ ¬ paLT u800000000000 N" (Lsyl ys_sum_small (iand (Lsyl anr sizes) (Lsyl anr t))))
							'(iand (ys_small (Lsyl (Lsyl anl anl) sizes) (Lsyl anl a))
								(iand (ys_small (Lsyl (Lsyl anl anr) sizes) (Lsyl anl i)) (iand (ys_small (Lsyl (Lsyl anr anr) sizes) (Lsyl anr i)) (ys_small (Lsyl (Lsyl anr anl) sizes) (Lsyl anr a)))))))
					(named 'ys_entry 'pub '((Q wff) (L M A In N Room class) (bound x1 x2 x3 set) (g "Q → ys_given M A In N Room"))
						(str "Q → ys_state M " run-of-given " ∧ yv_at_compile L M " run-of-given " A In N Room")
						(append
							(list ':steps
								'(m "Q → yi_memory M" (Lsyl (Lsyl anl (Lsyl anl anl)) g))
								'(aA "Q → ya_area M A Room" (Lsyl (Lsyl anl (Lsyl anr (Lsyl anl anl))) g))
								'(aI "Q → ya_area M In N" (Lsyl (Lsyl anr (Lsyl anr (Lsyl anl anl))) g))
								'(b "Q → yv_beside A (pAdd A Room) In (pAdd In N)" (Lsyl (Lsyl anl (Lsyl anr anl)) g))
								'(z "Q → ys_zeros M A" (Lsyl (Lsyl anr (Lsyl anr anl)) g))
								(list 'k (str "Q → (¬ paLT u800000000000 (pAdd A Room) ∧ ¬ paLT u800000000000 (pAdd In N)) ∧ "
										"(((¬ paLT N u40 ∧ ¬ paLT u100000000 N) ∧ ¬ paLT Room (pAdd (pMul " records-text " " (n need-records) ") " (n need-octets) ")) ∧ (yw_get M (pAdd In u10) = mz ∧ yw_get M (pAdd In (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = mz))")
									'(Lsyl anr g))
								'(h2 "Q → yw_get M (pAdd In u10) = mz" (Lsyl (Lsyl anl (Lsyl anr anr)) k))
								'(h3 "Q → yw_get M (pAdd In (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = mz" (Lsyl (Lsyl anr (Lsyl anr anr)) k))
								'(sA "ya_area M A Room → (pNat A ∧ pNat Room) ∧ paLT (pAdd A Room) word_mod64" ya_area_size)
								'(sI "ya_area M In N → (pNat In ∧ pNat N) ∧ paLT (pAdd In N) word_mod64" ya_area_size)
								'(sizes "Q → (pNat A ∧ pNat Room) ∧ (pNat In ∧ pNat N)" (iand (Lsyl (Lsyl anl sA) aA) (Lsyl (Lsyl anl sI) aI)))
								'(top "Q → ¬ paLT u100000000 N ∧ ¬ paLT N u40" (by taut k))
								'(tl "pNat N ∧ (¬ paLT u100000000 N ∧ ¬ paLT N u40) → ¬ paLT u800000000000 N" (by lia :cert ((0 1))))
								'(bN "Q → yb_bits u40 N" (ys_small (Lsyl (Lsyl anr anr) sizes) (Lsyl tl (iand (Lsyl (Lsyl anr anr) sizes) top)))))
							(let ((six (list (bkM-nat 6) (pow2-num 6) (bkM-lt 0 64))))
								(list
									(list 'bR (str "Q → yb_bits u40 " records-text) (append (cons 'yx_lshr_bits six) '(bN)))
									(list 'nR (str "Q → pNat " records-text) '(yl_word_nat bR))
									(list 'lo (str "Q → ¬ paLT N (pMul " records-text " u40)") (append (cons 'yx_lshr_low six) '(bN)))
									(list 'hi (str "Q → ¬ paLT (pAdd (pMul " records-text " u40) " (n 63) ") N") (append (cons 'yx_lshr_high six) (list (bkM-nat 63) (list 'mEqTr (pow2-num 6) (list 'ax_mp (bkM-suc 63) 'Teqcom)) 'bN)))
									(list 'r0 (str "((pNat N ∧ pNat " records-text ") ∧ (¬ paLT u100000000 N ∧ ¬ paLT N u40)) ∧ (¬ paLT N (pMul " records-text " u40) ∧ ¬ paLT (pAdd (pMul " records-text " u40) " (n 63) ") N) → ¬ paLT " records-text
											" u1 ∧ ¬ paLT u4000000 " records-text) 'ys_records_near)
									(list 'r (str "Q → ¬ paLT " records-text " u1 ∧ ¬ paLT u4000000 " records-text) '(Lsyl r0 (iand (iand (iand (Lsyl (Lsyl anr anr) sizes) nR) top) (iand lo hi))))
									'(e0 "pNat In → pNat (pAdd In u8)" (by lia)) '(e1 "pNat In → ¬ paLT (pAdd In u8) In" (by lia))
									'(e2 "(pNat In ∧ pNat N) ∧ (¬ paLT u100000000 N ∧ ¬ paLT N u40) → ¬ paLT (pAdd In N) (pAdd (pAdd In u8) u8)" (by lia :cert ((1 1))))
									'(nI "Q → pNat In" (Lsyl (Lsyl anl anr) sizes)) '(nN "Q → pNat N" (Lsyl (Lsyl anr anr) sizes))
									'(p "Q → yv_piece M In (pAdd In N)" (!! ys_piece_of x1 x2 aI nN (La1i mEqId)))
									(list 'aW "Q → ya_area M (pAdd In u8) u8" (list 'yv_piece_in (bkM-nat 8) 'p '(Lsyl e0 nI) '(Lsyl e1 nI) '(Lsyl e2 (iand (iand nI nN) top))))
									(list 'bW (str "Q → yb_bits u40 " word-text) '(yz_word_bits (yz_get m aW)))
									(list 'c (str "Q → ((¬ paLT " count-text " u1 ∧ ¬ paLT " records-text " " count-text ") ∧ pNat " count-text ") ∧ (¬ yw_ltu u40 (yw_sub u40 " word-text " u1) " records-text " = mz → " count-text " = " word-text ")")
										'(ys_counted bW nR (Lsyl anl r) (Lsyl anr r)))
									(list 'w (str "Q → " (numbers-of count-text records-text)) '(by taut sizes nR k c lo))
									(list 'cnt (str "Q → ¬ yw_ltu u40 (yw_sub u40 " word-text " u1) " records-text " = mz → " count-text " = " word-text) '(Lsyl anr c))
									(list 'all (str "Q → ys_state M " run-of-given)
										(foldr (λ (p r) (if r (list 'iand p r) p)) #false (map (λ (name) (ilist '!! name '(x1 x2 x3 m aA aI b z w (La1i mEqId) (La1i mEqId) cnt (La1i mEqId) bW h2 h3))) part-names)))
									(list 'at (str "Q → yv_at_compile L M " run-of-given " A In N Room") '(!! ys_entry_at x1 x2 x3 m aA aI b z w (La1i mEqId) (La1i mEqId) cnt (La1i mEqId) bW h2 h3))
									'(iand all at))))))))
		(define mm0
			(decls-text F '("../../../model/wasm/core/pair.mm0" "start-state.mm0")
				"Written by `../tests/safe.sh`: what `compile` needs of its arguments for an input of rank 0 that becomes an ELF, and that the invariant of the start holds then"))
))
