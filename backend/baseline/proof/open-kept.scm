# Each block of the input has 64 octets of its own, by the derivation of the input
#
#   ob_kept_all                so much there is between 2 places for the blocks that were seen on the way, for bodies and for blocks
#   ob_blocks_room             the same for the blocks between 2 places
(define-library (backend baseline proof open-kept)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof regs-adds) rule stated-as)
		(prefix (only (backend baseline proof open-count) F) backend/baseline/proof/open-count:)
		(prefix (only (backend baseline proof loop-read) F) backend/baseline/proof/loop-read:)
		(prefix (only (backend baseline proof loop-ops) F) backend/baseline/proof/loop-ops:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/open-kept"))
		(import-unit F backend/baseline/proof/open-count:F)
		(import-unit F backend/baseline/proof/loop-read:F)
		(import-unit F backend/baseline/proof/loop-ops:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(def F ob_room ((N D P class) (dummy c set)) wff #"∃ c ((finiteNat c ∧ ob_count D N c) ∧ ¬ paLT P (pMul u40 (ms c)))")
		(def F ob_step ((N P D Q E class)) wff #"pNat P → pNat Q ∧ (ob_room N D P → ob_room N E Q)")

		# --Records
		(define words '("i" "n" "E" "a" "b" "c" "d" "v"))
		(define (word j) (cat "br_word O P " (list-ref '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))" "(Tb1 (Tb1 u1))") j) " " (list-ref words j)))
		(define (pairs-of f) (cat "((" (f 0) " ∧ " (f 1) ") ∧ (" (f 2) " ∧ " (f 3) ")) ∧ ((" (f 4) " ∧ " (f 5) ") ∧ (" (f 6) " ∧ " (f 7) "))"))
		(define inner (cat "(R = br_put i n a b c d v ∧ (" (pairs-of word) "))"))
		(define record (cat "br_record O P R E Q → Q = pAdd (pAdd P u40) (pMul u8 E) ∧ ∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v " inner))
		(define (opened p) (foldr (λ (x p) `(!! eex ,x ,p)) p '(i n a b c d v)))
		(theorem F ob_word_nat ((O P J X class)) #"br_word O P J X → pNat X"
			(proof
				(d #"br_word O P J X → (mem_raw_size u8 ∧ mem_raw_readable O (pAdd P (pMul u8 J)) u8) ∧ (yb_bits (pMul u8 u8) X ∧ bytes_slice O (pAdd P (pMul u8 J)) u8 = mem_raw_le u8 X)" Lid)
				(n #"yb_bits (pMul u8 u8) X → pNat X" (yz_nat Lid))
				(by taut d n)))
		(rule F ob_record_far ((O P R E class) (q set) (bound i n a b c d v set)) #"pNat P → br_record O P R E q → pNat q ∧ ¬ paLT q (pAdd P u40)"
			`(:steps
				(r #"br_record O P R E q → q = pAdd (pAdd P u40) (pMul u8 E) ∧ ∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v (R = br_put i n a b c d v ∧ (((br_word O P mz i ∧ br_word O P u1 n) ∧ (br_word O P u2 E ∧ br_word O P (Tb1 u1) a)) ∧ ((br_word O P u4 b ∧ br_word O P (Tb1 u2) c) ∧ (br_word O P (Tb0 (Tb1 u1)) d ∧ br_word O P (Tb1 (Tb1 u1)) v))))" Lid)
				(w0 #"br_word O P u2 E → pNat E" ob_word_nat)
				(w1 ,(cat inner " → pNat E") (by taut w0)) (w2 ,(cat "(∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v " inner ") → pNat E") ,(opened 'w1))
				(n8 #"pNat u8" ,(bkM-nat 8)) (n64 #"pNat u40" ,(bkM-nat 64))
				(m #"pNat u8 → pNat E → pNat (pMul u8 E)" pMulNat) (s1 #"pNat P → pNat u40 → pNat (pAdd P u40)" pAddNat) (s2 #"pNat (pAdd P u40) → pNat (pMul u8 E) → pNat (pAdd (pAdd P u40) (pMul u8 E))" pAddNat)
				(l #"pNat P ∧ pNat E → ¬ paLT (pAdd (pAdd P u40) (pMul u8 E)) (pAdd P u40)" (by lia))
				(e1 #"q = pAdd (pAdd P u40) (pMul u8 E) → (pNat q ↔ pNat (pAdd (pAdd P u40) (pMul u8 E)))" (by congr)) (e2 #"q = pAdd (pAdd P u40) (pMul u8 E) → (paLT q (pAdd P u40) ↔ paLT (pAdd (pAdd P u40) (pMul u8 E)) (pAdd P u40))" (by congr))
				(by taut r w2 n8 n64 m s1 s2 l e1 e2)))
		# the number of the block of a header
		(rule F ob_record_block ((O P E Q class) (w set) (bound i n a b c d v set)) #"br_record O P (br_put mz mz mz w mz mz mz) E Q → pNat w"
			`(:steps
				(r #"br_record O P (br_put mz mz mz w mz mz mz) E Q → Q = pAdd (pAdd P u40) (pMul u8 E) ∧ ∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v (br_put mz mz mz w mz mz mz = br_put i n a b c d v ∧ (((br_word O P mz i ∧ br_word O P u1 n) ∧ (br_word O P u2 E ∧ br_word O P (Tb1 u1) a)) ∧ ((br_word O P u4 b ∧ br_word O P (Tb1 u2) c) ∧ (br_word O P (Tb0 (Tb1 u1)) d ∧ br_word O P (Tb1 (Tb1 u1)) v))))" Lid)
				(j #"br_put mz mz mz w mz mz mz = br_put i n a b c d v → ((mz = i ∧ mz = n) ∧ mz = a) ∧ ((w = b ∧ mz = c) ∧ (mz = d ∧ mz = v))"
					(lc_put_all (xSetN pZeroNat) (xSetN pZeroNat) (xSetN pZeroNat) xSetS (xSetN pZeroNat) (xSetN pZeroNat) (xSetN pZeroNat) xSetS xSetS xSetS xSetS xSetS xSetS xSetS))
				(w0 #"br_word O P u4 b → pNat b" ob_word_nat) (e #"w = b → (pNat w ↔ pNat b)" (by congr))
				(k #"br_put mz mz mz w mz mz mz = br_put i n a b c d v ∧ (((br_word O P mz i ∧ br_word O P u1 n) ∧ (br_word O P u2 E ∧ br_word O P (Tb1 u1) a)) ∧ ((br_word O P u4 b ∧ br_word O P (Tb1 u2) c) ∧ (br_word O P (Tb0 (Tb1 u1)) d ∧ br_word O P (Tb1 (Tb1 u1)) v))) → pNat w" (by taut j w0 e))
				(k1 #"(∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v (br_put mz mz mz w mz mz mz = br_put i n a b c d v ∧ (((br_word O P mz i ∧ br_word O P u1 n) ∧ (br_word O P u2 E ∧ br_word O P (Tb1 u1) a)) ∧ ((br_word O P u4 b ∧ br_word O P (Tb1 u2) c) ∧ (br_word O P (Tb0 (Tb1 u1)) d ∧ br_word O P (Tb1 (Tb1 u1)) v))))) → pNat w" ,(opened 'k))
				(by taut r k1)))

		# --Room
		(theorem F ob_set_at ((G X class) (a set) (bound w set)) #"pr a mz ∈ yb_set G X mz ↔ (a = X ∧ mz = mz ∨ ¬ a = X ∧ pr a mz ∈ G)"
			(proof
				(i #"pr a w ∈ yb_set G X mz ↔ (a = X ∧ w = mz ∨ ¬ a = X ∧ pr a w ∈ G)" yn_in)
				(c #"w = mz → ((pr a w ∈ yb_set G X mz ↔ (a = X ∧ w = mz ∨ ¬ a = X ∧ pr a w ∈ G)) ↔ (pr a mz ∈ yb_set G X mz ↔ (a = X ∧ mz = mz ∨ ¬ a = X ∧ pr a mz ∈ G)))" (by congr))
				(k #"w = mz → (pr a mz ∈ yb_set G X mz ↔ (a = X ∧ mz = mz ∨ ¬ a = X ∧ pr a mz ∈ G))" (by taut i c)) (s #"is_set mz" yi_set0)
				(ax_mp s (!! yi_val0 w k))))
		(rule F ob_room_up ((N D P Q class) (bound c set)) #"(pNat P ∧ pNat Q) ∧ ¬ paLT Q P → ob_room N D P → ob_room N D Q"
			`(:steps
				(nc #"finiteNat c → pNat c" indNatCv)
				(l #"((pNat P ∧ pNat Q) ∧ pNat c) ∧ (¬ paLT Q P ∧ ¬ paLT P (pMul u40 (ms c))) → ¬ paLT Q (pMul u40 (ms c))" (by lia :cert ((1 1) (0 1))))
				(k #"(finiteNat c ∧ ob_count D N c) ∧ ¬ paLT P (pMul u40 (ms c)) → (pNat P ∧ pNat Q) ∧ ¬ paLT Q P → (finiteNat c ∧ ob_count D N c) ∧ ¬ paLT Q (pMul u40 (ms c))" (by taut nc l))
				(k1 #"(finiteNat c ∧ ob_count D N c) ∧ ¬ paLT P (pMul u40 (ms c)) → (pNat P ∧ pNat Q) ∧ ¬ paLT Q P → ob_room N D Q" (syl6 (!! iex c) k))
				(k2 #"(∃ c ((finiteNat c ∧ ob_count D N c) ∧ ¬ paLT P (pMul u40 (ms c)))) → (pNat P ∧ pNat Q) ∧ ¬ paLT Q P → ob_room N D Q" (!! eex c k1))
				(Lcom12 k2)))
		(rule F ob_room_more ((D E P Q class) (b n set) (bound c y z x k d i j a v w g h k1 c1 i1 j1 x1 set))
			#"((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ ((finiteNat b ∧ ¬ pr b mz ∈ D) ∧ E = yb_set D b mz) → ob_room n D P → ob_room n E Q"
			`(:steps
				(nc #"finiteNat c → pNat c" indNatCv) (ny #"finiteNat y → pNat y" indNatCv)
				(m0 #"pr i mz ∈ yb_set D b mz ↔ (i = b ∧ mz = mz ∨ ¬ i = b ∧ pr i mz ∈ D)" (!! ob_set_at w)) (r #"mz = mz" mEqId)
				(m1 #"E = yb_set D b mz → (pr i mz ∈ E ↔ pr i mz ∈ yb_set D b mz)" (by congr))
				(e #"((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ ((finiteNat b ∧ ¬ pr b mz ∈ D) ∧ E = yb_set D b mz) → (i = b ∨ pr i mz ∈ D ↔ pr i mz ∈ E)" (by taut m0 r m1))
				(s #"((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ ((finiteNat b ∧ ¬ pr b mz ∈ D) ∧ E = yb_set D b mz) → ob_count D n c → ob_most E n c" (!! ob_count_more k d i j x z a v w g h k1 c1 i1 j1 x1 (Lsyl anl anr) e))
				(f #"ob_most E n c → ob_count E n c ∨ ∃ y ((finiteNat y ∧ y = ms c) ∧ ob_count E n y)" Lid)
				(l1 #"((pNat P ∧ pNat Q) ∧ pNat c) ∧ (¬ paLT Q (pAdd P u40) ∧ ¬ paLT P (pMul u40 (ms c))) → ¬ paLT Q (pMul u40 (ms c))" (by lia :cert ((2 1) (1 1))))
				(l2 #"((pNat P ∧ pNat Q) ∧ pNat c) ∧ (¬ paLT Q (pAdd P u40) ∧ ¬ paLT P (pMul u40 (ms c))) → ¬ paLT Q (pMul u40 (ms (ms c)))" (by lia :cert ((2 1) (1 1))))
				(c2 #"y = ms c → (paLT Q (pMul u40 (ms y)) ↔ paLT Q (pMul u40 (ms (ms c))))" (by congr))
				(o1 #"(finiteNat c ∧ ob_count E n c) ∧ ¬ paLT Q (pMul u40 (ms c)) → ob_room n E Q" (!! iex c)) (o2 #"(finiteNat y ∧ ob_count E n y) ∧ ¬ paLT Q (pMul u40 (ms y)) → ob_room n E Q" (!! iex y))
				(g1 #"((finiteNat y ∧ y = ms c) ∧ ob_count E n y) → ((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ (finiteNat c ∧ ¬ paLT P (pMul u40 (ms c))) → ob_room n E Q" (by taut nc l2 c2 o2))
				(g2 #"(∃ y ((finiteNat y ∧ y = ms c) ∧ ob_count E n y)) → ((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ (finiteNat c ∧ ¬ paLT P (pMul u40 (ms c))) → ob_room n E Q" (!! eex y g1))
				(h0 #"(finiteNat c ∧ ob_count D n c) ∧ ¬ paLT P (pMul u40 (ms c)) → ((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ ((finiteNat b ∧ ¬ pr b mz ∈ D) ∧ E = yb_set D b mz) → ob_room n E Q" (by taut s f nc l1 o1 g2))
				(h1 #"(∃ c ((finiteNat c ∧ ob_count D n c) ∧ ¬ paLT P (pMul u40 (ms c)))) → ((pNat P ∧ pNat Q) ∧ ¬ paLT Q (pAdd P u40)) ∧ ((finiteNat b ∧ ¬ pr b mz ∈ D) ∧ E = yb_set D b mz) → ob_room n E Q" (!! eex c h0))
				(Lcom12 h1)))
		(rule F ob_record_step ((N D O P R E class) (q set) (bound c i n a b d v set)) #"br_record O P R E q → ob_step N P D q D"
			`(:steps
				(f #"pNat P → br_record O P R E q → pNat q ∧ ¬ paLT q (pAdd P u40)" (!! ob_record_far i n a b c d v))
				(l #"(pNat P ∧ pNat q) ∧ ¬ paLT q (pAdd P u40) → ¬ paLT q P" (by lia :cert ((0 1))))
				(u #"(pNat P ∧ pNat q) ∧ ¬ paLT q P → ob_room N D P → ob_room N D q" (!! ob_room_up c))
				(by taut f l u (ob_step N P D q D))))
		(theorem F ob_step_then ((N P D Q E R G class)) #"ob_step N P D Q E ∧ ob_step N Q E R G → ob_step N P D R G" (proof (by taut (ob_step N P D Q E) (ob_step N Q E R G) (ob_step N P D R G))))

		# --What the derivation keeps
		# the numbers of all blocks of `W` are below `N`
		(def F ob_numbered ((N W class) (dummy w k v set)) wff #"pNat N ∧ ∀ w (w ∈ W → ∃ k ∃ v (w = pr k v ∧ word_below N k))")
		(define body "br_is_body p d g k q e") (define blocks "br_is_blocks p d q e")
		(define (holds x) (cat "∀ p ∀ d ∀ q ∀ e (∀ g ∀ k (" x " = " body " → ob_step N p d q e) ∧ (" x " = " blocks " → ob_step N p d q e ∧ (q = p ∨ paLT mz N)))"))
		(def F local ob_kept ((N W class) (dummy x p d g k q e set)) class (cat "{x | ob_numbered N W → " (holds "x") "}"))
		(rule F ob_kept_at ((N W class) (x set) (bound p d g k q e set)) (cat "x ∈ ob_kept N W ↔ (ob_numbered N W → " (holds "x") ")") '(by member))
		(define (body-of p d g k q e) (cat "(br_is_body " p " " d " " g " " k " " q " " e ")"))
		(define (blocks-of p d q e) (cat "(br_is_blocks " p " " d " " q " " e ")"))
		(define B (body-of "p" "d" "g" "H" "q" "e"))
		(define C (blocks-of "p" "d" "q" "e"))
		(define B1 (body-of "a" "b" "c" "h" "m" "n"))
		(define C1 (blocks-of "a" "b" "m" "n"))
		(define step "ob_step N p d q e")
		(define step1 "ob_step N a b m n")
		(define more "(q = p ∨ paLT mz N)")
		(define more1 "(m = a ∨ paLT mz N)")
		(define holds-1 (cat "∀ a ∀ b ∀ m ∀ n (∀ c ∀ h (y = " B1 " → " step1 ") ∧ (y = " C1 " → " step1 " ∧ " more1 "))"))
		(define member-1 (cat "y ∈ ob_kept N W ↔ (ob_numbered N W → " holds-1 ")"))
		(define S 'xSetS)
		(define pp `(xSetP ,S ,S))
		(define zero '(xSetN pZeroNat))
		(rule F ob_blocks_body ((a b c h p d g q e set) (H class) (hs "is_set H")) (cat "¬ br_is_blocks a b c h = " B)
			`(:steps
				(i ,(cat "br_is_blocks a b c h = " B " → u1 = mz") (Lsyl anl (xInjD (xSetN ,(bkM-nat 1)) (xSetP ,pp ,pp) ,zero (xSetP ,pp (xSetP (xSetP ,S hs) ,pp)) Lid)))
				(n "¬ u1 = mz" ,(bkM-ne 1 0))
				(by taut i n)))
		(rule F ob_blocks_inj ((a b c h p d q e set)) "br_is_blocks a b c h = br_is_blocks p d q e → (a = p ∧ b = d) ∧ (c = q ∧ h = e)"
			`(:steps
				(i "br_is_blocks a b c h = br_is_blocks p d q e → pr a b = pr p d ∧ pr c h = pr q e" (xInjD ,pp ,pp ,pp ,pp (Lsyl anr (xInjD (xSetN ,(bkM-nat 1)) (xSetP ,pp ,pp) (xSetN ,(bkM-nat 1)) (xSetP ,pp ,pp) Lid))))
				(iand (xInjD ,S ,S ,S ,S (Lsyl anl i)) (xInjD ,S ,S ,S ,S (Lsyl anr i)))))
		# a body is in the class if it keeps the room
		(rule F ob_kept_body ((N W H class) (y p d g q e set) (bound a b c h m n set) (hs "is_set H")) (cat "(ob_numbered N W → " step ") → y = " B " → y ∈ ob_kept N W")
			`(:steps
				(m0 ,member-1 (!! ob_kept_at a b c h m n))
				(j ,(cat B " = " B1 " → ((p = a ∧ d = b) ∧ (g = c ∧ H = h)) ∧ (q = m ∧ e = n)") (lc_body_inj hs))
				(t1 ,(cat "y = " B " ∧ y = " B1 " → " B " = " B1) (mEqTrd (opsSym anl) anr)) (t2 ,(cat "y = " B " ∧ y = " C1 " → " C1 " = " B) (mEqTrd (opsSym anr) anl))
				(k ,(cat "(p = a ∧ d = b) ∧ (q = m ∧ e = n) → (" step " ↔ " step1 ")") (by congr))
				(no ,(cat "¬ " C1 " = " B) (ob_blocks_body hs))
				(a1 ,(cat "(y = " B " ∧ " step ") → (y = " B1 " → " step1 ")") (by taut t1 j k))
				(a2 ,(cat "(y = " B " ∧ " step ") → (y = " C1 " → " step1 " ∧ " more1 ")") (by taut t2 no))
				(a3 ,(cat "(y = " B " ∧ " step ") → " holds-1) (!! iald a (!! iald b (!! iald m (!! iald n (iand (!! iald c (!! iald h a1)) a2))))))
				(by taut m0 a3)))
		(rule F ob_kept_blocks ((N W class) (y p d q e set) (bound a b c h m n set)) (cat "(ob_numbered N W → " step " ∧ " more ") → y = " C " → y ∈ ob_kept N W")
			`(:steps
				(m0 ,member-1 (!! ob_kept_at a b c h m n))
				(j ,(cat C " = " C1 " → (p = a ∧ d = b) ∧ (q = m ∧ e = n)") ob_blocks_inj)
				(t1 ,(cat "y = " C " ∧ y = " B1 " → " C " = " B1) (mEqTrd (opsSym anl) anr)) (t2 ,(cat "y = " C " ∧ y = " C1 " → " C " = " C1) (mEqTrd (opsSym anl) anr))
				(k ,(cat "(p = a ∧ d = b) ∧ (q = m ∧ e = n) → (" step " ↔ " step1 ")") (by congr)) (k1 "p = a ∧ q = m → (q = p ↔ m = a)" (by congr))
				(no ,(cat "¬ " C " = " B1) (ob_blocks_body xSetS))
				(a1 ,(cat "(y = " C " ∧ (" step " ∧ " more ")) → (y = " B1 " → " step1 ")") (by taut t1 no))
				(a2 ,(cat "(y = " C " ∧ (" step " ∧ " more ")) → (y = " C1 " → " step1 " ∧ " more1 ")") (by taut t2 j k k1))
				(a3 ,(cat "(y = " C " ∧ (" step " ∧ " more ")) → " holds-1) (!! iald a (!! iald b (!! iald m (!! iald n (iand (!! iald c (!! iald h a1)) a2))))))
				(by taut m0 a3)))
		# and keeps it if it's there
		(define Bd (body-of "p" "D" "G" "k" "q" "e"))
		(define Bs (body-of "p" "d" "g" "k" "q" "e"))
		(define Cd (blocks-of "P" "D" "q" "e"))
		(rule F ob_body_keeps ((N W D G class) (p k q e set) (bound y d g a b c h m n set) (hd "is_set D") (hg "is_set G")) (cat Bd " ∈ ob_kept N W → ob_numbered N W → ob_step N p D q e")
			`(:steps
				(m0 ,member-1 (!! ob_kept_at a b c h m n))
				(u ,(cat "y ∈ ob_kept N W ∧ ob_numbered N W → " holds-1) (by taut m0))
				(v ,(cat "y ∈ ob_kept N W ∧ ob_numbered N W → (∀ c ∀ h (y = " (body-of "p" "d" "c" "h" "q" "e") " → " step ") ∧ (y = " C " → " step " ∧ " more "))") (by inst u p d q e))
				(v1 ,(cat "y ∈ ob_kept N W ∧ ob_numbered N W → ∀ c ∀ h (y = " (body-of "p" "d" "c" "h" "q" "e") " → " step ")") (Lsyl anl v))
				(w ,(cat "y ∈ ob_kept N W ∧ ob_numbered N W → (y = " Bs " → " step ")") (by inst v1 g k))
				(e0 ,(cat "d = D ∧ g = G → " Bs " = " Bd) (by congr)) (e1 "d = D → (ob_step N p d q e ↔ ob_step N p D q e)" (by congr))
				(e2 ,(cat "y = " Bd " ∧ " Bs " = " Bd " → y = " Bs) (mEqTrd anl (opsSym anr))) (e3 ,(cat "y = " Bd " → (y ∈ ob_kept N W ↔ " Bd " ∈ ob_kept N W)") (by congr))
				(s0 ,(cat "y = " Bd " → d = D → g = G → " Bd " ∈ ob_kept N W → ob_numbered N W → ob_step N p D q e") (by taut w e0 e1 e2 e3))
				(ys ,(cat "is_set " Bd) ym_pair_set)
				(s1 ,(cat "d = D → g = G → " Bd " ∈ ob_kept N W → ob_numbered N W → ob_step N p D q e") (ax_mp ys (!! yi_val0 y s0)))
				(s2 ,(cat "g = G → " Bd " ∈ ob_kept N W → ob_numbered N W → ob_step N p D q e") (ax_mp hd (!! yi_val0 d s1)))
				(ax_mp hg (!! yi_val0 g s2))))
		(rule F ob_blocks_keep ((N W P D class) (q e set) (bound y p d a b c h m n set) (hp "is_set P") (hd "is_set D")) (cat Cd " ∈ ob_kept N W → ob_numbered N W → ob_step N P D q e ∧ (q = P ∨ paLT mz N)")
			`(:steps
				(m0 ,member-1 (!! ob_kept_at a b c h m n))
				(u ,(cat "y ∈ ob_kept N W ∧ ob_numbered N W → " holds-1) (by taut m0))
				(v ,(cat "y ∈ ob_kept N W ∧ ob_numbered N W → (∀ c ∀ h (y = " (body-of "p" "d" "c" "h" "q" "e") " → " step ") ∧ (y = " C " → " step " ∧ " more "))") (by inst u p d q e))
				(e0 ,(cat "d = D ∧ p = P → " C " = " Cd) (by congr)) (e1 "d = D ∧ p = P → (ob_step N p d q e ↔ ob_step N P D q e)" (by congr)) (e4 "p = P → (q = p ↔ q = P)" (by congr))
				(e2 ,(cat "y = " Cd " ∧ " C " = " Cd " → y = " C) (mEqTrd anl (opsSym anr))) (e3 ,(cat "y = " Cd " → (y ∈ ob_kept N W ↔ " Cd " ∈ ob_kept N W)") (by congr))
				(s0 ,(cat "y = " Cd " → d = D → p = P → " Cd " ∈ ob_kept N W → ob_numbered N W → ob_step N P D q e ∧ (q = P ∨ paLT mz N)") (by taut v e0 e1 e2 e3 e4))
				(ys ,(cat "is_set " Cd) ym_pair_set)
				(s1 ,(cat "d = D → p = P → " Cd " ∈ ob_kept N W → ob_numbered N W → ob_step N P D q e ∧ (q = P ∨ paLT mz N)") (ax_mp ys (!! yi_val0 y s0)))
				(s2 ,(cat "p = P → " Cd " ∈ ob_kept N W → ob_numbered N W → ob_step N P D q e ∧ (q = P ∨ paLT mz N)") (ax_mp hd (!! yi_val0 d s1)))
				(ax_mp hp (!! yi_val0 p s2))))
	))
