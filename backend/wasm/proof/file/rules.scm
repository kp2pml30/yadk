# The rules of binary.mm0 as theorems on classes, in any context `G`
(define-library (backend wasm proof file rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend wasm proof file names)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:)
		(prefix (only (backend amd64-bootstrap proof ops) F) backend/amd64-bootstrap/proof/ops:)
		(prefix (only (backend wasm proof arities) F) backend/wasm/proof/arities:)
		(prefix (only (backend wasm proof certs) F) backend/wasm/proof/certs:)
		(prefix (only (model wasm wasm32 binary) F) model/wasm/wasm32/binary:))
	(export F nat-of fin under behind)
	(begin
		(define F (unit "backend/wasm/proof/file/rules"))
		(import-unit F model/wasm/wasm32/binary:F)
		(import-unit F backend/wasm/proof/arities:F)
		(import-unit F bootstrap/sx/enc/ind:F)
		(import-unit F backend/wasm/proof/certs:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/ops:F)
		# besides those of the units on validity and of the bottom's ops
		(define F (congr-lemmas F '((wb_byte 3 #t) (wb_lebLast 4 #t) (w32_len 1 #f) (wb_u 4 #t) (wb_instr 3 #t) (wb_expr 3 #t))))

		(theorem F pub bwr_byte ((X S N class)) #"xSet X /\ seq_of S N seq_univ -> wb_byte (seq_cons X S) X S"
			`(iand
				,(get-names `((i (La1i ,(num 0))) (x anl)) (λ (lf eq)
					`(iand (iand anlr anr) (mpbird (sylc seq_consHead (Lsyl anr anll) anlr) anr))))
				(opsSym (Lsyl w32ex_dropCons anr))))

		# -- The least classes. Q is the body of the rule R at the sets i and y, S that at the class Y
		(theorem F bwr_mem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i" '(sylc xElL anl (Lsyl sx_elOf (Lsyl (bi2i mMember) anr))))
		(theorem F bwr_in0 ((G wff) (R Y class) (bound i y set) (Q (wff i y)) (S (wff i)) (e #"iterEdge i y R <-> Q") (c #"y = Y -> (Q <-> S)")
				(hy #"G -> xSet Y") (h #"G -> S"))
			#"G -> wb_ind R Y"
			'(Lmpd hy (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i e) (mpbird (Lsyl c anr) (Lsyl h anl))))))))
		(theorem F bwr_in1 ((G wff) (R X Y class) (bound i x y set) (Q (wff i y)) (S (wff i)) (e #"iterEdge i y R <-> Q") (c #"y = Y -> (Q <-> S)")
				(hx #"G -> wb_ind R X") (hy #"G -> xSet Y") (h #"G /\ X e. i -> S"))
			#"G -> wb_ind R Y"
			'(Lmpd hy (Lmpd hx (!! sx_indI1c x y (exp (exp (!! iald i (exp (Lsyl (bi2i e) (mpbird (Lsyl c anlr)
				(Lsyl h (iand an3l (Lsyl bwr_mem (iand anllr anr))))))))))))))
		(def F local bwr_from3 ((R class) (a1 a2 a3 y set) (dummy i set)) wff #"A. i (a1 es. i /\ (a2 es. i /\ a3 es. i) -> iterEdge i y R)")
		(theorem F bwr_step3 ((R class) (b1 b2 b3 a1 a2 a3 d set) (bound y i set))
			#"(incl b1 d /\ (incl b2 d /\ incl b3 d)) /\ y es. d -> (sx_in R b1 a1 /\ (sx_in R b2 a2 /\ sx_in R b3 a3)) /\ bwr_from3 R a1 a2 a3 y -> sx_in R d y"
			(let ((in (λ steps `(sylc sx_inLeast ,(apply pth (ilist 'anlr 'anl steps)) (sylc sx_lcDown ,(apply pth (ilist 'anll 'anl steps)) anr)))))
				`(exp (iand anlr (!! iald i (exp
					(Lmpd (Lmpd (iand ,(in 'anl) (iand ,(in 'anr 'anl) ,(in 'anr 'anr))) (Lsyl (!! eal i) ,(pth 'anlr 'anr)))
						(sylc sx_lcAt anr ,(pth 'anll 'anr)))))))))
		(theorem F bwr_in3 ((G wff) (R X1 X2 X3 Y class) (bound i x1 x2 x3 y set) (Q (wff i y)) (S (wff i)) (e #"iterEdge i y R <-> Q") (c #"y = Y -> (Q <-> S)")
				(h1 #"G -> wb_ind R X1") (h2 #"G -> wb_ind R X2") (h3 #"G -> wb_ind R X3") (hy #"G -> xSet Y")
				(h #"G /\ (X1 e. i /\ (X2 e. i /\ X3 e. i)) -> S"))
			#"G -> wb_ind R Y"
			(lets ((use (λ (x p q) `(!! opsUse ,x ,p ,q)))
					(from (λ (x d h) `(Lsyl (bi1i sx_indS) (mpbird (Lsyl sx_indCong ,(at d x)) (Lsyl ,h ,(up d)))))))
				(use 'y 'hy (use 'x1 '(Lsyl sx_indSet (Lsyl h1 anl)) (use 'x2 `(Lsyl sx_indSet (Lsyl h2 ,(up 2))) (use 'x3 `(Lsyl sx_indSet (Lsyl h3 ,(up 3)))
					(use 'b1 (from 2 4 'h1) (use 'b2 (from 3 5 'h2) (use 'b3 (from 4 6 'h3)
						(use 'u '(La1i (! ws_hull2 b1 b2 u)) (use 'v '(La1i (! ws_hull2 u b3 v)) (use 'd '(La1i (! hullExists v y d))
							`(mpbid (Lsyl sx_indCong ,(at 10 1)) (Lsyl sx_indOf (sylc (!! bwr_step3 y i)
								(iand (iand
										(sylc ws_inclTr (sylc ws_inclTr ,(fst (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10)))
										(iand (sylc ws_inclTr (sylc ws_inclTr ,(snd (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10)))
											(sylc ws_inclTr ,(snd (at 10 9)) ,(fst (at 10 10)))))
									,(snd (at 10 10)))
								(iand (iand ,(at 10 5) (iand ,(at 10 6) ,(at 10 7)))
									(!! iald i (exp (Lsyl (bi2i e) (mpbird (Lsyl c ,(at 11 1))
										(Lsyl h (iand ,(up 11)
											(iand (Lsyl bwr_mem (iand ,(at 11 2) ,(pth 'anr 'anl)))
												(iand (Lsyl bwr_mem (iand ,(at 11 3) ,(pth 'anr 'anr 'anl)))
													(Lsyl bwr_mem (iand ,(at 11 4) ,(pth 'anr 'anr 'anr)))))))))))))))))))))))))))

		# -- LEB128
		(def F local bwr_lebStep ((I Y class) (dummy s n o x p b q j m set)) wff
			#"E. s E. n E. o E. x E. p E. b E. q (Y = pr (pr s n) (pr o (pr x p)) /\ ((finiteNat n /\ finiteNat x) /\ wb_byte o b q) /\ (wb_lebLast s n b x /\ p = q \/ ~ paLT b u80 /\ E. j E. m (((finiteNat j /\ ~ j = mz) /\ pAdd j wb_7 = n) /\ (pr (pr s j) (pr q (pr m p)) e. I /\ pAdd x u80 = pAdd (pMul u80 m) b))))")
		(theorem F bwr_lebStepC ((I J Y Z class)) #"I = J /\ Y = Z -> (bwr_lebStep I Y <-> bwr_lebStep J Z)" (proof (by congr)))
		(theorem F bwr_lebAt ((i y set)) #"iterEdge i y wb_lebRule <-> bwr_lebStep i y"
			(with-dummies (s n o x p b q j m) '(!! relationAt i1 y1 (exp (Lsyl bwr_lebStepC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F bwr_natSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(define (nat-of n) `(Lsyl bwr_natSet ,n))
		(define (fin x lf h) `(Lsyl lit_fin (mpbird (Lsyl bNatCong ,(lf x)) ,h)))
		# SPECS with their proofs from K facts before; the names NS just taken, each with its equation
		(define (under k specs) (map (λ (s) (list (car s) `(Lsyl ,(cadr s) ,(up k)))) specs))
		(define (behind ns) (let ((d (length ns))) (zip (λ (n i) (cons n (at d i))) ns (iota 1 1 (+ d 1)))))
		(define leb-tuple'(= (pr (pr S N) (pr O (pr X P))) (pr (pr s n) (pr o (pr x p)))))
		(define leb-set `(sylc xSetPair (sylc xSetPair hs ,(nat-of 'hn)) (sylc xSetPair ho (sylc xSetPair ,(nat-of 'hx) hp))))
		(theorem F xSetPair ((A B class)) #"xSet A -> xSet B -> xSet (pr A B)"
			'(exp @ !! opsUse a anl @ !! opsUse b (Lsyl anr anl) @ mpbid (!! exeqd t @ Lsyl Teqeq2 @ sylc xPairEq anlr anr) (La1i (xSetP xSetS xSetS))))
		(theorem F bwr_lebLast ((G wff) (S N O X P B class)(hs #"G -> xSet S") (hn #"G -> pNat N") (ho #"G -> xSet O") (hx #"G -> pNat X")
				(hp #"G -> xSet P") (hb #"G -> xSet B") (h #"G -> wb_byte O B P") (l #"G -> wb_lebLast S N B X"))
			#"G -> wb_ind wb_lebRule (pr (pr S N) (pr O (pr X P)))"
			(with-dummies (j m) `(!! bwr_in0 i y bwr_lebAt (Lsyl bwr_lebStepC (iand ,same Lid)) ,leb-set
				,(get-names `((s hs) (n ,(nat-of 'hn)) (o ho) (x ,(nat-of 'hx)) (p hp) (b hb) (q hp)) (λ (lf eq)
					`(iand (iand ,(lf leb-tuple same)
							(iand (iand ,(fin 'n (λ (x) (eq x #f)) `(Lsyl hn ,(up 7))) ,(fin 'x (λ (x) (eq x #f)) `(Lsyl hx ,(up 7)))) ,(lf '(wb_byte o b q) 'h)))
						(orld ,(lf '(and (wb_lebLast s n b x) (= p q)) `(iand l ,same)))))))))
		(theorem F bwr_lebMore ((G wff) (S N O X P B Q J M class)(hs #"G -> xSet S") (hn #"G -> pNat N") (ho #"G -> xSet O")
				(hx #"G -> pNat X") (hp #"G -> xSet P") (hb #"G -> xSet B") (hq #"G -> xSet Q") (hj #"G -> pNat J /\ ~ J = mz") (hm #"G -> xSet M")
				(e #"G -> pAdd J wb_7 = N") (h #"G -> wb_byte O B Q") (l #"G -> ~ paLT B u80")
				(r #"G -> wb_ind wb_lebRule (pr (pr S J) (pr Q (pr M P)))") (v #"G -> pAdd X u80 = pAdd (pMul u80 M) B"))
			#"G -> wb_ind wb_lebRule (pr (pr S N) (pr O (pr X P)))"
			`(!! bwr_in1 i x1 y bwr_lebAt (Lsyl bwr_lebStepC (iand ,same Lid)) r ,leb-set
				,(get-names (under 1 `((s hs) (n ,(nat-of 'hn)) (o ho) (x ,(nat-of 'hx)) (p hp) (b hb) (q hq))) (λ (lf eq)
					`(iand (iand ,(lf leb-tuple same)
							(iand (iand ,(fin 'n (λ (x) (eq x #f)) `(Lsyl hn ,(up 8))) ,(fin 'x (λ (x) (eq x #f)) `(Lsyl hx ,(up 8)))) ,(lf '(wb_byte o b q) '(Lsyl h anl))))
						(orrd (iand ,(lf '(not (paLT b u80)) '(Lsyl l anl))
							,(get-more (behind '(s n o x p b q)) (under 8 `((j ,(nat-of '(Lsyl anl hj))) (m hm))) (λ (lf2 eq2)
								`(iand (iand (iand ,(fin 'j (λ (x) (eq2 x #f)) `(Lsyl (Lsyl anl hj) ,(up 10)))
											,(lf2 '(not (= j mz)) `(Lsyl (Lsyl anr hj) ,(up 8)))) ,(lf2 '(= (pAdd j wb_7) n) `(Lsyl e ,(up 8))))
									,(lf2 '(and (wcel (pr (pr s j) (pr q (pr m p))) i) (= (pAdd x u80) (pAdd (pMul u80 m) b)))
										`(iand (Lsyl anr ,(up 7)) (Lsyl v ,(up 8))))))))))))))

		# -- Items: `A` is Q at the classes O, X and P
		(define (sets . hs) (let ((r (reverse hs))) (fold (λ (t h) `(sylc xSetPair ,h ,t)) (car r) (cdr r))))
		(define edge '(iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))
		(theorem F bwr_by ((G wff) (bound o x p set) (A (wff o x p)) (O X P class) (Q wff) (c #"o = O /\ (x = X /\ p = P) -> (A <-> Q)")
				(ho #"G -> xSet O") (hx #"G -> xSet X") (hp #"G -> xSet P") (h #"G -> Q"))
			#"G -> wb_by o x p A O X P"
			(get-names '((o ho) (x hx) (p hp)) (λ (lf eq)
				(let ((e `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))) `(iand ,e (mpbird (Lsyl c ,e) (Lsyl h ,(up 3))))))))
		(theorem F bwr_oneSet ((X class)) #"xSet X -> xSet (bytes_one X)" '(Lsyl ws_seqSet w32ex_oneSeq))
		(theorem F bwr_byC ((bound o x p set) (A (wff o x p)) (O X P Q Y R class)) #"O = Q /\ (X = Y /\ P = R) -> (wb_by o x p A O X P <-> wb_by o x p A Q Y R)"
			(proof (by congr)))
		(theorem F bwr_item ((G wff) (bound o x p v set) (A (wff o x p)) (O X P class) (Q wff) (c #"o = O /\ (x = X /\ p = P) -> (A <-> Q)")
				(ho #"G -> xSet O") (hx #"G -> xSet X") (hp #"G -> xSet P") (h #"G -> Q"))
			#"G -> wb_by o v p (E. x (v = bytes_one x /\ A)) O (bytes_one X) P"
			(get-names '((o ho) (v (Lsyl bwr_oneSet hx)) (p hp)) (λ (lf eq)
				`(iand (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))
					,(get-names `((x (Lsyl hx ,(up 3)))) (λ (lf2 eq2)
						`(iand (mEqTrd ,(at 4 2) (Lsyl seq_oneCong (opsSym ,(at 4 4)))) (mpbird (Lsyl c (iand ,(at 4 1) (iand ,(at 4 4) ,(at 4 3)))) (Lsyl h ,(up 4))))))))))
		(def F local bwr_timesStep ((bound o x p set) (A (wff o x p)) (I Y class) (dummy n a b l q r set)) wff
			#"E. q Y = pr mz (pr q (pr mz q)) \/ E. n E. a E. b E. l E. q E. r ((wb_by o x p A a b q /\ pr n (pr q (pr l r)) e. I) /\ Y = pr (ms n) (pr a (pr (w32_cat b l) r)))")
		(theorem F bwr_timesC ((bound o x p set) (A (wff o x p)) (I J Y Z class)) #"I = J /\ Y = Z -> (bwr_timesStep o x p A I Y <-> bwr_timesStep o x p A J Z)"
			(proof (by congr)))
		(theorem F bwr_timesAt ((bound o x p set) (A (wff o x p)) (i y set)) #"iterEdge i y (wb_timesRule o x p A) <-> bwr_timesStep o x p A i y"
			(with-dummies (n a b l q r) `(!! relationAt i1 y1 (exp (Lsyl bwr_timesC ,edge)))))
		(theorem F bwr_times0 ((G wff) (bound o x p set) (A (wff o x p)) (Q class) (hq #"G -> xSet Q"))
			#"G -> wb_ind (wb_timesRule o x p A) (pr mz (pr Q (pr mz Q)))"
			(with-dummies (n a b l r)
				`(!! bwr_in0 i y bwr_timesAt (Lsyl bwr_timesC (iand ,same Lid)) ,(sets `(La1i ,(num 0)) 'hq `(La1i ,(num 0)) 'hq)
					(orld ,(get-names '((q hq)) (λ (lf eq) (lf '(= (pr mz (pr Q (pr mz Q))) (pr mz (pr q (pr mz q)))) same)))))))
		(theorem F bwr_times1 ((G wff) (bound o x p set) (A (wff o x p)) (N O B L C Q P class) (hn #"G -> pNat N") (ho #"G -> xSet O") (hb #"G -> xSet B")
				(hl #"G -> xSet L") (hc #"G -> xSet C") (hq #"G -> xSet Q") (hp #"G -> xSet P") (e #"G -> w32_cat B L = C")
				(h #"G -> wb_by o x p A O B Q") (r #"G -> wb_ind (wb_timesRule o x p A) (pr N (pr Q (pr L P)))"))
			#"G -> wb_ind (wb_timesRule o x p A) (pr (ms N) (pr O (pr C P)))"
			`(!! bwr_in1 i x1 y bwr_timesAt (Lsyl bwr_timesC (iand ,same Lid)) r ,(sets '(Lsyl bwr_natSet (Lsyl pSuccNat hn)) 'ho 'hc 'hp)
				(orrd ,(get-names (under 1 `((n ,(nat-of 'hn)) (a ho) (b hb) (l hl) (q hq) (r hp))) (λ (lf eq)
					`(iand (iand (mpbird (Lsyl bwr_byC (iand ,(at 6 2) (iand ,(at 6 3) ,(at 6 5)))) (Lsyl h ,(up 7))) ,(lf '(wcel (pr n (pr q (pr l r))) i) 'anr))
						(sylc xPairEq (opsSym (Lsyl Tsuceq ,(at 6 1)))
							(sylc xPairEq (opsSym ,(at 6 2))
								(sylc xPairEq (opsSym (mEqTrd (Lsyl congr_w32_cat (iand ,(at 6 3) ,(at 6 4))) (Lsyl e ,(up 7)))) (opsSym ,(at 6 6)))))))))))
		(theorem F bwr_lists ((G wff) (bound o x p set) (A (wff o x p)) (N O X Q P class) (hn #"G -> xSet N") (hq #"G -> xSet Q") (h #"G -> wb_u u20 O N Q")
				(r #"G -> wb_ind (wb_timesRule o x p A) (pr N (pr Q (pr X P)))"))
			#"G -> wb_lists o x p A O X P"
			(get-names '((n hn) (q hq)) (λ (lf eq)
				`(iand ,(lf '(wb_u u20 O n q) 'h) (mpbird (Lsyl sx_indCong (sylc xPairEq ,(at 2 1) (sylc xPairEq ,(at 2 2) ,same))) (Lsyl r ,(up 2)))))))
		(theorem F bwr_sized ((G wff) (bound o x p set) (A (wff o x p)) (N O X Q P class) (hn #"G -> xSet N") (hq #"G -> xSet Q") (h #"G -> wb_u u20 O N Q")
				(r #"G -> wb_by o x p A Q X P") (l #"G -> pAdd N (w32_len P) = w32_len Q"))
			#"G -> wb_sized o x p A O X P"
			(get-names '((n hn) (q hq)) (λ (lf eq)
				`(iand ,(lf '(wb_u u20 O n q) 'h)
					(iand (mpbird (Lsyl bwr_byC (iand ,(at 2 2) (iand ,same ,same))) (Lsyl r ,(up 2))) ,(lf '(= (pAdd n (w32_len P)) (w32_len q)) 'l))))))
		(theorem F bwr_sizedC ((bound o x p set) (A (wff o x p)) (O Q X P class)) #"O = Q -> (wb_sized o x p A O X P <-> wb_sized o x p A Q X P)" (proof (by congr)))
		(theorem F bwr_section ((G wff) (bound o x p set) (A (wff o x p)) (N O X Q P class) (hq #"G -> xSet Q") (h #"G -> wb_byte O N Q")
				(r #"G -> wb_sized o x p A Q X P"))
			#"G -> wb_section o x p N A O X P"
			(get-names '((q hq)) (λ (lf eq) `(iand ,(lf '(wb_byte O N q) 'h) (mpbird (Lsyl bwr_sizedC anr) (Lsyl r anl))))))

		# -- Code
		(def F local bwr_codeStep ((I Y class) (dummy z o p q r s t c d a b set)) wff
			#"E. z E. o E. c E. p (Y = pr z (pr o (pr c p)) /\ ((z = wb_else \/ z = wb_end) /\ (wb_byte o z p /\ c = mz) \/ E. a E. q E. d ((wb_instr o a q /\ pr z (pr q (pr d p)) e. I) /\ c = seq_cons a d) \/ E. q E. r E. s E. t E. a E. b E. d (((wb_byte o u4 q /\ wb_byte q u40 r) /\ (pr wb_else (pr r (pr a s)) e. I /\ (pr wb_end (pr s (pr b t)) e. I /\ pr z (pr t (pr d p)) e. I))) /\ c = seq_cons (w32_if (w32_sig mz mz) a b) d)))")
		(theorem F bwr_codeC ((I J Y Z class)) #"I = J /\ Y = Z -> (bwr_codeStep I Y <-> bwr_codeStep J Z)" (proof (by congr)))
		(theorem F bwr_codeAt ((i y set)) #"iterEdge i y wb_codeRule <-> bwr_codeStep i y"
			(with-dummies (z o p q r s t c d a b) `(!! relationAt i1 y1 (exp (Lsyl bwr_codeC ,edge)))))
		(define code-tuple '(= (pr Z (pr O (pr C P))) (pr z (pr o (pr c p)))))
		(define code-sets (sets 'hz 'ho 'hc 'hp))
		(define bound-code '((z hz) (o ho) (c hc) (p hp)))
		(theorem F bwr_codeEnd ((G wff) (Z O P C class)(hz #"G -> xSet Z") (ho #"G -> xSet O") (hc #"G -> xSet C") (hp #"G -> xSet P")
				(k #"G -> Z = wb_else \/ Z = wb_end") (h #"G -> wb_byte O Z P") (e #"G -> C = mz"))
			#"G -> wb_ind wb_codeRule (pr Z (pr O (pr C P)))"
			(with-dummies (q r s t d a b)
				`(!! bwr_in0 i y bwr_codeAt (Lsyl bwr_codeC (iand ,same Lid)) ,code-sets
					,(get-names bound-code (λ (lf eq)
						`(iand ,(lf code-tuple same)
							(orld (orld ,(lf '(and (or (= z wb_else) (= z wb_end)) (and (wb_byte o z p) (= c mz))) '(iand k (iand h e)))))))))))
		(theorem F bwr_codeOne ((G wff) (Z O P C A Q D class)(hz #"G -> xSet Z") (ho #"G -> xSet O") (hc #"G -> xSet C") (hp #"G -> xSet P")
				(ha #"G -> xSet A") (hq #"G -> xSet Q") (hd #"G -> xSet D") (h #"G -> wb_instr O A Q")
				(n #"G -> wb_ind wb_codeRule (pr Z (pr Q (pr D P)))") (e #"G -> C = seq_cons A D"))
			#"G -> wb_ind wb_codeRule (pr Z (pr O (pr C P)))"
			(with-dummies (r s t b)
				`(!! bwr_in1 i x1 y bwr_codeAt (Lsyl bwr_codeC (iand ,same Lid)) n ,code-sets
					,(get-names (under 1 bound-code) (λ (lf eq)
						`(iand ,(lf code-tuple same)
							(orld (orrd ,(get-more (behind '(z o c p)) (under 5 '((a ha) (q hq) (d hd))) (λ (lf2 eq2)
								(lf2 '(and (and (wb_instr o a q) (wcel (pr z (pr q (pr d p))) i)) (= c (seq_cons a d)))
									`(iand (iand (Lsyl h ,(up 5)) (Lsyl anr ,(up 4))) (Lsyl e ,(up 5))))))))))))))
		(theorem F bwr_codeIf ((G wff) (Z O P C Q R S T A B D class)(hz #"G -> xSet Z") (ho #"G -> xSet O") (hc #"G -> xSet C")
				(hp #"G -> xSet P") (hq #"G -> xSet Q") (hr #"G -> xSet R") (hs #"G -> xSet S") (ht #"G -> xSet T")
				(ha #"G -> xSet A") (hb #"G -> xSet B") (hd #"G -> xSet D") (h1 #"G -> wb_byte O u4 Q") (h2 #"G -> wb_byte Q u40 R")
				(na #"G -> wb_ind wb_codeRule (pr wb_else (pr R (pr A S)))") (nb #"G -> wb_ind wb_codeRule (pr wb_end (pr S (pr B T)))")
				(nd #"G -> wb_ind wb_codeRule (pr Z (pr T (pr D P)))") (e #"G -> C = seq_cons (w32_if (w32_sig mz mz) A B) D"))
			#"G -> wb_ind wb_codeRule (pr Z (pr O (pr C P)))"
			`(!! bwr_in3 i x1 x2 x3 y bwr_codeAt (Lsyl bwr_codeC (iand ,same Lid)) na nb nd ,code-sets
				,(get-names (under 1 bound-code) (λ (lf eq)
					`(iand ,(lf code-tuple same)
						(orrd ,(get-more (behind '(z o c p)) (under 5 '((q hq) (r hr) (s hs) (t ht) (a ha) (b hb) (d hd))) (λ (lf2 eq2)
							(lf2 '(and (and (and (wb_byte o u4 q) (wb_byte q u40 r))
										(and (wcel (pr wb_else (pr r (pr a s))) i) (and (wcel (pr wb_end (pr s (pr b t))) i) (wcel (pr z (pr t (pr d p))) i))))
									(= c (seq_cons (w32_if (w32_sig mz mz) a b) d)))
								`(iand (iand (iand (Lsyl h1 ,(up 5)) (Lsyl h2 ,(up 5))) (Lsyl anr ,(up 4))) (Lsyl e ,(up 5))))))))))))))
