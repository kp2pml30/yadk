# The binary format read from its definitions: 1 rule per item, that octets begin with it when their parts do
(define-library (backend wasm proof reads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source steps) wits)
		(only (backend wasm proof items) add sm spares closed)
		(prefix (only (backend wasm proof one-module) F) backend/wasm/proof/one-module:)
		(prefix (only (model wasm wasm32 example vec) F) model/wasm/wasm32/example/vec:)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:))
	(export F cong)
	(begin
		(define F (unit "backend/wasm/proof/reads"))
		(import-unit F backend/wasm/proof/one-module:F)
		(import-unit F model/wasm/wasm32/example/vec:F)

		# -- A rule: PROOF of `SAYS` for sets, as F for any classes that are sets. The names of A stay
		(define (conj ps) (let ((r (reverse ps))) (fold (λ (t p) `(iand ,p ,t)) (car r) (cdr r))))
		(define (big x) (string->symbol (list->string (map (λ (c) (- c 32)) (string->list (symbol->string x))))))
		(define (rule-with u f binders names says proof)
			(lets ((small (apply says names)) (large (apply says (map big names)))
					(eqs (map (λ (x) (str x " = " (big x))) names)) (k (length names))
					(all (let ((r (reverse eqs))) (fold (λ (t e) (str e " /\\ (" t ")")) (car r) (cdr r))))
					(set (λ (x) (sm "h" x))))
				(add
					(add
						(add u (sm f 'S) (append binders (list (cons 'bound (append names '(set))))) small proof)
						(sm f 'C) (append binders (list (append names '(set)) (append (map big names) '(class))))
						(str all " -> ((" small ") <-> (" large "))") '(:steps (by congr)))
					(sm f) (append binders (list (append (map big names) '(class))) (map (λ (x) (list (set x) (str "xSet " (big x)))) names))
					large
					(closed (wits (map (λ (x) (list x (set x))) names)
							`(mpbid (Lsyl ,(sm f 'C) ,(conj (map (λ (i) (at k i)) (iota 1 1 (+ k 1))))) (La1i ,(sm f 'S))))))))
		(define (rule u f names says proof) (rule-with u f '() names says proof))

		# -- Numbers
		(theorem F wrFin ((y set) (bound n set)) #"pNat y -> finiteNat y" '(!! eex n (mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(define (fin p) `(Lsyl (!! wrFin n1) ,p))
		(theorem F wrByteC ((O B P R C Q class)) #"O = R /\ (B = C /\ P = Q) -> (wb_byte O B P <-> wb_byte R C Q)" (proof (by congr)))
		(theorem F wrPrC0 ((S T A B class)) #"S = T -> pr (pr S A) B = pr (pr T A) B" (proof (by congr)))
		# Y by a rule with the edges AT, from nothing or from X that is derived: BODY has Y as the last fact, and before it X as `have`
		(define (from-none set at body) `(Lmpd (La1i ,set) (!! sx_indI0c y1 (exp (!! iald i1 (Lsyl (bi2i ,at) ,body))))))
		(define (from-one set ind at body) `(Lmpd (La1i ,set) (Lmpd ,ind (!! sx_indI1c x1 y1 (exp (exp (!! iald i1 (exp (Lsyl (bi2i ,at) ,body)))))))))
		(define have `(Lsyl smMem (iand ,(at 3 1) anr)))
		(define F (rule F "wrLast" '(n o x p)
				(λ (n o x p) (str "(wb_byte " o " " x " " p " /\\ paLT " x " u80) /\\ ((pNat " n " /\\ pNat " x ") /\\ paLT " x " (pow2 " n ")) -> sx_ind wb_lebRule (pr (pr mz " n ") (pr " o " (pr " x " " p ")))"))
				(with-dummies (u v w) (from-none (tset '((0 . n) o x . p)) 'woLebAt
					(wits `((s ,(num-set 0)) (b (! xSetS x)) (q (! xSetS p)))
						(lets ((g (up 4)) (s= (at 4 2)) (b= (at 4 3)) (q= (at 4 4)))
							(ex '(s n o x p b q)
								`(iand
									(iand ,(tr (at 4 1) `(Lsyl wrPrC0 ,(sym s=)))
										(iand (iand ,(fin (fst (fst (snd g)))) ,(fin (snd (fst (snd g))))) (mpbird (Lsyl wrByteC (iand ,refl (iand ,b= ,q=))) ,(fst (fst g)))))
									(orld (iand
											(iand (mpbird (Lsyl word_ltCongL ,b=) ,(snd (fst g)))
												(orld (iand ,s= (iand (mpbird (Lsyl word_ltCongL ,b=) ,(snd (snd g))) ,(sym b=)))))
											,(sym q=)))))))))))
		(define F (rule F "wrLastI" '(j n o x p)
				(λ (j n o x p) (str "(wb_byte " o " " x " " p " /\\ (paLT " x " u40 /\\ paLT " x " u80)) /\\ (((pNat " j " /\\ pNat " n ") /\\ ms " j " = " n ") /\\ (pNat " x
						" /\\ paLT " x " (pow2 " j "))) -> sx_ind wb_lebRule (pr (pr u1 " n ") (pr " o " (pr " x " " p ")))"))
				(with-dummies (u v) (from-none (tset '((1 . n) o x . p)) 'woLebAt
					(wits `((s ,(num-set 1)) (b (! xSetS x)) (q (! xSetS p)))
						(lets ((g (up 4)) (s= (at 4 2)) (b= (at 4 3)) (q= (at 4 4)) (lt (λ (p) `(mpbird (Lsyl word_ltCongL ,b=) ,p))) (nats (fst (fst (snd g)))))
							(ex '(s n o x p b q)
								`(iand
									(iand ,(tr (at 4 1) `(Lsyl wrPrC0 ,(sym s=)))
										(iand (iand ,(fin (snd nats)) ,(fin (fst (snd (snd g))))) (mpbird (Lsyl wrByteC (iand ,refl (iand ,b= ,q=))) ,(fst (fst g)))))
									(orld (iand
											(iand ,(lt (snd (snd (fst g))))
												(orrd (iand ,s= ,(ex '(j)
													`(iand (iand ,(fin (fst nats)) ,(snd (fst (snd g))))
														(orld (iand (iand ,(lt (fst (snd (fst g)))) ,(lt (snd (snd (snd g))))) ,(sym b=))))))))
											,(sym q=)))))))))))
		(define F (rule F "wrMore" '(s n j o b q m x p)
				(λ (s n j o b q m x p) (str "((wb_byte " o " " b " " q " /\\ ~ paLT " b " u80) /\\ ((pNat " n " /\\ pNat " x ") /\\ ((pNat " j " /\\ ~ " j " = mz) /\\ pAdd " j
						" wb_7 = " n "))) /\\ (sx_ind wb_lebRule (pr (pr " s " " j ") (pr " q " (pr " m " " p "))) /\\ pAdd " x " u80 = pAdd (pMul u80 " m ") " b
						") -> sx_ind wb_lebRule (pr (pr " s " " n ") (pr " o " (pr " x " " p ")))"))
				(from-one (tset '((s . n) o x . p)) (fst 'anr) 'woLebAt
					(let ((g (fst (up 3))) (k (snd (up 3))))
						(ex '(s n o x p b q)
							`(iand
								(iand ,(at 3 2) (iand (iand ,(fin (fst (fst (snd g)))) ,(fin (snd (fst (snd g))))) ,(fst (fst g))))
								(orrd (iand ,(snd (fst g)) ,(ex '(j m)
									`(iand (iand (iand ,(fin (fst (fst (snd (snd g))))) ,(snd (fst (snd (snd g))))) ,(snd (snd (snd g))))
										(iand ,have ,(snd k))))))))))))

		(define (xpair a b) `(sylc xPairEq ,a ,b))

		# -- Lists
		(define A '((bound o x p set) (W (wff o x p))))
		(define (times y) (str "sx_ind (wb_timesRule o x p W) " y))
		(define F (rule-with F "wrNone" A '(q r) (λ (q r) (str q " = " r " -> " (times (str "(pr mz (pr " q " (pr mz " r ")))"))))
				(with-dummies (n1 n2 n3 n4 n5) (from-none (tset '(0 q 0 . r)) 'woTimesAt `(orld ,(ex '(q) (tr 'anr (xpair refl (xpair refl (xpair refl (sym 'anl)))))))))))
		(define F (rule-with F "wrNext" A '(n a b l q r)
				(λ (n a b l q r) (str "wb_by o x p W " a " " b " " q " /\\ " (times (str "(pr " n " (pr " q " (pr " l " " r ")))")) " -> "
						(times (str "(pr (ms " n ") (pr " a " (pr (w32_cat " b " " l ") " r ")))"))))
				(from-one '(xSetP (woMsSet xSetS) (xSetP xSetS (xSetP (woCatSet xSetS xSetS) xSetS))) 'anr 'woTimesAt
					`(orrd ,(ex '(n a b l q r) `(iand (iand (Lsyl woByRel ,(fst (up 3))) ,have) ,(at 3 2)))))))
		(define F (rule-with F "wrLists" A '(n a l q r)
				(λ (n a l q r) (str "wb_u u20 " a " " n " " q " /\\ " (times (str "(pr " n " (pr " q " (pr " l " " r ")))")) " -> wb_lists o x p W " a " " l " " r))
				(ex '(n q) 'Lid)))
		(define F (rule-with F "wrSized" A '(a n q c r)
				(λ (a n q c r) (str "wb_u u20 " a " " n " " q " /\\ (wb_by o x p W " q " " c " " r " /\\ pAdd " n " (w32_len " r ") = w32_len " q ") -> wb_sized o x p W " a " " c " " r))
				(ex '(n q) 'Lid)))
		(define F (rule-with F "wrSection" A '(a k q c r)
				(λ (a k q c r) (str "wb_byte " a " " k " " q " /\\ wb_sized o x p W " q " " c " " r " -> wb_section o x p " k " W " a " " c " " r))
				(ex '(q) 'Lid)))

		# -- Items of a list: A by its text for o x p, that it follows the equality of all 3, and A as an item, alone and as a vector of 1
		(define (cong u f names say)
			(add u f (list (append '(bound o x p) names '(set)) '(O X P class))
				(str "o = O /\\ (x = X /\\ p = P) -> (" (say "o" "x" "p") " <-> " (say "O" "X" "P") ")") '(:steps (by congr))))
		(define eqs3 `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
		(theorem F wrOneC ((X Y class)) #"X = Y -> bytes_one X = bytes_one Y" (proof (by congr)))
		(theorem F wrPlain ((bound o x p set) (A (wff o x p)) (B wff) (O X P class)
				(c #"o = O /\ (x = X /\ p = P) -> (A <-> B)") (ho #"xSet O") (hx #"xSet X") (hp #"xSet P") (b #"B"))
			#"wb_by o x p A O X P"
			(closed `(!! xPut o ho (!! xPut x hx (!! xPut p hp (iand ,eqs3 (mpbird (Lsyl c ,eqs3) (La1i b))))))))
		(theorem F wrOne ((bound o x p v set) (A (wff o x p)) (B wff) (O X P class)
				(c #"o = O /\ (x = X /\ p = P) -> (A <-> B)") (ho #"xSet O") (hx #"xSet X") (hp #"xSet P") (b #"B"))
			#"wb_by o v p (E. x (v = bytes_one x /\ A)) O (bytes_one X) P"
			(closed `(!! xPut o ho (!! xPut v (xOneSet hx) (!! xPut p hp (iand ,eqs3
							(!! xPut x hx (iand ,(tr (at 4 2) (sym '(Lsyl wrOneC anr)))
								(mpbird (Lsyl c (iand ,(at 4 1) (iand anr ,(at 4 3)))) (La1i b))))))))))
		(def F local wrItems ((bound o x p set) (A (wff o x p)) (N O X P class) (dummy v set)) wff
			#"sx_ind (wb_timesRule o v p (E. x (v = bytes_one x /\ A))) (pr N (pr O (pr X P)))")
		(theorem F wrOneCat ((X S class) (x #"xSet X")) #"w32_cat (bytes_one X) S = seq_cons X S"
			'(ws_catEq mEqId (mEqTr (mEqTr (ws_lenEq (Teqcom (w32ex_consOne x))) (ax_mp (w32ex_consSeq x seq_emptySeq) w32ex_lenOf)) mEqId) mEqId))

		(theorem F wrNil ((bound o x p set) (A (wff o x p)) (Q class) (q #"xSet Q")) #"wrItems o x p A mz Q mz Q" (with-dummies (v) '(ax_mp mEqId (wrNone q q))))
		(theorem F wrItemsC ((bound o x p set) (A (wff o x p)) (M N O X Y P class))
			#"M = N /\ X = Y -> (wrItems o x p A M O X P <-> wrItems o x p A N O Y P)" (proof (by congr)))
		(theorem F wrCons ((bound o x p set) (A (wff o x p)) (B wff) (N M O X Q L P class)
				(c #"o = O /\ (x = X /\ p = Q) -> (A <-> B)") (m #"ms N = M")
				(hn #"xSet N") (ho #"xSet O") (hx #"xSet X") (hq #"xSet Q") (hl #"xSet L") (hp #"xSet P")
				(b #"B") (r #"wrItems o x p A N Q L P"))
			#"wrItems o x p A M O (seq_cons X L) P"
			'(ax_mp (ax_mp (iani (!! wrOne o x p v c ho hx hq b) r) (wrNext hn ho (xOneSet hx) hl hq hp)) (bi1i (ax_mp (iani m (wrOneCat hx)) wrItemsC))))
		(theorem F wrList ((bound o x p set) (A (wff o x p)) (N O X Q P class)
				(hn #"xSet N") (ho #"xSet O") (hx #"xSet X") (hq #"xSet Q") (hp #"xSet P")
				(n #"wb_u u20 O N Q") (r #"wrItems o x p A N Q X P"))
			#"wb_list o x p A O X P"
			(with-dummies (v) '(ax_mp (iani n r) (wrLists hn ho hx hq hp))))
		(theorem F wrSec ((bound o x p set) (A (wff o x p)) (B wff) (K N O Q R X P class)
				(c #"o = R /\ (x = X /\ p = P) -> (A <-> B)")
				(hk #"xSet K") (hn #"xSet N") (ho #"xSet O") (hq #"xSet Q") (hr #"xSet R") (hx #"xSet X") (hp #"xSet P")
				(k #"wb_byte O K Q") (n #"wb_u u20 Q N R") (b #"B") (l #"pAdd N (w32_len P) = w32_len R"))
			#"wb_section o x p K A O X P"
			'(ax_mp (iani k (ax_mp (iani n (iani (!! wrPlain o x p c hr hx hp b) l)) (wrSized hq hn hr hx hp))) (wrSection ho hk hq hx hp)))

		# -- The items. An item X is given by an equation, as the names of its parts are bound in the definitions
		(define E3 '((bound e f h set)))
		(define F (rule F "wrV32" '(o p) (λ (o p) (str "wb_byte " o " (wb_x wb_7 wb_f) " p " -> wb_valtype " o " u20 " p)) `(orld (iand Lid ,refl))))
		(define F (rule F "wrV64" '(o p) (λ (o p) (str "wb_byte " o " (wb_x wb_7 wb_e) " p " -> wb_valtype " o " u40 " p)) `(orrd (iand Lid ,refl))))
		(define types "wb_list e f h (wb_valtype e f h) ")
		(define F (rule-with F "wrType" E3 '(a b q r o x p)
				(λ (a b q r o x p) (str "((wb_byte " o " (wb_x wb_6 mz) " q " /\\ " types q " " a " " r ") /\\ (" types r " " b " " p " /\\ " x " = w32_sig " a " " b ")) -> wb_functype " o " " x " " p))
				(ex '(a b q r) 'Lid)))
		(define F (rule F "wrImport" '(m n j q r s o x p)
				(λ (m n j q r s o x p) (str "(wb_name " o " " m " " q " /\\ wb_name " q " " n " " r ") /\\ (wb_byte " r " mz " s " /\\ wb_u u20 " s " " j " " p ") /\\ " x " = w32_import " m " " n " " j
						" -> wb_import " o " " x " " p))
				(ex '(m n j q r s) 'Lid)))
		(define F (rule F "wrTable" '(q r o n p)
				(λ (q r o n p) (str "(wb_byte " o " (wb_x wb_7 mz) " q " /\\ wb_byte " q " mz " r ") /\\ wb_u u40 " r " " n " " p " -> wb_table " o " " n " " p)) (ex '(q r) 'Lid)))
		(define F (rule F "wrMem" '(q o n p) (λ (q o n p) (str "wb_byte " o " mz " q " /\\ wb_u u40 " q " " n " " p " -> wb_mem " o " " n " " p)) (ex '(q) 'Lid)))
		(define F (rule F "wrExport" '(n k j q r o x p)
				(λ (n k j q r o x p) (str "(wb_name " o " " n " " q " /\\ (wb_byte " q " " k " " r " /\\ paLT " k " u4)) /\\ (wb_u u20 " r " " j " " p " /\\ " x " = w32_export " n " " k " " j ") -> wb_export " o " " x " " p))
				(ex '(n k j q r) 'Lid)))
		(define (somes o x p) (str "E. g (wb_u u20 " o " g " p " /\\ " x " = w32_some g)"))
		(theorem F wrSomeE ((O X P F G class)) #"F = G -> (wb_u u20 O F P /\ X = w32_some F <-> wb_u u20 O G P /\ X = w32_some G)" (proof (by congr)))
		(define F (rule-with F "wrSome" '((bound g set)) '(f o x p) (λ (f o x p) (str "wb_u u20 " o " " f " " p " /\\ " x " = w32_some " f " -> " (somes o x p)))
				'(!! xPut g xSetS (mpbird (Lsyl wrSomeE anr) anl))))
		(define F (rule-with F "wrElem" '((bound e f h g set)) '(a l q r o x p)
				(λ (a l q r o x p) (str "(wb_u u20 " o " mz " q " /\\ wb_expr " q " (bytes_one (w32_const u20 " a ")) " r ") /\\ (wb_list e f h (" (somes "e" "f" "h") ") " r " " l " " p " /\\ " x " = w32_segment " a " " l
						") -> wb_elem " o " " x " " p))
				(ex '(a l q r) 'Lid)))
		(define F (rule F "wrLocals" '(n t q o x p)
				(λ (n t q o x p) (str "(wb_u u20 " o " " n " " q " /\\ wb_valtype " q " " t " " p ") /\\ " x " = seq_rep " t " " n " -> wb_locals " o " " x " " p)) (ex '(n t q) 'Lid)))
		(define F (rule-with F "wrFunc" E3 '(l c q o x p)
				(λ (l c q o x p) (str "(wb_lists e f h (wb_locals e f h) " o " " l " " q " /\\ wb_expr " q " " c " " p ") /\\ " x " = pr " l " " c " -> wb_func " o " " x " " p)) (ex '(l c q) 'Lid)))
		(define F (rule-with F "wrCode" E3 '(o x p) (λ (o x p) (str "wb_sized e f h (wb_func e f h) " o " " x " " p " -> wb_code " o " " x " " p)) 'Lid))

		# -- Instructions
		(define F (rule F "wrPlainI" '(b q i o p) (λ (b q i o p) (str "wb_byte " o " " b " " q " /\\ (wb_plain " b " " i " /\\ " p " = " q ") -> wb_instr " o " " i " " p))
				(with-dummies (d1 d2 d3) (ex '(b q) `(iand anl (orld (orld (orld (orld anr)))))))))
		(define F (rule F "wrIndexed" '(b q x i o p) (λ (b q x i o p) (str "wb_byte " o " " b " " q " /\\ (wb_u u20 " q " " x " " p " /\\ wb_indexed " b " " x " " i ") -> wb_instr " o " " i " " p))
				(with-dummies (d1 d2) (ex '(b q) `(iand anl (orld (orld (orld (orrd ,(ex '(x) 'anr))))))))))
		(define F (rule F "wrConst" '(b q x i o p) (λ (b q x i o p) (str "wb_byte " o " " b " " q " /\\ (" b " = wb_x u4 u1 /\\ (wb_i u20 " q " " x " " p " /\\ " i " = w32_const u20 " x ") \\/ "
						b " = wb_x u4 u2 /\\ (wb_i u40 " q " " x " " p " /\\ " i " = w32_const u40 " x ")) -> wb_instr " o " " i " " p))
				(with-dummies (d1 d2) (ex '(b q) `(iand anl (orld (orld (orrd ,(ex '(x) 'anr)))))))))
		(theorem F wrCodeEqC ((Z O C D P class)) #"C = D -> pr Z (pr O (pr C P)) = pr Z (pr O (pr D P))" (proof (by congr)))
		(define (code z o c p) (str "sx_ind wb_codeRule (pr " z " (pr " o " (pr " c " " p ")))"))
		(define F (rule F "wrCodeEnd" '(z o p) (λ (z o p) (str "(" z " = wb_else \\/ " z " = wb_end) /\\ wb_byte " o " " z " " p " -> " (code z o "mz" p)))
				(with-dummies ,(spares 7) (from-none (tset '(z o 0 . p)) 'woCodeAt
					(wits `((c ,(num-set 0))) (ex '(z o c p) `(iand ,(tr (at 2 1) `(Lsyl wrCodeEqC ,(sym (at 2 2)))) (orld (orld (iand ,(fst (up 2)) (iand ,(snd (up 2)) ,(at 2 2))))))))))))
		(define F (rule F "wrCodeCons" '(z o a q d c p)
				(λ (z o a q d c p) (str "wb_instr " o " " a " " q " /\\ (" (code z q d p) " /\\ " c " = seq_cons " a " " d ") -> " (code z o c p)))
				(with-dummies ,(spares 4) (from-one (tset '(z o c . p)) (fst 'anr) 'woCodeAt
					(ex '(z o c p) `(iand ,(at 3 2) (orld (orrd ,(ex '(a q d) `(iand (iand ,(fst (up 3)) ,have) ,(snd (snd (up 3)))))))))))))
		# derived by a step with 3 premises
		(def F local wrStep3 ((R class) (a b e y set) (dummy i set)) wff #"A. i ((a es. i /\ b es. i) /\ e es. i -> iterEdge i y R)")
		(theorem F wrInStep3 ((R class) (c e u d a b h set) (bound y i set))
			#"((((incl c d /\ incl e d) /\ incl u d) /\ y es. d) /\ ((sx_in R c a /\ sx_in R e b) /\ sx_in R u h)) /\ wrStep3 R a b h y -> sx_in R d y"
			(lets ((k (fst (fst (up 1)))) (s (snd (fst (up 1)))) (i (fst k))
					(least (λ (in incl) `(sylc sx_inLeast ,in (sylc sx_lcDown ,incl anr)))))
				`(iand ,(snd (fst 'anl)) (!! iald i (exp (sxn_syl3 sx_lcAt anr ,(snd k) (Lmpd
								(iand (iand ,(least (fst (fst s)) (fst (fst i))) ,(least (snd (fst s)) (snd (fst i)))) ,(least (snd s) (snd i)))
								(Lsyl (!! eal i) ,(snd (up 1))))))))))
		(theorem F wrI3 ((R class) (a b h set) (bound y set)) #"((sx_ind R a /\ sx_ind R b) /\ sx_ind R h) /\ wrStep3 R a b h y -> sx_ind R y"
			(let ((in (λ (p) `(Lsyl (bi1i sx_indS) ,p))))
				`(!! opsUse c ,(in (fst (fst 'anl))) (!! opsUse e ,(in (snd (fst (up 2)))) (!! opsUse k ,(in (snd (up 3)))
							(!! opsUse u (La1i (! ws_hull2 c e u)) (!! opsUse w (La1i (! ws_hull2 u k w)) (!! opsUse d (La1i (! hullExists w y d))
										(Lsyl sx_indOf (Lsyl (!! wrInStep3 y i) (iand (iand
														(iand (iand (iand
																	(sylc ws_inclTr ,(fst (at 6 4)) (sylc ws_inclTr ,(fst (at 6 5)) ,(fst (at 6 6))))
																	(sylc ws_inclTr ,(snd (at 6 4)) (sylc ws_inclTr ,(fst (at 6 5)) ,(fst (at 6 6)))))
																(sylc ws_inclTr ,(snd (at 6 5)) ,(fst (at 6 6))))
															,(snd (at 6 6)))
														(iand (iand ,(at 6 1) ,(at 6 2)) ,(at 6 3)))
													,(snd (up 6)))))))))))))
		(theorem F wrEl ((x i set) (T class)) #"T = x /\ x es. i -> T e. i" `(Lsyl smMem (iand ,(sym 'anl) anr)))
		(define F (rule F "wrCodeIf" '(z o q r a s b t d c p)
				(λ (z o q r a s b t d c p) (str "((wb_byte " o " u4 " q " /\\ wb_byte " q " u40 " r ") /\\ " c " = seq_cons (w32_if (w32_sig mz mz) " a " " b ") " d ") /\\ (("
						(code "wb_else" r a s) " /\\ " (code "wb_end" s b t) ") /\\ " (code z t d p) ") -> " (code z o c p)))
				(let ()
					(wits (list (list 'k1 (tset '(5 r a . s))) (list 'l1 (tset '(11 s b . t))) (list 'm1 (tset '(z t d . p))) (list 'y1 (tset '(z o c . p))))
						(lets ((g (up 5)) (is (λ (n p) `(mpbird (Lsyl sx_indCong ,(at 4 n)) ,p))) (r (snd (up 4)))
								(in (λ (n p) `(Lsyl wrEl (iand ,(sym (at 5 n)) ,p)))) (m (at 5 5)))
							`(mpbid (Lsyl sx_indCong ,(at 4 4)) (Lsyl (!! wrI3 y1) (iand
										(iand (iand ,(is 1 (fst (fst r))) ,(is 2 (snd (fst r)))) ,(is 3 (snd r)))
										(!! iald i1 (exp (Lsyl (bi2i woCodeAt) ,(ex '(z o c p) `(iand ,(at 5 4) (orrd ,(ex '(q r s t a b d)
																`(iand (iand ,(fst (fst g)) (iand ,(in 1 (fst (fst m))) (iand ,(in 2 (snd (fst m))) ,(in 3 (snd m))))) ,(snd (fst g))))))))))))))))))

		# -- Vectors with a head, by their entries
		(def F local wrTail ((S class) (i b set) (dummy j set)) wff #"E. j (bytes_at S j b /\ pAdd (ms mz) j = i)")
		(theorem F wrConsAt ((X S class) (i b set) (bound j set)) #"bytes_at (seq_cons X S) i b <-> (i = mz /\ b = X) \/ wrTail S i b"
			'(bitr (!! bytes_catAt j) (oreq1i bytes_oneAt)))
		(theorem F wrDownL ((K I J class)) #"(pNat K /\ pNat J) /\ (pAdd (ms mz) J = I /\ paLT I (ms K)) -> paLT J K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F wrUpL ((K I J class)) #"(pNat K /\ pNat J) /\ (pAdd (ms mz) J = I /\ paLT J K) -> paLT I (ms K)" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F wrUpN ((I J class)) #"pNat J /\ pAdd (ms mz) J = I -> pNat I"
			'(mpbid (Lsyl lgNatC anr) (sylc pAddNat (La1i (pSuccNat pZeroNat)) anl)))
		(theorem F wrDown ((K class) (i j set)) #"(pNat K /\ finiteNat j) /\ (pAdd (ms mz) j = i /\ word_below (ms K) i) -> word_below K j"
			`(iand ,(snd 'anl) (Lsyl wrDownL (iand (iand ,(fst 'anl) (Lsyl indNatCv ,(snd 'anl))) (iand ,(fst 'anr) ,(snd (snd 'anr)))))))
		(theorem F wrUp ((K class) (i j set)) #"(pNat K /\ finiteNat j) /\ (pAdd (ms mz) j = i /\ word_below K j) -> word_below (ms K) i"
			(let ((j `(Lsyl indNatCv ,(snd 'anl))))
				`(iand ,(fin `(Lsyl wrUpN (iand ,j ,(fst 'anr)))) (Lsyl wrUpL (iand (iand ,(fst 'anl) ,j) (iand ,(fst 'anr) ,(snd (snd 'anr))))))))
		(theorem F wrPos ((K class)) #"pNat K -> paLT mz (ms K)" (proof (by lia)))
		(theorem F wrHead ((K class) (i set)) #"pNat K /\ i = mz -> word_below (ms K) i"
			`(iand ,(fin '(mpbird (Lsyl lgNatC anr) (La1i pZeroNat))) (mpbird (Lsyl word_ltCongL anr) (Lsyl wrPos anl))))
		# by the head and the tail of a vector with a head, as P: HEAD and, for an entry j of the tail, TAIL
		(define (at-cons p) `(Lsyl (bi1i (!! wrConsAt j)) ,p))
		(define (head-of p) `(Lsyl (bi2i (!! wrConsAt j)) (orld ,p)))
		(define (tail-of p) `(!! opsUse j anr (Lsyl (bi2i (!! wrConsAt j)) (orrd (Lsyl (!! iex j) ,p)))))
		(theorem F wrTakeAt ((X S N V K class) (i b set))
			#"seq_of S N V /\ pNat K -> (bytes_at (seq_take (seq_cons X S) (ms K)) i b <-> bytes_at (seq_cons X (seq_take S K)) i b)"
			(let ((fin-of (λ (p) `(Lsyl anl (Lsyl anl (sylc seq_bound ,(fst (up 3)) ,p))))) (k (snd (up 3))) (is (snd 'anr)))
				(let ((a `(Lsyl (bi1i seq_takeAt) ,(snd (up 2)))) (t `(Lsyl (bi1i seq_takeAt) ,(fst 'anr))))
					`(ibid
						(exp ,(cases* (at-cons (snd '(Lsyl (bi1i seq_takeAt) anr))) (head-of 'anr)
								(tail-of `(iand (Lsyl (bi2i seq_takeAt) (iand (Lsyl wrDown (iand (iand ,k ,(fin-of (fst 'anr))) (iand ,is ,(fst a)))) ,(fst 'anr))) ,is))))
						(exp (Lsyl (bi2i seq_takeAt) ,(cases* (at-cons 'anr)
									`(iand (Lsyl wrHead (iand ,(snd (up 2)) ,(fst 'anr))) ,(head-of 'anr))
									`(iand
										(!! opsUse j anr (Lsyl wrUp (iand (iand ,k ,(fst (fst t))) (iand ,is ,(fst t)))))
										,(tail-of `(iand ,(snd t) ,is))))))))))
		(theorem F wrNeg ((I class)) #"pNat I -> ~ paLT I mz" (proof (by lia)))
		(theorem F wrZero ((I class)) #"pNat I -> I = mz \/ paLT mz I"
			`(Lmpd (sylc word_compare Lid (La1i pZeroNat)) (eord
					(exp ,(cases* '(bytes_leCases (La1i pZeroNat) anr) `(orld ,(sym 'anr)) '(orrd anr))) (exp (sylc absurd (Lsyl wrNeg anl) anr)))))
		(def F local wrSucc ((i set) (dummy j set)) wff #"E. j (finiteNat j /\ pAdd (ms mz) j = i)")
		(theorem F wrPred ((i set) (bound j set)) #"finiteNat i -> i = mz \/ wrSucc i"
			`(Lmpd (Lsyl wrZero indNatCv) (eord (exp (orld anr)) (exp (orrd (!! opsUse j (Lsyl (!! woGap j) (iand (Lsyl indNatCv anl) anr))
								(Lsyl (!! iex j) (iand ,(fst 'anr) ,(tr '(La1i (Taddeq1 (Teqcom Tb10))) (snd 'anr))))))))))
		(theorem F wrRepAt ((X N class) (i b set)) #"pNat N -> (bytes_at (seq_rep X (ms N)) i b <-> bytes_at (seq_cons X (seq_rep X N)) i b)"
			(let ((r (λ (p) `(Lsyl (bi1i seq_repAt) ,p))) (is (snd 'anr)))
				(let ((a (r (snd (up 1)))))
					`(ibid
						(exp ,(cases* `(Lsyl (!! wrPred j) (Lsyl anl ,(fst (r (quote anr)))))
								(head-of `(iand anr ,(snd a)))
								(let ((a (r (snd (up 2)))))
									(tail-of `(iand (Lsyl (bi2i seq_repAt) (iand (Lsyl wrDown (iand (iand ,(up 3) ,(fst 'anr)) (iand ,is ,(fst a)))) ,(snd a))) ,is)))))
						(exp (Lsyl (bi2i seq_repAt) ,(cases* (at-cons 'anr)
									`(iand (Lsyl wrHead (iand ,(up 2) ,(fst 'anr))) ,(snd 'anr))
									(let ((t (r (fst 'anr))))
										`(!! opsUse j anr (iand (Lsyl wrUp (iand (iand ,(up 3) ,(fst (fst t))) (iand ,is ,(fst t)))) ,(snd t)))))))))))

		(theorem F wrRelC ((bound i b set) (P Q (wff i b)) (h #"P <-> Q")) #"relationClass i b P = relationClass i b Q"
			`(ax_mp tru (!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (La1i h)))))))
		(theorem F wrTakeS ((X S N V K class) (s #"seq_of S N V") (k #"pNat K")) #"seq_take (seq_cons X S) (ms K) = seq_cons X (seq_take S K)"
			(with-dummies (i b j l) '(wrRelC (bitr (bicom bytes_sliceAt) (bitr (ax_mp (iani s k) wrTakeAt) bytes_catAt)))))
		(theorem F wrRepS ((X N class) (n #"pNat N")) #"seq_rep X (ms N) = seq_cons X (seq_rep X N)"
			(with-dummies (i b j) '(wrRelC (bitr (bicom seq_repAt) (bitr (ax_mp n wrRepAt) bytes_catAt)))))
		(theorem F wrDropN ((K I J M class)) #"(pNat K /\ pNat I) /\ (pAdd (ms mz) I = J /\ pAdd K J = M) -> pAdd (ms K) I = M" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F wrDropAt ((S K class) (i b set) (k #"pNat K")) #"finiteNat i -> (bytes_at (seq_drop (seq_drop S K) (ms mz)) i b <-> bytes_at (seq_drop S (ms K)) i b)"
			`(!! opsUseNat j (sylc pAddNat (La1i (pSuccNat pZeroNat)) indNatCv) (!! opsUseNat m (sylc pAddNat (La1i k) (Lsyl indNatCv ,(fst 'anr)))
				(bitrd (sylc seq_dropIndex ,(up 2) ,(sym (snd (at 2 1)))) (bitrd (sylc seq_dropIndex ,(fst (at 2 1)) ,(sym (snd 'anr)))
					(Lsyl bicom (sylc seq_dropIndex ,(up 2) (Lsyl wrDropN (iand (iand (La1i k) (Lsyl indNatCv ,(up 2))) (iand ,(sym (snd (at 2 1))) ,(sym (snd 'anr))))))))))))
		(theorem F wrDropS ((S K class) (bound i b j set) (k #"pNat K")) #"seq_drop (seq_drop S K) (ms mz) = seq_drop S (ms K)"
			'(!! wrRelC i b (ax_mp tru (bitrd (La1i (bicom (!! seq_dropAt j))) (bitrd (seq_guardIff
								(La1i (Lsyl anl (bi1i (!! seq_dropAt j)))) (La1i (Lsyl anl (bi1i (!! seq_dropAt j)))) (La1i (wrDropAt k))) (La1i (!! seq_dropAt j)))))))

		# -- The functions of a module by the heads of their types and codes
		(def F local wrLater ((S X class) (i set) (dummy j set)) wff #"E. j ((finiteNat j /\ w32_hasAt S j X) /\ pAdd (ms mz) j = i)")
		(theorem F wrHasAtC ((S X class) (i j set)) #"i = j -> (w32_hasAt S i X <-> w32_hasAt S j X)" (proof (by congr)))
		(theorem F wrHasOf ((S X N V class) (i set)) #"seq_of S N V /\ w32_hasAt S i X -> finiteNat i"
			(open 'anr (list '(j x) (fin `(mpbid (Lsyl lgNatC ,(fst (fst (at 1 1)))) (Lsyl indNatCv (Lsyl anl (Lsyl anl (sylc seq_bound ,(fst (up 1)) ,(snd (at 1 1)))))))))))
		(theorem F wrHasCons ((X S Y N V class) (i set) (s #"seq_of S N V")) #"w32_hasAt (seq_cons X S) i Y -> (i = mz /\ Y = X) \/ wrLater S Y i"
			(open 'Lid (list '(k x)
					(lets ((h (λ (n) (at n 1))) (k= (λ (n) (fst (fst (h n))))) (x= (λ (n) (snd (fst (h n))))))
						(cases* `(Lsyl (bi1i (!! wrConsAt j)) ,(snd 'anr))
							`(orld (iand ,(tr (sym (k= 2)) (fst 'anr)) ,(tr (sym (x= 2)) (snd 'anr))))
							`(orrd (!! opsUse j anr (Lsyl (!! iex j) (iand
											(iand (Lsyl anl (Lsyl anl (sylc seq_bound (La1i s) ,(fst 'anr))))
												(!! xPut m xSetS ,(ex '(x) `(iand (iand anr ,(down (x= 3))) (mpbird (Lsyl woAtC anr) ,(down (fst 'anr)))))))
											,(tr (snd 'anr) (k= 3)))))))))))
		(theorem F wrHasHead ((X S class) (i set) (x #"xSet X")) #"i = mz -> w32_hasAt (seq_cons X S) i X"
			`(!! xPut k xSetS (!! xPut v x (iand (iand anlr anr) ,(head-of `(iand ,(tr 'anlr (up 2)) anr))))))
		(theorem F wrHasTail ((X S Y class) (i set)) #"wrLater S Y i -> w32_hasAt (seq_cons X S) i Y"
			(open 'Lid (list '(j)
					(open (snd (fst 'anr)) (list '(k v)
							`(!! xPut m xSetS ,(ex '(v) `(iand (iand anr ,(snd (fst (snd 'anl))))
										(Lsyl (bi2i (!! wrConsAt l)) (orrd ,(ex '(j) `(iand (mpbid (Lsyl woAtC ,(fst (fst (snd 'anl)))) ,(snd (snd 'anl))) ,(tr (snd (snd (up 2))) (sym 'anr))))))))))))))
		(theorem F wrNoTail ((I J class)) #"pNat J /\ pAdd (ms mz) J = I -> ~ I = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F wrSameTail ((I J K class)) #"(pNat J /\ pNat K) /\ (pAdd (ms mz) J = I /\ pAdd (ms mz) K = I) -> J = K" (proof (by lia :cert ((1 -1) (0 1)))))
		(def F local wrFn ((T C class) (i f set) (dummy t l c set)) wff #"E. t E. l E. c ((w32_hasAt T i t /\ w32_hasAt C i (pr l c)) /\ f = w32_defined t l c)")
		(theorem F wrDefinedC ((T L B X M C class)) #"T = X /\ (L = M /\ B = C) -> w32_defined T L B = w32_defined X M C" (proof (by congr)))
		(theorem F wrHasValC ((S I X Y class)) #"X = Y -> (w32_hasAt S I X <-> w32_hasAt S I Y)" (proof (by congr)))
		(theorem F wrFnHead ((T L B X Y class) (i f set) (t #"xSet T") (l #"xSet L") (b #"xSet B"))
			#"i = mz /\ f = w32_defined T L B -> wrFn (seq_cons T X) (seq_cons (pr L B) Y) i f"
			(let ((p '(xSetP l b)))
				`(!! xPut t1 t (!! xPut l1 l (!! xPut c1 b (iand
								(iand (mpbird (Lsyl wrHasValC ,(at 3 1)) (Lsyl (wrHasHead t) ,(fst (up 3))))
									(mpbird (Lsyl wrHasValC (sylc xPairEq ,(at 3 2) ,(at 3 3))) (Lsyl (wrHasHead ,p) ,(fst (up 3)))))
								,(tr (snd (up 3)) (sym `(Lsyl wrDefinedC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))))))))))
		(theorem F wrFnC ((T C class) (i f j g set)) #"i = j /\ f = g -> (wrFn T C i f <-> wrFn T C j g)" (proof (by congr)))
		(theorem F wrFnAt ((T C class) (i f set)) #"bytes_at (wb_funcs T C) i f <-> wrFn T C i f"
			(with-dummies ,(spares 3) `(!! relationAt i1 y1 @ exp @ Lsyl wrFnC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F wrFnCons ((T L B X Y N V M W class) (i f set)
				(t #"xSet T") (l #"xSet L") (b #"xSet B") (x #"seq_of X N V") (y #"seq_of Y M W"))
			#"wrFn (seq_cons T X) (seq_cons (pr L B) Y) i f <-> bytes_at (seq_cons (w32_defined T L B) (wb_funcs X Y)) i f"
			(let ((no (λ (tail zero) `(sylc absurd (Lsyl wrNoTail (iand (Lsyl indNatCv ,(fst (fst tail))) ,(snd tail))) ,zero))))
				`(ibii
					,(open 'Lid (list '(t1 l1 c1)
								(let ((is (snd 'anr)))
									(cases* `(Lsyl (wrHasCons x) ,(fst (fst 'anr)))
										(cases* `(Lsyl (wrHasCons y) ,(snd (fst (snd 'anl))))
											(let ((i `(xInjD xSetS xSetS l b ,(snd 'anr))))
												(head-of `(iand ,(fst 'anr) ,(tr (down (down is)) `(Lsyl wrDefinedC (iand ,(snd (snd (up 1))) ,i))))))
											`(!! opsUse j anr ,(no 'anr (fst (snd (up 2))))))
										(cases* `(Lsyl (wrHasCons y) ,(snd (fst (snd 'anl))))
											`(!! opsUse j ,(snd (up 1)) ,(no 'anr (fst (snd (up 1)))))
											`(!! opsUse j ,(snd (up 1)) (!! opsUse k ,(snd (up 1))
													(Lsyl (bi2i (!! wrConsAt m)) (orrd ,(ex '(j) `(iand
																	(Lsyl (bi2i wrFnAt) ,(ex '(t1 l1 c1) `(iand (iand ,(snd (fst (snd 'anl)))
																					(mpbird (Lsyl wrHasAtC (Lsyl wrSameTail (iand
																									(iand (Lsyl indNatCv ,(fst (fst (snd 'anl)))) (Lsyl indNatCv ,(fst (fst 'anr))))
																									(iand ,(snd (snd 'anl)) ,(snd 'anr)))))
																						,(snd (fst 'anr))))
																				,(downs 4 is))))
																	,(snd (snd 'anl)))))))))))))
					,(cases* `(Lsyl (bi1i (!! wrConsAt j)) Lid) '(Lsyl (wrFnHead t l b) anr)
						`(!! opsUse j anr ,(open `(Lsyl (bi1i wrFnAt) ,(fst 'anr)) (list '(t1 l1 c1)
										(let ((later (λ (h p) `(Lsyl wrHasTail (Lsyl (!! iex j) (iand (iand (Lsyl wrHasOf (iand (La1i ,h) ,p)) ,p) ,(snd (snd 'anl))))))))
											(ex '(t1 l1 c1) `(iand (iand ,(later (quote x) (fst (fst (quote anr)))) ,(later (quote y) (snd (fst (quote anr))))) ,(snd 'anr)))))))))))
		(theorem F wrFuncs ((T L B X Y N V M W class)
				(t #"xSet T") (l #"xSet L") (b #"xSet B") (x #"seq_of X N V") (y #"seq_of Y M W"))
			#"wb_funcs (seq_cons T X) (seq_cons (pr L B) Y) = seq_cons (w32_defined T L B) (wb_funcs X Y)"
			(with-dummies ,(spares 6) '(wrRelC (bitr (wrFnCons t l b x y) bytes_catAt))))
		(theorem F wrNoEdge ((i b set)) #"~ bytes_at mz i b" (with-dummies (t) '(nexi (mt anr mNoBits))))
		(theorem F wrNoneThere ((X class) (i set)) #"~ w32_hasAt mz i X"
			`(mt (!! eex k (!! eex x (Lsyl (absurd wrNoEdge) anr))) ,(ne 0 1)))
		(theorem F wrFuncsNil ((bound i f t set)) #"wb_funcs mz mz = mz"
			`(!! ax_gen t (ibii
					(Lsyl (!! eex i (!! eex f (Lsyl (!! eex n1 (!! eex n2 (!! eex n3 (Lsyl (absurd wrNoneThere) (Lsyl anl anl))))) anr))) (bi1i (!! relationBit i f)))
					(absurd mNoBits))))

		# -- The octets of a file, each before the rest P of it
		(theorem F wrSetOf ((B C class) (e #"B = C") (c #"xSet C")) #"xSet B" '(ax_mp c (bi2i (ax_mp e woSetC))))
		(theorem F wrOctIn ((C class) (n #"pNat C") (l #"paLT C u100")) #"C e. seq_octets"
			(closed `(!! opsUse c (La1i (xSetN n)) (sylc xElL anr (Lsyl sx_elOf (Lsyl (bi2i seq_octetsAt) (iand ,(fin '(mpbird (Lsyl lgNatC anr) (La1i n))) (mpbird (Lsyl word_ltCongL anr) (La1i l)))))))))
		(theorem F wrOctSeq ((B C P N M class) (e #"B = C") (o #"C e. seq_octets") (s #"seq_of P N seq_octets") (m #"ms N = M"))
			#"seq_of (seq_cons B P) M seq_octets"
			'(ax_mp (ax_mp s (ax_mp (ax_mp o (ax_mp (Teqcom e) xElL)) ws_consSeq)) (bi1i (ax_mp m seq_lenCong))))
		(theorem F wrOctet ((B C P N V class) (c #"xSet C") (e #"B = C") (s #"seq_of P N V")) #"wb_byte (seq_cons B P) C P"
			'(iani (ax_mp (w32ex_consHead (wrSetOf e c) s) (bi1i (ax_mp e wrHasValC))) (Teqcom (ax_mp s w32ex_dropCons))))
		(theorem F wrSeqSet ((S N V class) (s #"seq_of S N V")) #"xSet S" (with-dummies (t) '(ax_mp s seq_materialize)))
		(theorem F wrLens ((P R N M K V class) (p #"seq_of P N V") (r #"seq_of R M V") (a #"pAdd K N = M")) #"pAdd K (w32_len P) = w32_len R"
			'(Teqtr (Taddeq2 (ax_mp p w32ex_lenOf)) (Teqtr a (Teqcom (ax_mp r w32ex_lenOf)))))
		(theorem F wrDoublePos ((W class)) #"pNat W /\ paLT mz W -> paLT mz (pMul W u2)" (proof (by lia :cert ((0 1)))))
		(theorem F wrPowC ((X Y class)) #"X = Y -> (paLT mz (word_pow u2 X) <-> paLT mz (word_pow u2 Y))" (proof (by congr)))
		(theorem F wrPowPos ((N class) (n #"pNat N")) #"paLT mz (pow2 N)"
			`(ax_mp n (!! interpInd x y wrPowC wrPowC wrPowC wrPowC
					(mpbir (ordLtCongR (ax_mp ,(nat 2) word_powZero)) (ax_mp pZeroNat ordLtSuccSelf))
					(exp (mpbird (Lsyl ordLtCongR (sylc word_powSucc (La1i ,(nat 2)) anl)) (Lsyl wrDoublePos (iand (La1i word_powNat) anr)))))))
		(theorem F wrRepSeqC ((X Y N class)) #"X = Y -> (seq_of (seq_rep X N) N seq_univ <-> seq_of (seq_rep Y N) N seq_univ)" (proof (by congr)))
		(theorem F wrRepSeq ((X N class) (x #"xSet X") (n #"pNat N")) #"seq_of (seq_rep X N) N seq_univ"
			(closed '(!! opsUse t (La1i x) (mpbid (Lsyl wrRepSeqC anr) (La1i (ax_mp seq_univAt (ax_mp n seq_repSeq)))))))
		(theorem F wrTimesC ((R M N O X Y P class)) #"M = N /\ X = Y -> (sx_ind R (pr M (pr O (pr X P))) <-> sx_ind R (pr N (pr O (pr Y P))))" (proof (by congr)))
		(theorem F wrLists1 ((bound o x p set) (A (wff o x p)) (B wff) (O Q X P K class) (c #"o = Q /\ (x = X /\ p = P) -> (A <-> B)")
				(ho #"xSet O") (hq #"xSet Q") (hx #"xSet X") (hp #"xSet P") (n #"wb_u u20 O u1 Q") (b #"B") (s #"seq_of X K seq_univ"))
			#"wb_lists o x p A O X P"
			`(ax_mp (iani n (ax_mp
						(ax_mp (iani (!! wrPlain o x p c hq hx hp b) (ax_mp mEqId (wrNone hp hp))) (wrNext (xSetN pZeroNat) hq hx (xSetN pZeroNat) hp hp))
						(bi1i (ax_mp (iani (Teqcom Tb10) (ax_mp s ws_appEmptyR)) wrTimesC)))) (wrLists ,(num-set 1) ho hx hq hp)))

		# -- The instructions with these octets
		(theorem F wrLocalGet ((X class)) #"wb_indexed (wb_x u2 mz) X (w32_localGet X)" '(orl (orl (orl (iani mEqId mEqId)))))
		(theorem F wrLocalSet ((X class)) #"wb_indexed (wb_x u2 u1) X (w32_localSet X)" '(orl (orl (orr (iani mEqId mEqId)))))
		(theorem F wrCall ((X class)) #"wb_indexed (wb_x u1 mz) X (w32_call X)" '(orl (orr (orl (iani mEqId mEqId)))))
		(theorem F wrReturnCall ((X class)) #"wb_indexed (wb_x u1 u2) X (w32_returnCall X)" '(orl (orr (orr (iani mEqId mEqId)))))
		(theorem F wrWrap () #"wb_plain (wb_x wb_a wb_7) w32_wrap" (with-dummies (o) '(orl (orl (orl (orr (iani mEqId mEqId)))))))
		(theorem F wrLtUOct () #"wb_x wb_5 u4 = pAdd (wb_x wb_5 u1) (ms u2)" (proof (by lia)))
		(theorem F wrLtUIn () #"~ paLT w32_op_ge_u (ms u2)" (proof (by lia)))
		(theorem F wrRelopC ((A B N class)) #"A = B -> w32_relop A N = w32_relop B N" (proof (by congr)))
		(theorem F wrLtU () #"wb_plain (wb_x wb_5 u4) (w32_relop w32_op_lt_u u40)"
			(closed `(orrd (!! xPut o (xSetN (pSuccNat ,(nat 2))) (iand ,(fin `(mpbird (Lsyl lgNatC anr) (La1i (pSuccNat ,(nat 2))))) (orld (iand
								(mtbird (Lsyl ordLtCongR anr) (La1i wrLtUIn))
								(orrd (iand ,(to '(La1i wrLtUOct) '(Lsyl Taddeq2 anr)) ,(sym '(Lsyl wrRelopC anr)))))))))))

		# -- A module
		(define F (rule-with F "wrModule" '((bound o1 v1 p1 i1 r1 s1 set)) '(y m t n l x e c a b d f g h j o z)
				(λ (y m t n l x e c a b d f g h j o z)
					(let ((sec (λ (k item from what to) (str "wb_section o1 v1 p1 " k " (wb_list i1 r1 s1 (" item " i1 r1 s1) o1 v1 p1) " from " " what " " to " /\\ "))))
						(str "(bytes_seq " o " (w32_len " o ") /\\ seq_take " o " u8 = wb_preamble) /\\ "
							(sec "u1" "wb_functype" (str "(seq_drop " o " u8)") y a) (sec "u2" "wb_import" a m b) (sec "wb_3" "wb_u u20" b t d)
							(sec "u4" "wb_table" d (str "(bytes_one " n ")") f) (sec "wb_5" "wb_mem" f (str "(bytes_one " l ")") g)
							(sec "wb_7" "wb_export" g x h) (sec "wb_9" "wb_elem" h e j) (sec "wb_a" "wb_code" j c "mz") "w32_len " t " = w32_len " c " /\\ "
							z " = w32_module " y " (w32_cat " m " (wb_funcs " t " " c ")) (w32_some " n ") (w32_limits " l " u10000) mz " e " mz " x " mz -> wb_module " o " " z)))
				(ex '(y m t n l x e c a b d f g h j) 'Lid)))
		(theorem F wrExprC ((X Y O P class)) #"X = Y -> (sx_ind wb_codeRule (pr wb_end (pr O (pr X P))) <-> sx_ind wb_codeRule (pr wb_end (pr O (pr Y P))))" (proof (by congr)))
		(theorem F wrExprOf ((X O P class)) #"sx_ind wb_codeRule (pr wb_end (pr O (pr X P))) -> wb_expr O X P" 'Lid)
		(theorem F wrOneExpr ((X O P class) (x #"xSet X") (h #"sx_ind wb_codeRule (pr wb_end (pr O (pr (seq_cons X mz) P)))")) #"wb_expr O (bytes_one X) P"
			'(ax_mp (ax_mp h (bi1i (ax_mp (w32ex_consOne x) wrExprC))) wrExprOf))
		(theorem F wrSecE ((bound o x p set) (A (wff o x p)) (K O R X Y P class)) #"O = R /\ X = Y -> (wb_section o x p K A O X P <-> wb_section o x p K A R Y P)" (proof (by congr)))
		(theorem F wrSecC ((bound o x p set) (A (wff o x p)) (K O R X Y P class) (o1 #"O = R") (x1 #"X = Y") (h #"wb_section o x p K A O X P")) #"wb_section o x p K A R Y P"
			'(ax_mp h (bi1i (ax_mp (iani o1 x1) wrSecE))))

		# -- The preamble of a file, 1 octet at a time
		(theorem F wrDropC ((O S K J class)) #"K = J /\ O = S -> seq_drop O K = seq_drop S J" (proof (by congr)))
		(theorem F wrDropNext ((O X S N V K J class) (k #"pNat K") (d #"seq_drop O K = seq_cons X S") (j #"ms K = J") (s #"seq_of S N V")) #"seq_drop O J = S"
			(with-dummies ,(spares 3)
				'(Teqtr (ax_mp (iani (Teqcom j) mEqId) wrDropC) (Teqtr (Teqcom (wrDropS k))
						(Teqtr (ax_mp (iani (Teqcom Tb10) d) wrDropC) (ax_mp s w32ex_dropCons))))))
		(theorem F wrTakeC ((O S K J class)) #"K = J /\ O = S -> seq_take O K = seq_take S J" (proof (by congr)))
		(theorem F wrTakeNext ((B C S N V K J A class) (s #"seq_of S N V") (k #"pNat K") (j #"ms K = J") (b #"B = C") (t #"seq_take S K = A"))
			#"seq_take (seq_cons B S) J = seq_cons C A"
			'(Teqtr (ax_mp (iani (Teqcom j) mEqId) wrTakeC) (Teqtr (wrTakeS s k) (ax_mp (iani b t) woConsC))))
		(theorem F wrRepC ((X K J class)) #"K = J -> seq_rep X K = seq_rep X J" (proof (by congr)))
		(theorem F wrRepNext ((X K J A class) (k #"pNat K") (j #"ms K = J") (t #"seq_rep X K = A")) #"seq_rep X J = seq_cons X A"
			'(Teqtr (ax_mp (Teqcom j) wrRepC) (Teqtr (wrRepS k) (ax_mp (iani mEqId t) woConsC))))
		(theorem F wrBytesC ((O K J class)) #"K = J -> (bytes_seq O K <-> bytes_seq O J)" (proof (by congr)))
		(theorem F wrBytesOf ((O N class) (s #"seq_of O N seq_octets")) #"bytes_seq O (w32_len O)"
			'(ax_mp (ax_mp s (bi2i seq_bytes)) (bi2i (ax_mp (ax_mp s w32ex_lenOf) wrBytesC))))
		(theorem F wrSameLen ((X Y N V W class) (x #"seq_of X N V") (y #"seq_of Y N W")) #"w32_len X = w32_len Y"
			'(Teqtr (ax_mp x w32ex_lenOf) (Teqcom (ax_mp y w32ex_lenOf))))

		# -- 1 vector behind another, by the head of the first
		(def F local wrFar ((N B class) (i b set) (dummy j set)) wff #"E. j (bytes_at B j b /\ pAdd N j = i)")
		(theorem F wrCatAt ((A N B class) (i b set)) #"bytes_at (bytes_cat A N B) i b <-> bytes_at A i b \/ wrFar N B i b" (with-dummies (j) 'bytes_catAt))
		(theorem F wrFarUp ((N J M I class)) #"(pNat N /\ pNat J) /\ (pAdd N J = M /\ pAdd (ms N) J = I) -> pAdd (ms mz) M = I" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F wrFarDown ((N J M I class)) #"(pNat N /\ pNat J) /\ (pAdd N J = M /\ pAdd (ms mz) M = I) -> pAdd (ms N) J = I" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F wrCatCons ((X A N B M V class) (i b set) (n #"pNat N") (b1 #"seq_of B M V"))
			#"bytes_at (bytes_cat (seq_cons X A) (ms N) B) i b <-> bytes_at (seq_cons X (bytes_cat A N B)) i b"
			(let ((nat-of (λ (p) `(iand (La1i n) (Lsyl indNatCv (Lsyl anl (Lsyl anl (sylc seq_bound (La1i b1) ,p))))))))
				`(ibii
					,(cases* '(Lsyl (bi1i wrCatAt) Lid)
						(cases* (at-cons 'anr) (head-of 'anr) (tail-of `(iand (Lsyl (bi2i wrCatAt) (orld ,(fst 'anr))) ,(snd 'anr))))
						`(!! opsUse k anr (!! opsUseNat j (sylc pAddNat (La1i n) ,(snd (nat-of (fst 'anr))))
								(Lsyl (bi2i (!! wrConsAt l)) (orrd ,(ex '(j) `(iand
												(Lsyl (bi2i wrCatAt) (orrd ,(ex '(k) `(iand ,(fst (snd 'anl)) ,(sym (snd 'anr))))))
												(Lsyl wrFarUp (iand ,(nat-of (fst (snd 'anl))) (iand ,(sym (snd 'anr)) ,(snd (snd 'anl)))))))))))) 
					,(cases* (at-cons 'Lid)
						`(Lsyl (bi2i wrCatAt) (orld ,(head-of 'anr)))
						`(!! opsUse j anr ,(cases* `(Lsyl (bi1i wrCatAt) ,(fst 'anr))
								`(Lsyl (bi2i wrCatAt) (orld (Lsyl (bi2i (!! wrConsAt l)) (orrd ,(ex '(j) `(iand anr ,(snd (snd 'anl))))))))
								`(!! opsUse k anr (Lsyl (bi2i wrCatAt) (orrd ,(ex '(k) `(iand ,(fst 'anr)
													(Lsyl wrFarDown (iand ,(nat-of (fst 'anr)) (iand ,(snd 'anr) ,(snd (snd (up 2)))))))))))))))))
		(theorem F wrCatC ((A N B K class)) #"N = K -> bytes_cat A N B = bytes_cat A K B" (proof (by congr)))
		(theorem F wrCatNext ((X A N B M W class) (x #"xSet X") (a #"seq_of A N seq_univ") (b1 #"seq_of B M W"))
			#"w32_cat (seq_cons X A) B = seq_cons X (w32_cat A B)"
			(with-dummies ,(spares 4)
				'(Teqtr (ax_mp (ax_mp (w32ex_consSeq x a) w32ex_lenOf) wrCatC)
					(Teqtr (wrRelC (bitr (bicom bytes_catAt) (bitr (wrCatCons (ax_mp a seq_nat) b1) bytes_catAt)))
						(ax_mp (iani mEqId (ax_mp (Teqcom (ax_mp a w32ex_lenOf)) wrCatC)) woConsC)))))
		(theorem F wrDropOneC ((A B class)) #"A = B -> seq_drop A u1 = seq_drop B u1" (proof (by congr)))
		(theorem F wrHasInC ((S T I X class)) #"S = T -> (w32_hasAt S I X <-> w32_hasAt T I X)" (proof (by congr)))
		(theorem F wrHeadIs ((X Y A N V class) (x #"xSet X") (a #"seq_of A N V")) #"w32_hasAt (seq_cons X A) mz Y -> Y = X"
			(open 'Lid (list '(k v) (tr (sym (snd (fst 'anr))) `(mpbid (Lsyl (seq_consHead a) ,(fst (fst 'anr))) ,(snd 'anr))))))
		(theorem F wrConsInj ((X Y A B N M V W class) (x #"xSet X") (y #"xSet Y") (a #"seq_of A N V") (b #"seq_of B M W")) #"seq_cons X A = seq_cons Y B -> X = Y /\ A = B"
			`(iand (Lsyl (wrHeadIs y b) (mpbid (Lsyl wrHasInC Lid) (La1i (w32ex_consHead x a))))
				,(tr '(La1i (Teqcom (ax_mp a w32ex_dropCons))) (tr 'wrDropOneC '(La1i (ax_mp b w32ex_dropCons))))))
		(theorem F wrModuleE ((O M N class)) #"M = N -> (wb_module O M <-> wb_module O N)" (proof (by congr)))
		(theorem F wrModuleOnce ((O M N class) (m1 #"xSet M") (n1 #"xSet N") (r #"wb_module O M")) #"wb_module O N -> M = N"
			`(!! opsUse m (La1i m1) (!! opsUse n (La1i n1) ,(tr (sym 'anlr)
						(tr `(Lsyl wb_moduleOnce (iand (mpbird (Lsyl wrModuleE anlr) (La1i r)) (mpbird (Lsyl wrModuleE anr) ,(up 2)))) 'anr)))))
		(theorem F wrNilSeq () #"seq_of mz mz seq_univ" 'seq_emptySeq)
))
