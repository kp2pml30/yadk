# What a run of the free machine has in the place of what the eager one has: the same but for suspensions, each in the place of the value
# that the eager machine gives for it. The 1st of a pair is of the free run
(define-library (frontend lisp source free-relation)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) fine show add-theorem add-lifted)
		(only (frontend lisp source keeps) add-decided)
		(only (frontend lisp source once) grows)
		(prefix (only (frontend lisp source free-eager) F) frontend/lisp/source/free-eager:)
		(prefix (only (model endless) F) model/endless:))
	(export F same add-related)
	(begin
		(define F (unit "frontend/lisp/source/free-relation"))
		(import-unit F frontend/lisp/source/free-eager:F)
		(import-unit F model/endless:F)

		# -- Pure steps, and what they give
		(def F local lfrFreeP ((S T class) (dummy e set)) wff #"E. e (e = mz /\ lf_go lp_table mz S e T)")
		(def F local lfrFree ((dummy s t set)) class #"relationClass s t (lfrFreeP s t)")
		(theorem F lfrFreeC ((S T V W class)) #"S = V /\ T = W -> (lfrFreeP S T <-> lfrFreeP V W)" (proof (by congr)))
		(theorem F lfrFreeAt ((s t set)) #"iterEdge s t lfrFree <-> lfrFreeP s t"
			`(!! relationAt a b (exp (Lsyl lfrFreeC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(def F local lfrGives ((E G V class) (dummy s t set)) wff
			#"E. s E. t ((s = lm_ev E G mz /\ t = lm_rt (lm_one V) mz) /\ io_chain s (lm_quiet lp_table) t)")
		(def F local lfrStops ((E G class) (dummy s set)) wff #"A. s (s = lm_ev E G mz -> ~ run_endless lfrFree s)")

		# -- The rules, by the kinds of fine.scm: NAME KIND FORM TUPLE PARTS, a part being `(KIND NAME)` for 2 that are related, `(fine KIND
		# NAME)` or `(any NAME)` for the same in both. The 2nd of NAME is NAMEw
		(define rows
			'((Pair 0 (lm_pair a d) (2 a . d) ((0 a) (0 d)))
				(Clo 0 (lm_clo q b r g) (3 (q . b) r . g) ((any q) (fine 2 r) (fine 3 b) (1 g)))
				(Typed 0 (lp_typed n x) (11 n . x) ((0 n) (0 x)))
				(Env0 1 (mz) 0 ())
				(EnvSet 1 (yb_set g x v) (set g x v) ((any x) (1 g) (0 v)))
				(Kont0 4 (mz) 0 ())
				(Kont 4 (pr d k) (d . k) ((5 d) (4 k)))
				(KCall 5 (lm_kCall) (0 . 0) ())
				(KIf 5 (lm_kIf b d g) (1 b d . g) ((fine 3 b) (fine 3 d) (1 g)))
				(KArg 5 (lm_kArg b g) (2 b . g) ((fine 3 b) (1 g)))
				(KRest 5 (lm_kRest v) (3 . v) ((0 v)))
				(KRecv 5 (lm_kRecv f) (4 . f) ((0 f)))
				(KSeq 5 (lm_kSeq b g) (5 b . g) ((fine 3 b) (1 g)))
				(KRun 5 (lm_kRun) (6 . 0) ())
				(KThen 5 (lm_kThen f) (7 . f) ((0 f)))
				(Done 6 (mz) 0 ())
				(Ev 6 (lm_ev e g k) (0 e g . k) ((fine 3 e) (1 g) (4 k)))
				(Rt 6 (lm_rt a k) (1 a . k) ((0 a) (4 k)))
				(Ap 6 (lm_ap f a k) (2 f a . k) ((0 f) (0 a) (4 k)))))
		(define (kind r) (list-ref r 1))
		(define (form r) (list-ref r 2))
		(define (parts r) (list-ref r 4))
		(define (related r) (filter (λ (p) (number? (car p))) (parts r)))
		(define (second x) (string->symbol (str x "w")))
		(define (name-of p) (if (eq? (car p) 'fine) (caddr p) (cadr p)))
		(define (names r) (map name-of (parts r)))
		(define (new-names r) (map (λ (p) (second (cadr p))) (related r)))
		# the 2nd of FORM or of TUPLE, whose related names are those of R
		(define (other r t)
			(let ((old (map cadr (related r)))) (let loop ((t t)) (cond ((pair? t) (cons (loop (car t)) (loop (cdr t)))) ((memq t old) (second t)) (else t)))))
		(define kinds '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))"))
		(define (two k x y) (str "pr " (list-ref kinds k) " (pr " (show x) " " (show y) ")"))
		(define (same k x y) (str "sx_ind lfrRule (" (two k x y) ")"))
		(define (conj ss) (cond ((null? ss) "mz = mz") ((null? (cdr ss)) (car ss)) (else (str "(" (car ss) " /\\ " (conj (cdr ss)) ")"))))
		(define (binds names s) (foldr (λ (x s) (str "E. " x " " s)) s names))
		(define (fine-parts r) (map (λ (p) (fine (cadr p) (caddr p))) (filter (λ (p) (eq? (car p) 'fine)) (parts r))))
		(define (pairs r) (map (λ (p) (list (car p) (cadr p) (second (cadr p)))) (related r)))
		(define (row-text r)
			(binds (append (names r) (new-names r))
				(str "(" (conj (append (fine-parts r) (map (λ (p) (str (apply two p) " e. i")) (pairs r)))) " /\\ y = " (two (kind r) (form r) (other r (form r))) ")")))
		(define first-rows
			(list
				(str "E. n E. x (lfPlain n /\\ y = " (two 0 '(pr n x) '(pr n x)) ")")
				(str "E. r E. g E. g2 ((" (fine 2 'r) " /\\ " (two 1 'g 'g2) " e. i) /\\ lfrIsRec y r g g2)")
				(str "E. e E. g E. g2 E. v2 (((" (fine 3 'e) " /\\ " (fine 0 'v2) ") /\\ " (two 1 'g 'g2) " e. i) /\\ ((lfrGives e g2 v2 /\\ lfrStops e g) /\\ y = " (two 0 '(lf_sus e g) 'v2) "))")))
		(define all-rows (append first-rows (map row-text rows)))
		(define count (length all-rows))
		(def F local lfrIsRec ((Y R G H class) (dummy h j set)) wff #"E. h E. j ((h = lm_recEnv R G /\ j = lm_recEnv R H) /\ Y = pr u1 (pr h j))")
		(def F local lfrStep ((i y set) (dummy a aw b d dw e f fw g g2 gw k kw n nw q r v v2 vw x xw set)) wff
			(foldr (λ (s l) (if (equal? l "") s (str s " \\/ " l))) "" all-rows))
		(def F local lfrRule ((dummy i y set)) class #"relationClass i y (lfrStep i y)")
		(theorem F lfrStepC ((i y j x set)) #"i = j /\ y = x -> (lfrStep i y <-> lfrStep j x)" (proof (by congr)))
		(theorem F lfrStepAt ((i y set)) #"iterEdge i y lfrRule <-> lfrStep i y" `(!! relationAt i1 y1 @ exp @ Lsyl lfrStepC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lfrGivesC ((E G V D H W class)) #"E = D /\ (G = H /\ V = W) -> (lfrGives E G V <-> lfrGives D H W)" (proof (by congr)))
		(theorem F lfrStopsC ((E G D H class)) #"E = D /\ G = H -> (lfrStops E G <-> lfrStops D H)" (proof (by congr)))
		(theorem F lfrIsRecC ((Y R G H Z S J K class)) #"Y = Z /\ (R = S /\ (G = J /\ H = K)) -> (lfrIsRec Y R G H <-> lfrIsRec Z S J K)" (proof (by congr)))
		(define open-names '(lfrGives lfrStops (same lfrGivesC lfrStopsC lfrIsRecC lfPlainC)))
		(define closed (append '(lfPlain lfrIsRec) open-names))
		(theorem F lfrStepMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfrStep r y -> lfrStep s y"
			`(:steps (by decide ,@closed)))
		(theorem F lfrMono () #"sx_mono lfrRule" (grows 'lfrStepAt 'lfrStepMore))
		(theorem F lfrCloseAny ((G wff) (R X Z W Y class) (bound x z w y i set) (hy #"xSet Y") (hp #"G -> sx_ind R X /\ (sx_ind R Z /\ sx_ind R W)")
				(h #"((((((G /\ x = X) /\ z = Z) /\ w = W) /\ y = Y) /\ x es. i) /\ z es. i) /\ w es. i -> iterEdge i y R"))
			#"G -> sx_ind R Y"
			(let ((in (λ (d i p) `(Lsyl (bi1i sx_indS) (mpbird (Lsyl sx_indCong ,(at d i)) ,(p `(Lsyl hp ,(up d)))))))
					(x fst) (z (λ (p) (fst (snd p)))) (w (λ (p) (snd (snd p)))))
				`(!! opsUse x (Lsyl sx_indSet ,(x 'hp)) @ !! opsUse z (Lsyl sx_indSet ,(z '(Lsyl hp anl))) @ !! opsUse w (Lsyl sx_indSet ,(w `(Lsyl hp ,(up 2)))) @ !! opsUse y (La1i hy) @
					mpbid (Lsyl sx_indCong ,(at 4 4))
						(!! opsUse c ,(in 4 1 x) @ !! opsUse e ,(in 5 2 z) @ !! opsUse f ,(in 6 3 w) @
							!! opsUse u (La1i (! ws_hull2 c e u)) @ !! opsUse v (La1i (! ws_hull2 u f v)) @ !! opsUse d (La1i (! hullExists v y d)) @
							Lsyl sx_indOf @ Lsyl (!! lnIn3 i y) @ iand
								(iand
									(iand ,(at 10 5) (sylc ws_inclTr (sylc ws_inclTr ,(fst (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10))))
									(iand
										(iand ,(at 10 6) (sylc ws_inclTr (sylc ws_inclTr ,(snd (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10))))
										(iand ,(at 10 7) (sylc ws_inclTr ,(snd (at 10 9)) ,(fst (at 10 10))))))
								(iand ,(snd (at 10 10))
									(!! iald i @ exp @ exp @ exp @ Lsyl h
										,(fold (λ (p i) `(iand ,p ,(at 13 i))) (up 13) '(1 2 3 4 11 12 13))))))))
		(theorem F lfrClose ((G wff) (X Z W Y class) (bound x z w y i set) (hy #"xSet Y") (hp #"G -> sx_ind lfrRule X /\ (sx_ind lfrRule Z /\ sx_ind lfrRule W)")
				(h #"((((((G /\ x = X) /\ z = Z) /\ w = W) /\ y = Y) /\ x es. i) /\ z es. i) /\ w es. i -> lfrStep i y"))
			#"G -> sx_ind lfrRule Y" '(!! lfrCloseAny x z w y i hy hp (Lsyl (bi2i lfrStepAt) h)))

		# -- `lfrInNAME`: what a row makes of related parts is related
		(define (named s r) (string->symbol (str s (car r))))
		(define (list-of-3 l) (case (length l) ((1) (list (car l) (car l) (car l))) ((2) (list (car l) (cadr l) (cadr l))) (else l)))
		(define (tuple-set t)
			(if (and (pair? t) (eq? (car t) 'set)) `(smSetSet xSetS ,(tset (cons (list-ref t 2) (list-ref t 3)))) (tset t)))
		(define (row-set r) `(xSetP ,(num-set (kind r)) (xSetP ,(tuple-set (list-ref r 3)) ,(tuple-set (other r (list-ref r 3))))))
		(define (sets xs) (if (null? xs) '() (list (append xs '(set)))))
		(define (given r) (str "(" (conj (fine-parts r)) " /\\ " (conj (map (λ (p) (apply same p)) (pairs r))) ")"))
		(define (premises n)
			(case n ((1) '(iand anr (iand anr anr))) ((2) (list 'iand (fst 'anr) (list 'iand (snd 'anr) (snd 'anr)))) (else 'anr)))
		(define (add-inner u r)
			(lets ((is (two (kind r) (form r) (other r (form r)))) (ps (map (λ (p) (apply two p)) (list-of-3 (pairs r))))
					(where (str "((((((" (given r) " /\\ x1 = " (car ps) ") /\\ z1 = " (cadr ps) ") /\\ w1 = " (caddr ps) ") /\\ y1 = " is ") /\\ x1 es. i1) /\\ z1 es. i1) /\\ w1 es. i1 -> lfrStep i1 y1"))
					(all (append (names r) (new-names r)))
					(u (add-theorem u (named "lfrAt" r) (list (append all '(x1 z1 w1 y1 i1 set))) where `(:steps (by decide ,@closed)))))
				(add-theorem u (named "lfrIn" r) (sets all) (str (given r) " -> sx_ind lfrRule (" is ")")
					`(!! lfrClose x1 z1 w1 y1 i1 ,(row-set r) ,(premises (length (pairs r))) ,(named "lfrAt" r)))))
		(theorem F lfrLeaf ((G wff) (Y class) (bound y i set) (hy #"xSet Y") (h #"G /\ y = Y -> lfrStep i y")) #"G -> sx_ind lfrRule Y"
			'(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfrStepAt) h)))) Lid (La1i hy)))
		(define (add-leaf u r)
			(lets ((is (two (kind r) (form r) (form r)))
					(u (add-theorem u (named "lfrAt" r) '((y1 i1 set)) (str "mz = mz /\\ y1 = " is " -> lfrStep i1 y1") `(:steps (by decide ,@closed)))))
				(add-theorem u (named "lfrIn" r) '() (str "sx_ind lfrRule (" is ")") `(ax_mp mEqId (!! lfrLeaf y1 i1 ,(row-set r) ,(named "lfrAt" r))))))
		(define (inner? r) (pair? (related r)))
		(define F (fold (λ (u r) ((if (inner? r) add-inner add-leaf) u r)) F rows))
		(define F
			(add-theorem F 'lfrAtPlain '((n x y i set)) (str "lfPlain n /\\ y = " (two 0 '(pr n x) '(pr n x)) " -> lfrStep i y") `(:steps (by decide ,@closed))))
		(theorem F lfrInPlain ((n x set)) (str "lfPlain n -> " (same 0 '(pr n x) '(pr n x)))
			`(!! lfrLeaf y i ,(tset '(0 (n . x) n . x)) lfrAtPlain))
		(define (add-3 u name all where proof) (add-theorem u name (list (append all '(set))) where proof))
		(define F
			(add-3 F 'lfrAtSus '(e g g2 v2 x z w y i)
				(str "(((((((((" (fine 3 'e) " /\\ " (fine 0 'v2) ") /\\ (lfrGives e g2 v2 /\\ lfrStops e g)) /\\ " (same 1 'g 'g2) ") /\\ x = " (two 1 'g 'g2) ") /\\ z = " (two 1 'g 'g2)
					") /\\ w = " (two 1 'g 'g2) ") /\\ y = " (two 0 '(lf_sus e g) 'v2) ") /\\ x es. i) /\\ z es. i) /\\ w es. i -> lfrStep i y")
				`(:steps (by decide ,@closed))))
		(theorem F lfrInSus ((e g h v set))
			(str "((" (fine 3 'e) " /\\ " (fine 0 'v) ") /\\ (lfrGives e h v /\\ lfrStops e g)) /\\ " (same 1 'g 'h) " -> " (same 0 '(lf_sus e g) 'v))
			`(!! lfrClose x z w y i ,(tset '(0 (12 e . g) . v)) (iand anr (iand anr anr)) lfrAtSus))
		(define F
			(add-3 F 'lfrAtRec '(r g g2 y0 x z w y i)
				(str "((((((((" (fine 2 'r) " /\\ " (same 1 'g 'g2) ") /\\ lfrIsRec y0 r g g2) /\\ x = " (two 1 'g 'g2) ") /\\ z = " (two 1 'g 'g2) ") /\\ w = " (two 1 'g 'g2)
					") /\\ y = y0) /\\ x es. i) /\\ z es. i) /\\ w es. i -> lfrStep i y")
				`(:steps (by decide ,@closed))))
		(theorem F lfrInRec0 ((r g g2 y0 set)) (str "(" (fine 2 'r) " /\\ " (same 1 'g 'g2) ") /\\ lfrIsRec y0 r g g2 -> sx_ind lfrRule y0")
			`(!! lfrClose x z w y i xSetS (iand ,(snd 'anl) (iand ,(snd 'anl) ,(snd 'anl))) lfrAtRec))
		(theorem F lfrInRec ((r g g2 set)) (str (fine 2 'r) " /\\ " (same 1 'g 'g2) " -> " (same 1 '(lm_recEnv r g) '(lm_recEnv r g2)))
			`(!! opsUse h (Lsyl lfRecEnvSet anl) (!! opsUse j (Lsyl lfRecEnvSet (Lsyl anl anl)) (!! opsUse y (La1i (xSetP ,(num-set 1) (xSetP (! xSetS h) (! xSetS j))))
				(mpbid (Lsyl sx_indCong ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,(at 3 1) ,(at 3 2)))))
					(Lsyl lfrInRec0 (iand ,(up 3) (!! xPut h1 xSetS (!! xPut j1 xSetS
						(iand (iand ,(tr (at 5 4) (at 5 1)) ,(tr (at 5 5) (at 5 2))) ,(tr (at 5 3) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 5 4)) ,(sym (at 5 5)))))))))))))))

		(theorem F lfrRecs ((r g g2 h j set)) (str "(h = lm_recEnv r g /\\ j = lm_recEnv r g2) /\\ (" (fine 2 'r) " /\\ " (same 1 'g 'g2) ") -> " (same 1 'h 'j))
			`(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(fst 'anl) ,(snd 'anl)))) (Lsyl lfrInRec anr)))
		(theorem F lfrRecFine ((r g h set)) (str "h = lm_recEnv r g /\\ (" (fine 2 'r) " /\\ " (fine 1 'g) ") -> " (fine 1 'h))
			`(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anl)) (Lsyl lfRecEnvFine anr)))
		(theorem F lfrSelfRec ((y r g k x set)) (str "((" (fine 2 'r) " /\\ " (same 1 'g 'g) ") /\\ lfIsRec y r g) /\\ y = pr k x -> sx_ind lfrRule (pr k (pr x x))")
			(open (snd 'anl)
				(list '(h)
					(let ((is `(xInjD xSetS xSetS ,(num-set 1) xSetS ,(tr2 (snd (up 1)) (snd 'anr)))))
						`(mpbird (Lsyl sx_indCong (sylc xPairEq ,(fst is) (sylc xPairEq ,(snd is) ,(snd is))))
							(Lsyl lfrRecs (iand (iand ,(fst 'anr) ,(fst 'anr)) ,(fst (fst (up 1))))))))))
		(theorem F lfrRightRec ((t r g g2 k x y set)) (str "((" (fine 2 'r) " /\\ " (fine 1 'g2) ") /\\ lfrIsRec t r g g2) /\\ t = pr k (pr x y) -> sx_ind lfRule (pr k y)")
			(open (snd 'anl)
				(list '(h j)
					(let ((is `(xInjD xSetS (xSetP xSetS xSetS) ,(num-set 1) (xSetP xSetS xSetS) ,(tr2 (snd (up 1)) (snd 'anr)))))
						`(mpbird (Lsyl sx_indCong (sylc xPairEq ,(fst is) ,(snd `(xInjD xSetS xSetS xSetS xSetS ,(snd is)))))
							(Lsyl lfrRecFine (iand ,(snd (fst 'anr)) ,(fst (fst (up 1))))))))))

		# -- `lfrOfNAME`: what is related to what a row makes is made by the same row
		(define (by-inverse step) `(!! sxuInv x1 j1 z1 lfrMono (Lsyl ,(list '!! step 'z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))
		(define (add-inversion u name ns k form like)
			(let ((from (string->symbol (str name "From"))))
				(add-theorem
					(add-theorem u from (list (append ns '(y x1 j1 set)) '(bound z1 set))
						(str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfrRule) /\\ lfrStep j1 x1) /\\ x1 = " (two k form 'y) " -> " like) `(:steps (by decide ,@open-names)))
					name (list (append ns '(y set))) (str (same k form 'y) " -> " like) (by-inverse from))))
		(define (add-def u name ns new value)
			(put u 'decls (cons (list 'def name 'local (def-text name (cons (append ns '(y class)) (if (null? new) '() (list (cons 'dummy (append new '(set)))))) 'wff value) #false) (get u 'decls '()))))
		(define (add-inverse u r)
			(lets ((like (named "lfrLike" r)) (ns (names r)) (new (new-names r)))
				(add-inversion
					(add-def u like ns new
						(binds new (conj (append (fine-parts r) (list (str "y = " (show (other r (form r))))) (map (λ (p) (apply same p)) (pairs r))))))
					(named "lfrOf" r) ns (kind r) (form r) (foldr (λ (x s) (str x " " s)) "y" (cons like ns)))))
		(define F (fold add-inverse F (remove (λ (r) (= (kind r) 1)) rows)))
		(define F
			(add-def F 'lfrLikeSus '(e g) '(g2)
				(str "E. g2 (((" (fine 3 'e) " /\\ " (fine 0 'y) ") /\\ (lfrGives e g2 y /\\ lfrStops e g)) /\\ " (same 1 'g 'g2) ")")))
		(define F (add-inversion F 'lfrOfSus '(e g) 0 '(lf_sus e g) "lfrLikeSus e g y"))
		(define F
			(add-theorem F 'lfrPlainFrom '((n x y x1 j1 set) (bound z1 set))
				(str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfrRule) /\\ lfrStep j1 x1) /\\ (x1 = " (two 0 '(pr n x) 'y) " /\\ lfPlain n) -> y = pr n x") `(:steps (by decide ,@open-names))))

		# -- What is fine is related to itself
		(def F local lfrTwin ((K class)) wff #"(K = mz \/ K = u1) \/ ((K = u4 \/ K = Tb1 u2) \/ K = Tb0 (Tb1 u1))")
		(def F local lfrSelf ((T class) (dummy k x set)) wff #"A. k A. x (T = pr k x -> lfrTwin k -> sx_ind lfrRule (pr k (pr x x)))")
		(def F local lfrSelfs ((dummy t set)) class #"{t | sx_ind lfRule t /\ lfrSelf t}")
		(theorem F lfrSelfC ((T S class)) #"T = S -> (lfrSelf T <-> lfrSelf S)" (proof (by congr)))
		(theorem F lfrSelfAnd ((T class)) #"T e. lfrSelfs -> sx_ind lfRule T /\ lfrSelf T" '(!! sx_abE t v (aneqd sx_indCong lfrSelfC)))
		(theorem F lfrSelfAt ((T class)) #"T e. lfrSelfs -> lfrSelf T" '(Lsyl anr lfrSelfAnd))
		(theorem F lfrSelfFine ((k x set)) #"pr k x e. lfrSelfs -> sx_ind lfRule (pr k x)" '(Lsyl anl lfrSelfAnd))
		(theorem F lfrSelfIn ((y set)) #"sx_ind lfRule y /\ lfrSelf y -> y ec. lfrSelfs" '(bi2i (ax_mp mEqId (!! indBeta t (aneqd sx_indCong lfrSelfC)))))
		(theorem F lfrTwinC ((K L class)) #"K = L -> (lfrTwin K <-> lfrTwin L)" (proof (by congr)))
		(theorem F lfrSelfUse ((k x set)) #"pr k x e. lfrSelfs /\ lfrTwin k -> sx_ind lfrRule (pr k (pr x x))"
			(inst '(k1 x1) '(k x) '(Lsyl lfrSelfAt anl)
				(λ (p)
					`(mpbid (Lsyl sx_indCong (sylc xPairEq ,(at 2 1) (sylc xPairEq ,(at 2 2) ,(at 2 2))))
						(Lmpd (mpbird (Lsyl lfrTwinC ,(at 2 1)) ,(snd (up 2))) (Lmpd (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,p))))))
		# the use of it in each kind, so that nothing is asked of the kind in a proof by cases
		(define twins '(0 1 4 5 6))
		(define F
			(fold
				(λ (u k)
					(add-theorem u (string->symbol (str "lfrSelf" k)) '((x set)) (str "pr " (list-ref kinds k) " x e. lfrSelfs -> " (same k 'x 'x))
						(gets 0 (list (list 'k `(La1i ,(num-set k))))
							`(mpbid (Lsyl sx_indCong (sylc xPairEq ,(at 1 1) ,refl))
								(Lsyl lfrSelfUse (iand (sylc xElL (sylc xPairEq ,(sym (at 1 1)) ,refl) ,(up 1))
									,(case k ((0) `(orld (orld ,(at 1 1)))) ((1) `(orld (orrd ,(at 1 1)))) ((4) `(orrd (orld (orld ,(at 1 1))))) ((5) `(orrd (orld (orrd ,(at 1 1))))) (else `(orrd (orrd ,(at 1 1)))))))))))
				F twins))
		(define (each name) (λ (k) (string->symbol (str name k))))
		(define (is-kind k p) (gets 0 (list (list 'k `(La1i ,(num-set k)))) `(mpbid (Lsyl sx_indCong (sylc xPairEq ,(at 1 1) ,refl)) ,p)))
		(define F
			(fold
				(λ (u k)
					(add-theorem u ((each "lfrSelfFine") k) '((x set)) (str "pr " (list-ref kinds k) " x e. lfrSelfs -> " (fine k 'x))
						(is-kind k `(Lsyl lfrSelfFine (sylc xElL (sylc xPairEq ,(sym (at 1 1)) ,refl) ,(up 1))))))
				F '(0 1 2 3)))
		(define ins (append '(lfrInPlain lfrInRec) (map (λ (r) (named "lfrIn" r)) rows)))
		(define F
			(add-theorem F 'lfrSelfStep '((i y k x set) (bound z set)) #"((A. z (z es. i -> z ec. lfrSelfs) /\ lfStep i y) /\ y = pr k x) /\ lfrTwin k -> sx_ind lfrRule (pr k (pr x x))"
				`(:steps (by decide lfPlain lfIsRec (same lfPlainC lfIsRecC) (through lfrSelfRec ,@(map (each "lfrSelfFine") '(0 1 2 3)) ,@(map (λ (k) (string->symbol (str "lfrSelf" k))) twins)) (back ,@ins)))))
		(theorem F lfrSelfFines ((i set) (bound z set)) #"A. z (z es. i -> z ec. lfrSelfs) -> A. z (z es. i -> z ec. sxuOf lfRule)"
			`(!! alimi z (imim2i (Lsyl (bi2i (ax_mp mEqId (!! indBeta p sx_indCong))) (Lsyl anl (Lsyl lfrSelfAnd sx_elOf))))))
		(theorem F lfrSelfAll ((X class)) #"sx_ind lfRule X -> X e. lfrSelfs"
			`(!! sx_indInd2 i y z (exp (Lsyl lfrSelfIn (iand
				(Lsyl (!! lfClosed z) (iand (Lsyl (!! lfrSelfFines z) anl) (Lsyl (bi1i lfStepAt) anr)))
				(!! iald k (!! iald x (exp (exp
					(Lsyl (!! lfrSelfStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfStepAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr)))))))))))
		(define F
			(fold
				(λ (u k) (add-theorem u (string->symbol (str "lfrFine" k)) '((x set)) (str (fine k 'x) " -> " (same k 'x 'x)) (list 'Lsyl (string->symbol (str "lfrSelf" k)) 'lfrSelfAll)))
				F twins))

		# -- And what is on the right is fine
		(def F local lfrRight ((T class) (dummy k x y set)) wff #"A. k A. x A. y (T = pr k (pr x y) -> sx_ind lfRule (pr k y))")
		(def F local lfrRights ((dummy t set)) class #"{t | lfrRight t}")
		(theorem F lfrRightC ((T S class)) #"T = S -> (lfrRight T <-> lfrRight S)" (proof (by congr)))
		(theorem F lfrRightAt ((T class)) #"T e. lfrRights -> lfrRight T" '(!! sx_abE t v lfrRightC))
		(theorem F lfrRightIn ((y set)) #"lfrRight y -> y ec. lfrRights" '(bi2i (ax_mp mEqId (!! indBeta t lfrRightC))))
		(theorem F lfrRightUse ((k x y set)) #"pr k (pr x y) e. lfrRights -> sx_ind lfRule (pr k y)"
			(inst '(k1 x1 y1) '(k x y) 'lfrRightAt
				(λ (p) `(mpbid (Lsyl sx_indCong (sylc xPairEq ,(at 3 1) ,(at 3 3))) (Lmpd (sylc xPairEq ,(sym (at 3 1)) (sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3)))) ,p)))))
		(define F
			(fold
				(λ (u k)
					(add-theorem u ((each "lfrRight") k) '((x y set)) (str (two k 'x 'y) " e. lfrRights -> " (fine k 'y))
						(is-kind k `(Lsyl lfrRightUse (sylc xElL (sylc xPairEq ,(sym (at 1 1)) ,refl) ,(up 1))))))
				F twins))
		(define F
			(add-decided F 'lfrRightStep '((i t k x y set) (bound z set))
				#"(A. z (z es. i -> z ec. lfrRights) /\ lfrStep i t) /\ t = pr k (pr x y) -> sx_ind lfRule (pr k y)"
				'lfPlain 'lfrGives 'lfrStops 'lfrIsRec (append '(through lfrRightRec) (map (each "lfrRight") twins)) '(same lfPlainC lfrIsRecC)))
		(theorem F lfrRightAll ((X class)) #"sx_ind lfrRule X -> X e. lfrRights"
			`(!! sx_indInd2 i y z (exp (Lsyl lfrRightIn (!! iald k (!! iald x (!! iald w (exp
				(Lsyl (!! lfrRightStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))))))))
		(theorem F lfrFineOf ((k x y set)) #"sx_ind lfrRule (pr k (pr x y)) -> sx_ind lfRule (pr k y)" '(Lsyl lfrRightUse lfrRightAll))

		# -- Related environments have related values for the same names
		(theorem F lfrSetNew ((g x v y a set)) #"y = x /\ a = v -> lfHas y a (yb_set g x v)" '(Lsyl (bi2i (smSetAt xSetS xSetS)) orl))
		(theorem F lfrSetOld ((g x v y a set)) #"~ y = x /\ lfHas y a g -> lfHas y a (yb_set g x v)" '(Lsyl (bi2i (smSetAt xSetS xSetS)) orr))
		(theorem F lfrRecNew ((r g x a set)) #"lfMade r g x a -> lfHas x a (lm_recEnv r g)" (with-dummies (d1) '(Lsyl (bi2i lmrPartAt) orl)))
		(theorem F lfrRecOld ((r g x a set)) #"~ lfSome x r /\ lfHas x a g -> lfHas x a (lm_recEnv r g)" (with-dummies (d1 d2) '(Lsyl (bi2i lmrPartAt) orr)))
		# `SIDEMate x a h`: h has for x what is related to a, with a on the left for L and on the right for R
		(define (add-mates u side turn)
			(lets ((n (λ (s) (string->symbol (str "lfr" side s)))) (rel (λ (x y) (let ((p (turn x y))) (same 1 (car p) (cadr p)))))
					(val (λ (x y) (let ((p (turn x y))) (same 0 (car p) (cadr p)))))
					(both-are (λ (x y) (let ((p (turn x y))) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(car p) ,(cadr p)))))))
					(u (put u 'decls (cons (list 'def (n "Mate") 'local (def-text (n "Mate") '((X A H class) (dummy b set)) 'wff (str "E. b (lfHas X b H /\\ " (val 'A 'b) ")")) #false) (get u 'decls '()))))
					(mate (λ (x a h) (str (n "Mate") " " x " " a " " h)))
					(u (add-theorem u (n "SetNew") '((h x v w y a k set)) (str "((y = x /\\ a = v) /\\ " (val 'v 'w) ") /\\ k = yb_set h x w -> " (mate 'y 'a 'k))
							`(!! xPut b1 xSetS (iand (sylc xElR ,(sym (snd (up 1))) (Lsyl lfrSetNew (iand ,(fst (fst (fst (up 1)))) ,(at 1 1))))
								(mpbird ,(both-are (snd (fst (fst (up 1)))) (at 1 1)) ,(snd (fst (up 1))))))))
					(u (add-theorem u (n "SetOld") '((h x w y a k set)) (str "(~ y = x /\\ " (mate 'y 'a 'h) ") /\\ k = yb_set h x w -> " (mate 'y 'a 'k))
							(open (snd 'anl) (list '(b) (ex '(b) `(iand (sylc xElR ,(sym (snd (up 1))) (Lsyl lfrSetOld (iand ,(fst (fst (up 1))) ,(fst 'anr)))) ,(snd 'anr)))))))
					(u (add-theorem u (n "RecNew") '((r g h x a k set)) (str "(lfMade r g x a /\\ (" (fine 2 'r) " /\\ " (rel 'g 'h) ")) /\\ k = lm_recEnv r h -> " (mate 'x 'a 'k))
							(open (fst 'anl)
								(list '(q b)
									`(!! xPut c ,(tset '(3 (q . b) r . h))
										(iand (sylc xElR ,(sym (snd (up 2))) (Lsyl lfrRecNew ,(ex '(q b) `(iand ,(fst (at 2 1)) ,(at 2 2)))))
											(mpbird ,(both-are (snd (at 2 1)) (at 2 2))
												(Lsyl lfrInClo (iand
													(iand ,(fst (snd (fst (up 2)))) (Lsyl lfRecPair (iand (Lsyl lfRecFine ,(fst (snd (fst (up 2))))) ,(fst (at 2 1)))))
													,(snd (snd (fst (up 2)))))))))))))
					(u (add-theorem u (n "RecOld") '((r h x a k set)) (str "(~ lfSome x r /\\ " (mate 'x 'a 'h) ") /\\ k = lm_recEnv r h -> " (mate 'x 'a 'k))
							(open (snd 'anl) (list '(b) (ex '(b) `(iand (sylc xElR ,(sym (snd (up 1))) (Lsyl lfrRecOld (iand ,(fst (fst (up 1))) ,(fst 'anr)))) ,(snd 'anr))))))))
				u))
		(define F (add-mates (add-mates F "L" (λ (x y) (list x y))) "R" (λ (x y) (list y x))))
		(def F local lfrBoth ((X A G H class)) wff #"(lfHas X A G -> lfrLMate X A H) /\ (lfHas X A H -> lfrRMate X A G)")
		(def F local lfrMates ((G H class) (dummy x a set)) wff #"A. x A. a lfrBoth x a G H")
		(theorem F lfrBothC ((X A Y B G H class)) #"X = Y /\ A = B -> (lfrBoth X A G H <-> lfrBoth Y B G H)" (proof (by congr)))
		(theorem F lfrMatesC ((G H J K class)) #"G = J /\ H = K -> (lfrMates G H <-> lfrMates J K)" (proof (by congr)))
		(theorem F lfrMatesAt ((g h x a set) (bound y c set)) #"lfrMates g h -> lfrBoth x a g h"
			`(!! get y (Lcom12 (!! get c (exp (exp (mpbid (Lsyl lfrBothC (iand ,(eqs 'anr) ,(eqs 'anll))) anlr)))))))
		(theorem F lfrLMatesOf ((g h x a set)) #"lfrMates g h /\ lfHas x a g -> lfrLMate x a h" '(Lmpd anr (Lsyl anl (Lsyl (!! lfrMatesAt d1 d2) anl))))
		(theorem F lfrRMatesOf ((g h x a set)) #"lfrMates g h /\ lfHas x a h -> lfrRMate x a g" '(Lmpd anr (Lsyl anr (Lsyl (!! lfrMatesAt d1 d2) anl))))
		(theorem F lfrMatesOf ((P wff) (G H class) (bound x a set) (h #"P /\ lfHas x a G -> lfrLMate x a H") (k #"P /\ lfHas x a H -> lfrRMate x a G"))
			#"P -> lfrMates G H" '(!! iald x (!! iald a (iand (exp h) (exp k)))))
		(define F
			(fold
				(λ (u side)
					(lets ((n (λ (s) (string->symbol (str "lfr" side s)))) (left? (equal? side "L")) (gives (λ (h) (str (n "Mate") " y a " h)))
							(u (add-theorem u (n "Set") '((g h x v w y a j k set))
									(str "(((lfrMates g h /\\ " (same 0 'v 'w) ") /\\ (j = yb_set g x v /\\ k = yb_set h x w)) /\\ lfHas y a " (if left? 'j 'k) ") -> " (gives (if left? 'k 'j)))
									(cases* `(Lsyl lfSplit (sylc xElR ,((if left? fst snd) (snd 'anl)) anr))
										`(Lsyl ,(n "SetNew") (iand (iand anr ,(snd (fst (fst (up 1))))) ,((if left? snd fst) (snd (fst (up 1))))))
										`(Lsyl ,(n "SetOld") (iand (iand ,(fst 'anr) (Lsyl ,(n "MatesOf") (iand ,(fst (fst (fst (up 1)))) ,(snd 'anr)))) ,((if left? snd fst) (snd (fst (up 1))))))))))
						(add-theorem u (n "Rec") '((r g h y a j k set))
							(str "(((lfrMates g h /\\ (" (fine 2 'r) " /\\ " (same 1 'g 'h) ")) /\\ (j = lm_recEnv r g /\\ k = lm_recEnv r h)) /\\ lfHas y a " (if left? 'j 'k) ") -> " (gives (if left? 'k 'j)))
							(cases* `(Lsyl lfRecSplit (sylc xElR ,((if left? fst snd) (snd 'anl)) anr))
								`(Lsyl ,(n "RecNew") (iand (iand anr ,(snd (fst (fst (up 1))))) ,((if left? snd fst) (snd (fst (up 1))))))
								`(Lsyl ,(n "RecOld") (iand (iand ,(fst 'anr) (Lsyl ,(n "MatesOf") (iand ,(fst (fst (fst (up 1)))) ,(snd 'anr)))) ,((if left? snd fst) (snd (fst (up 1))))))))))
				F '("L" "R")))
		(theorem F lfrMates0 () #"lfrMates mz mz"
			`(ax_mp tru (!! lfrMatesOf x a (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfNone anr)) (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfNone anr)))))
		(theorem F lfrMatesSet ((g h x v w j k set)) (str "(lfrMates g h /\\ " (same 0 'v 'w) ") /\\ (j = yb_set g x v /\\ k = yb_set h x w) -> lfrMates j k") '(!! lfrMatesOf y a lfrLSet lfrRSet))
		(theorem F lfrMatesSets ((g h x v w set)) (str "lfrMates g h /\\ " (same 0 'v 'w) " -> lfrMates (yb_set g x v) (yb_set h x w)")
			(let ((env '(La1i (smSetSet xSetS (xSetP xSetS xSetS)))))
				`(!! opsUse j ,env (!! opsUse k ,env
					(mpbid (Lsyl lfrMatesC (iand ,(at 2 1) ,(at 2 2))) (Lsyl lfrMatesSet (iand ,(up 2) (iand ,(at 2 1) ,(at 2 2)))))))))
		(theorem F lfrMatesRec ((r g h j k set)) (str "(lfrMates g h /\\ (" (fine 2 'r) " /\\ " (same 1 'g 'h) ")) /\\ (j = lm_recEnv r g /\\ k = lm_recEnv r h) -> lfrMates j k")
			'(!! lfrMatesOf y a lfrLRec lfrRRec))
		(theorem F lfrMatesOfRec ((t r g g2 x y set))
			(str "((" (fine 2 'r) " /\\ (" (same 1 'g 'g2) " /\\ lfrMates g g2)) /\\ lfrIsRec t r g g2) /\\ t = pr u1 (pr x y) -> lfrMates x y")
			(open (snd 'anl)
				(list '(h j)
					(let ((is `(xInjD xSetS xSetS xSetS xSetS ,(snd `(xInjD ,(num-set 1) (xSetP xSetS xSetS) ,(num-set 1) (xSetP xSetS xSetS) ,(tr2 (snd (up 1)) (snd 'anr)))))) (known (fst (fst (up 1)))))
						`(Lsyl lfrMatesRec (iand
							(iand ,(snd (snd known)) (iand ,(fst known) ,(fst (snd known))))
							(iand ,(tr (fst is) (fst (fst 'anr))) ,(tr (snd is) (snd (fst 'anr))))))))))
		(def F local lfrLook ((T class) (dummy g h set)) wff #"A. g A. h (T = pr u1 (pr g h) -> lfrMates g h)")
		(def F local lfrLooks ((dummy t set)) class #"{t | sx_ind lfrRule t /\ lfrLook t}")
		(theorem F lfrLookC ((T S class)) #"T = S -> (lfrLook T <-> lfrLook S)" (proof (by congr)))
		(theorem F lfrLookAnd ((T class)) #"T e. lfrLooks -> sx_ind lfrRule T /\ lfrLook T" '(!! sx_abE t v (aneqd sx_indCong lfrLookC)))
		(theorem F lfrLookIn ((y set)) #"sx_ind lfrRule y /\ lfrLook y -> y ec. lfrLooks" '(bi2i (ax_mp mEqId (!! indBeta t (aneqd sx_indCong lfrLookC)))))
		(theorem F lfrLookEnv ((g h set)) (str (two 1 'g 'h) " e. lfrLooks -> " (same 1 'g 'h) " /\\ lfrMates g h")
			`(iand (Lsyl anl lfrLookAnd)
				,(inst '(g1 h1) '(g h) '(Lsyl anr lfrLookAnd)
					(λ (p) `(mpbid (Lsyl lfrMatesC (iand ,(at 2 1) ,(at 2 2))) (Lmpd (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))) ,p))))))
		(theorem F lfrLookVal ((v w set)) (str (two 0 'v 'w) " e. lfrLooks -> " (same 0 'v 'w)) '(Lsyl anl lfrLookAnd))
		(define F
			(add-decided F 'lfrLookStep '((i t g h set) (bound z set))
				#"(A. z (z es. i -> z ec. lfrLooks) /\ lfrStep i t) /\ t = pr u1 (pr g h) -> lfrMates g h"
				'lfPlain 'lfrGives 'lfrStops 'lfrIsRec 'lfrMates '(through lfrLookEnv lfrLookVal lfrMatesOfRec) '(back lfrMates0 lfrMatesSets) '(same lfPlainC lfrIsRecC lfrMatesC)))
		(theorem F lfrIsSus ((e g g2 v2 y set))
			(str "(((" (fine 3 'e) " /\\ " (fine 0 'v2) ") /\\ (lfrGives e g2 v2 /\\ lfrStops e g)) /\\ " (same 1 'g 'g2) ") /\\ y = " (two 0 '(lf_sus e g) 'v2) " -> sx_ind lfrRule y")
			'(mpbird (Lsyl sx_indCong anr) (Lsyl lfrInSus anl)))
		(define F
			(add-theorem F 'lfrClosed '((i y set) (bound z set)) #"A. z (z es. i -> z ec. sxuOf lfrRule) /\ lfrStep i y -> sx_ind lfrRule y"
				`(:steps (by decide lfPlain lfrIsRec lfrGives lfrStops (same lfPlainC lfrIsRecC lfrGivesC lfrStopsC) (through lfrInRec0 lfrIsSus) (back lfrInPlain ,@(map (λ (r) (named "lfrIn" r)) rows))))))
		(theorem F lfrLookFines ((i set) (bound z set)) #"A. z (z es. i -> z ec. lfrLooks) -> A. z (z es. i -> z ec. sxuOf lfrRule)"
			`(!! alimi z (imim2i (Lsyl (bi2i (ax_mp mEqId (!! indBeta p sx_indCong))) (Lsyl anl (Lsyl lfrLookAnd sx_elOf))))))
		(theorem F lfrLookAll ((X class)) #"sx_ind lfrRule X -> X e. lfrLooks"
			`(!! sx_indInd2 i y z (exp (Lsyl lfrLookIn (iand
				(Lsyl (!! lfrClosed z) (iand (Lsyl (!! lfrLookFines z) anl) (Lsyl (bi1i lfrStepAt) anr)))
				(!! iald g (!! iald h (exp
					(Lsyl (!! lfrLookStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))))))))
		(theorem F lfrEnvs ((g h set)) (str (same 1 'g 'h) " -> lfrMates g h") '(Lsyl anr (Lsyl lfrLookEnv lfrLookAll)))
		(theorem F lfrLookup ((g h x a set)) (str (same 1 'g 'h) " /\\ lfHas x a g -> lfrLMate x a h") '(Lsyl lfrLMatesOf (anim1 lfrEnvs)))
		(theorem F lfrLookupR ((g h x a set)) (str (same 1 'g 'h) " /\\ lfHas x a h -> lfrRMate x a g") '(Lsyl lfrRMatesOf (anim1 lfrEnvs)))

		# -- Parameters: what a call binds in a free run, the eager one binds too, to related values
		(theorem F lfrBindLeaf ((G wff) (Y class) (bound y i set) (hy #"xSet Y") (h #"G /\ y = Y -> klRows i y")) #"G -> sx_ind lm_bindRule Y"
			'(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i klRowsAt) h)))) Lid (La1i hy)))
		(define F (add-theorem F 'lfrAtEnd '((g y i set)) #"mz = mz /\ y = lm_bind lm_qEnd lm_nil g g -> klRows i y" '(:steps (by decide))))
		(theorem F lfrBindEnd ((g set)) #"lm_binds lm_qEnd lm_nil g g" `(ax_mp mEqId (!! lfrBindLeaf y1 i1 ,(tset '(((0 . 0) 0 . 0) g . g)) lfrAtEnd)))
		(define F
			(add-theorem F 'lfrAtRest '((x a g h y i set)) #"h = yb_set g x a /\ y = lm_bind (lm_qRest x) a g h -> klRows i y" '(:steps (by decide))))
		(theorem F lfrBindRest ((x a g h set)) #"h = yb_set g x a -> lm_binds (lm_qRest x) a g h" `(!! lfrBindLeaf y1 i1 ,(tset '(((1 . x) . a) g . h)) lfrAtRest))
		(define arg-from "lm_bind q a (yb_set g x v) h")
		(define F
			(add-theorem F 'lfrAtArg '((x q v a g h x1 z1 w1 y1 i1 set))
				(str "((((((lm_binds q a (yb_set g x v) h /\\ x1 = " arg-from ") /\\ z1 = " arg-from ") /\\ w1 = " arg-from
					") /\\ y1 = lm_bind (lm_qArg x q) (lm_pair v a) g h) /\\ x1 es. i1) /\\ z1 es. i1) /\\ w1 es. i1 -> klRows i1 y1")
				`(:steps (by decide lm_binds))))
		(theorem F lfrBindArg ((x q v a g h set)) #"lm_binds q a (yb_set g x v) h -> lm_binds (lm_qArg x q) (lm_pair v a) g h"
			`(!! lfrCloseAny x1 z1 w1 y1 i1 ,(tset '(((2 x . q) 2 v . a) g . h)) (iand Lid (iand Lid Lid)) (Lsyl (bi2i klRowsAt) lfrAtArg)))
		(def F local lfrTied ((Q A G H class) (dummy h set)) wff (str "E. h (lm_binds Q A G h /\\ " (same 1 'H 'h) ")"))
		(theorem F lfrTiedC ((Q A G H R B J K class)) #"Q = R /\ (A = B /\ (G = J /\ H = K)) -> (lfrTied Q A G H <-> lfrTied R B J K)" (proof (by congr)))
		(theorem F lfrTiedEnd ((h k set)) (str (same 1 'h 'k) " -> lfrTied lm_qEnd lm_nil k h")
			`(!! xPut j xSetS (iand (mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,refl anr))) (La1i lfrBindEnd))
				(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl anr))) anl))))
		(theorem F lfrTiedRest ((x a b g k h set)) (str "(" (same 1 'g 'k) " /\\ " (same 0 'a 'b) ") /\\ h = yb_set g x a -> lfrTied (lm_qRest x) b k h")
			`(!! xPut j (smSetSet xSetS (xSetP xSetS xSetS)) (iand (Lsyl lfrBindRest anr)
				(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(snd 'anl) anr))) (Lsyl lfrInEnvSet (iand ,refl ,(fst 'anl)))))))
		(theorem F lfrTiedArg ((x q v b k h set)) #"lfrTied q b (yb_set k x v) h -> lfrTied (lm_qArg x q) (lm_pair v b) k h"
			(open 'Lid (list '(j) (ex '(j) `(iand (Lsyl lfrBindArg ,(fst 'anr)) ,(snd 'anr))))))
		(def F local lfrTake ((T Q A G H B K class)) wff
			(str "T = lm_bind Q A G H -> " (same 0 'A 'B) " /\\ " (same 1 'G 'K) " -> lfrTied Q B K H"))
		(def F local lfrBound ((T class) (dummy q a g h b k set)) wff #"A. q A. a A. g A. h A. b A. k lfrTake T q a g h b k")
		(def F local lfrBounds ((dummy t set)) class #"{t | lfrBound t}")
		(theorem F lfrBoundC ((T S class)) #"T = S -> (lfrBound T <-> lfrBound S)" (proof (by congr)))
		(theorem F lfrBoundAt ((T class)) #"T e. lfrBounds -> lfrBound T" '(!! sx_abE t v lfrBoundC))
		(theorem F lfrBoundIn ((y set)) #"lfrBound y -> y ec. lfrBounds" '(bi2i (ax_mp mEqId (!! indBeta t lfrBoundC))))
		(define same-args (str (same 0 'a 'b) " /\\ " (same 1 'g 'k)))
		(define (both-of e f) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,e ,f))))
		(define (bind-of q a g h) `(sylc xPairEq (sylc xPairEq ,(sym q) ,(sym a)) (sylc xPairEq ,(sym g) ,(sym h))))
		(define tied `(Lsyl lfrTiedC (iand ,(at 6 1) (iand ,(at 6 5) (iand ,(at 6 6) ,(at 6 4))))))
		(theorem F lfrBoundUse ((q a g h b k set)) (str "lm_bind q a g h e. lfrBounds /\\ (" same-args ") -> lfrTied q b k h")
			(inst '(q1 a1 g1 h1 b1 k1) '(q a g h b k) '(Lsyl lfrBoundAt anl)
				(λ (p)
					`(mpbid ,tied (Lmpd (iand (mpbird ,(both-of (at 6 2) (at 6 5)) ,(fst (snd (up 6)))) (mpbird ,(both-of (at 6 3) (at 6 6)) ,(snd (snd (up 6)))))
						(Lmpd ,(bind-of (at 6 1) (at 6 2) (at 6 3) (at 6 4)) ,p))))))
		(theorem F lfrBoundNext ((q a g x v h b k w set))
			(str "lm_bind q a (yb_set g x v) h e. lfrBounds /\\ ((" same-args ") /\\ " (same 0 'v 'w) ") -> lfrTied q b (yb_set k x w) h")
			(let ((env '(La1i (smSetSet xSetS (xSetP xSetS xSetS)))) (known (snd (up 2))))
				`(!! opsUse d ,env (!! opsUse m ,env
					(mpbid (Lsyl lfrTiedC (iand ,refl (iand ,refl (iand ,(at 2 2) ,refl))))
						(Lsyl lfrBoundUse (iand
							(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,refl)) ,(fst (up 2)))
							(iand ,(fst (fst known)) (mpbird ,(both-of (at 2 1) (at 2 2)) (Lsyl lfrInEnvSet (iand ,refl (iand ,(snd (fst known)) ,(snd known)))))))))))))
		(theorem F lfrTiedRests ((x a b g k set)) (str same-args " -> lfrTied (lm_qRest x) b k (yb_set g x a)")
			`(!! opsUse h (La1i (smSetSet xSetS (xSetP xSetS xSetS)))
				(mpbid (Lsyl lfrTiedC (iand ,refl (iand ,refl (iand ,refl ,(at 1 1))))) (Lsyl lfrTiedRest (iand (iand ,(snd (up 1)) ,(fst (up 1))) ,(at 1 1))))))
		(theorem F lfrOfPlain ((n x y set)) (str (same 0 '(pr n x) 'y) " -> lfPlain n -> y = pr n x")
			`(!! sxuInv x1 j1 z1 lfrMono (exp (Lsyl (!! lfrPlainFrom z1)
				(iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfrStepAt) ,(snd (fst 'anl)))) (iand ,(snd 'anl) anr))))))
		(define F (add-theorem F 'lfrNilPlain '() #"mz = mz -> lfPlain mz" '(:steps (by decide))))
		(theorem F lfrOfNil ((y set)) (str (same 0 'lm_nil 'y) " -> y = lm_nil")
			(gets 0 (list (list 'n `(La1i ,(num-set 0))) (list 'x `(La1i ,(num-set 0))))
				(let ((is `(sylc xPairEq ,(at 2 1) ,(at 2 2))))
					(tr `(Lmpd (mpbird (Lsyl lfPlainC ,(at 2 1)) (La1i (ax_mp mEqId lfrNilPlain)))
							(Lsyl lfrOfPlain (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,is ,refl))) ,(up 2))))
						is))))
		(define F (add-theorem F 'lfrPrimPlain '() #"mz = mz -> lfPlain (Tb0 (Tb1 u1))" '(:steps (by decide))))
		(theorem F lfrOfPrim ((n y set)) (str (same 0 '(lm_prim n) 'y) " -> y = lm_prim n")
			(gets 0 (list (list 'm `(La1i ,(num-set 6))))
				(let ((is `(sylc xPairEq ,(at 1 1) ,refl)))
					(tr `(Lmpd (mpbird (Lsyl lfPlainC ,(at 1 1)) (La1i (ax_mp mEqId lfrPrimPlain)))
							(Lsyl lfrOfPlain (mpbird ,(both-of is refl) ,(up 1))))
						is))))
		(define F
			(add-decided F 'lfrBoundStep '((i y q a g h b k set) (bound z set))
				(str "((A. z (z es. i -> z ec. lfrBounds) /\\ klRows i y) /\\ y = lm_bind q a g h) /\\ (" same-args ") -> lfrTied q b k h")
				'lfrTied '(through lfrBoundNext lfrOfNil lfrOfPair) '(back lfrTiedEnd lfrTiedRests lfrTiedArg) '(same lfrTiedC)))
		(theorem F lfrBoundAll ((X class)) #"sx_ind lm_bindRule X -> X e. lfrBounds"
			`(!! sx_indInd2 i y z (exp (Lsyl lfrBoundIn (!! iald q (!! iald a (!! iald g (!! iald h (!! iald b (!! iald k (exp (exp
				(Lsyl (!! lfrBoundStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i klRowsAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))))))))))
		(theorem F lfrBinds ((q a g h b k set)) (str "lm_binds q a g h /\\ (" same-args ") -> lfrTied q b k h") '(Lsyl lfrBoundUse (anim1 lfrBoundAll)))
		(theorem F lfrBindsRec ((q a r g h b k set)) (str "lm_binds q a (lm_recEnv r g) h /\\ (" (fine 2 'r) " /\\ (" same-args ")) -> lfrTied q b (lm_recEnv r k) h")
			(lets ((fine-r (fst (snd (up 2)))) (args (snd (snd (up 2)))) (rec-set `(Lsyl lfRecEnvSet ,(fst '(Lsyl anr anl)))))
				`(!! opsUse d (Lsyl lfRecEnvSet ,(fst 'anr)) (!! opsUse m ,rec-set
					(mpbid (Lsyl lfrTiedC (iand ,refl (iand ,refl (iand ,(at 2 2) ,refl))))
						(Lsyl lfrBinds (iand
							(mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,(at 2 1) ,refl))) ,(fst (up 2)))
							(iand ,(fst args) (mpbird ,(both-of (at 2 1) (at 2 2)) (Lsyl lfrInRec (iand ,fine-r ,(snd args))))))))))))

		# -- The same for classes that are sets, as `decide` wants them: `lfrMkNAME` and `lfrByNAME`
		(define (given-on r on)
			(str "(" (conj (map (λ (p) (fine (cadr p) (on (caddr p)))) (filter (λ (p) (eq? (car p) 'fine)) (parts r)))) " /\\ "
				(conj (map (λ (p) (same (car p) (on (cadr p)) (on (caddr p)))) (pairs r))) ")"))
		(define F
			(fold
				(λ (u r)
					(add-lifted u (named "lfrMk" r) (named "lfrIn" r) (append (names r) (new-names r)) (λ (on) (given-on r on))
						(λ (on) (same (kind r) (on (form r)) (on (other r (form r)))))))
				F (filter inner? rows)))
		(define (add-by u name xs k form conclusion)
			(add-lifted u (string->symbol (str "lfrBy" name)) (string->symbol (str "lfrOf" name)) (append xs '(y)) (λ (on) (same k (on form) (on 'y))) conclusion))
		(define (like-on name xs) (λ (on) (foldr (λ (x s) (str x " " s)) (str (on 'y)) (cons (str "lfrLike" name) (map on xs)))))
		(define invertible (remove (λ (r) (= (kind r) 1)) rows))
		(define F (fold (λ (u r) (add-by u (car r) (names r) (kind r) (form r) (like-on (car r) (names r)))) F invertible))
		(define F (add-by F "Sus" '(e g) 0 '(lf_sus e g) (like-on "Sus" '(e g))))
		(define F (add-by F "Nil" '() 0 'lm_nil (λ (on) (str (on 'y) " = lm_nil"))))
		(define F (add-by F "Prim" '(n) 0 '(lm_prim n) (λ (on) (str (on 'y) " = lm_prim " (on 'n)))))
		(define F (add-by F "Plain"'(n x) 0 '(pr n x) (λ (on) (str "(lfPlain " (on 'n) " -> " (on 'y) " = " (show (on '(pr n x))) ")"))))
		(define F
			(add-lifted F 'lfrMkPlain 'lfrInPlain '(n x) (λ (on) (str "lfPlain " (on 'n))) (λ (on) (same 0 (on '(pr n x)) (on '(pr n x))))))
		(define F
			(add-lifted F 'lfrMkSus 'lfrInSus '(e g h v)
				(λ (on) (str "(((" (fine 3 (on 'e)) " /\\ " (fine 0 (on 'v)) ") /\\ (" (show (on '(lfrGives e h v))) " /\\ " (show (on '(lfrStops e g))) ")) /\\ " (same 1 (on 'g) (on 'h)) ")"))
				(λ (on) (same 0 (on '(lf_sus e g)) (on 'v)))))
		(define by-likes (map (each "lfrBy") (append '(Sus Nil) (map car invertible))))
		(define by-forms (append '(lfrMkPlain) (map (λ (r) (named (if (inner? r) "lfrMk" "lfrIn") r)) rows)))
		# a theorem by `decide` with all that is known of related things
		(define (add-related u name binders stmt . more)
			(let ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))))
				(add-theorem u name binders stmt
					`(:steps (by decide lfrGives lfrStops lfPlain ,@(remove pair? more) (through ,@(under 'through) ,@by-likes) (back ,@(under 'back) ,@by-forms)
						(same lfrGivesC lfrStopsC lfPlainC ,@(under 'same)))))))

		# -- Steps of the machine from related states: the eager one has a step to what the free one went to
		(theorem F lfrBindsC ((Q A G H R B J K class)) #"Q = R /\ (A = B /\ (G = J /\ H = K)) -> (lm_binds Q A G H <-> lm_binds R B J K)" (proof (by congr)))
		(define goes-ap (str "E. u (lm_apStep z u /\\ " (same 6 't 'u) ")"))
		(def F local lfrCalled ((Z T class) (dummy c h k q r g a set)) wff
			(str "E. q E. c E. r E. g E. a E. k E. h ((Z = lm_ap (lm_clo q c r g) a k /\\ lm_binds q a (lm_recEnv r g) h) /\\ " (same 6 'T '(lm_ev c h k)) ")"))
		(define F
			(add-related F 'lfrCallParts '((s z t q b r g a k set))
				(str "(" (same 6 's 'z) " /\\ s = lm_ap (lm_clo q b r g) a k) /\\ lm_apStep s t -> lfrCalled z t")
				'(through lfrBindsRec) '(same lfrBindsC lfrTiedC)))
		(define F
			(add-related F 'lfrCallStep '((z q c r g a h k u set)) "(z = lm_ap (lm_clo q c r g) a k /\\ lm_binds q a (lm_recEnv r g) h) /\\ u = lm_ev c h k -> lm_apStep z u" 'lm_binds
				'(same lfrBindsC)))
		# from a u that is the class T by its set, and from what is related to T
		(define (to-state set step near)
			`(!! xPut u ,set (iand ,step (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl ,(at 1 1)))) ,near))))
		(theorem F lfrCall ((s z t q b r g a k set) (bound u set))
			(str "(" (same 6 's 'z) " /\\ s = lm_ap (lm_clo q b r g) a k) /\\ lm_apStep s t -> " goes-ap)
			(open 'lfrCallParts
				(list '(q1 c1 r1 g1 a1 k1 h1) (to-state (tset '(0 c1 h1 . k1)) `(Lsyl lfrCallStep (iand ,(fst (at 2 1)) anr)) (snd (at 2 1))))))

		(def F local lfrCarIs ((A E V class) (dummy x d set)) wff #"E. x E. d (A = lm_one (lm_pair x d) /\ (E = mz /\ V = lm_one x))")
		(define F
			(add-decided F 'lfrCarRow '((n y a e v set)) #"(n = lp_car /\ rwRow n y) /\ y = pr a (pr e v) -> lfrCarIs a e v" 'lp_diff 'lp_divides 'lp_octets 'lp_says 'bytes_seq))
		(define F
			(add-decided F 'lfrRowCar '((n y x d set)) #"n = lp_car /\ y = pr (lm_one (lm_pair x d)) (pr mz (lm_one x)) -> rwRow n y"))
		(theorem F lfrCarOut ((n a e v set)) #"n = lp_car /\ pr n (pr a (pr e v)) e. lp_table -> lfrCarIs a e v"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl lfrCarRow (iand (iand ,(fst 'anl) (Lsyl (bi1i rwRowAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(snd 'anl))))) anr))))
		(theorem F lfrCarIn ((x d set)) #"mz = mz -> pr lp_car (pr (lm_one (lm_pair x d)) (pr mz (lm_one x))) e. lp_table"
			`(!! opsUse n (La1i ,(num-set 1)) (!! opsUse y1 (La1i ,(tset '((2 (2 x . d) 0 . 0) 0 2 x 0 . 0)))
				(sylc xElL (sylc xPairEq ,(at 2 1) ,(at 2 2)) (Lsyl (bi1i xEdge) (Lsyl (bi2i rwRowAt) (Lsyl lfrRowCar (iand ,(at 2 1) ,(at 2 2)))))))))
		(def F local lfrOnPair ((Z T class) (dummy x d k set)) wff
			(str "E. x E. d E. k (Z = lm_ap (lm_prim lp_car) (lm_one (lm_pair x d)) k /\\ " (same 6 'T '(lm_rt (lm_one x) k)) ")"))
		(define F
			(add-related F 'lfrCarParts '((s z e t a k set))
				(str "(" (same 6 's 'z) " /\\ s = lm_ap (lm_prim lp_car) a k) /\\ lm_primStep lp_table s e t -> lfrOnPair z t")
				'(through lfrByPrim lfrCarOut)))
		(theorem F lfrCarStep ((z x d k e u set)) #"(z = lm_ap (lm_prim lp_car) (lm_one (lm_pair x d)) k /\ e = mz) /\ u = lm_rt (lm_one x) k -> lm_primStep lp_table z e u"
			(lets ((n (at 4 1)) (a (at 4 2)) (v (at 4 3)) (l (at 4 4)) (given (up 4)) (e (snd (fst given))))
				`(!! xPut n1 ,(num-set 1) (!! xPut a1 ,(tset '(2 (2 x . d) 0 . 0)) (!! xPut v1 ,(tset '(2 x 0 . 0)) (!! xPut l1 (! xSetS k)
					(iand
						(iand ,(tr (fst (fst given)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(sym n)) (sylc xPairEq ,(sym a) ,(sym l)))))
							(sylc xElL (sylc xPairEq ,(sym n) (sylc xPairEq ,(sym a) (sylc xPairEq ,(sym e) ,(sym v)))) (La1i (ax_mp mEqId lfrCarIn))))
						(orrd (iand (Lsyl inot (exp (sylc absurd (La1i (xPairNe ,(num-set 2))) ,(tr2 (list 'Lsyl v 'anl) 'anr))))
							,(tr (snd given) `(sylc xPairEq ,refl (sylc xPairEq ,(sym v) ,(sym l)))))))))))))
		(theorem F lfrCar ((s z e t a k set) (bound f u set))
			(str "(" (same 6 's 'z) " /\\ s = lm_ap (lm_prim lp_car) a k) /\\ lm_primStep lp_table s e t -> E. f E. u ((f = mz /\\ lm_primStep lp_table z f u) /\\ " (same 6 't 'u) ")")
			(open 'lfrCarParts
				(list '(x1 d1 k1)
					`(!! xPut f ,(num-set 0) (!! xPut u ,(tset '(1 (2 x1 0 . 0) . k1))
						(iand (iand ,(at 3 2) (Lsyl lfrCarStep (iand (iand ,(fst (at 3 1)) ,(at 3 2)) ,(at 3 3))))
							(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl ,(at 3 3)))) ,(snd (at 3 1)))))))))

		# passing an argument as a suspension, where the eager run has its value
		(define F
			(add-related F 'lfrPass '((a b g k g2 k2 v set))
				(str "((" (fine 3 'a) " /\\ " (fine 3 'b) ") /\\ (" (same 1 'g 'g2) " /\\ " (same 4 'k 'k2) ")) /\\ (" (fine 0 'v) " /\\ (lfrGives a g2 v /\\ lfrStops a g)) -> "
					(same 6 '(lm_ev b g (pr (lm_kRest (lf_sus a g)) k)) '(lm_ev b g2 (pr (lm_kRest v) k2))))
				'(through lfrInSus)))
		# and evaluating one that was given back: the eager run was once in a related state, and has its value now
		(def F local lfrOnce ((E G K Z class) (dummy h v l set)) wff
			(str "E. h E. v E. l ((Z = lm_rt (lm_one v) l /\\ " (same 6 '(lm_ev E G K) '(lm_ev E h l)) ") /\\ lfrGives E h v)"))
		(define F
			(add-related F 'lfrForce '((e g k z set)) (str (same 6 '(lm_rt (lm_one (lf_sus e g)) k) 'z) " -> lfrOnce e g k z")
				'(through lfrInSus)))
	))
