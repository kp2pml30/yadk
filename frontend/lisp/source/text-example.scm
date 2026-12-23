# A text that is a program, so `lm_text` is not empty: the octets, the datums, and the rules of text.scm that they need
(define-library (frontend lisp source text-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx text literal) n text name numeral num nat-set)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp source text) params-rule expr-rule forms-rule)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend sx text literal) F) frontend/sx/text/literal:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/text-example"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/text/literal:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define F (congr-lemmas F '((pr 2 #f))))
		(define (closed p) `(ax_mp tru ,p))

		# -- Congruences and sets
		(theorem F ltIsC ((S X Y class)) #"X = Y -> (lt_is S X <-> lt_is S Y)" (proof (by congr)))
		(theorem F ltNameC ((X N Y M class)) #"X = Y /\ N = M -> (lt_name X N <-> lt_name Y M)" (proof (by congr)))
		(theorem F ltFreeC ((X N Y M class)) #"X = Y /\ N = M -> (lt_free X N <-> lt_free Y M)" (proof (by congr)))
		(theorem F ltAddC ((T N U M class)) #"T = U /\ N = M -> lt_add T N = lt_add U M" (proof (by congr)))
		(theorem F ltBothC ((S T U V class)) #"S = U /\ T = V -> lt_both S T = lt_both U V" (proof (by congr)))
		(define add-at '(!! mBeta x (oreqd xClel (Lsyl Teqeq1 (bi2i mSetEq)))))
		(define (member-of is p) `(Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElR ,(sym is) (Lsyl sx_elOf ,p)))))
		(theorem F ltAddSet ((T N class) (ht #"xSet T") (hn #"xSet N")) #"xSet (lt_add T N)"
			(closed
				(wits '((a ht) (k hn) (b insertExists))
					`(Lsyl (!! bsSep s t) (!! iald t (exp (mpbird (Lsyl insertAt ,(at 4 3))
						,(cases* `(Lsyl (bi1i ,add-at) anr)
							`(orld ,(member-of (at 5 1) 'anr))
							`(orrd (Lsyl (bi1i mSetEq) ,(to 'anr (at 5 2))))))))))))
		(theorem F ltAddNew ((T N class) (hn #"xSet N")) #"N e. lt_add T N"
			(closed (wits '((k hn)) `(sylc xElL anr (Lsyl sx_elOf (Lsyl (bi2i ,add-at) (orrd anr)))))))
		(theorem F ltBothSet ((S T class) (hs #"xSet S") (ht #"xSet T")) #"xSet (lt_both S T)"
			(closed
				(wits '((a hs) (b ht) (u ws_hull2))
					`(Lsyl (!! bsSep s t) (!! iald t (exp
						,(cases* '(Lsyl (bi1i (!! mBeta x (oreqd xClel xClel))) anr)
							`(sylc inclAt ,(fst (at 5 3)) ,(member-of (at 5 1) 'anr))
							`(sylc inclAt ,(snd (at 5 3)) ,(member-of (at 5 2) 'anr)))))))))

		# -- The rules as theorems, over terms of numbers, names, pairs, and these heads: the congruence of each, and that it is a set
		(define nil-set '(ax_mp sx_dNil_set Lid))
		(define (cell-set a b) `(ax_mp ,b (ax_mp ,a sx_dPair_set)))
		(define heads
			(list
				(list 'nil (λ () refl) (λ () nil-set))
				(list 'cell (λ (a b) `(sylc sx_dPair_eq ,a ,b)) cell-set)
				(list 'number (λ (a) `(Lsyl sx_dNumber_eq ,a)) (λ (a) `(ax_mp ,a sx_dNumber_set)))
				(list 'value (λ (a) (tr `(Lsyl natvEq ,a) '(La1i (ax_mp h anr)))) (λ (a) 'hn))
				(list 'add (λ (a b) `(Lsyl ltAddC (iand ,a ,b))) (λ (a b) `(ltAddSet ,a ,b)))
				(list 'both (λ (a b) `(Lsyl ltBothC (iand ,a ,b))) (λ (a b) `(ltBothSet ,a ,b)))
				(list 'set (λ (a b c) `(Lsyl smSetC (iand (iand ,a ,b) ,c))) (λ (a b c) `(smSetSet ,a (xSetP ,b ,c))))))
		(define (walk t number leaf pair pick)
			(let go ((t t))
				(cond
					((number? t) (number t))
					((symbol? t) (leaf t))
					((assq (car t) heads) (apply (pick (assq (car t) heads)) (map go (cdr t))))
					(else (pair (go (car t)) (go (cdr t)))))))
		# G -> T = T', from the proofs IS of it for the names of T
		(define (cong t is) (walk t (λ (n) refl) is (λ (a b) `(sylc xPairEq ,a ,b)) cadr))
		# Rule I of the K at AT derives the term T from the premise PREM, or #false. NAMES are those of the rule, each with a proof
		# that its class is a set; SPARE are names for those of the other rules. BODY proves what the rule asks from `is`, of a name
		# that it is its class, from `mem`, of a term that it is in the set of the premises, and from the proof that T is derived
		(define (derive at-rule prem names spare i k t body)
			(lets ((b (if prem 3 1)) (d (+ b (length names))) (vars (map car names))
					(is (λ (x) (let loop ((l vars) (j (+ b 1))) (if (eq? x (car l)) (at d j) (loop (cdr l) (+ j 1))))))
					(mem (λ (t) `(sylc xElL ,(sym (cong t is)) (Lsyl sxrMem (iand ,(at d 1) ,(at d 3))))))
					(set (walk t num-set (λ (x) (cadr (assq x names))) (λ (a b) `(xSetP ,a ,b)) caddr))
					(edge
						`(Lsyl (bi2i ,at-rule)
							,(wits names (nth-or i k (ex vars (body is mem (to (at d (if prem 2 1)) (cong t is)))))))))
				(with-dummies ,spare
					(closed
						`(Lmpd (La1i ,set)
							,(if prem `(Lmpd (La1i ,prem) (!! sx_indI1c x1 y1 (exp (exp (!! iald i1 (exp ,edge))))))
								`(!! sx_indI0c y1 (exp (!! iald i1 ,edge)))))))))
		(define (spares k) (map (λ (i) (string->symbol (str "d" i))) (iota 1 1 (+ k 1))))
		(define (as thm is p) `(mpbird (Lsyl ,thm ,is) (La1i ,p)))
		(define (both a b) `(iand ,a ,b))
		(define (rule-at c) `(!! relationAt a1 b1 (exp (Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))))

		(def F local ltParamsP ((E U class) (i y set) (dummy x n d q t set)) wff params-rule)
		(theorem F ltParamsC ((E U class) (i y j z set)) #"i = j /\ y = z -> (ltParamsP E U i y <-> ltParamsP E U j z)" (proof (by congr)))
		(theorem F ltParamsAt ((E U class) (i y set)) #"iterEdge i y (lt_paramsRule E U) <-> ltParamsP E U i y"
			(with-dummies ,(spares 5) (rule-at 'ltParamsC)))
		(def F local ltExprP ((i y set) (dummy s x n v k a b c d e f g q r t set)) wff expr-rule)
		(theorem F ltExprC ((i y j z set)) #"i = j /\ y = z -> (ltExprP i y <-> ltExprP j z)" (proof (by congr)))
		(theorem F ltExprAt ((i y set)) #"iterEdge i y lt_exprRule <-> ltExprP i y"
			(with-dummies ,(spares 15) (rule-at 'ltExprC)))
		(def F local ltFormsP ((i y set) (dummy s x m n k a b d e f q set)) wff forms-rule)
		(theorem F ltFormsC ((i y j z set)) #"i = j /\ y = z -> (ltFormsP i y <-> ltFormsP j z)" (proof (by congr)))
		(theorem F ltFormsAt ((i y set)) #"iterEdge i y lt_formsRule <-> ltFormsP i y"
			(with-dummies ,(spares 11) (rule-at 'ltFormsC)))

		(theorem F ltParamsNil ((E U class) (he #"xSet E") (hu #"xSet U")) #"lt_params sx_dNil E U E U"
			(with-dummies ,(spares 5)
				(closed `(Lmpd (La1i (xSetP ,nil-set (xSetP he hu))) (!! sx_indI0c y1 (exp (!! iald i1 (Lsyl (bi2i ltParamsAt) (orld anr)))))))))
		(theorem F ltParamsCons ((E U D Q T X N class) (hd #"xSet D") (hq #"xSet Q") (ht #"xSet T") (hx #"xSet X") (hn #"xSet N")
				(f #"lt_free X N") (new #"~ N e. T") (h #"lt_params D E U Q T"))
			#"lt_params (sx_dPair X D) E U (lm_qArg N Q) (lt_add T N)"
			(derive 'ltParamsAt 'h '((x hx) (n hn) (d hd) (q hq) (t ht)) '() 1 2 '((cell x d) (2 n . q) . (add t n))
				(λ (is mem y)
					(both
						(both (mem '(d q . t))
							(both (as 'ltFreeC (both (is 'x) (is 'n)) 'f)
								`(mtd (La1i new) (exp (sylc xElR ,(down (is 't)) (sylc xElL ,(down (is 'n)) (Lsyl sx_elOf anr)))))))
						y))))
		(theorem F ltNumber ((S X N class) (hs #"xSet S") (hn #"xSet N") (h #"sx_isNat X /\ natv X = N"))
			#"lt_expr S (sx_dNumber X) (lm_const (lp_nat N))"
			(derive 'ltExprAt #false '((s hs) (x (ax_mp (ax_mp h anl) sx_indSet))) (spares 13) 1 12 '(0 s (number x) 1 8 . (value x))
				(λ (is mem y) (both (as 'sxrNatC (is 'x) '(ax_mp h anl)) y))))
		(theorem F ltLambda ((S K D Q T B E class) (hs #"xSet S") (hk #"xSet K") (hd #"xSet D") (hq #"xSet Q") (ht #"xSet T") (hb #"xSet B")
				(he #"xSet E") (l #"lt_is lt_lambda K") (p #"lt_params D lm_qEnd mz Q T") (h #"lt_expr (lt_both S T) B E"))
			#"lt_expr S (lt_l3 K D B) (lm_lam Q E)"
			(derive 'ltExprAt 'h '((s hs) (k hk) (d hd) (q hq) (t ht) (b hb) (e he)) (spares 8) 3 12 '(0 s (cell k (cell d (cell b (nil)))) 2 q . e)
				(λ (is mem y)
					(both (both (both (as 'ltIsC (is 'k) 'l) (as 'sx_indCong (cong '(d q . t) is) 'p)) (mem '(0 (both s t) b . e))) y))))
		(theorem F ltFormsEnd ((S M N class) (hs #"xSet S") (hm #"xSet M") (hn #"xSet N") (l #"lt_is lt_main M") (m #"lt_name M N") (b #"N e. S"))
			#"sx_ind lt_formsRule (pr S (pr sx_dNil (lt_exit N)))"
			(derive 'ltFormsAt #false '((s hs) (m hm) (n hn)) (spares 8) 0 4
				'(s (nil) 5 7 (1 6 . 19) 7 (0 . 0) 7 (5 7 (0 . n) 7 (0 . 0) 6 . 0) 6 . 0)
				(λ (is mem y)
					(both (both (as 'ltIsC (is 'm) 'l) (as 'ltNameC (both (is 'm) (is 'n)) 'm))
						(both `(Lsyl sx_elAt (sylc xElR ,(sym (is 's)) (sylc xElL ,(sym (is 'n)) (La1i b)))) y)))))
		(theorem F ltFormsLambda ((S K X N A D Q B E class) (hs #"xSet S") (hk #"xSet K") (hx #"xSet X") (hn #"xSet N") (ha #"xSet A") (hd #"xSet D")
				(hq #"xSet Q") (hb #"xSet B") (he #"xSet E") (l #"lt_is lt_define K") (f #"lt_free X N")
				(a #"lt_expr (lt_add S N) A (lm_lam Q B)") (h #"sx_ind lt_formsRule (pr (lt_add S N) (pr D E))"))
			#"sx_ind lt_formsRule (pr S (pr (sx_dPair (lt_l3 K X A) D) (lt_let N (lm_rec (yb_set mz N (pr Q B)) (lm_var N)) E)))"
			(derive 'ltFormsAt 'h '((s hs) (k hk) (x hx) (n hn) (a ha) (d hd) (q hq) (b hb) (f he)) (spares 2) 1 4
				'(s (cell (cell k (cell x (cell a (nil)))) d) 5 7 (2 (2 n 0 . 0) . f) 7 (3 (set 0 n (q . b)) 0 . n) 6 . 0)
				(λ (is mem y)
					(both
						(both (both (as 'ltIsC (is 'k) 'l) (as 'ltFreeC (both (is 'x) (is 'n)) 'f))
							(both (as 'sx_indCong (cong '(0 (add s n) a 2 q . b) is) 'a) (mem '((add s n) d . f))))
						y))))

		# -- Names
		(define (octets s) (string->list s))
		(define (number s) (fold (λ (n c) (+ (* 256 n) c)) 0 (octets s)))
		(define (bits k) (if (= k 0) "sx_Z" (str (if (even? k) "(sx_B0 " "(sx_B1 ") (bits (quotient k 2)) ")")))
		(define (dname s) (str "sx_dName " (bits (number s))))
		(define (name-set s) `(ax_mp (ax_mp (ax_mp ,(num (number s)) anl) sx_indSet) sx_dName_set))
		(define (word s) (closed (name (octets s) '())))
		(theorem F ltOther ((bound j set) (S X Y class) (h #"lt_is S Y") (ne #"~ X = Y")) #"~ lt_is S X"
			`(mt
				,(wits `((j ,(num-set 0)))
					(fst `(Lsyl (!! sxuAtomFun j)
						(iand (iand (La1i sxrSeq0) (mpbird (Lsyl sxrSeqC anr) (La1i sxrSeq0)))
							(iand anl (mpbird (Lsyl sxrAtomC (iand (iand ,refl ,refl) anr)) (La1i h)))))))
				ne))
		(theorem F ltNameNe ((X Y N M class) (hx #"sx_isNat X /\ natv X = N") (hy #"sx_isNat Y /\ natv Y = M") (ne #"~ N = M"))
			#"~ sx_dName X = sx_dName Y"
			`(mt ,(tr (sym '(La1i (ax_mp hx anr))) (tr '(Lsyl natvEq sx_dName_inj1) '(La1i (ax_mp hy anr)))) ne))
		(theorem F ltNameIs ((X N class) (h #"sx_isNat X /\ natv X = N")) #"lt_name (sx_dName X) N"
			(closed
				`(!! xPut x (ax_mp (ax_mp h anl) sx_indSet)
					(iand (mpbird (Lsyl sxrNatC anr) (La1i (ax_mp h anl)))
						(iand ,(sym '(Lsyl sx_dName_eq anr)) ,(sym (tr '(Lsyl natvEq anr) '(La1i (ax_mp h anr)))))))))
		(theorem F ltWordLambda () (str "lt_is lt_lambda (" (dname "lambda") ")") (word "lambda"))
		(theorem F ltWordRec () (str "lt_is lt_rec (" (dname "rec") ")") (word "rec"))
		(theorem F ltWordIf () (str "lt_is lt_if (" (dname "if") ")") (word "if"))
		(theorem F ltWordDefine () (str "lt_is lt_define (" (dname "define") ")") (word "define"))
		(theorem F ltWordQuote () (str "lt_is sxt_quote (" (dname "quote") ")") (word "quote"))
		(theorem F ltWordMain () (str "lt_is lt_main (" (dname "main") ")") (word "main"))
		(define (free s)
			(lets ((k (number s))
					(no (λ (thm w) `(sylc absurd (La1i (!! ltOther j1 ,thm (ltNameNe ,(num k) ,(num (number w)) ,(ne k (number w))))) Lid))))
				`(ax_mp tru (iand (La1i (ltNameIs ,(num k)))
					(La1i (ax_mp
						(eori (eori (eori ,(no 'ltWordLambda "lambda") ,(no 'ltWordRec "rec")) (eori ,(no 'ltWordIf "if") ,(no 'ltWordDefine "define")))
							,(no 'ltWordQuote "quote"))
						inot))))))
		(def F lte_main () class
			#"Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))))))))))))))))))))))))")
		(def F lte_x () class "sxt_x")
		(theorem F ltFreeMain () (str "lt_free (" (dname "main") ") lte_main") (free "main"))
		(theorem F ltFreeX () (str "lt_free (" (dname "x") ") lte_x") (free "x"))

		# -- The program
		(define program "(define main (lambda (x) 0))")
		(define octets-term
			#"(lt_3 sxt_open lt_d sxt_e (lt_3 sxt_f sxt_i sxt_n (lt_3 sxt_e sxt_space lt_m (lt_3 sxt_a sxt_i sxt_n (lt_3 sxt_space sxt_open lt_l (lt_3 sxt_a lt_m lt_b (lt_3 lt_d sxt_a sxt_space (lt_3 sxt_open sxt_x sxt_close (lt_3 sxt_space sxt_c0 sxt_close (lt_1 sxt_close mz))))))))))")
		(define lambda-term (str "(lt_l3 (" (dname "lambda") ") (lt_l1 (" (dname "x") ")) (sx_dNumber sx_Z))"))
		(define datums-term (str "(lt_l1 (lt_l3 (" (dname "define") ") (" (dname "main") ") " lambda-term "))"))
		# the datums at the start of the octets CS, up to a `)` or the end: (PROOF, that the list of them is a set, the octets left)
		(define (datums cs)
			(define (atom make num)
				(lets ((l r (break (λ (c) (memq c '(32 41))) cs)) (more (datums r)) (x (num l)))
					(list `(sxrAtom ,(set-text cs) (La1i ,x) ,(set-text r) (La1i ,(cadr more)) ,(set-text (caddr more)) ,(make l r) ,(car more))
						(cell-set x (cadr more)) (caddr more))))
			(define (set-text cs) `(Lsyl sxrSeqSet ,(text cs)))
			(cond
				((or (null? cs) (eq? (car cs) 41)) (list `(sxrNone ,(text cs)) nil-set cs))
				((eq? (car cs) 32)
					(let ((more (datums (cdr cs))))
						(cons `(sxrBlank ,(n 32) ,(text (cdr cs)) (La1i ,(cadr more)) ,(set-text (caddr more)) (orrd (orld ,refl)) ,(car more)) (cdr more))))
				((eq? (car cs) 40)
					(lets ((in (datums (cdr cs))) (r (cdr (caddr in))) (more (datums r)))
						(list
							`(sxrList ,(text (cdr cs)) (La1i ,(cadr in)) ,(set-text r) (La1i ,(cadr more)) ,(set-text (caddr more)) ,(car in) ,(car more))
							(cell-set (cadr in) (cadr more)) (caddr more))))
				((< (car cs) 58) (atom (λ (l r) (numeral 10 l r)) (λ (l) `(ax_mp (ax_mp (ax_mp ,(num (- (car l) 48)) anl) sx_indSet) sx_dNumber_set))))
				(else (atom name (λ (l) (name-set (list->string l)))))))
		(define read (datums (octets program)))
		(theorem F ltDatums () (str "sxt_text " octets-term " " datums-term) (closed (car read)))
		(define x-set (num-set (number "x")))
		(define main-set (num-set (number "main")))
		(define end-set `(xSetP ,(num-set 0) ,(num-set 0)))
		(define params-set `(xSetP ,(num-set 2) (xSetP ,x-set ,end-set)))
		(define zero-set `(xSetP ,(num-set 1) (xSetP ,(num-set 8) ,(num-set 0))))
		(define bound-main `(ltAddSet ,(num-set 0) ,main-set))
		(define bound-x `(ltAddSet ,(num-set 0) ,x-set))
		(define params-datum (cell-set (name-set "x") nil-set))
		(define zero-datum `(ax_mp (ax_mp sx_isNat_Z sx_indSet) sx_dNumber_set))
		(theorem F ltMain () (str "lt_expr (lt_add mz lte_main) " lambda-term " (lm_lam (lm_qArg lte_x lm_qEnd) (lm_const (lp_nat mz)))")
			`(ltLambda ,bound-main ,(name-set "lambda") ,params-datum ,params-set ,bound-x ,zero-datum ,zero-set ltWordLambda
				(ltParamsCons ,nil-set ,end-set ,(num-set 0) ,(name-set "x") ,x-set ltFreeX (ax_mp (Lsyl xNone (iand ,refl Lid)) inot)
					(ltParamsNil ,end-set ,(num-set 0)))
				(ltNumber (ltBothSet ,bound-main ,bound-x) ,(num-set 0) sxlNatZ)))
		(define exit-set
			(walk '(5 7 (1 6 . 19) 7 (0 . 0) 7 (5 7 (0 . main) 7 (0 . 0) 6 . 0) 6 . 0) num-set (λ (x) main-set) (λ (a b) `(xSetP ,a ,b)) caddr))
		(theorem F pub lte_text ()
			(str "lm_text " octets-term " (lt_let lte_main (lm_rec (yb_set mz lte_main (pr (lm_qArg lte_x lm_qEnd) (lm_const (lp_nat mz)))) (lm_var lte_main)) (lt_exit lte_main))")
			(closed
				`(!! xPut d ,(cadr read)
					(iand ,(as 'sx_indCong (pair* refl 'anr refl) 'ltDatums)
						,(as 'sx_indCong `(sylc xPairEq ,refl (sylc xPairEq anr ,refl))
							`(ltFormsLambda ,(num-set 0) ,(name-set "define") ,(name-set "main") ,main-set
								,(foldr cell-set nil-set (list (name-set "lambda") params-datum zero-datum)) ,nil-set ,params-set ,zero-set ,exit-set
								ltWordDefine ltFreeMain ltMain
								(ltFormsEnd ,bound-main ,(name-set "main") ,main-set ltWordMain (ax_mp ltFreeMain anl) (ltAddNew ,main-set))))))))))
