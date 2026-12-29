# The program of a text is a fine expression: the datums that the reader gives are fine values, and what the text's rules make of these
(define-library (frontend lisp source fine-text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source fine) fine show add-theorem add-lifted upper)
		(only (frontend lisp source keeps) add-decided)
		(prefix (only (frontend lisp source one-program) F) frontend/lisp/source/one-program:)
		(prefix (only (frontend lisp source keeps) F) frontend/lisp/source/keeps:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/fine-text"))
		(import-unit F frontend/lisp/source/one-program:F)
		(import-unit F frontend/lisp/source/keeps:F)

		# -- The names of the start are bound to fine values
		(theorem F ltHas ((L V G class) (x v set) (hv #"sx_ind lfRule (pr mz V)") (h #"pr x v e. G -> sx_ind lfRule (pr mz v)")) (str "pr x v e. lt_has L V G -> " (fine 0 'v))
			`(Lsyl ,(cases* 'Lid `(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd 'anr))) (La1i hv)) `(Lsyl h ,(snd 'anr))) (bi1i (smSetAt xSetS xSetS))))
		(define globals
			(append '("lm_values" "lm_cwv" "lm_apply")
				(map (λ (p) (str "(lm_prim lp_" p ")"))
					'(cons car cdr isNull isPair eq eq add sub mul quotient remainder equal less isInteger isSymbol isBoolean isProcedure isBytes ofList length at
							isTyped type typeName inner error shl shr band bior bxor nameOf symbolOf))))
		(define (global-name i) (string->symbol (str "ltGlobal" i)))
		(define F
			(fold (λ (u ig) (add-decided u (global-name (car ig)) '() (str "mz = mz -> " (fine 0 (cdr ig))))) F (zip cons (iota 0 1 (length globals)) globals)))
		(theorem F ltGlobal ((x v set)) (str "pr x v e. lt_globals -> " (fine 0 'v))
			(foldr (λ (i p) `(ltHas (ax_mp mEqId ,(global-name i)) ,p)) '(Lsyl (ax_mp lnNot0 absurd) Lid) (iota 0 1 (length globals))))

		# -- An invariant NAME of a rule: whatever NAMES are, for the tuple FORM of them, PREM has CONCL
		(define (form-text t)
			(let ((part (λ (t) (if (pair? t) (str "(" (form-text t) ")") (str t)))))
				(if (pair? t) (str "pr " (part (car t)) " " (part (cdr t))) (str t))))
		(define (renamed t sub) (cond ((pair? t) (cons (renamed (car t) sub) (renamed (cdr t) sub))) ((assq t sub) => cdr) (else t)))
		(define (all-sets names)
			(let ((is (str "xSet " (upper (car names))))) (if (null? (cdr names)) is (str "(" is " /\\ " (all-sets (cdr names)) ")"))))
		# its use for a member, with classes for the names. PICK takes the part of the invariant
		(define (add-use u name all names form prem concl pick)
			(lets ((n (length names)) (own (map (λ (x) (string->symbol (str x "1"))) names)) (is (λ (x) (let loop ((xs names) (i 1)) (if (eq? x (car xs)) (at n i) (loop (cdr xs) (+ i 1))))))
					(same (let loop ((t form)) (cond ((pair? t) `(sylc xPairEq ,(loop (car t)) ,(loop (cdr t)))) ((memq t names) (sym (is t))) (else refl))))
					(moved (λ (f) `(Lsyl sx_indCong (sylc xPairEq ,refl ,(is (cadr f))))))
					(classes (map (λ (x) (cons x (upper x))) names))
					(sets (let loop ((n n) (p (fst 'anl))) (if (= n 1) (list p) (cons (fst p) (loop (- n 1) (snd p))))))
					(member (snd (fst (up n))))
					(inner (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) `(Lsyl (!! sx_abE p1 v1 ,(string->symbol (str all "C"))) ,member) own)))
				(add-theorem u name (list (append (map cdr classes) '(class)))
					(str "(" (all-sets names) " /\\ " (form-text (renamed form classes)) " e. " all "s) /\\ "
						(fine (car prem) (upper (cadr prem))) " -> " (fine (car concl) (upper (cadr concl))))
					(let loop ((xs own) (ps sets) (d 0))
						(if (null? xs)
							`(mpbid ,(moved concl) (Lmpd (mpbird ,(moved prem) ,(snd (up n))) (Lmpd ,same ,(pick inner))))
							`(!! opsUse ,(car xs) (Lsyl ,(car ps) ,(up d)) ,(loop (cdr xs) (cdr ps) (+ d 1))))))))

		# -- Expressions, spines and the maps of `letrec`
		(def F local ltExpr ((V class) (dummy s d e set)) wff
			(str "A. s A. d A. e (((V = lt_isE s d e -> " (fine 0 'd) " -> " (fine 3 'e) ") /\\ (V = lt_isA s d e -> " (fine 0 'd) " -> " (fine 3 'e) ")) /\\ (V = lt_isR s d e -> " (fine 0 'd) " -> " (fine 2 'e) "))"))
		(def F local ltExprs ((dummy v set)) class #"{v | ltExpr v}")
		(theorem F ltExprC ((V W class)) #"V = W -> (ltExpr V <-> ltExpr W)" (proof (by congr)))
		(define scope '(s d e))
		(define F (add-use F 'ltUseE "ltExpr" scope '(mz s d . e) '(0 d) '(3 e) (λ (p) (fst (fst p)))))
		(define F (add-use F 'ltUseA "ltExpr" scope '(u1 s d . e) '(0 d) '(3 e) (λ (p) (snd (fst p)))))
		(define F (add-use F 'ltUseR "ltExpr" scope '(u2 s d . e) '(0 d) '(2 e) snd))
		# the last step of a derivation, STEP its rule, for the member FORM
		(define (add-last u name all step names form prem concl . more)
			(apply add-decided
				(ilist u name (list (append '(i y) names '(set)) '(bound z set))
					(str "((A. z (z es. i -> z ec. " all "s) /\\ " step " i y) /\\ y = " (form-text form) ") /\\ " (fine (car prem) (cadr prem)) " -> " (fine (car concl) (cadr concl)))
					more)))
		(define F
			(fold
				(λ (u l) (add-last u (car l) "ltExpr" "loExpr" scope (cadr l) '(0 d) (caddr l) 'lt_free 'lt_params '(through ltUseE ltUseA ltUseR ltGlobal)))
				F '((ltLastE (mz s d . e) (3 e)) (ltLastA (u1 s d . e) (3 e)) (ltLastR (u2 s d . e) (2 e)))))
		# NAMES for all, from the last steps LASTS
		(define (all-from at c lasts names)
			(let ((last (λ (l) `(exp (exp (Lsyl (!! ,l z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i ,at) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))
					(in `(bi2i (ax_mp mEqId (!! indBeta v1 ,c)))))
				`(!! sx_indInd2 i y z (exp (Lsyl ,in ,(foldr (λ (x p) `(!! iald ,x ,p)) (fold (λ (p l) `(iand ,p ,(last l))) (last (car lasts)) (cdr lasts)) names))))))
		(theorem F ltExprAll ((Y class)) #"sx_ind lt_exprRule Y -> Y e. ltExprs" (all-from 'loExprAt 'ltExprC '(ltLastE ltLastA ltLastR) scope))
		(theorem F ltExprFine ((S D E class)) (str "(" (all-sets scope) " /\\ lt_expr S D E) /\\ " (fine 0 'D) " -> " (fine 3 'E)) '(Lsyl ltUseE (anim1 (anim2 ltExprAll))))
		(theorem F ltLambdasFine ((S D E class)) (str "(" (all-sets scope) " /\\ lt_lambdas S D E) /\\ " (fine 0 'D) " -> " (fine 2 'E)) '(Lsyl ltUseR (anim1 (anim2 ltExprAll))))

		# -- A group of lambdas and what is left behind it
		(def F local ltGroup ((V class) (dummy d r g set)) wff
			(str "A. d A. r A. g ((V = pr d (pr r g) -> " (fine 0 'd) " -> " (fine 0 'r) ") /\\ (V = pr d (pr r g) -> " (fine 0 'd) " -> " (fine 0 'g) "))"))
		(def F local ltGroups ((dummy v set)) class #"{v | ltGroup v}")
		(theorem F ltGroupC ((V W class)) #"V = W -> (ltGroup V <-> ltGroup W)" (proof (by congr)))
		(define group '(d r g))
		(define F (add-use F 'ltUseP "ltGroup" group '(d r . g) '(0 d) '(0 r) fst))
		(define F (add-use F 'ltUseG "ltGroup" group '(d r . g) '(0 d) '(0 g) snd))
		(define F
			(fold (λ (u l) (add-last u (car l) "ltGroup" "loGroup" group '(d r . g) '(0 d) (cadr l) 'loStarts 'lt_isLambda '(through ltUseP ltUseG)))
				F '((ltLastP (0 r)) (ltLastG (0 g)))))
		(theorem F ltGroupAll ((Y class)) #"sx_ind lt_groupRule Y -> Y e. ltGroups" (all-from 'loGroupAt 'ltGroupC '(ltLastP ltLastG) group))
		(theorem F ltGroupFine ((d r g set)) (str "lt_group d r g /\\ " (fine 0 'd) " -> " (fine 0 'r) " /\\ " (fine 0 'g))
			(let ((of (λ (use) `(Lsyl ,use (anim1 (iand (La1i (iani xSetS (iani xSetS xSetS))) ltGroupAll)))))) `(iand ,(of 'ltUseP) ,(of 'ltUseG))))

		# -- Forms
		(def F local ltForms ((V class) (dummy s d e set)) wff (str "A. s A. d A. e (V = pr s (pr d e) -> " (fine 0 'd) " -> " (fine 3 'e) ")"))
		(def F local ltFormss ((dummy v set)) class #"{v | ltForms v}")
		(theorem F ltFormsC ((V W class)) #"V = W -> (ltForms V <-> ltForms W)" (proof (by congr)))
		(define F (add-use F 'ltUseF "ltForms" scope '(s d . e) '(0 d) '(3 e) (λ (p) p)))
		(theorem F ltExprSame ((S T D C E B class)) #"S = T /\ (D = C /\ E = B) -> (lt_expr S D E <-> lt_expr T C B)" (proof (by congr)))
		(theorem F ltLambdasSame ((S T D C E B class)) #"S = T /\ (D = C /\ E = B) -> (lt_lambdas S D E <-> lt_lambdas T C B)" (proof (by congr)))
		(theorem F ltGroupSame ((D C R P G E class)) #"D = C /\ (R = P /\ G = E) -> (lt_group D R G <-> lt_group C P E)" (proof (by congr)))
		(define F
			(add-last F 'ltLastF "ltForms" "loForms" scope '(s d . e) '(0 d) '(3 e) 'lt_free 'lt_isLambda
				'(through ltUseF ltExprFine ltLambdasFine ltGroupFine) '(same ltExprSame ltLambdasSame ltGroupSame)))
		(theorem F ltFormsAll ((Y class)) #"sx_ind lt_formsRule Y -> Y e. ltFormss" (all-from 'loFormsAt 'ltFormsC '(ltLastF) scope))
		(theorem F ltFormsFine ((d e set)) (str "lt_forms d e /\\ " (fine 0 'd) " -> " (fine 3 'e))
			`(Lsyl ltUseF (anim1 (iand (La1i (iani ,(num-set 0) (iani xSetS xSetS))) ltFormsAll))))

		# -- What the reader is reading: a list to turn round, for a list or for a mark; a datum; a text; anything else
		(def F local ltMark ((W class)) wff #"(W = lr_double \/ W = lr_bar) \/ (W = sxt_hash \/ W = lt_c8)")
		(def F local ltTurn ((M class) (dummy a b w set)) wff
			(str "E. a E. b E. w (M = lr_turn a b w /\\ (" (fine 0 'a) " /\\ " (fine 0 'b) ")) \\/ E. a E. b E. w (M = lr_turn a b w /\\ ltMark w)"))
		(def F local ltInText ((M class) (dummy w l n set)) wff
			#"E. w E. l (((M = lr_text w l \/ M = lr_escape w l) \/ M = lr_escapeX w l) /\ ltMark w) \/ E. w E. l E. n (M = lr_escapeN w l n /\ ltMark w)")
		(define (numeral n) (cond ((= n 0) "mz") ((even? n) (str "(Tb0 " (numeral (quotient n 2)) ")")) (else (str "(Tb1 " (numeral (quotient n 2)) ")"))))
		(def F local ltTag ((N class)) wff
			(let ((is (λ (n) (str "N = " (numeral n))))) (fold (λ (s n) (str "(" s " \\/ " (is n) ")")) (is 1) (append (iota 2 1 11) (iota 15 1 22)))))
		(def F local ltElse ((M class) (dummy n x set)) wff #"M = mz \/ E. n E. x (M = pr n x /\ ltTag n)")
		# the 2nd part of a pair may as well be a set
		(theorem F ltNoSet ((B class) (y set)) #"~ xSet B -> ~ y = B" '(con3 (mpbid (!! exeqd x1 Teqeq2) (La1i xSetS))))
		(theorem F ltPairNoSet ((A B class)) #"~ xSet B -> pr A B = pr A A"
			'(!! mAbsCond s (oreqd (La1i (ibii Lid Lid)) (!! aleqd y (bieq2d (bitrd (Lsyl bior2 ltNoSet) (La1i (bicom oridm))))))))
		(theorem F ltPairSome ((A B class) (bound x set) (h #"xSet A")) #"E. x pr A B = pr A x"
			`(ax_mp (! em #"xSet B") (eori (!! eximi x (sylc xPairEq ,refl (opsSym Lid)))
				(Lmpd (La1i h) (!! eximd x (exp (mEqTrd (Lsyl ltPairNoSet anl) (sylc xPairEq ,refl ,(sym 'anr)))))))))
		(theorem F ltMarkOf ((W class)) #"(W = lr_double \/ W = lr_bar) \/ (W = sxt_hash \/ W = lt_c8) -> ltMark W" 'Lid)
		(theorem F ltMarkSome ((w set)) #"w = mz /\ ltMark w -> mz = u1" (proof (by decide)))
		(define F
			(add-decided F 'ltMade '((w b v set)) (str "(" (fine 0 'b) " \\/ ltMark w) /\\ lr_made w b v -> " (fine 0 'v))
				'ltMarkSome 'lr_isForm 'lr_radix 'lr_digits 'lp_octets 'lp_decodes '(through klDiff)))
		(theorem F ltMadeC ((W B V X C U class)) #"W = X /\ (B = C /\ V = U) -> (lr_made W B V <-> lr_made X C U)" (proof (by congr)))
		(theorem F ltDiffC ((V A B W C D class)) #"V = W /\ (A = C /\ B = D) -> (lp_diff V A B <-> lp_diff W C D)" (proof (by congr)))
		(theorem F ltMarkC ((V W class)) #"V = W -> (ltMark V <-> ltMark W)" (proof (by congr)))
		(theorem F ltTagC ((V W class)) #"V = W -> (ltTag V <-> ltTag W)" (proof (by congr)))
		(define reads (str "(ltTurn M \\/ E. v (M = lr_give v /\\ " (fine 0 'v) ")) \\/ (ltInText M \\/ ltElse M)"))
		(def F local ltReads ((M class) (dummy v set)) wff reads)
		# the same, for `decide` to take apart
		(def F local ltWas ((M class) (dummy v set)) wff reads)
		(theorem F ltReadsC ((M N class)) #"M = N -> (ltReads M <-> ltReads N)" (proof (by congr)))
		(theorem F ltReads0 () #"mz = mz -> ltReads mz" (proof (by decide)))
		# (NAME SETS PREMISE FORM)
		(define shapes
			(list
				(list 'ltIsList '(a b w) (λ (on) (str "(" (fine 0 (on 'a)) " /\\ " (fine 0 (on 'b)) ")")) '(lr_turn a b w))
				(list 'ltIsMarked '(a b w) (λ (on) (str "ltMark " (on 'w))) '(lr_turn a b w))
				(list 'ltIsGiven '(v) (λ (on) (fine 0 (on 'v))) '(lr_give v))
				(list 'ltIsText '(w l) (λ (on) (str "ltMark " (on 'w))) '(lr_text w l))
				(list 'ltIsEscape '(w l) (λ (on) (str "ltMark " (on 'w))) '(lr_escape w l))
				(list 'ltIsEscapeX '(w l) (λ (on) (str "ltMark " (on 'w))) '(lr_escapeX w l))
				(list 'ltIsEscapeS '(w l n) (λ (on) (str "ltMark " (on 'w))) '(lr_escapeN w l n))))
		(theorem F ltIsTagged ((n x set)) #"ltTag n -> ltReads (pr n x)" (proof (by decide ltTag (same ltTagC))))
		(define F
			(fold
				(λ (u s)
					(lets ((from (string->symbol (str (car s) "0"))) (xs (cadr s)) (conclusion (λ (on) (str "ltReads " (show (on (cadddr s))))))
							(u (add-theorem u from (list (append xs '(set))) (str ((caddr s) (λ (x) x)) " -> " (conclusion (λ (x) x))) '(:steps (by decide ltMark (same ltMarkC))))))
						(add-lifted u (car s) from xs (caddr s) conclusion)))
				F shapes))
		(theorem F ltIsElse ((N X class)) #"xSet N /\ ltTag N -> ltReads (pr N X)"
			`(!! opsUse n1 anl
				,(open '(La1i (!! ltPairSome x1 (! xSetS n1)))
					(list '(x1)
						`(mpbid (Lsyl ltReadsC ,(tr (sym 'anr) `(sylc xPairEq ,(at 2 1) ,refl))) (Lsyl ltIsTagged (mpbird (Lsyl ltTagC ,(at 2 1)) ,(snd (up 2)))))))))
		(theorem F ltIsEscapeN ((W L N class)) #"(xSet W /\ xSet L) /\ ltMark W -> ltReads (lr_escapeN W L N)"
			`(!! opsUse w1 (Lsyl anl anl) (!! opsUse l1 ,(snd (fst 'anl))
				,(open '(La1i (!! ltPairSome x1 (xSetP xSetS xSetS)))
					(list '(x1)
						`(mpbid (Lsyl ltReadsC (sylc xPairEq ,refl ,(tr (sym 'anr) `(sylc xPairEq (sylc xPairEq ,(at 3 1) ,(at 3 2)) ,refl))))
							(Lsyl ltIsEscapeS0 (mpbird (Lsyl ltMarkC ,(at 3 1)) ,(snd (up 3))))))))))
		(define (add-read u name binders stmt . more)
			(apply add-decided
				(ilist u name binders stmt
					(append more
						(list 'sxt_digit 'sxt_decimal 'lr_inner 'lr_white 'lr_unit 'lr_pointed 'lr_escaped 'lr_character 'lr_opensOctets 'lp_scalar 'sxt_lineEnd
							'ltMarkSome '(through klDiff ltMade) (append '(back ltReads0 ltIsElse ltIsEscapeN ltMarkOf) (map car shapes)) '(same ltReadsC ltMarkC ltMadeC ltDiffC))))))
		(define both (str "ltReads n /\\ " (fine 7 'j)))
		(define F
			(fold
				(λ (u l) (add-read u (car l) (list (append (cadr l) '(set))) (str (caddr l) " -> " (cadddr l))))
				F
				(list
					(list 'ltTakeOpen '(c k n j) (str "(pNat c /\\ " (fine 7 'k) ") /\\ lr_takeOpen c k n j") both)
					(list 'ltTakeWord '(c m n) "lr_takeWord c m n" "ltReads n")
					(list 'ltTakeHash '(c m k n j) (str (fine 7 'k) " /\\ lr_takeHash c m k n j") both)
					(list 'ltTakeText '(c m n) "ltWas m /\\ lr_takeText c m n" "ltReads n")
					(list 'ltStay '(c m k n j) (str (fine 7 'k) " /\\ lr_stay c m k n j") both)
					(list 'ltAlone '(m k n j) (str "(ltWas m /\\ " (fine 7 'k) ") /\\ lr_alone m k n j") both)
					(list 'ltGiven '(m d) "ltWas m /\\ m = lr_give d" (fine 0 'd)))))

		# -- All states of a reader's run are good, so what it gives is fine
		(define reading (str "(ltReads m /\\ " (fine 7 'k) ")"))
		(theorem F ltAloneOf ((m k n j set)) (str reading " /\\ lr_alone m k n j -> " both) 'ltAlone)
		(theorem F ltGivenOf ((m d set)) (str "ltReads m /\\ m = lr_give d -> " (fine 0 'd)) 'ltGiven)
		(theorem F ltTake ((c m k n j set)) (str "(pNat c /\\ " reading ") /\\ lr_take c m k n j -> " both)
			(lets ((given (fst (up 2))) (stack (snd (snd given))) (same-stack `(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd 'anr))) ,stack)))
				(cases* 'anr
					(cases* 'anr
						`(Lsyl ltTakeOpen (iand (iand ,(fst given) ,stack) ,(snd 'anr)))
						`(iand (Lsyl ltTakeWord ,(fst 'anr)) ,same-stack))
					(cases* 'anr
						`(Lsyl ltTakeHash (iand ,stack anr))
						`(iand (Lsyl ltTakeText (iand ,(fst (snd given)) ,(fst 'anr))) ,same-stack)))))
		(define good (str "E. l E. m E. k (X = lr_at3 l m k /\\ " reading ")"))
		(def F local ltGood ((X class) (dummy l m k set)) wff good)
		(def F local ltWasGood ((X class) (dummy l m k set)) wff good)
		(theorem F ltGoodC ((X Y class)) #"X = Y -> (ltGood X <-> ltGood Y)" (proof (by congr)))
		(define F (add-read F 'ltGoodAt0 '((l m k set)) (str reading " -> ltGood (lr_at3 l m k)")))
		(define F
			(add-lifted F 'ltGoodAt 'ltGoodAt0 '(l m k) (λ (on) (str "(ltReads " (on 'm) " /\\ " (fine 7 (on 'k)) ")"))
				(λ (on) (str "ltGood " (show (on '(lr_at3 l m k)))))))
		(theorem F ltTakeC ((C M K N J D L H O P class))
			#"C = D /\ (M = L /\ (K = H /\ (N = O /\ J = P))) -> (lr_take C M K N J <-> lr_take D L H O P)" (proof (by congr)))
		(theorem F ltStayC ((C M K N J D L H O P class))
			#"C = D /\ (M = L /\ (K = H /\ (N = O /\ J = P))) -> (lr_stay C M K N J <-> lr_stay D L H O P)" (proof (by congr)))
		(theorem F ltAloneC ((M K N J L H O P class)) #"M = L /\ (K = H /\ (N = O /\ J = P)) -> (lr_alone M K N J <-> lr_alone L H O P)" (proof (by congr)))
		(define F
			(add-read F 'ltGoodStep '((x y set)) "ltWasGood x /\\ loStep x y -> ltGood y"
				'luRuneNat '(through ltTake ltStay ltAloneOf) '(back ltGoodAt) '(same ltGoodC ltTakeC ltStayC ltAloneC)))
		(define F (add-read F 'ltGoodStart '((x l set)) "x = lr_at3 l lr_none (pr (lr_open u1 lm_nil) mz) -> ltGood x" '(back ltGoodAt) '(same ltGoodC)))
		(define F (add-read F 'ltGoodEnd '((x d set)) (str "ltGood x /\\ x = lr_at3 lm_nil (lr_give d) mz -> " (fine 0 'd)) '(through ltGivenOf)))
		(def F local ltGoods ((dummy v set)) class #"{v | ltGood v}")
		(theorem F ltGoodsAt ((v set)) #"v ec. ltGoods <-> ltGood v" '(ax_mp mEqId (!! indBeta v1 ltGoodC)))
		(theorem F ltReadsFine ((i d set)) (str "lr_reads i d -> " (fine 0 'd))
			(open '(Lsyl anr loReadsAt)
				(list '(l1)
					(open (snd 'anr)
						(list '(s1 t1 n1)
							`(Lsyl ltGoodEnd (iand
								(Lsyl (bi1i ltGoodsAt)
									(Lsyl
										(!! ioInd v1 w1 (Lsyl (bi2i ltGoodsAt) (Lsyl ltGoodStep (iand (Lsyl (bi1i ltGoodsAt) ,(snd 'anl)) (Lsyl (bi1i loStepAt) anr)))))
										(iand (iand anl (Lsyl (bi2i ltGoodsAt) (Lsyl ltGoodStart ,(fst (fst 'anr))))) (Lsyl (!! iex n1) ,(snd 'anr)))))
								,(snd (fst 'anr)))))))))
		(theorem F ltTextFine ((i p set)) (str "lm_text i p -> " (fine 3 'p))
			(open 'Lid (list '(d1) `(Lsyl ltFormsFine (iand ,(snd 'anr) (Lsyl ltReadsFine ,(fst 'anr)))))))
	))
