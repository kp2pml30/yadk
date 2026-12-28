# The program of a text is a tidy expression, as fine-text.scm has it for `fine`: the rules of the text give `lm_call` only spines
(define-library (frontend lisp source free-text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source fine) show add-theorem add-lifted upper)
		(prefix (only (frontend lisp source free-tidy) F tidy add-tidy) frontend/lisp/source/free-tidy:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-text"))
		(define tidy frontend/lisp/source/free-tidy:tidy)
		(define add-tidy frontend/lisp/source/free-tidy:add-tidy)
		(import-unit F frontend/lisp/source/free-tidy:F)

		# -- The names of the start are bound to tidy values
		(theorem F lfxHas ((L V G class) (x v set) (hv #"sx_ind lfyRule (pr mz V)") (h #"pr x v e. G -> sx_ind lfyRule (pr mz v)")) (str "pr x v e. lt_has L V G -> " (tidy 0 'v))
			`(Lsyl ,(cases* 'Lid `(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd 'anr))) (La1i hv)) `(Lsyl h ,(snd 'anr))) (bi1i (smSetAt xSetS xSetS))))
		(define globals
			(append '("lm_values" "lm_cwv" "lm_apply")
				(map (λ (p) (str "(lm_prim lp_" p ")"))
					'(cons car cdr isNull isPair eq eq add sub mul quotient remainder equal less isInteger isSymbol isBoolean isProcedure isBytes ofList length at
							isTyped type typeName inner error shl shr band bior bxor nameOf symbolOf))))
		(define (global-name i) (string->symbol (str "lfxGlobal" i)))
		(define F
			(fold (λ (u ig) (add-tidy u (global-name (car ig)) '() (str "mz = mz -> " (tidy 0 (cdr ig))))) F (zip cons (iota 0 1 (length globals)) globals)))
		(theorem F lfxGlobal ((x v set)) (str "pr x v e. lt_globals -> " (tidy 0 'v))
			(foldr (λ (i p) `(lfxHas (ax_mp mEqId ,(global-name i)) ,p)) '(Lsyl (ax_mp lnNot0 absurd) Lid) (iota 0 1 (length globals))))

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
						(tidy (car prem) (upper (cadr prem))) " -> " (tidy (car concl) (upper (cadr concl))))
					(let loop ((xs own) (ps sets) (d 0))
						(if (null? xs)
							`(mpbid ,(moved concl) (Lmpd (mpbird ,(moved prem) ,(snd (up n))) (Lmpd ,same ,(pick inner))))
							`(!! opsUse ,(car xs) (Lsyl ,(car ps) ,(up d)) ,(loop (cdr xs) (cdr ps) (+ d 1))))))))

		# -- Expressions, spines and the maps of `letrec`
		(def F local lfxExpr ((V class) (dummy s d e set)) wff
			(str "A. s A. d A. e (((V = lt_isE s d e -> " (tidy 0 'd) " -> " (tidy 3 'e) ") /\\ (V = lt_isA s d e -> " (tidy 0 'd) " -> " (tidy 4 'e) ")) /\\ (V = lt_isR s d e -> " (tidy 0 'd) " -> " (tidy 2 'e) "))"))
		(def F local lfxExprs ((dummy v set)) class #"{v | lfxExpr v}")
		(theorem F lfxExprC ((V W class)) #"V = W -> (lfxExpr V <-> lfxExpr W)" (proof (by congr)))
		(define scope '(s d e))
		(define F (add-use F 'lfxUseE "lfxExpr" scope '(mz s d . e) '(0 d) '(3 e) (λ (p) (fst (fst p)))))
		(define F (add-use F 'lfxUseA "lfxExpr" scope '(u1 s d . e) '(0 d) '(4 e) (λ (p) (snd (fst p)))))
		(define F (add-use F 'lfxUseR "lfxExpr" scope '(u2 s d . e) '(0 d) '(2 e) snd))
		# the last step of a derivation, STEP its rule, for the member FORM
		(define (add-last u name all step names form prem concl . more)
			(apply add-tidy
				(ilist u name (list (append '(i y) names '(set)) '(bound z set))
					(str "((A. z (z es. i -> z ec. " all "s) /\\ " step " i y) /\\ y = " (form-text form) ") /\\ " (tidy (car prem) (cadr prem)) " -> " (tidy (car concl) (cadr concl)))
					more)))
		(define F
			(fold
				(λ (u l) (add-last u (car l) "lfxExpr" "loExpr" scope (cadr l) '(0 d) (caddr l) 'lt_free 'lt_params '(through lfxUseE lfxUseA lfxUseR lfxGlobal)))
				F '((lfxLastE (mz s d . e) (3 e)) (lfxLastA (u1 s d . e) (4 e)) (lfxLastR (u2 s d . e) (2 e)))))
		# NAMES for all, from the last steps LASTS
		(define (all-from at c lasts names)
			(let ((last (λ (l) `(exp (exp (Lsyl (!! ,l z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i ,at) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))
					(in `(bi2i (ax_mp mEqId (!! indBeta v1 ,c)))))
				`(!! sx_indInd2 i y z (exp (Lsyl ,in ,(foldr (λ (x p) `(!! iald ,x ,p)) (fold (λ (p l) `(iand ,p ,(last l))) (last (car lasts)) (cdr lasts)) names))))))
		(theorem F lfxExprAll ((Y class)) #"sx_ind lt_exprRule Y -> Y e. lfxExprs" (all-from 'loExprAt 'lfxExprC '(lfxLastE lfxLastA lfxLastR) scope))
		(theorem F lfxExprTidy ((S D E class)) (str "(" (all-sets scope) " /\\ lt_expr S D E) /\\ " (tidy 0 'D) " -> " (tidy 3 'E)) '(Lsyl lfxUseE (anim1 (anim2 lfxExprAll))))
		(theorem F lfxLambdasTidy ((S D E class)) (str "(" (all-sets scope) " /\\ lt_lambdas S D E) /\\ " (tidy 0 'D) " -> " (tidy 2 'E)) '(Lsyl lfxUseR (anim1 (anim2 lfxExprAll))))

		# -- A group of lambdas and what is left behind it
		(def F local lfxGroup ((V class) (dummy d r g set)) wff
			(str "A. d A. r A. g ((V = pr d (pr r g) -> " (tidy 0 'd) " -> " (tidy 0 'r) ") /\\ (V = pr d (pr r g) -> " (tidy 0 'd) " -> " (tidy 0 'g) "))"))
		(def F local lfxGroups ((dummy v set)) class #"{v | lfxGroup v}")
		(theorem F lfxGroupC ((V W class)) #"V = W -> (lfxGroup V <-> lfxGroup W)" (proof (by congr)))
		(define group '(d r g))
		(define F (add-use F 'lfxUseP "lfxGroup" group '(d r . g) '(0 d) '(0 r) fst))
		(define F (add-use F 'lfxUseG "lfxGroup" group '(d r . g) '(0 d) '(0 g) snd))
		(define F
			(fold (λ (u l) (add-last u (car l) "lfxGroup" "loGroup" group '(d r . g) '(0 d) (cadr l) 'loStarts 'lt_isLambda '(through lfxUseP lfxUseG)))
				F '((lfxLastP (0 r)) (lfxLastG (0 g)))))
		(theorem F lfxGroupAll ((Y class)) #"sx_ind lt_groupRule Y -> Y e. lfxGroups" (all-from 'loGroupAt 'lfxGroupC '(lfxLastP lfxLastG) group))
		(theorem F lfxGroupTidy ((d r g set)) (str "lt_group d r g /\\ " (tidy 0 'd) " -> " (tidy 0 'r) " /\\ " (tidy 0 'g))
			(let ((of (λ (use) `(Lsyl ,use (anim1 (iand (La1i (iani xSetS (iani xSetS xSetS))) lfxGroupAll)))))) `(iand ,(of 'lfxUseP) ,(of 'lfxUseG))))

		# -- Forms
		(def F local lfxForms ((V class) (dummy s d e set)) wff (str "A. s A. d A. e (V = pr s (pr d e) -> " (tidy 0 'd) " -> " (tidy 3 'e) ")"))
		(def F local lfxFormss ((dummy v set)) class #"{v | lfxForms v}")
		(theorem F lfxFormsC ((V W class)) #"V = W -> (lfxForms V <-> lfxForms W)" (proof (by congr)))
		(define F (add-use F 'lfxUseF "lfxForms" scope '(s d . e) '(0 d) '(3 e) (λ (p) p)))
		(define F
			(add-last F 'lfxLastF "lfxForms" "loForms" scope '(s d . e) '(0 d) '(3 e) 'lt_free 'lt_isLambda
				'(through lfxUseF lfxExprTidy lfxLambdasTidy lfxGroupTidy) '(same ltExprSame ltLambdasSame ltGroupSame)))
		(theorem F lfxFormsAll ((Y class)) #"sx_ind lt_formsRule Y -> Y e. lfxFormss" (all-from 'loFormsAt 'lfxFormsC '(lfxLastF) scope))
		(theorem F lfxFormsTidy ((d e set)) (str "lt_forms d e /\\ " (tidy 0 'd) " -> " (tidy 3 'e))
			`(Lsyl lfxUseF (anim1 (iand (La1i (iani ,(num-set 0) (iani xSetS xSetS))) lfxFormsAll))))

		# -- What the reader is reading: a list to turn round, for a list or for a mark; a datum; a text; anything else
		(def F local lfxTurn ((M class) (dummy a b w set)) wff
			(str "E. a E. b E. w (M = lr_turn a b w /\\ (" (tidy 0 'a) " /\\ " (tidy 0 'b) ")) \\/ E. a E. b E. w (M = lr_turn a b w /\\ ltMark w)"))
		(define F
			(add-tidy F 'lfxMade '((w b v set)) (str "(" (tidy 0 'b) " \\/ ltMark w) /\\ lr_made w b v -> " (tidy 0 'v))
				'ltMarkSome 'lr_isForm 'lr_radix 'lr_digits 'lp_octets 'lp_decodes '(through lfyDiff)))
		(define reads (str "(lfxTurn M \\/ E. v (M = lr_give v /\\ " (tidy 0 'v) ")) \\/ (ltInText M \\/ ltElse M)"))
		(def F local lfxReads ((M class) (dummy v set)) wff reads)
		# the same, for `decide` to take apart
		(def F local lfxWas ((M class) (dummy v set)) wff reads)
		(theorem F lfxReadsC ((M N class)) #"M = N -> (lfxReads M <-> lfxReads N)" (proof (by congr)))
		(theorem F lfxReads0 () #"mz = mz -> lfxReads mz" (proof (by decide)))
		# (NAME SETS PREMISE FORM)
		(define shapes
			(list
				(list 'lfxIsList '(a b w) (λ (on) (str "(" (tidy 0 (on 'a)) " /\\ " (tidy 0 (on 'b)) ")")) '(lr_turn a b w))
				(list 'lfxIsMarked '(a b w) (λ (on) (str "ltMark " (on 'w))) '(lr_turn a b w))
				(list 'lfxIsGiven '(v) (λ (on) (tidy 0 (on 'v))) '(lr_give v))
				(list 'lfxIsText '(w l) (λ (on) (str "ltMark " (on 'w))) '(lr_text w l))
				(list 'lfxIsEscape '(w l) (λ (on) (str "ltMark " (on 'w))) '(lr_escape w l))
				(list 'lfxIsEscapeX '(w l) (λ (on) (str "ltMark " (on 'w))) '(lr_escapeX w l))
				(list 'lfxIsEscapeS '(w l n) (λ (on) (str "ltMark " (on 'w))) '(lr_escapeN w l n))))
		(theorem F lfxIsTagged ((n x set)) #"ltTag n -> lfxReads (pr n x)" (proof (by decide ltTag (same ltTagC))))
		(define F
			(fold
				(λ (u s)
					(lets ((from (string->symbol (str (car s) "0"))) (xs (cadr s)) (conclusion (λ (on) (str "lfxReads " (show (on (cadddr s))))))
							(u (add-theorem u from (list (append xs '(set))) (str ((caddr s) (λ (x) x)) " -> " (conclusion (λ (x) x))) '(:steps (by decide ltMark (same ltMarkC))))))
						(add-lifted u (car s) from xs (caddr s) conclusion)))
				F shapes))
		(theorem F lfxIsElse ((N X class)) #"xSet N /\ ltTag N -> lfxReads (pr N X)"
			`(!! opsUse n1 anl
				,(open '(La1i (!! ltPairSome x1 (! xSetS n1)))
					(list '(x1)
						`(mpbid (Lsyl lfxReadsC ,(tr (sym 'anr) `(sylc xPairEq ,(at 2 1) ,refl))) (Lsyl lfxIsTagged (mpbird (Lsyl ltTagC ,(at 2 1)) ,(snd (up 2)))))))))
		(theorem F lfxIsEscapeN ((W L N class)) #"(xSet W /\ xSet L) /\ ltMark W -> lfxReads (lr_escapeN W L N)"
			`(!! opsUse w1 (Lsyl anl anl) (!! opsUse l1 ,(snd (fst 'anl))
				,(open '(La1i (!! ltPairSome x1 (xSetP xSetS xSetS)))
					(list '(x1)
						`(mpbid (Lsyl lfxReadsC (sylc xPairEq ,refl ,(tr (sym 'anr) `(sylc xPairEq (sylc xPairEq ,(at 3 1) ,(at 3 2)) ,refl))))
							(Lsyl lfxIsEscapeS0 (mpbird (Lsyl ltMarkC ,(at 3 1)) ,(snd (up 3))))))))))
		(define (add-read u name binders stmt . more)
			(apply add-tidy
				(ilist u name binders stmt
					(append more
						(list 'sxt_digit 'sxt_decimal 'lr_inner 'lr_white 'lr_unit 'lr_pointed 'lr_escaped 'lr_character 'lr_opensOctets 'lp_scalar 'sxt_lineEnd
							'ltMarkSome '(through lfyDiff lfxMade) (append '(back lfxReads0 lfxIsElse lfxIsEscapeN ltMarkOf) (map car shapes)) '(same lfxReadsC ltMarkC ltMadeC ltDiffC))))))
		(define both (str "lfxReads n /\\ " (tidy 10 'j)))
		(define F
			(fold
				(λ (u l) (add-read u (car l) (list (append (cadr l) '(set))) (str (caddr l) " -> " (cadddr l))))
				F
				(list
					(list 'lfxTakeOpen '(c k n j) (str "(pNat c /\\ " (tidy 10 'k) ") /\\ lr_takeOpen c k n j") both)
					(list 'lfxTakeWord '(c m n) "lr_takeWord c m n" "lfxReads n")
					(list 'lfxTakeHash '(c m k n j) (str (tidy 10 'k) " /\\ lr_takeHash c m k n j") both)
					(list 'lfxTakeText '(c m n) "lfxWas m /\\ lr_takeText c m n" "lfxReads n")
					(list 'lfxStay '(c m k n j) (str (tidy 10 'k) " /\\ lr_stay c m k n j") both)
					(list 'lfxAlone '(m k n j) (str "(lfxWas m /\\ " (tidy 10 'k) ") /\\ lr_alone m k n j") both)
					(list 'lfxGiven '(m d) "lfxWas m /\\ m = lr_give d" (tidy 0 'd)))))

		# -- All states of a reader's run are good, so what it gives is tidy
		(define reading (str "(lfxReads m /\\ " (tidy 10 'k) ")"))
		(theorem F lfxAloneOf ((m k n j set)) (str reading " /\\ lr_alone m k n j -> " both) 'lfxAlone)
		(theorem F lfxGivenOf ((m d set)) (str "lfxReads m /\\ m = lr_give d -> " (tidy 0 'd)) 'lfxGiven)
		(theorem F lfxTake ((c m k n j set)) (str "(pNat c /\\ " reading ") /\\ lr_take c m k n j -> " both)
			(lets ((given (fst (up 2))) (stack (snd (snd given))) (same-stack `(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd 'anr))) ,stack)))
				(cases* 'anr
					(cases* 'anr
						`(Lsyl lfxTakeOpen (iand (iand ,(fst given) ,stack) ,(snd 'anr)))
						`(iand (Lsyl lfxTakeWord ,(fst 'anr)) ,same-stack))
					(cases* 'anr
						`(Lsyl lfxTakeHash (iand ,stack anr))
						`(iand (Lsyl lfxTakeText (iand ,(fst (snd given)) ,(fst 'anr))) ,same-stack)))))
		(define good (str "E. l E. m E. k (X = lr_at3 l m k /\\ " reading ")"))
		(def F local lfxGood ((X class) (dummy l m k set)) wff good)
		(def F local lfxWasGood ((X class) (dummy l m k set)) wff good)
		(theorem F lfxGoodC ((X Y class)) #"X = Y -> (lfxGood X <-> lfxGood Y)" (proof (by congr)))
		(define F (add-read F 'lfxGoodAt0 '((l m k set)) (str reading " -> lfxGood (lr_at3 l m k)")))
		(define F
			(add-lifted F 'lfxGoodAt 'lfxGoodAt0 '(l m k) (λ (on) (str "(lfxReads " (on 'm) " /\\ " (tidy 10 (on 'k)) ")"))
				(λ (on) (str "lfxGood " (show (on '(lr_at3 l m k)))))))
		(define F
			(add-read F 'lfxGoodStep '((x y set)) "lfxWasGood x /\\ loStep x y -> lfxGood y"
				'luRuneNat '(through lfxTake lfxStay lfxAloneOf) '(back lfxGoodAt) '(same lfxGoodC ltTakeC ltStayC ltAloneC)))
		(define F (add-read F 'lfxGoodStart '((x l set)) "x = lr_at3 l lr_none (pr (lr_open u1 lm_nil) mz) -> lfxGood x" '(back lfxGoodAt) '(same lfxGoodC)))
		(define F (add-read F 'lfxGoodEnd '((x d set)) (str "lfxGood x /\\ x = lr_at3 lm_nil (lr_give d) mz -> " (tidy 0 'd)) '(through lfxGivenOf)))
		(def F local lfxGoods ((dummy v set)) class #"{v | lfxGood v}")
		(theorem F lfxGoodsAt ((v set)) #"v ec. lfxGoods <-> lfxGood v" '(ax_mp mEqId (!! indBeta v1 lfxGoodC)))
		(theorem F lfxReadsTidy ((i d set)) (str "lr_reads i d -> " (tidy 0 'd))
			(open '(Lsyl anr loReadsAt)
				(list '(l1)
					(open (snd 'anr)
						(list '(s1 t1 n1)
							`(Lsyl lfxGoodEnd (iand
								(Lsyl (bi1i lfxGoodsAt)
									(Lsyl
										(!! ioInd v1 w1 (Lsyl (bi2i lfxGoodsAt) (Lsyl lfxGoodStep (iand (Lsyl (bi1i lfxGoodsAt) ,(snd 'anl)) (Lsyl (bi1i loStepAt) anr)))))
										(iand (iand anl (Lsyl (bi2i lfxGoodsAt) (Lsyl lfxGoodStart ,(fst (fst 'anr))))) (Lsyl (!! iex n1) ,(snd 'anr)))))
								,(snd (fst 'anr)))))))))
		(theorem F lfxText ((i p set)) (str "lm_text i p -> " (tidy 3 'p))
			(open 'Lid (list '(d1) `(Lsyl lfxFormsTidy (iand ,(snd 'anr) (Lsyl lfxReadsTidy ,(fst 'anr)))))))

		# -- So the free machine starts in a tidy state
		(define F (add-tidy F 'lfxStartAt '((p s set)) (str (tidy 3 'p) " /\\ s = lm_ev p mz (pr lm_kRun mz) -> " (tidy 8 's))))
		(theorem F lfxStart ((i p s set)) (str "lm_text i p /\\ s = lm_ev p mz (pr lm_kRun mz) -> " (tidy 8 's)) '(Lsyl lfxStartAt (anim1 lfxText)))
	))
