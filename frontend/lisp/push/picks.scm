# Which case a list is, by its way, in each mode
(define-library (frontend lisp push picks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend object proof eval) equation)
		(frontend sx text terms)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push halves) F) frontend/lisp/push/halves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/picks"))
		(import-unit F frontend/lisp/push/halves:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))

		# -- A datum with good parts, and the elements of a list
		(def F local lcmFit ((D class)) wff #"sx_isLDatum D /\ lczAll D")
		(theorem F lcmGood ((D class)) #"lcmFit D -> lpc_good D" `(Lsyl lczGood (iand ,(is-set 'anl) anr)))
		(theorem F lcmHalves ((D class)) #"lcmFit D /\ sx_head D = sym_ldPair -> lcmFit (sx_arg1 D) /\ lcmFit (sx_arg2 D)"
			(let* ((parts `(Lsyl lcaPair (iand ,(fst 'anl) anr))) (a (fst (snd parts))) (r (snd (snd parts)))
					(all `(Lsyl lczHalvesOf (iand (iand ,(is-set a) ,(is-set r)) (mpbid (Lsyl lczAllC ,(fst parts)) ,(snd 'anl))))))
				`(iand (iand ,a ,(fst all)) (iand ,r ,(snd all)))))
		(theorem F lcmTwo ((D class))
			#"lcmFit D /\ lcaTwo D -> D = sx_ldPair (sx_arg1 D) (sx_ldPair (sx_arg1 (sx_arg2 D)) sx_ldNil) /\ (lcmFit (sx_arg1 D) /\ lcmFit (sx_arg1 (sx_arg2 D)))"
			(let ((first `(Lsyl lcmHalves (iand anl ,(fst 'anr)))))
				`(iand ,(fst `(Lsyl lcaTwoIs (iand ,(fst 'anl) anr))) (iand ,(fst first) ,(fst `(Lsyl lcmHalves (iand ,(snd first) ,(fst (snd 'anr)))))))))
		(theorem F lcmThree ((D class))
			(str #"lcmFit D /\ lcaThree D -> D = sx_ldPair (sx_arg1 D) (sx_ldPair (sx_arg1 (sx_arg2 D)) (sx_ldPair (sx_arg1 (sx_arg2 (sx_arg2 D))) sx_ldNil)) /\ "
				#"(lcmFit (sx_arg1 D) /\ (lcmFit (sx_arg1 (sx_arg2 D)) /\ lcmFit (sx_arg1 (sx_arg2 (sx_arg2 D)))))")
			(let ((first `(Lsyl lcmHalves (iand anl ,(fst 'anr)))))
				`(iand ,(fst `(Lsyl lcaThreeIs (iand ,(fst 'anl) anr))) (iand ,(fst first) ,(snd `(Lsyl lcmTwo (iand ,(snd first) ,(snd 'anr))))))))
		(theorem F lcmNames ((P class)) #"sx_isLDatum P /\ sx_head (lps_names P sx_Nil) = sym_Some -> lps_names P sx_Nil = sx_Some (sx_arg1 (lps_names P sx_Nil))"
			(fst `(Lsyl lpvSome (iand ,(mp* 'lps_namesTy 'anl '(La1i sx_isList_Nil)) anr))))

		# -- The list is another one
		(theorem F lcmTypedC ((D E S G K F N class)) #"D = E -> (lpcTyped D S G K F N <-> lpcTyped E S G K F N)" (proof (by congr)))
		(theorem F lcmCodeC ((M D E S G K F N V class)) #"D = E -> (lps_code M D S G K F N = V <-> lps_code M E S G K F N = V)" (proof (by congr)))
		(theorem F lcmIsC ((D E V class)) #"D = E -> (D = V <-> E = V)" (proof (by congr)))
		(theorem F lcmWayC ((M A E V class)) #"A = E -> (lps_way M A = V <-> lps_way M E = V)" `(Lsyl lcmIsC ,(mp* 'lps_wayEq refl 'Lid)))
		(theorem F lcmExprC ((D E S G K F N T B class)) #"D = E -> (lpc_expr D S G K F N T B <-> lpc_expr E S G K F N T B)" (proof (by congr)))
		(theorem F lcmFormsC ((D E S G K F N T B class)) #"D = E -> (lpc_forms D S G K F N T B <-> lpc_forms E S G K F N T B)" (proof (by congr)))
		(theorem F lcmInC ((I J D E S G K F N T B class)) #"I = J /\ D = E -> (lpc_formsIn I D S G K F N T B <-> lpc_formsIn J E S G K F N T B)" (proof (by congr)))
		(theorem F lcmIsLambdaC ((D E V class)) #"D = E -> (lps_lambda__p D = V <-> lps_lambda__p E = V)" (proof (by congr)))
		(theorem F lcmGroupC ((I D E S N T B class)) #"D = E -> (lpc_group I D S N T B <-> lpc_group I E S N T B)" (proof (by congr)))
		(theorem F lcmFirstsC ((D E I class)) #"D = E -> (lps_names (lps_firsts D) sx_Nil = sx_Some I <-> lps_names (lps_firsts E) sx_Nil = sx_Some I)" (proof (by congr)))
		(define (first-eq p) (mp* 'sx_ldPair_eq p refl))
		(define (rest-eq p) (mp* 'sx_ldPair_eq refl p))

		# -- The ways
		(define expr-ways
			'((lwNone (sx_lyOperands (sx_Nil))) (lwQuote (sx_lyQuote)) (lwIf (sx_lyIf)) (lwLambda (sx_lyLambda)) (lwLetrec (sx_lyLetrec)) (lwSeq (sx_lySeq)) (lwBad (sx_lyBad))))
		(define (way-of word) (string->symbol (str "lcmWay_" word)))
		(generate F
			(λ (env mutation)
				(append
					(map
						(λ (row)
							(equation env
								(list (way-of (car row)) '(A) (list '(ws_isSet A) (list 'wceq '(lps_word A) (list (string->symbol (str "sx_" (car row)))))) '(lps_way (sx_lmExpr) A))))
						expr-ways)
					(list
						(equation env '(lcmWayRest (L A) ((ws_isSet L) (ws_isSet A)) (lps_way (sx_lmRest L) A)))
						(equation env '(lcmWayGroup (A) ((ws_isSet A)) (lps_way (sx_lmGroup) A)))
						(equation env '(lcmWayForms (B A) ((ws_isSet B) (ws_isSet A)) (lps_way (sx_lmForms B) A)) 'lps_define__p 'lps_lambda__p)
						(equation env '(lcmQuoteSimple (A R) ((ws_isSet A) (ws_isSet R) (wceq (lps_word A) (sx_lwQuote))) (lps_simple__p (sx_ldPair A R))) 'lps_word)))))

		# the list (A . R) at a scope, with the names and the number of a block
		(def F local lcmHere ((A R S G K F N class)) wff
			#"(lcmFit A /\ lcmFit R) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N)))")
		# of a proof P of `lcmHere`
		(define (fit-a p) (fst (fst p)))
		(define (fit-r p) (snd (fst p)))
		(define (data p) `(iand ,(fst (fit-a p)) ,(fst (fit-r p))))
		(define (good p) `(Lsyl lcmGood ,p))
		(define (at-scope d p) `(iand (iand ,d ,(fst (snd p))) ,(snd (snd p))))
		(define (typed-pair p) (at-scope (mp* 'sx_isLDatum_ldPair (fst (fit-a p)) (fst (fit-r p))) p))
		(define (list-of mode p) `(iand ,mode (iand ,(typed-pair p) ,(data p))))
		(define h (fst 'anl))
		(define code (snd 'anl))
		(define word 'anr)
		(define mode-expr '(La1i sx_isLMode_lmExpr))
		(define (way-by name) (mp* (way-of name) (is-set (fst (fit-a h))) word))

		# -- An expression
		(define expr-goal #"lcmHere A R S G K F N /\ lps_code sx_lmExpr (sx_ldPair A R) S G K F N = sx_lCode T B")
		(define (expr-case name) (str expr-goal #" /\ lps_word A = sx_" name " -> lpc_expr (sx_ldPair A R) S G K F N T B"))
		(define (know simple) `(iand (iand (iand ,(typed-pair (down h)) ,(data (down h))) (La1i sx_isList_Nil)) (iand (iand (iand ,mode-expr ,(down (way-by 'lwNone))) ,simple) ,(down code))))
		(theorem F lcmCall ((A R S G K F N T B class)) (expr-case 'lwNone)
			(cases* `(Lsyl lchBool ,(fst (fit-a h)))
				`(Lsyl lcvSimpleCall (iand ,(know 'anr) ,(good (fit-r (down h)))))
				`(Lsyl lcvCall (iand ,(data (down h)) (Lsyl lcfArg (iand ,(know 'anr) (iand ,(good (fit-a (down h))) ,(good (fit-r (down h))))))))))
		(theorem F lcmQuoted ((A R S G K F N T B class)) (expr-case 'lwQuote)
			(let ((a (is-set (fst (fit-a h)))) (r (is-set (fst (fit-r h)))))
				`(Lsyl lpaQuote (iand ,(typed-pair h) (iand (iand ,(way-by 'lwQuote) ,(mp* 'lcmQuoteSimple a r word)) (iand (iand ,a ,r) ,code))))))
		(theorem F lcmIfBy ((A E B C S G K F N T D class))
			(str #"((lcmFit A /\ (lcmFit E /\ (lcmFit B /\ lcmFit C))) /\ (lpcTyped (lciOf A E B C) S G K F N /\ lps_code sx_lmExpr (lciOf A E B C) S G K F N = sx_lCode T D)) /\ lps_word A = sx_lwIf -> "
				"lpc_expr (lciOf A E B C) S G K F N T D")
			(let* ((fits h) (a (fst fits)) (e (fst (snd fits))) (b (fst (snd (snd fits)))) (c (snd (snd (snd fits)))) (gb (down (good b))) (gc (down (good c)))
					(know `(iand (iand ,(down (fst code)) ,(down `(iand (iand ,(fst a) ,(fst e)) (iand ,(fst b) ,(fst c)))))
							(iand (iand (iand ,(down (mp* (way-of 'lwIf) (is-set (fst a)) word)) ,(down word)) anr) ,(down (snd code))))))
				(cases* `(Lsyl lchBool ,(fst e))
					`(Lsyl lciOp (iand ,know (iand ,gb ,gc)))
					`(Lsyl lciFrame (iand ,know (iand ,(down (good e)) (iand ,gb ,gc)))))))
		(theorem F lcmSeqBy ((A E B S G K F N T D class))
			(str #"((lcmFit A /\ (lcmFit E /\ lcmFit B)) /\ (lpcTyped (lcqSeqOf A E B) S G K F N /\ lps_code sx_lmExpr (lcqSeqOf A E B) S G K F N = sx_lCode T D)) /\ lps_word A = sx_lwSeq -> "
				"lpc_expr (lcqSeqOf A E B) S G K F N T D")
			(let* ((a (fst h)) (e (fst (snd h))) (b (snd (snd h))) (gb (down (good b)))
					(know `(iand (iand ,(down (fst code)) ,(down `(iand (iand ,(fst a) ,(fst e)) ,(fst b))))
							(iand (iand (iand ,(down (mp* (way-of 'lwSeq) (is-set (fst a)) word)) ,(down word)) anr) ,(down (snd code))))))
				(cases* `(Lsyl lchBool ,(fst e))
					`(Lsyl lcqOp (iand ,know ,gb))
					`(Lsyl lcqFrame (iand ,know (iand ,(down (good e)) ,gb))))))
		# with the word of A known, behind the list and its code
		(define (shape-of lemma name) `(Lsyl ,lemma (iand ,(list-of mode-expr h) (iand ,(way-by name) ,code))))
		# from EQ that the list is another one, by P for that one
		(define (as-other eq typed-p p)
			`(mpbird (Lsyl lcmExprC ,eq) ,(p `(mpbid (Lsyl lcmTypedC ,eq) ,typed-p) `(mpbid (Lsyl lcmCodeC ,eq) ,code))))
		(theorem F lcmIf ((A R S G K F N T B class)) (expr-case 'lwIf)
			(let ((parts `(Lsyl lcmThree (iand ,(fit-r h) ,(shape-of 'lcaIf 'lwIf)))))
				(as-other (rest-eq (fst parts)) (typed-pair h)
					(λ (typed-p code-p) `(Lsyl lcmIfBy (iand (iand (iand ,(fit-a h) ,(snd parts)) (iand ,typed-p ,code-p)) ,word))))))
		(theorem F lcmSeq ((A R S G K F N T B class)) (expr-case 'lwSeq)
			(let ((parts `(Lsyl lcmTwo (iand ,(fit-r h) ,(shape-of 'lcaSeq 'lwSeq)))))
				(as-other (rest-eq (fst parts)) (typed-pair h)
					(λ (typed-p code-p) `(Lsyl lcmSeqBy (iand (iand (iand ,(fit-a h) ,(snd parts)) (iand ,typed-p ,code-p)) ,word))))))
		(define (two-parts lemma name) `(Lsyl lcmTwo (iand ,(fit-r h) ,(fst (shape-of lemma name)))))
		(define (body-know parts names name)
			(λ (typed-p code-p)
				`(iand (iand ,typed-p (iand ,(fst (fit-a h)) (iand ,(fst (fst (snd parts))) ,(fst (snd (snd parts)))))) (iand (iand ,(way-by name) (iand ,word ,names)) ,code-p))))
		(theorem F lcmLambda ((A R S G K F N T B class)) (expr-case 'lwLambda)
			(let* ((parts (two-parts 'lcaLambda 'lwLambda)) (names `(Lsyl lcmNames (iand (Lsyl lps_paramsTy ,(fst (fst (snd parts)))) ,(snd (shape-of 'lcaLambda 'lwLambda))))))
				(as-other (rest-eq (fst parts)) (typed-pair h)
					(λ (typed-p code-p) `(Lsyl lclLambda (iand ,((body-know parts names 'lwLambda) typed-p code-p) ,(good (snd (snd parts)))))))))
		(theorem F lcmLetrec ((A R S G K F N T B class)) (expr-case 'lwLetrec)
			(let* ((parts (two-parts 'lcaLetrec 'lwLetrec)) (names `(Lsyl lcmNames (iand (Lsyl lps_firstsTy ,(fst (fst (snd parts)))) ,(snd (shape-of 'lcaLetrec 'lwLetrec))))))
				(as-other (rest-eq (fst parts)) (typed-pair h)
					(λ (typed-p code-p)
						`(Lsyl lcrLetrec (iand ,((body-know parts names 'lwLetrec) typed-p code-p) (iand ,(good (fst (snd parts))) ,(good (snd (snd parts))))))))))
		(theorem F lcmExpr ((A R S G K F N T B class)) (str expr-goal " -> lpc_expr (sx_ldPair A R) S G K F N T B")
			(apply open
				(cons `(Lsyl sx_isLWordInv (Lsyl lps_wordTy ,(fst (fit-a 'anl))))
					(map (λ (p) (list '() p)) (list 'lcmCall 'lcmQuoted 'lcmIf 'lcmLambda 'lcmLetrec 'lcmSeq (shape-of 'lcaBad 'lwBad))))))

		# -- The operands behind the names L
		(theorem F lcmRest ((L A R S G K F N T B class))
			#"(lcmHere A R S G K F N /\ sx_isList sxt_Nat L) /\ lps_code (sx_lmRest L) (sx_ldPair A R) S G K F N = sx_lCode T B -> lpc_rest L (sx_ldPair A R) S G K F N T B"
			(let* ((p '(Lsyl anl (Lsyl anl anl))) (l (down (snd 'anl))) (way (mp* 'lcmWayRest (is-set l) (is-set (fst (fit-a p)))))
					(know `(iand (iand (iand ,(typed-pair p) ,(data p)) ,l) (iand (iand (iand ,(mp* 'sx_isLMode_lmRest l) ,way) anr) ,(down 'anr)))))
				(cases* `(Lsyl lchBool ,(fst (fit-a '(Lsyl anl anl))))
					`(Lsyl lcvArg (iand ,know ,(good (fit-r p))))
					`(Lsyl lcfArg (iand ,know (iand ,(good (fit-a p)) ,(good (fit-r p))))))))

		# -- The lambdas of a group
		(theorem F lcmGroup ((I A R S G K F N T B class))
			(str #"(lcmHere A R S G K F N /\ lps_names (lps_firsts (sx_ldPair A R)) sx_Nil = sx_Some I) /\ lps_code sx_lmGroup (sx_ldPair A R) S G K F N = sx_lLams T B -> "
				"lpc_group I (sx_ldPair A R) S N T B")
			(let* ((p '(Lsyl anl anl)) (a (fit-a p)) (way `(Lsyl lcmWayGroup ,(is-set (fst a))))
					(shape `(Lsyl lcaGroup (iand ,(list-of '(La1i sx_isLMode_lmGroup) p) (iand ,way anr)))) (head (fst shape))
					(first `(Lsyl lcmTwo (iand ,a (iand ,(fst head) (iand ,(fst (fst (snd head))) ,(snd (snd head)))))))
					(lam `(Lsyl lcmThree (iand ,(snd (snd first)) ,(snd (fst (snd head)))))) (fits (snd lam))
					(a-eq (tr (fst first) (mp* 'sx_ldPair_eq refl (first-eq (fst lam))))) (eq (first-eq a-eq))
					(word `(Lsyl lcaIs_lwLambda (iand (Lsyl lps_wordTy ,(fst (fst fits))) ,(fst (snd shape)))))
					(names `(Lsyl lcmNames (iand (Lsyl lps_paramsTy ,(fst (fst (snd fits)))) ,(snd (snd shape))))))
				`(mpbird (Lsyl lcmGroupC ,eq)
					(Lsyl lcuGroup
						(iand
							(iand
								(iand
									(iand (mpbid (Lsyl lcmTypedC ,eq) ,(typed-pair p))
										(iand (iand ,(fst (fst (snd first))) ,(fst (fit-r p))) (iand ,(fst (fst fits)) (iand ,(fst (fst (snd fits))) ,(fst (snd (snd fits)))))))
									(iand (iand (iand (mpbid (Lsyl lcmWayC ,a-eq) ,way) ,word) ,names) (mpbid (Lsyl lcmCodeC ,eq) anr)))
								(mpbid (Lsyl lcmFirstsC ,eq) ,(snd 'anl)))
							(iand ,(good (snd (snd fits))) ,(good (fit-r p))))))))

		# -- A form `(A0 W E)`: a definition of a lambda or of another value
		(def F local lcmHead ((A class)) wff
			#"sx_head A = sym_ldPair /\ ((sx_head (sx_arg2 A) = sym_ldPair /\ sx_head (lcaHalf A) = sym_ldSym) /\ (sx_head (sx_arg2 (sx_arg2 A)) = sym_ldPair /\ sx_head (sx_arg2 (sx_arg2 (sx_arg2 A))) = sym_ldNil))")
		(def F local lcmDefines ((A class)) wff #"lcmHead A /\ lps_define__p (sx_arg1 A) = sx_True")
		(define (named-way b) (str "lps_way (sx_lmForms " b ") A = sx_lyNamed " b #" /\ (lcmDefines A /\ lps_lambda__p (lcaThird A) = sx_True)"))
		(define (define-way b) (str "lps_way (sx_lmForms " b ") A = sx_lyDefine " b #" /\ (lcmDefines A /\ ~ lps_lambda__p (lcaThird A) = sx_True)"))
		(theorem F lcmFormsWay ((B A class)) (str #"xSet B /\ sx_isLDatum A -> (" (named-way "B") #") \/ (" (define-way "B") #") \/ lps_way (sx_lmForms B) A = sx_lyBad")
			(let* ((eq (mp* 'lcmWayForms 'anl (is-set 'anr))) (yes (λ (p) (tr (down p) '(Lsyl ws_ifT anr)))) (no (λ (p) (tr (down p) '(Lsyl ws_ifF anr))))
					(defines `(iand ,(downs 2 'anr) ,(down 'anr))))
				(cases* '(La1i em)
					(cases* '(La1i em)
						(cases* '(La1i em)
							`(orld (orld (iand ,(yes (yes (yes eq))) (iand ,defines anr))))
							`(orld (orrd (iand ,(no (yes (yes eq))) (iand ,defines anr)))))
						`(orrd ,(no (yes eq))))
					`(orrd ,(no eq)))))
		(theorem F lcmForm ((A class))
			(str #"lcmFit A /\ lcmHead A -> A = lclOf (sx_arg1 A) (sx_ldSym (sx_arg1 (lcaHalf A))) (lcaThird A) /\ "
				#"(lcmFit (sx_arg1 A) /\ (lwiWord (sx_arg1 (lcaHalf A)) /\ lcmFit (lcaThird A)))")
			(let* ((parts `(Lsyl lcmThree (iand anl (iand ,(fst 'anr) (iand ,(fst (fst (snd 'anr))) ,(snd (snd 'anr))))))) (fits (snd parts))
					(name `(Lmpd ,(snd (fst (snd 'anr))) ,(snd (snd `(Lsyl lwnWholeAll ,(fst (fst (snd fits)))))))))
				`(iand ,(tr (fst parts) (rest-eq (first-eq (fst name)))) (iand ,(fst fits) (iand ,(snd name) ,(snd (snd fits)))))))
		(theorem F lcmIsLambda ((E class)) #"lps_lambda__p E = sx_True -> sx_head (lps_word (sx_arg1 E)) = sym_lwLambda"
			(fst `(Lsyl (lwnIf lcaFalseNotTrue) ,(snd '(Lsyl (lwnIf lcaFalseNotTrue) Lid)))))
		(theorem F lcmNoLambda ((E class)) #"sx_isLDatum E /\ ~ lps_lambda__p E = sx_True -> lps_lambda__p E = sx_False"
			(cases* '(Lsyl sx_isBoolInv (Lsyl lps_lambda__pTy anl)) `(sylc absurd ,(down 'anr) anr) 'anr))

		# at the end of the forms or behind a group that is still open, whose lambdas are to be I
		(def F local lcmAsks ((I D Z class)) wff #"lpn_isScope Z /\ lps_defined D Z sx_Nil = sx_Some I")
		(define forms-code #"lps_code (sx_lmForms sx_False) (sx_ldPair A R) S G K F N = sx_lCode T B")
		(define in-code #"lps_code (sx_lmForms sx_True) (sx_ldPair A R) S G K F N = sx_lCode T B")
		(define forms-goal (str #"lcmHere A R S G K F N /\ " forms-code))
		(define in-goal (str #"(lcmHere A R S G K F N /\ " in-code #") /\ lcmAsks I (sx_ldPair A R) Z"))
		(define forms-result " -> lpc_forms (sx_ldPair A R) S G K F N T B")
		(define in-result " -> lpc_formsIn I (sx_ldPair A R) S G K F N T B")
		(define (mode-forms b) `(La1i (ax_mp ,(string->symbol (str "sx_isBool_" b)) sx_isLMode_lmForms)))
		# with the way in `anr`, from what BASE says of the list and its code
		(define (form-of base) `(Lsyl lcmForm (iand ,(fit-a (fst base)) ,(fst (fst (snd 'anr))))))
		(define (form-shape lemma b base) `(Lsyl ,lemma (iand ,(list-of (mode-forms b) (fst base)) (iand ,(fst 'anr) ,(snd base)))))
		(define (define-of lemma b base)
			(let* ((h (fst base)) (form (form-of base)) (fits (snd form)) (e (snd (snd fits))) (eq (first-eq (fst form))))
				`(Lsyl ,lemma
					(iand
						(iand
							(iand
								(iand (mpbid (Lsyl lcmTypedC ,eq) ,(typed-pair h)) (iand (iand ,(fst (fst fits)) (iand ,(fst (snd fits)) ,(fst e))) ,(fst (fit-r h))))
								(iand (iand ,(snd (fst (snd 'anr))) ,(snd (snd 'anr))) ,(snd (form-shape (if (eq? b 'True) 'lcaDefineIn 'lcaDefine) b base))))
							(iand ,(good e) ,(good (fit-r h))))
						(iand (mpbid (Lsyl lcmWayC ,(fst form)) ,(fst 'anr)) (mpbid (Lsyl lcmCodeC ,eq) ,(snd base)))))))
		(theorem F lcmDefine ((A R S G K F N T B class)) (str forms-goal #" /\ (" (define-way "sx_False") ")" forms-result)
			`(mpbird (Lsyl lcmFormsC ,(first-eq (fst (form-of 'anl)))) ,(define-of 'lchDef 'False 'anl)))
		(theorem F lcmDefineIn ((I Z A R S G K F N T B class)) (str in-goal #" /\ (" (define-way "sx_True") ")" in-result)
			(let* ((base (fst 'anl)) (asks (snd 'anl)) (form (form-of base)) (fits (snd form)) (eq (first-eq (fst form))) (e (fst (snd (snd fits)))))
				`(mpbird
					(Lsyl lcmInC (iand
						(Lsyl lvdOther
							(iand (iand (iand (iand ,(fst (fst fits)) (iand ,(fst (snd fits)) ,e)) ,(fst (fit-r (fst base)))) ,(fst asks))
								(iand (iand ,(snd (fst (snd 'anr))) (Lsyl lcmNoLambda (iand ,e ,(snd (snd 'anr))))) ,(tr (mp* 'lps_definedEq (sym eq) refl refl) (snd asks)))))
						,eq))
					,(define-of 'lchDefIn 'True base))))
		# what `lcdNamedOut` and `lcdNamedIn` ask for, with the proof MORE of what the forms define
		(define (named-of lemma b base names more)
			(let* ((h (fst base)) (form (form-of base)) (fits (snd form)) (third (snd (snd (snd (fst (form-shape (if (eq? b 'True) 'lcaNamedIn 'lcaNamed) b base))))))
					(lam `(Lsyl lcmThree (iand ,(snd (snd fits)) ,third))) (in-lam (snd lam)) (p (fst (fst (snd in-lam)))) (is-lam (snd (snd 'anr)))
					(a-eq (tr (fst form) (rest-eq (rest-eq (first-eq (fst lam)))))) (lam-ty `(mpbid (Lsyl sx_indCong ,(fst lam)) ,(fst (snd (snd fits))))))
				`(Lsyl ,lemma
					(iand
						(iand
							(iand ,(typed-pair h)
								(iand
									(iand (iand (iand ,(fst (fst fits)) (iand ,(fst (snd fits)) ,lam-ty)) ,(fst (fit-r h))) (iand ,(fst (fst in-lam)) (iand ,p ,(fst (snd (snd in-lam))))))
									,(first-eq a-eq)))
							(iand
								(iand
									(iand ,(snd (fst (snd 'anr)))
										(iand (mpbid (Lsyl lcmIsLambdaC ,(fst lam)) ,is-lam) (Lsyl lcaIs_lwLambda (iand (Lsyl lps_wordTy ,(fst (fst in-lam))) (Lsyl lcmIsLambda ,is-lam)))))
									(Lsyl lcmNames (iand (Lsyl lps_paramsTy ,p) ,names)))
								(iand (iand (mpbid (Lsyl lcmWayC ,a-eq) ,(fst 'anr)) ,(snd base)) (iand ,(good (snd (snd in-lam))) ,(good (fit-r h))))))
						,more))))
		(theorem F lcmNamedForm ((A R S G K F N T B class)) (str forms-goal #" /\ (" (named-way "sx_False") ")" forms-result)
			(let ((h (fst 'anl)) (shape (snd (form-shape 'lcaNamed 'False 'anl))))
				(named-of 'lcdNamedOut 'False 'anl (snd shape)
					(fst `(Lsyl lpvSome (iand ,(mp* 'lps_definedTy (mp* 'sx_isLDatum_ldPair (fst (fit-a h)) (fst (fit-r h))) (fst (snd h)) '(La1i sx_isList_Nil)) ,(fst shape)))))))
		(theorem F lcmNamedIn ((I Z A R S G K F N T B class)) (str in-goal #" /\ (" (named-way "sx_True") ")" in-result)
			(named-of 'lcdNamedIn 'True (fst 'anl) (snd (form-shape 'lcaNamedIn 'True (fst 'anl))) (snd 'anl)))
		(theorem F lcmForms ((A R S G K F N T B class)) (str forms-goal forms-result)
			(open `(Lsyl lcmFormsWay (iand (La1i sx_False_set) ,(fst (fit-a 'anl))))
				(list '() 'lcmNamedForm) (list '() 'lcmDefine)
				(list '() `(Lsyl lcaBad (iand ,(list-of (mode-forms 'False) h) (iand anr ,code))))))
		(theorem F lcmFormsIn ((I Z A R S G K F N T B class)) (str in-goal in-result)
			(open `(Lsyl lcmFormsWay (iand (La1i sx_True_set) ,(fst (fit-a (fst 'anl)))))
				(list '() 'lcmNamedIn) (list '() 'lcmDefineIn)
				(list '() `(Lsyl lcaBad (iand ,(list-of (mode-forms 'True) (fst (fst 'anl))) (iand anr ,(snd (fst 'anl))))))))
		))
