# What a list is that has a code: the parts that its way asks for
(define-library (frontend lisp push shapes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push selves) F) frontend/lisp/push/selves:)
		(prefix (only (frontend lisp push seqs) F) frontend/lisp/push/seqs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/shapes"))
		(import-unit F frontend/lisp/push/selves:F)
		(import-unit F frontend/lisp/push/seqs:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))

		# -- A list of 2 elements, one of 3, and the elements that it has then
		(def F local lcaTwo ((D class)) wff #"sx_head D = sym_ldPair /\ (sx_head (sx_arg2 D) = sym_ldPair /\ sx_head (sx_arg2 (sx_arg2 D)) = sym_ldNil)")
		(def F local lcaThree ((D class)) wff #"sx_head D = sym_ldPair /\ lcaTwo (sx_arg2 D)")
		(theorem F lcaNil ((D class)) #"sx_isLDatum D /\ sx_head D = sym_ldNil -> D = sx_ldNil" `(Lmpd anr ,(fst '(Lsyl lwnWholeAll anl))))
		(theorem F lcaPair ((D class))
			#"sx_isLDatum D /\ sx_head D = sym_ldPair -> D = sx_ldPair (sx_arg1 D) (sx_arg2 D) /\ (sx_isLDatum (sx_arg1 D) /\ sx_isLDatum (sx_arg2 D))"
			`(Lmpd anr ,(fst (snd '(Lsyl lwnWholeAll anl)))))
		(theorem F lcaTwoIs ((D class))
			#"sx_isLDatum D /\ lcaTwo D -> D = sx_ldPair (sx_arg1 D) (sx_ldPair (sx_arg1 (sx_arg2 D)) sx_ldNil) /\ (sx_isLDatum (sx_arg1 D) /\ sx_isLDatum (sx_arg1 (sx_arg2 D)))"
			(let* ((first `(Lsyl lcaPair (iand anl ,(fst 'anr)))) (second `(Lsyl lcaPair (iand ,(snd (snd first)) ,(fst (snd 'anr)))))
					(end `(Lsyl lcaNil (iand ,(snd (snd second)) ,(snd (snd 'anr))))))
				`(iand ,(tr (fst first) (mp* 'sx_ldPair_eq refl (tr (fst second) (mp* 'sx_ldPair_eq refl end)))) (iand ,(fst (snd first)) ,(fst (snd second))))))
		(theorem F lcaThreeIs ((D class))
			(str #"sx_isLDatum D /\ lcaThree D -> D = sx_ldPair (sx_arg1 D) (sx_ldPair (sx_arg1 (sx_arg2 D)) (sx_ldPair (sx_arg1 (sx_arg2 (sx_arg2 D))) sx_ldNil)) /\ "
				#"(sx_isLDatum (sx_arg1 D) /\ (sx_isLDatum (sx_arg1 (sx_arg2 D)) /\ sx_isLDatum (sx_arg1 (sx_arg2 (sx_arg2 D)))))")
			(let* ((first `(Lsyl lcaPair (iand anl ,(fst 'anr)))) (others `(Lsyl lcaTwoIs (iand ,(snd (snd first)) ,(snd 'anr)))))
				`(iand ,(tr (fst first) (mp* 'sx_ldPair_eq refl (fst others))) (iand ,(fst (snd first)) ,(snd others)))))

		# -- The word of a name, by its head
		(define word-names '(lwNone lwQuote lwIf lwLambda lwLetrec lwSeq lwBad))
		(define F
			(fold
				(λ (u to)
					(add-theorem u (string->symbol (str "lcaIs_" to)) '((X class)) (str "sx_isLWord X /\\ sx_head X = sym_" to " -> X = sx_" to)
						(apply open
							(cons '(Lsyl sx_isLWordInv anl)
								(map
									(λ (name)
										(list '()
											(if (eq? name to) 'anr
												`(sylc absurd (La1i ,(sx-sym-ne name to)) ,(tr (sym (tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (down 'anr))))))
									word-names)))))
				F '(lwNone lwIf lwLambda lwLetrec lwSeq)))

		# -- A code that a condition C asks for has it
		(define (asks no)
			(cases* '(La1i em)
				`(iand anr ,(tr (sym (tr (fst 'anl) '(Lsyl ws_ifT anr))) (snd 'anl)))
				`(sylc absurd (La1i ,no) ,(tr (sym (tr (fst 'anl) '(Lsyl ws_ifF anr))) (snd 'anl)))))
		(theorem F lcaAsks ((C wff) (X Y T B class)) #"X = ws_if C Y sx_lNone /\ X = sx_lCode T B -> C /\ Y = sx_lCode T B" (asks 'lpvNoCode))
		(theorem F lcaAsksLams ((C wff) (X Y T B class)) #"X = ws_if C Y sx_lNone /\ X = sx_lLams T B -> C /\ Y = sx_lLams T B" (asks 'lpvNoLams))
		(theorem F lcaAsksSome ((C wff) (X Y class)) #"X = ws_if C Y sx_None /\ sx_head X = sym_Some -> C"
			(cases* '(La1i em) 'anr
				`(sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) ,(tr (sym (tr `(Lsyl sx_headEq ,(tr (fst 'anl) '(Lsyl ws_ifF anr))) '(La1i sx_headNode))) (snd 'anl)))))

		(def F local lcaList ((M A R S G K F N class)) wff #"sx_isLMode M /\ (lpcTyped (sx_ldPair A R) S G K F N /\ (sx_isLDatum A /\ sx_isLDatum R))")
		(define typed-list (fst (snd 'anl)))
		(define set-a (is-set (fst (snd (snd 'anl)))))
		(define (eq-of row)
			(apply mp* (append (list row (is-set (fst 'anl)) set-a (is-set (snd (snd (snd 'anl)))))
				(map (λ (x) (is-set (field x typed-list))) '(scope g k f n)) (list `(Lsyl sx_isLDatumSized ,(field 'datum typed-list)) (fst 'anr)))))
		(define (more p) `(Lsyl lcaAsks (iand ,refl ,(snd p))))
		(define (more-lams p) `(Lsyl lcaAsksLams (iand ,refl ,(snd p))))
		(define (first-of row) `(Lsyl lcaAsks (iand ,(eq-of row) ,(snd 'anr))))
		(define (given way) (str #"lcaList M A R S G K F N /\ (lps_way M A = " way #" /\ lps_code M (sx_ldPair A R) S G K F N = sx_lCode T B) -> "))
		(theorem F lcaBad ((M A R S G K F N T B class) (C wff)) (str (given "sx_lyBad") "C") `(sylc absurd (La1i lpvNoCode) ,(tr (sym (eq-of 'lpq_wayBad)) (snd 'anr))))
		(theorem F lcaIf ((M A R S G K F N T B class)) (str (given "sx_lyIf") "lcaThree R") (fst (first-of 'lpq_wayIf)))
		(theorem F lcaSeq ((M A R S G K F N T B class)) (str (given "sx_lySeq") "lcaTwo R") (fst (first-of 'lpq_waySeq)))
		(theorem F lcaLambda ((M A R S G K F N T B class)) (str (given "sx_lyLambda") #"lcaTwo R /\ sx_head (lps_names (lps_params (sx_arg1 R)) sx_Nil) = sym_Some")
			(let ((p (first-of 'lpq_wayLambda))) `(iand ,(fst p) ,(fst (more p)))))
		(theorem F lcaLetrec ((M A R S G K F N T B class)) (str (given "sx_lyLetrec") #"lcaTwo R /\ sx_head (lps_names (lps_firsts (sx_arg1 R)) sx_Nil) = sym_Some")
			(let ((p (first-of 'lpq_wayLetrec))) `(iand ,(fst p) ,(fst (more p)))))
		(def F local lcaHalf ((D class)) class #"sx_arg1 (sx_arg2 D)")

		# -- A form, behind a group that is still open or not
		(def F local lcaDefineHead ((A class)) wff #"sx_head A = sym_ldPair /\ ((sx_head (sx_arg2 A) = sym_ldPair /\ sx_head (lcaHalf A) = sym_ldSym) /\ sx_head (sx_arg2 (sx_arg2 A)) = sym_ldPair)")
		(define define-shape #"lcaDefineHead A /\ lps_new__p (sx_arg1 (lcaHalf A)) S sx_Nil = sx_True")
		(define (define-by row) (let ((p (first-of row))) `(iand ,(fst p) ,(fst (more p)))))
		(theorem F lcaDefine ((M A R S G K F N T B class)) (str (given "sx_lyDefine sx_False") define-shape) (define-by 'lpq_wayDefine))
		(theorem F lcaDefineIn ((M A R S G K F N T B class)) (str (given "sx_lyDefine sx_True") define-shape) (define-by 'lpq_wayDefineIn))
		(def F local lcaThird ((A class)) class #"sx_arg1 (sx_arg2 (sx_arg2 A))")
		(def F local lcaNamedHead ((A class)) wff
			#"sx_head A = sym_ldPair /\ (sx_head (sx_arg2 A) = sym_ldPair /\ (sx_head (sx_arg2 (sx_arg2 A)) = sym_ldPair /\ lcaThree (lcaThird A)))")
		(def F local lcaNames ((E class)) wff #"sx_head (lps_names (lps_params (lcaHalf E)) sx_Nil) = sym_Some")
		(theorem F lcaNamedIn ((M A R S G K F N T B class)) (str (given "sx_lyNamed sx_True") #"lcaNamedHead A /\ lcaNames (lcaThird A)")
			(let ((p (first-of 'lpq_wayNamedIn))) `(iand ,(fst p) ,(fst (more p)))))
		(theorem F lcaFalseNotTrue () #"~ sx_False = sx_True" `(ax_mp (sylc absurd (La1i ,(sx-sym-ne 'False 'True)) ,(tr (sym '(La1i sx_headNode)) (tr '(Lsyl sx_headEq Lid) '(La1i sx_headNode)))) inot))
		(theorem F lcaDefinedSome ((M A R S class))
			#"lps_way M A = sx_lyNamed sx_False /\ sx_head (lps_code__7 M (sx_ldPair A R) S) = sym_Some -> sx_head (lps_defined (sx_ldPair A R) S sx_Nil) = sym_Some"
			(let ((in (tr `(Lsyl sxx_arg1Eq ,(tr (mp* 'lps_wayEq refl '(La1i sx_arg1Node)) 'anl)) '(La1i sx_arg1Node))))
				`(Lsyl lcaAsksSome (iand (Lsyl ws_ifF (mtd (La1i lcaFalseNotTrue) (exp ,(tr (sym (down in)) 'anr)))) anr))))
		(theorem F lcaNamed ((M A R S G K F N T B class))
			(str (given "sx_lyNamed sx_False") #"lcaNamedHead A /\ (sx_head (lps_defined (sx_ldPair A R) S sx_Nil) = sym_Some /\ lcaNames (lcaThird A))")
			(let* ((p (first-of 'lpq_wayNamed)) (q (more p))) `(iand ,(fst p) (iand (Lsyl lcaDefinedSome (iand ,(fst 'anr) ,(fst q))) ,(fst (more q))))))

		# -- A lambda of a group
		(def F local lcaGroupHead ((A class)) wff
			#"sx_head A = sym_ldPair /\ ((sx_head (sx_arg2 A) = sym_ldPair /\ lcaThree (lcaHalf A)) /\ sx_head (sx_arg2 (sx_arg2 A)) = sym_ldNil)")
		(theorem F lcaGroup ((M A R S G K F N T B class))
			(str #"lcaList M A R S G K F N /\ (lps_way M A = sx_lyGroup /\ lps_code M (sx_ldPair A R) S G K F N = sx_lLams T B) -> "
				#"lcaGroupHead A /\ (sx_head (lps_word (sx_arg1 (lcaHalf A))) = sym_lwLambda /\ lcaNames (lcaHalf A))")
			(let* ((p `(Lsyl lcaAsksLams (iand ,(eq-of 'lpq_wayGroup) ,(snd 'anr)))) (q (more-lams p))) `(iand ,(fst p) (iand ,(fst q) ,(fst (more-lams q))))))

		# -- An atom that has a code of another mode is the end of the list
		(define (atom-goal mode result) (str #"((lpcTyped D S G K F N /\ ~ sx_head D = sym_ldPair) /\ lps_code (" mode ") D S G K F N = " result ")"))
		(define (atom row no p . sets)
			(let* ((t (λ (x) (down (field x (fst (fst p))))))
					(eq (apply mp* (append (cons row sets) (map (λ (x) (is-set (t x))) '(datum scope g k f n)) (list `(Lsyl sx_isLDatumSized ,(t 'datum)) (down (snd (fst p))) 'anr)))))
				(cases* '(La1i em)
					`(Lsyl lcaNil (iand ,(t 'datum) anr))
					`(sylc absurd (La1i ,no) ,(tr (sym eq) (down (snd p)))))))
		(theorem F lcaEndRest ((L D S G K F N T B class)) (str #"sx_isList sxt_Nat L /\ " (atom-goal "sx_lmRest L" "sx_lCode T B") " -> D = sx_ldNil")
			(atom 'lpq_noRest 'lpvNoCode 'anr (is-set (down 'anl))))
		(theorem F lcaEndGroup ((D S G K F N T B class)) (str (atom-goal "sx_lmGroup" "sx_lLams T B") " -> D = sx_ldNil") (atom 'lpq_noGroup 'lpvNoLams 'Lid))
		(theorem F lcaEndForms ((D S G K F N T B class)) (str (atom-goal "sx_lmForms sx_False" "sx_lCode T B") " -> D = sx_ldNil") (atom 'lpq_noForms 'lpvNoCode 'Lid))
		(theorem F lcaEndFormsIn ((D S G K F N T B class)) (str (atom-goal "sx_lmForms sx_True" "sx_lCode T B") " -> D = sx_ldNil") (atom 'lpq_noFormsIn 'lpvNoCode 'Lid))
		))
