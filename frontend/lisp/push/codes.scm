# The induction over the codes of the pushing
(define-library (frontend lisp push codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push opens) mp*)
		(prefix (only (frontend lisp push picks) F) frontend/lisp/push/picks:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/codes"))
		(import-unit F frontend/lisp/push/picks:F)
		(define (cat . xs) (string->symbol (foldr str "" xs)))

		# `lpc_good` from the 4 modes, each with its code behind the scope and the numbers
		(define (modes expr rest forms group)
			`(!! iald s1 (!! iald g1 (!! iald k1 (!! iald f1 (!! iald n1 (!! iald t1 (!! iald b1 (exp
				(iand (iand (exp ,expr) (!! iald l1 (exp ,rest))) (iand (exp ,forms) (!! iald h1 (exp ,group)))))))))))))
		(theorem F lcnPair ((A R class)) #"lcmFit A /\ lcmFit R -> lpc_good (sx_ldPair A R)"
			(let ((turn `(iand (iand anl ,(fst 'anr)) ,(snd 'anr))))
				(modes 'lcmExpr `(Lsyl lcmRest ,turn) 'lcmForms `(Lsyl lcmGroup ,turn))))
		(theorem F lcnRestC ((L D E S G K F N T B class)) #"D = E -> (lpc_rest L D S G K F N T B <-> lpc_rest L E S G K F N T B)" (proof (by congr)))
		(theorem F lcnAtom ((D class)) #"sx_isLDatum D /\ ~ sx_head D = sym_ldPair -> lpc_good D"
			(let* ((known '(Lsyl anl anl)) (at '(Lsyl anr anl)) (typed `(iand (iand ,(fst known) ,(fst at)) ,(snd at)))
					(as-nil (λ (congr eq code p)
						`(mpbird (Lsyl ,congr ,eq) ,(p `(mpbid (Lsyl lcmTypedC ,eq) ,typed) `(mpbid (Lsyl lcmCodeC ,eq) ,code)))))
					(atom `(iand ,typed ,(snd known))))
				(modes
					`(Lsyl lpaAtom (iand ,typed (iand ,(snd known) anr)))
					(as-nil 'lcnRestC `(Lsyl lcaEndRest (iand ,(fst 'anr) (iand ,atom ,(snd 'anr)))) (snd 'anr)
						(λ (typed code) `(Lsyl lcvRestEnd (iand (iand ,typed ,(fst 'anr)) ,code))))
					(as-nil 'lcmFormsC `(Lsyl lcaEndForms (iand ,atom anr)) 'anr (λ (typed code) `(Lsyl lceForms (iand ,typed ,code))))
					(let ((eq `(Lsyl lcaEndGroup (iand ,atom ,(snd 'anr)))))
						(as-nil 'lcmGroupC eq (snd 'anr)
							(λ (typed code) `(Lsyl lcuGroupEnd (iand (iand ,typed (mpbid (Lsyl lcmFirstsC ,eq) ,(fst 'anr))) ,code))))))))
		(theorem F lcnWhole ((D class)) #"sx_isLDatum D -> lczAll D"
			(let* ((in (λ (set p) `(sylc (!! sx_abI u v lczAllC) (La1i ,set) ,p)))
					(no-pair (λ (name) `(Lsyl inot (exp (sylc absurd (La1i ,(sx-sym-ne name 'ldPair)) ,(tr (sym '(La1i sx_headNode)) 'anr))))))
					(atom (λ (name set typed)
						(in set `(Lsyl (lczAtom ,set) (iand (Lsyl lcnAtom (iand ,typed ,(no-pair name))) ,(no-pair name))))))
					(flat (λ (name) `(ax_mp tru ,(atom name (cat "sx_" name "_set") `(La1i ,(cat "sx_isLDatum_" name))))))
					(leaf (λ (name) (atom name `(ax_mp ws_setSet ,(cat "sx_" name "_set")) (cat "sx_isLDatum_" name))))
					(part (λ (p) `(Lsyl (!! sx_abE u v lczAllC) (Lsyl sx_elOf ,p))))
					(a `(iand ,(downs 2 'anl) ,(part (downs 2 'anr)))) (b `(iand ,(down 'anr) ,(part 'anr))))
				`(Lsyl (!! sx_abE u v lczAllC)
					(!! sx_isLDatumInd a b
						,(flat 'ldNil) ,(flat 'ldTrue) ,(flat 'ldFalse) ,(leaf 'ldInt) ,(leaf 'ldNeg) ,(leaf 'ldSym) ,(leaf 'ldStr)
						(exp (exp (exp ,(in '(ax_mp ws_setSet (ax_mp ws_setSet sx_ldPair_set))
							`(Lsyl (lczPair ws_setSet ws_setSet) (iand (Lsyl lcnPair (iand ,a ,b)) (iand ,(snd a) ,(snd b))))))))))))
		(theorem F pub lpc_codes ((D class)) #"sx_isLDatum D -> lpc_good D" '(Lsyl lczGood (iand sx_indSet lcnWhole)))
		(theorem F pub lpc_only ((M D S G K F N T B class))
			#"(sx_isLMode M /\ sx_isLDatum D) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N))) -> lps_code M D S G K F N = sx_lCode T B \/ lps_code M D S G K F N = sx_lLams T B -> lpg_only (lpd_prog B) /\ lpc_within (lpd_prog B) D N"
			'Lid)

		# -- A program: its forms in the scope of `main`'s value, whose blocks are from 1 on
		(define scope "(sx_Cons (sx_Cons sx_None sx_Nil) sx_Nil)")
		(define args "(lpr_args (lm_qArg mz lm_qEnd) mz)")
		(define numbers (str "sx_Z (" (sxb-lit 1) ") (" (sxb-lit 2) ")"))
		(define one (str "(" (sxb-lit 1) ")"))
		(define (nat k) (list 'La1i (sxb-isnat k)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define body-set `(xSetP ,(cons-set (tset '(4 . 0)) (cons-set (tset '(5 . 0)) 'sx_nilSet)) sxd_trSet))
		(theorem F lcnScopeTy () (str "lpn_isScope " scope) '(ax_mp (iani lpnFrame1Is sx_isList_Nil) lwiScopeCons))
		(theorem F lcnNoSymbol ((l set)) #"mz = lp_sym l -> ~ mz = lp_sym l" (proof (by decide)))
		(theorem F lcnZeroName ((x set)) #"x = mz -> ~ lt_isSymbol x" '(mtbird lnSymbolC (La1i (!! nexi l (ax_mp lcnNoSymbol inot)))))
		(theorem F lcnScopeC ((M x z class)) (str "x = mz /\\ z = mz -> (lpn_scope M " scope " (lpr_args (lm_qArg x lm_qEnd) z) <-> lpn_scope M " scope " " args ")") (proof (by congr)))
		(theorem F lcnNilC ((M z class)) #"z = mz -> (lpn_scope M sx_Nil z <-> lpn_scope M sx_Nil mz)" (proof (by congr)))
		(theorem F lcnFirstBy ((bound m x y z w i j set)) (str "x = mz /\\ z = mz -> lpn_binds " scope " mz /\\ lpn_scope m " scope " " args)
			(let ((known '(iand (La1i sx_isList_Nil) (Lsyl lcnZeroName anl))))
				`(iand ,(fst `(Lsyl (!! lpn_unnamed x y w) (iand ,known (La1i (ax_mp (!! lpn_none y) anl)))))
					(mpbid lcnScopeC (Lsyl (!! lpnScope1 w i j) (iand ,known (mpbird (Lsyl lcnNilC anr) (La1i (ax_mp (ax_mp (!! lpn_none m) anr) (!! eal m))))))))))
		(theorem F lcnFirst ((bound m set)) (str "lpn_binds " scope " mz /\\ lpn_scope m " scope " " args)
			`(ax_mp tru (!! opsUse x1 (La1i ,(tset 0)) (!! opsUse z1 (La1i ,(tset 0)) (Lsyl (!! lcnFirstBy m x1 y1 z1 w1 i1 j1) (iand ,(at 2 1) ,(at 2 2)))))))
		(theorem F lcnCode ((D Q class))
			#"sx_isLDatum D /\ lps_push D = sx_Some Q -> (lps_push__1 D = sx_lCode (sx_arg1 (lps_push__1 D)) (sx_arg2 (lps_push__1 D)) /\ (sx_isLTerm (sx_arg1 (lps_push__1 D)) /\ sx_isList sxt_LBlock (sx_arg2 (lps_push__1 D)))) /\ Q = sx_Cons (sx_lbBody sx_Z (sx_arg1 (lps_push__1 D))) (sx_arg2 (lps_push__1 D))"
			(cases* '(La1i em)
				`(iand
					(Lsyl lpvCode (iand ,(mp* 'lps_codeTy '(La1i sx_isLMode_lmForms) (fst 'anl) '(La1i lcnScopeTy) (nat 0) (nat 1) (nat 2) (nat 1)) anr))
					(Lsyl sx_Some_inj1 ,(tr (sym (snd 'anl)) '(Lsyl ws_ifT anr))))
				`(sylc absurd (La1i ,(sx-sym-ne 'None 'Some))
					,(tr (sym '(La1i sx_headNode)) (tr `(Lsyl sx_headEq ,(tr (sym '(Lsyl ws_ifF anr)) (snd 'anl))) '(La1i sx_headNode))))))
		(theorem F lcnBelow ((N class)) #"pNat N /\ N = u1 -> paLT mz N" (proof (by lia :cert ((0 -1)))))
		(theorem F lcnFree ((D class)) (str "~ lpc_in D " one " mz")
			`(ax_mp tru (Lsyl inot (exp (sylc absurd ,(fst (snd 'anr)) (Lsyl lcnBelow (iand (Lsyl natvNat ,(nat 1)) (La1i ljOne))))))))
		(def F local lcnOnlyOne ((P class) (b x y set)) wff #"pr b x e. P /\ pr b y e. P -> x = y")
		(theorem F lcnOnlyOneC ((P class) (b x y c z w set)) #"b = c /\ (x = z /\ y = w) -> (lcnOnlyOne P b x y <-> lcnOnlyOne P c z w)" (proof (by congr)))
		(theorem F lcnOnlyAt ((P class) (b x y set)) #"lpg_only P -> lcnOnlyOne P b x y" (use-all '(b1 x1 y1) '(b x y) 'lcnOnlyOneC))
		(theorem F lcnOnlyAdd ((P N V class) (bound b x y w set) (hn #"xSet N") (hv #"xSet V")) #"lpg_only P /\ ljMisses P N -> lpg_only (lt_add P (pr N V))"
			(let* ((added (λ (p) `(Lsyl (bi1i (lnAddAt (xSetP xSetS xSetS))) ,p)))
					(inj (λ (p) `(xInjD xSetS xSetS hn hv ,p)))
					(missed (λ (is in) `(sylc absurd (Lsyl ljMissesAt ,(snd (downs 2 'anl))) (sylc xElL (sylc xPairEq ,(fst (inj is)) ,refl) ,in)))))
				`(!! iald b (!! iald x (!! iald y (exp
					,(cases* (added (fst 'anr))
						(cases* (added (snd (down 'anr)))
							`(Lmpd (iand ,(down 'anr) anr) (Lsyl lcnOnlyAt ,(fst (downs 2 'anl))))
							(missed 'anr (down 'anr)))
						(cases* (added (snd (down 'anr)))
							(missed (down 'anr) 'anr)
							(tr (snd (inj (down 'anr))) (sym (snd (inj 'anr))))))))))))
		(theorem F lcnSelf ((M D N class) (bound b w set)) #"lpc_agrees M M D N" '(!! ax_gen b (!! ax_gen w (La1i biid))))
		(theorem F lcnLambdas ((P M class)) #"lpc_lambdas P M M -> lpg_lambdas P M" 'Lid)
		(def F local lcnGood ((P E M J class)) wff
			#"lpg_only P /\ (lpg_lambdas P M /\ (pr mz (pr lpd_body J) e. P /\ lpg_expr P M E (lpr_args (lm_qArg mz lm_qEnd) mz) mz u1 u2 J))")
		(theorem F lcnGoodC ((P E M J K class)) #"J = K -> (lcnGood P E M J <-> lcnGood P E M K)" (proof (by congr)))
		(theorem F lcnGoodSet ((P E class) (bound m j set)) #"lcnGood P E m j -> lpg_program P E"
			`(iand anl (Lsyl (!! iex m) (iand ,(fst 'anr) (Lsyl (!! iex j) ,(snd 'anr))))))
		(theorem F lcnGoodIn ((P E J class) (bound m set) (hj #"xSet J")) #"lcnGood P E m J -> lpg_program P E"
			'(!! opsUse j1 (La1i hj) (Lsyl (!! lcnGoodSet m j1) (mpbird (Lsyl lcnGoodC anr) anl))))

		(theorem F lcnFromC ((M L P R U D S N B Z class)) #"M = L /\ P = R -> (lpc_here P M U D N B S Z /\ lpn_sys M S Z <-> lpc_here R L U D N B S Z /\ lpn_sys L S Z)" (proof (by congr)))
		# the congruence of the rule by hand, with 1 name for each variable on both sides
		(theorem F lcnRelC ((bound i y set) (G wff) (P Q (wff i y)) (h #"G -> (P <-> Q)")) #"G -> relationClass i y P = relationClass i y Q"
			'(!! mAbsCond x1 (!! exeqd i (!! exeqd y (aneq2d h)))))
		(theorem F lcnInC ((P R X class)) #"P = R -> (X e. P <-> X e. R)" (proof (by congr)))
		(theorem F lcnOpC ((M L S E G J class)) #"M = L -> (lpg_op M S E G J <-> lpg_op L S E G J)" (proof (by congr)))
		(theorem F lcnGroupC ((M L S R T class)) #"M = L -> (lpg_group M S R T <-> lpg_group L S R T)" (proof (by congr)))
		(define same '(La1i biid))
		(define op-c '(Lsyl lcnOpC anl))
		(define group-c '(Lsyl lcnGroupC anl))
		(define in-c '(Lsyl lcnInC anr))
		(define (case-c names p) (all names `(aneqd ,p ,same)))
		(theorem F lcnRuleC ((M L P R class) (bound i y a b c e f g h j k l m n o p q r s t set)) #"M = L /\ P = R -> lpg_rule P M = lpg_rule R L"
			`(!! lcnRelC i y
				,(fold (λ (before p) (if before `(oreqd ,before ,p) p)) #false
					(list
						(case-c '(e s g k f o) op-c)
						same
						(case-c '(a b c s g k f o j h) `(aneqd ,op-c ,same))
						(case-c '(a b c s g k f n j h m) `(aneqd ,same (aneqd ,in-c ,same)))
						(case-c '(e s g k f r t j) `(aneqd ,group-c ,same))
						same
						(case-c '(e a s g k f l o j) `(aneqd ,op-c ,same))
						(case-c '(e a s g k f l o j r t) `(aneqd ,group-c (aneqd ,op-c ,same)))
						(case-c '(e a s g k f l j m n p q r) `(aneqd ,same (aneqd ,same (aneqd ,in-c ,same))))))))
		(theorem F lcnIndC ((A B X class)) #"A = B -> (sx_ind A X <-> sx_ind B X)" (proof (by congr)))
		(theorem F lcnDoesC ((M L P R E Z G K F J class)) #"M = L /\ P = R -> (lpg_expr P M E Z G K F J <-> lpg_expr R L E Z G K F J)" 
			'(Lsyl lcnIndC (!! lcnRuleC i1 y1 a1 b1 c1 e1 f1 g1 h1 j1 k1 l1 m1 n1 o1 p1 q1 r1 s1 t1)))
		(theorem F lcnBodyC ((M L P R B X class) (bound n q e s j set)) #"M = L /\ P = R -> (ljBody P M B X <-> ljBody R L B X)"
			(all '(n q e s j) '(aneqd (La1i biid) (aneqd (Lsyl lcnInC anr) lcnDoesC))))
		(theorem F lcnOnlyByC ((M L B X class)) #"M = L -> (lpr_only M B X <-> lpr_only L B X)" (proof (by congr)))
		(theorem F lcnAllC ((M L P R U class) (bound b u set)) #"M = L /\ P = R -> (ljAll P M U <-> ljAll R L U)"
			'(!! aleqd b (!! aleqd u (imeqd (La1i biid) (aneqd (Lsyl lcnOnlyByC anl) (!! lcnBodyC n1 q1 e1 s1 j1))))))
		(theorem F lcnIsAll ((P M U class)) #"lpc_lambdas P M U -> ljAll P M U" 'Lid)
		(theorem F lcnLambdasC ((M L P R U class) (bound b u set)) #"M = L /\ P = R -> (lpc_lambdas P M U <-> lpc_lambdas R L U)"
			'(bitrd (La1i (ibii lcnIsAll ljAllIs)) (bitrd (!! lcnAllC b u) (La1i (ibii ljAllIs lcnIsAll)))))
		(theorem F lcnRunC ((M L P R U D S G K F N T B E Z class)) #"M = L /\ P = R -> (lcoTopRun M P U D S G K F N T B E Z <-> lcoTopRun L R U D S G K F N T B E Z)" '(imeqd lcnFromC (aneqd (!! lcnLambdasC b1 u1) lcnDoesC)))
		(theorem F lcnRunAt ((P U D S G K F N T B E Z class) (m set) (hp #"xSet P")) #"lcoTopRuns U D S G K F N T B E Z -> lcoTopRun m P U D S G K F N T B E Z"
			`(!! opsUse m1 (La1i xSetS) (!! opsUse p1 (La1i hp) (mpbid (Lsyl lcnRunC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! lcoTopRunsAt m1 p1) ,(up 2))))))
		(theorem F lcnExprC ((P M E S G K F H I O J class)) #"G = H /\ (K = I /\ F = O) -> (lpg_expr P M E S G K F J <-> lpg_expr P M E S H I O J)" (proof (by congr)))
		(theorem F lcnBlockC ((N X class)) #"N = mz -> pr N X = pr mz X" (proof (by congr)))
		(theorem F lcnBlock ((T class)) #"lpd_block (sx_lbBody sx_Z T) = pr mz (pr lpd_body (lpd_term T))" '(mEqTr lpd_blockBody (ax_mp natv_Z lcnBlockC)))
		(theorem F lcnProgC ((A B class)) #"A = B -> lpd_prog A = lpd_prog B" (proof (by congr)))
		(theorem F lcnAddC ((P A B class)) #"A = B -> lt_add P A = lt_add P B" (proof (by congr)))
		(theorem F lcnOnlyC ((A B class)) #"A = B -> (lpg_only A <-> lpg_only B)" (proof (by congr)))
		(theorem F lcnBlocks ((Q T B class))
			#"(sx_isLTerm T /\ sx_isList sxt_LBlock B) /\ Q = sx_Cons (sx_lbBody sx_Z T) B -> lpd_prog Q = lt_add (lpd_prog B) (pr mz (pr lpd_body (lpd_term T))) /\ (ljIn B (lpd_prog Q) /\ pr mz (pr lpd_body (lpd_term T)) e. lpd_prog Q)"
			(let* ((block (mp* 'sx_isLBlock_lbBody (nat 0) (fst 'anl)))
					(all `(mpbid (Lsyl (!! ljInCons x1 b1) (iand ,block ,(snd 'anl))) (mpbid (Lsyl ljBlocksC anr) (La1i (!! ax_gen b1 Lid))))))
				`(iand ,(tr '(Lsyl lcnProgC anr) (tr (mp* 'lpd_progCons block (snd 'anl)) '(La1i (ax_mp lcnBlock lcnAddC))))
					(iand ,(fst all) (sylc xElL (La1i lcnBlock) ,(snd all))))))
		(def F local lcnParts ((D T B P class)) wff
			#"(sx_isLDatum D /\ (sx_isLTerm T /\ sx_isList sxt_LBlock B)) /\ (lpg_only P /\ (ljIn B P /\ pr mz (pr lpd_body (lpd_term T)) e. P))")
		(theorem F lcnParted ((D Q class))
			#"sx_isLDatum D /\ lps_push D = sx_Some Q -> lcnParts D (sx_arg1 (lps_push__1 D)) (sx_arg2 (lps_push__1 D)) (lpd_prog Q)"
			(let* ((code '(Lsyl lcnCode Lid)) (blocks `(Lsyl lcnBlocks (iand ,(snd (fst code)) ,(snd code))))
					(typed `(iand (iand (La1i sx_isLMode_lmForms) anl) (iand (La1i lcnScopeTy) (iand (iand ,(nat 0) ,(nat 1)) (iand ,(nat 2) ,(nat 1))))))
					(only `(Lmpd (orld ,(fst (fst code))) (Lsyl lpc_only ,typed))))
				`(iand (iand anl ,(snd (fst code)))
					(iand
						(mpbird (Lsyl lcnOnlyC ,(fst blocks))
							(Lsyl (!! lcnOnlyAdd b1 x1 y1 w1 ,(tset 0) ,body-set) (iand ,(fst only) (Lsyl (!! ljMissesIn w1 ,(tset 0)) (iand ,(snd only) (La1i lcnFree))))))
						,(snd blocks)))))
		(define top (str "lcoFormsOf D " scope " " numbers " " one " T B e"))
		(theorem F lcnTop ((D T B P class) (bound e m set) (hp #"xSet P")) (str "lcnParts D T B P /\\ " top " -> lt_forms (lpd_datum D) e /\\ lpg_program P e")
			(let* ((first '(La1i (!! lcnFirst m))) (parts (snd 'anl)))
				`(iand (Lsyl (lcoTopsAt ,(tset 0)) (iand ,(fst 'anr) ,(fst first)))
					,(open `(Lsyl (lcoTopAllAt ,(tset '((0 2 0 0 . 0) . 0))) ,(snd 'anr))
						(list '(m)
							(let ((run `(Lmpd (iand (Lsyl ljHereIn (iand (iand (La1i (!! lcnSelf b1 w1)) ,(down (fst (snd parts)))) ,(snd first))) (La1i lpn_sysFirst))
										(Lsyl (lcnRunAt hp) ,(snd 'anr)))))
								`(Lsyl (!! lcnGoodIn m sxd_trSet)
									(iand ,(down (fst parts))
										(iand (Lsyl lcnLambdas ,(fst run))
											(iand ,(down (snd (snd parts))) (mpbid (La1i (ax_mp (iani natv_Z (iani ljOne ljTwo)) lcnExprC)) ,(snd run))))))))))))
		(def F local lcnDoes ((D P class) (dummy e set)) wff #"E. e (lt_forms (lpd_datum D) e /\ lpg_program P e)")
		(theorem F lcnDoesBack ((D P class) (bound e set)) #"E. e (lt_forms (lpd_datum D) e /\ lpg_program P e) -> lcnDoes D P" 'Lid)
		(theorem F lcnProgram ((D Q class)) #"sx_isLDatum D /\ lps_push D = sx_Some Q -> lcnDoes D (lpd_prog Q)"
			(let ((forms
						`(Lsyl lcoForms
							(iand (iand (iand anl (La1i lcnScopeTy)) (iand (iand ,(nat 0) ,(nat 1)) (iand ,(nat 2) ,(nat 1))))
								(iand (Lsyl lpc_codes anl) ,(fst (fst '(Lsyl lcnCode Lid))))))))
				(open `(Lsyl (!! lcoFormsOut e1) ,forms)
					(list '(e1) `(Lsyl (!! lcnDoesBack e1) ,(ex '(e1) '(Lsyl (!! lcnTop e1 m1 sxd_spSet) (iand (Lsyl lcnParted anl) anr))))))))
		(theorem F pub lpc_program ((D Q class) (bound e set))
			#"sx_isLDatum D -> lps_push D = sx_Some Q -> E. e (lt_forms (lpd_datum D) e /\ lpg_program (lpd_prog Q) e)" '(exp lcnProgram))))
