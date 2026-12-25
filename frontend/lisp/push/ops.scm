# An op of a good body: it gives a value, that of its expression
(define-library (frontend lisp push ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) inst tset)
		(only (frontend lisp source once) same-in)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend sx source dec-example) F) frontend/sx/source/dec-example:)
		(prefix (only (frontend lisp push intro) F) frontend/lisp/push/intro:))
	(export F use-all)
	(begin
		(define F (unit "frontend/lisp/push/ops"))
		(import-unit F frontend/lisp/push/intro:F)
		(import-unit F frontend/sx/source/dec-example:F)
		# -- The types of the names
		(theorem F lpoTypesAt ((D A T V class) (i t set) (bound x y set) (ht #"xSet T") (hv #"xSet V"))
			#"E. x pr i (pr t x) e. yb_set D A (pr T V) <-> (i = A /\ t = T \/ ~ i = A /\ E. y pr i (pr t y) e. D)"
			(let ((moved '(sylc xPairEq (La1i mEqId) (sylc xPairEq (La1i mEqId) (opsSym anr)))))
				`(ibii
					(!! eex x ,(cases* '(lpnSetOf xSetS (xSetP xSetS xSetS))
						`(orld (iand ,(fst 'anr) ,(fst `(xInjD xSetS xSetS ht hv ,(snd 'anr)))))
						`(orrd (iand ,(fst 'anr) (!! xPut y (! xSetS x) (sylc xElL ,moved ,(snd (at 2 1))))))))
					(eori
						(!! xPut x hv (Lsyl (lpnSetIn xSetS (xSetP xSetS xSetS)) (orld (iand ,(fst (up 1)) (sylc xPairEq ,(snd (up 1)) anr)))))
						(imp (Lcom12 (!! eex y (exp (!! xPut x (! xSetS y)
							(Lsyl (lpnSetIn xSetS (xSetP xSetS xSetS)) (orrd (iand ,(snd (up 1)) (sylc xElL ,moved ,(fst (up 1)))))))))))))))
		(theorem F lpoHasTypeC ((D class) (i j t s set) (bound x set))#"i = j /\ t = s -> (E. x yb_at D i t x <-> E. x yb_at D j s x)" (proof (by congr)))
		(theorem F lpoTypeAt ((D class) (i t set) (bound x set)) #"pr i t e. yb_types D <-> E. x yb_at D i t x" (same-in 'lpoHasTypeC))
		(theorem F lpoTypesSet ((D A T V class) (ht #"xSet T") (hv #"xSet V")) #"yb_types (yb_set D A (pr T V)) = yb_set (yb_types D) A T"
			'(ax_mp tru (!! mAbsCond p @ !! exeqd a @ !! exeqd v @ aneq2d @ La1i
				(bitr (!! lpoTypesAt x y ht hv) (oreqi biid (aneq2i (ax_mp (!! lpoTypeAt y) bicom)))))))
		(theorem F lpoTypesOne ((T V class) (ht #"xSet T") (hv #"xSet V")) #"yb_types (yb_set mz mz (pr T V)) = bytes_one T"
			`(ax_mp tru (!! mAbsCond p @ !! exeqd a @ !! exeqd v @ aneq2d @ La1i
				(bitr (!! lpoTypesAt x y ht hv) (ibii (eori Lid (Lsyl (!! eex y (Lsyl xNone (iand ,refl Lid))) anr)) orl)))))
		(theorem F lpoEntryTypes ((G K class) (hg #"xSet G") (hk #"xSet K")) #"yb_types (ll_entry G K) = lpd_body"
			(let ((type (λ (k) `(xSetP ,(num-set k) ,(num-set 0)))))
				`(ax_mp tru ,(tr `(La1i (lpoTypesSet ,(type 5) hk))
					(tr `(Lsyl smSetC (iand (iand (La1i (lpoTypesOne ,(type 4) hg)) ,refl) ,refl)) (sym '(La1i srxTwo)))))))
		(theorem F lpoEnters ((P G K class) (b j set) (hg #"xSet G") (hk #"xSet K")) #"lpg_block P b lpd_body j -> ll_enters P b (ll_entry G K) j"
			`(iand anl (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym '(La1i (lpoEntryTypes hg hk))) ,refl)) anr)))

		# -- The theorem CONGR for sets TS in place of the NAMES
		(define (use-all names ts congr)
			(let ((d (length names)))
				(inst names ts 'Lid
					(λ (p) `(mpbid (Lsyl ,congr ,(let loop ((i 1)) (if (= i d) (at d i) `(iand ,(at d i) ,(loop (+ i 1)))))) ,p)))))
		(def F local lpoHas ((M V X H class) (dummy w set)) wff #"E. w (lpr_value M V w /\ pr X w e. H)")
		(def F local lpoVarOf ((M X I J G H class) (v set)) wff #"ll_look G I J v -> lpoHas M v X H")
		(def F local lpoVarsOf ((M X I J G H class) (dummy v set)) wff #"A. v lpoVarOf M X I J G H v")
		(def F local lpoVarAt ((M S X I J G H class) (dummy v set)) wff #"lpr_env M S G H -> E. v ll_look G I J v /\ lpoVarsOf M X I J G H")
		(theorem F lpoVarC ((M S X I J G H K L class)) #"G = K /\ H = L -> (lpoVarAt M S X I J G H <-> lpoVarAt M S X I J K L)" (proof (by congr)))
		(theorem F lpoVarOfC ((M X I J G H class) (v w set)) #"v = w -> (lpoVarOf M X I J G H v <-> lpoVarOf M X I J G H w)" (proof (by congr)))
		(theorem F lpoVarAll ((M S X I J class) (a h set)) #"lpg_var M S X I J -> lpoVarAt M S X I J a h" (use-all '(g1 h1) '(a h) 'lpoVarC))
		(theorem F lpoVarOfAll ((M X I J G H class) (v set)) #"lpoVarsOf M X I J G H -> lpoVarOf M X I J G H v" (use-all '(v1) '(v) 'lpoVarOfC))
		(def F local lpoLooks ((G I J class) (dummy v set)) wff #"E. v ll_look G I J v")
		(theorem F lpoVarHas ((M S X I J class) (a h v set)) #"lpg_var M S X I J /\ (lpr_env M S a h /\ ll_look a I J v) -> lpoHas M v X h"
			(with-dummies (v1) `(Lmpd ,(snd 'anr) (Lsyl lpoVarOfAll (Lsyl anr (Lmpd ,(fst 'anr) (Lsyl lpoVarAll anl)))))))
		(theorem F lpoVarLooks ((M S X I J class) (a h set)) #"lpg_var M S X I J /\ lpr_env M S a h -> lpoLooks a I J"
			`(Lsyl anl (Lmpd anr (Lsyl lpoVarAll anl))))

		# -- What the op gives
		(def F local lpoIs ((D X T A class) (dummy z set)) wff #"yb_at D X T A /\ A. z (yb_at D X T z -> z = A)")
		(def F local lpoIsOf ((D X T A class) (z set)) wff #"yb_at D X T z -> z = A")
		(theorem F lpoIsOfC ((D X T A class) (z y set)) #"z = y -> (lpoIsOf D X T A z <-> lpoIsOf D X T A y)" (proof (by congr)))
		(def F local lpoAlone ((D X T A class) (dummy z set)) wff #"A. z lpoIsOf D X T A z")
		(theorem F lpoAloneAll ((D X T A class) (b set)) #"lpoAlone D X T A -> lpoIsOf D X T A b" (use-all '(z1) '(b) 'lpoIsOfC))
		(theorem F lpoIsOne ((D X T A class) (b set)) #"lpoIs D X T A /\ yb_at D X T b -> b = A" (with-dummies (z1) '(imp (Lsyl lpoAloneAll anr))))
		(theorem F lpoIsAt ((D X T A class)) #"lpoIs D X T A -> yb_at D X T A" (with-dummies (z1) 'anl))
		(theorem F lpoIsSole ((D F T class) (x a set) (bound z set) (ht #"xSet T")) #"lpm_fresh D F /\ yb_at D x T a -> lpoIs D x T a"
			`(iand anr (!! iald z (exp ,(snd `(xInjD ht xSetS ht xSetS (Lsyl (lpnFreshOne (xSetP ht xSetS) (xSetP ht xSetS)) (iand ,(fst (up 1)) (iand anr ,(snd (up 1)))))))))))
		# no name is bound twice, so that `decide` may choose each
		(def F local lpoMade ((M V E H class) (dummy v x w u c y q b set)) wff
			(flat #"E. v E. x E. w (V = pr ll_value v /\ (lpr_value M v w /\ (E = lm_var x /\ pr x w e. H))) \/
				E. u E. c (V = pr ll_value u /\ (lpr_value M u c /\ E = lm_const c)) \/
				E. y E. q E. b (V = pr ll_value y /\ (lpr_value M y (lm_clo q b mz H) /\ E = lm_lam q b))"))
		(theorem F lpoValueC ((M N V W X Y class)) #"M = N /\ (V = W /\ X = Y) -> (lpr_value M V X <-> lpr_value N W Y)" (proof (by congr)))
		(theorem F lpoEnvC ((M N S T G H J K class)) #"M = N /\ (S = T /\ (G = H /\ J = K)) -> (lpr_env M S G J <-> lpr_env N T H K)" (proof (by congr)))
		(theorem F lpoVarSameC ((M N S T X Y I J K L class)) #"M = N /\ (S = T /\ (X = Y /\ (I = J /\ K = L))) -> (lpg_var M S X I K <-> lpg_var N T Y J L)" (proof (by congr)))
		(theorem F lpoLookC ((G H I J K L V W class)) #"G = H /\ (I = J /\ (K = L /\ V = W)) -> (ll_look G I K V <-> ll_look H J L W)" (proof (by congr)))
		(theorem F lpoIsC ((D E X Y S T A B class)) #"D = E /\ (X = Y /\ (S = T /\ A = B)) -> (lpoIs D X S A <-> lpoIs E Y T B)" (proof (by congr)))
		(define of-op
			'(:steps (by decide ll_enters lpg_group lpr_only (through lpoVarHas lpoIsOne) (back lpiClo)
				(same lptAtC lptEntersC lpiOnlyC lpoValueC lpoEnvC lpoVarSameC lpoLookC lpoIsC))))
		(theorem F lpoOut ((M P class) (d s e g o a h v set))
			#"((lpg_op M s e g o /\ lpr_env M s a h) /\ lpoIs d g ll_env a) /\ ll_op P d o v -> lpoMade M v e h" of-op)

		# -- That it gives one. First what each op needs
		(theorem F lpoArgsOkC ((D E A B class)) #"D = E /\ A = B -> (yb_argsOk D A <-> yb_argsOk E B)" (proof (by congr)))
		(define op-in
			'(:steps (by decide ll_enters ll_look yb_at yb_argsOk (same lptAtC lptEntersC lpoLookC lpoArgsOkC))))
		(theorem F lpoConstIn ((P class) (d f z v set)) #"f = ll_const v /\ z = pr ll_value v -> ll_op P d f z" op-in)
		(theorem F lpoVarIn ((P class) (d f z g i j a v set))
			#"(f = ll_var g i j /\ z = pr ll_value v) /\ (yb_at d g ll_env a /\ ll_look a i j v) -> ll_op P d f z" op-in)
		(theorem F lpoClosureIn ((P class) (d f z g n b a k set))
			#"(f = ll_closure n b g /\ z = pr ll_value (lm_clo n b mz a)) /\ (yb_at d g ll_env a /\ ll_enters P b (ll_entry mz mz) k) -> ll_op P d f z" op-in)
		(theorem F lpoFalseIn ((P class) (d f z x v set))
			#"(f = ll_isFalse x /\ z = pr (yb_bv u1) u1) /\ (yb_at d x ll_value v /\ v = lm_false) -> ll_op P d f z" op-in)
		(theorem F lpoTrueIn ((P class) (d f z x v set))
			#"(f = ll_isFalse x /\ z = pr (yb_bv u1) mz) /\ (yb_at d x ll_value v /\ ~ v = lm_false) -> ll_op P d f z" op-in)

		# -- The block of a lambda is in the program
		(def F local lpoBlock ((P B class) (dummy k set)) wff #"E. k ll_enters P B (ll_entry mz mz) k")
		(theorem F lpoBlockIn ((P class) (b j set)) #"lpg_block P b lpd_body j -> lpoBlock P b"
			`(!! xPut k xSetS (Lsyl (lpoEnters ,(num-set 0) ,(num-set 0)) (iand (Lsyl anl anl) (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl (opsSym anr))) (Lsyl anr anl))))))
		(def F local lpoLambdaOf ((P M B U class) (dummy n q e s t j set)) wff
			(flat #"pr B U e. M -> lpr_only M B U /\ E. n E. q E. e E. s E. t E. j ((U = lpr_lambda n q e s /\ lpg_takes q n t) /\
				(lpg_block P B lpd_body j /\ lpg_expr P M e (lpr_args t s) mz u1 u2 j))"))
		(theorem F lpoLambdaOfC ((P M A B U V class)) #"A = B /\ U = V -> (lpoLambdaOf P M A U <-> lpoLambdaOf P M B V)" (proof (by congr)))
		(theorem F lpoLambdaAll ((P M class) (b n q e s set)) #"lpg_lambdas P M -> lpoLambdaOf P M b (lpr_lambda n q e s)"
			(use-all '(b1 w1) '(b (n q e . s)) 'lpoLambdaOfC))
		(def F local lpoOnlyOf ((M B U W class)) wff #"pr B W e. M <-> W = U")
		(theorem F lpoOnlyOfC ((M B U V W class)) #"V = W -> (lpoOnlyOf M B U V <-> lpoOnlyOf M B U W)" (proof (by congr)))
		(theorem F lpoOnlyIn ((M class) (b n q e s set)) #"lpr_only M b (lpr_lambda n q e s) -> pr b (lpr_lambda n q e s) e. M"
			`(mpbird ,(use-all '(w1) '((n q e . s)) 'lpoOnlyOfC) ,refl))
		# what M says of the block b, and that an op can be done
		(def F local lpoGood ((P M B N Q E S class) (dummy t j set)) wff
			#"E. t E. j (lpg_takes Q N t /\ (lpg_block P B lpd_body j /\ lpg_expr P M E (lpr_args t S) mz u1 u2 j))")
		(theorem F lpoTakesC ((Q R N M T S class)) #"Q = R /\ (N = M /\ T = S) -> (lpg_takes Q N T <-> lpg_takes R M S)" (proof (by congr)))
		(theorem F lpoExprC ((P M A B S T G H K L E F I J class))
			#"A = B /\ (S = T /\ (G = H /\ (K = L /\ (E = F /\ I = J)))) -> (lpg_expr P M A S G K E I <-> lpg_expr P M B T H L F J)"
			(proof (by congr)))
		(def F local lpoLambdaIs ((P M B U class) (dummy n q e s t j set)) wff
			(flat #"lpr_only M B U /\ E. n E. q E. e E. s E. t E. j ((U = lpr_lambda n q e s /\ lpg_takes q n t) /\
				(lpg_block P B lpd_body j /\ lpg_expr P M e (lpr_args t s) mz u1 u2 j))"))
		(theorem F lpoGoodOf ((P M class) (b n q e s set)) #"lpoLambdaIs P M b (lpr_lambda n q e s) -> lpoGood P M b n q e s"
			(proof (by decide lpr_only lpg_takes lpg_expr (same lpoTakesC lpoExprC))))
		(theorem F lpoGoodAt ((P M class) (b n q e s set)) #"lpg_lambdas P M /\ lpr_only M b (lpr_lambda n q e s) -> lpoGood P M b n q e s"
			'(Lsyl lpoGoodOf (Lmpd (Lsyl lpoOnlyIn anr) (Lsyl lpoLambdaAll anl))))
		(theorem F lpoGoodBlock ((P M N Q E S class) (b set)) #"lpoGood P M b N Q E S -> lpoBlock P b"
			'(!! eex t (!! eex j (Lsyl lpoBlockIn (Lsyl anl anr)))))
		(def F local lpoCanDo ((P D F class) (dummy v set)) wff #"E. v ll_op P D F v")
		(theorem F lpoConstCan ((P class) (d f v set)) #"f = ll_const v -> lpoCanDo P d f"
			`(!! xPut z ,(tset '((3 . 0) . v)) (Lsyl lpoConstIn Lid)))
		(theorem F lpoCanDoC ((P D E F G class)) #"D = E /\ F = G -> (lpoCanDo P D F <-> lpoCanDo P E G)" (proof (by congr)))
		# that the op of the tuple OP can be done, by the lemma IN and with the value V
		(define (named-op op v in)
			`(!! opsUse f (La1i ,(tset op)) (mpbid (Lsyl lpoCanDoC (iand ,refl anr)) (!! xPut z ,(tset v) (Lsyl ,in (iand (iand ,(at 2 1) anr) ,(up 2)))))))
		(theorem F lpoVarCan ((P class) (d g i j a v set)) #"yb_at d g ll_env a /\ ll_look a i j v -> lpoCanDo P d (ll_var g i j)"
			(named-op '(15 1 g i . j) '((3 . 0) . v) 'lpoVarIn))
		(theorem F lpoClosureAt ((P class) (d g n b a k set))
			#"yb_at d g ll_env a /\ ll_enters P b (ll_entry mz mz) k -> lpoCanDo P d (ll_closure n b g)"
			(named-op '(15 2 n b . g) '((3 . 0) 3 (n . b) 0 . a) 'lpoClosureIn))
		(theorem F lpoClosureCan ((P M Q E S class) (d g n b a set))
			#"yb_at d g ll_env a /\ lpoGood P M b n Q E S -> lpoCanDo P d (ll_closure n b g)"
			'(Lmpd (Lsyl lpoGoodBlock anr) (Lcom12 (!! eex k (exp (Lsyl lpoClosureAt (iand (Lsyl anl anr) anl)))))))
		(theorem F lpoCan ((P M class) (d s e g o a h set))
			#"(lpg_lambdas P M /\ (lpg_op M s e g o /\ lpr_env M s a h)) /\ yb_at d g ll_env a -> lpoCanDo P d o"
			(proof (by decide ll_enters ll_look yb_at lpr_value lpg_lambdas lpg_takes lpg_expr lpr_only (through lpoGoodAt lpoGoodBlock lpoVarLooks lpoVarCan lpoClosureCan)
				(back lpoConstCan) (same lpoCanDoC lptAtC lptEntersC lpiOnlyC lpoValueC lpoEnvC lpoVarSameC lpoLookC))))

		# -- The op of a `#let`
		(theorem F lpoBindIn ((P class) (d f z g x a v set))
			#"(f = ll_bind g x /\ z = pr ll_env (lm_pair (ll_args (lm_one v)) a)) /\ (yb_at d g ll_env a /\ yb_at d x ll_value v) -> ll_op P d f z" op-in)
		(theorem F lpoBindCan ((P class) (d g x a v set)) #"yb_at d g ll_env a /\ yb_at d x ll_value v -> lpoCanDo P d (ll_bind g x)"
			(named-op '(15 6 g . x) '((4 . 0) 2 (0 2 v 0 . 0) . a) 'lpoBindIn))

		# -- The op of a group
		(def F local lpoAllEnter ((P R class) (dummy i n b k set)) wff #"A. i A. n A. b (pr i (pr n b) e. R -> E. k ll_enters P b (ll_entry mz mz) k)")
		(theorem F lpoAllEnterC ((P Q R class)) #"Q = R -> (lpoAllEnter P Q <-> lpoAllEnter P R)" (proof (by congr)))
		(theorem F lpoRecIn ((P class) (d f z g a r set))
			#"(f = ll_rec r g /\ z = pr ll_env (lm_pair (ll_group r) a)) /\ (yb_at d g ll_env a /\ lpoAllEnter P r) -> ll_op P d f z"
			(proof (by decide ll_enters yb_at lpoAllEnter (same lpoAllEnterC lptAtC lptEntersC))))
		(def F local lpoGroupAt ((M S R T I N B class) (dummy q e set)) wff
			#"pr I (pr N B) e. R -> E. q E. e lpr_only M B (lpr_lambda N q e (lpr_group R T S))")
		(theorem F lpoGroupC ((M S R T I J N K A B class)) #"I = J /\ (N = K /\ A = B) -> (lpoGroupAt M S R T I N A <-> lpoGroupAt M S R T J K B)" (proof (by congr)))
		(theorem F lpoGroupAll ((M S R T class) (i n b set)) #"lpg_group M S R T -> lpoGroupAt M S R T i n b" (use-all '(i1 n1 b1) '(i n b) 'lpoGroupC))
		(theorem F lpoOnlyBlock ((P M class) (b n q e s set)) #"lpr_only M b (lpr_lambda n q e s) /\ lpg_lambdas P M -> lpoBlock P b"
			'(Lsyl lpoGoodBlock (Lsyl lpoGoodAt (iand anr anl))))
		(theorem F lpoGroupEnters ((P M class) (s r t set)) #"lpg_lambdas P M /\ lpg_group M s r t -> lpoAllEnter P r"
			(let ((same '(Lsyl lpiOnlyC (iand (La1i mEqId) (iand (La1i mEqId) (sylc xPairEq (La1i mEqId) (sylc xPairEq (La1i mEqId) (sylc xPairEq (La1i mEqId) anr))))))))
				(with-dummies (k)
					`(!! iald i (!! iald n (!! iald b (exp (Lmpd (Lmpd anr (Lsyl lpoGroupAll ,(snd (up 1))))
						(Lcom12 (!! eex q (!! eex e (exp (!! opsUse c (La1i ,(tset '((1 r . t) . s)))
							(Lsyl lpoOnlyBlock (iand (mpbird ,same ,(up 2)) ,(fst (fst (at 2 1))))))))))))))))))))
