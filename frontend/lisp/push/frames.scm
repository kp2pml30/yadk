# The code of a call with an operand that needs code of its own: a frame saves the values that wait, and a block goes on
(define-library (frontend lisp push frames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) field mp* typed)
		(only (frontend lisp push operands) know)
		(prefix (only (frontend lisp push operands) F) frontend/lisp/push/operands:)
		(prefix (only (frontend lisp push conses) F) frontend/lisp/push/conses:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/frames"))
		(import-unit F frontend/lisp/push/operands:F)
		(import-unit F frontend/lisp/push/conses:F)
		(define (nat-ty n) `(La1i ,(sxb-isnat n)))
		(define (is x) (know x 'Lid))
		(define (is-set x) `(Lsyl sx_indSet ,(is x)))
		(define (nats-ty h l) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,h) l))

		(def F local lcfInner ((A S G F N class)) class #"lps_code sx_lmExpr A S G F (nat_inc F) (nat_inc N)")
		(def F local lcfFrom ((A N class)) class #"nat_inc (nat_add N (lps_size A))")
		(def F local lcfNames ((L class)) class (str "lps_saved L (" (sxb-lit 3) ")"))
		(def F local lcfRest ((A R L S N class)) class
			(str "lps_code (sx_lmRest (lcfNames L)) R S (" (sxb-lit 1) ") (" (sxb-lit 2) ") (lcsFree L) (lcfFrom A N)"))
		# `know` is for this too
		(def F local lcfKnow ((M A R L S G K F N T B class)) wff
			(str #"((lpcTyped (sx_ldPair A R) S G K F N /\ (sx_isLDatum A /\ sx_isLDatum R)) /\ sx_isList sxt_Nat L) /\ "
				#"(((sx_isLMode M /\ lps_way M A = sx_lyOperands L) /\ lps_simple__p A = sx_False) /\ lps_code M (sx_ldPair A R) S G K F N = sx_lCode T B)"))
		(theorem F lcfFromTy ((A N class)) #"sx_isLDatum A /\ sx_isNat N -> sx_isNat (lcfFrom A N)" `(Lsyl nat_incTy ,(mp* 'nat_addTy 'anr '(Lsyl lps_sizeTy anl))))
		(theorem F lcfNamesTy ((L class)) #"sx_isList sxt_Nat L -> sx_isList sxt_Nat (lcfNames L)" (mp* 'lps_savedTy 'Lid (nat-ty 3)))
		(theorem F lcfFirstTyped ((M A R L S G K F N T B class)) #"lcfKnow M A R L S G K F N T B -> lpcTyped A S G F (nat_inc F) (nat_inc N)"
			(typed (is 'a) (is 'scope) (is 'g) (is 'f) `(Lsyl nat_incTy ,(is 'f)) `(Lsyl nat_incTy ,(is 'n))))
		(theorem F lcfRestTyped ((M A R L S G K F N T B class))
			(str "lcfKnow M A R L S G K F N T B -> lpcTyped R S (" (sxb-lit 1) ") (" (sxb-lit 2) ") (lcsFree L) (lcfFrom A N)")
			(typed (is 'r) (is 'scope) (nat-ty 1) (nat-ty 2) `(Lsyl lcsFreeTy ,(is 'l)) `(Lsyl lcfFromTy (iand ,(is 'a) ,(is 'n)))))
		(def F local lcfCode ((G K F N L T B Y Z class)) wff
			(str #"(Y = sx_lCode (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isLTerm (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))) /\ "
				#"((Z = sx_lCode (sx_arg1 Z) (sx_arg2 Z) /\ (sx_isLTerm (sx_arg1 Z) /\ sx_isList sxt_LBlock (sx_arg2 Z))) /\ "
				#"(T = sx_ltLet F (sx_loFrame N (sx_Cons G (sx_Cons K L))) (sx_arg1 Y) /\ B = sx_Cons (sx_lbRest N L (sx_arg1 Z)) (list_append (sx_arg2 Y) (sx_arg2 Z))))"))
		(theorem F lcfCodeOf ((M A R L S G K F N T B class)) #"lcfKnow M A R L S G K F N T B -> lcfCode G K F N L T B (lcfInner A S G F N) (lcfRest A R L S N)"
			(let* ((tys (λ (lemma) (map (λ (x) (field x `(Lsyl ,lemma Lid))) '(datum scope g k f n))))
					(eq (apply mp* (cons 'lpq_operandThen (append (map is-set '(mode a r l scope g k f n)) (list `(Lsyl sx_isLDatumSized ,(is 'datum)) (is 'way) (is 'simple))))))
					(split `(Lsyl lpvThen ,(tr (sym eq) (is 'code)))))
				`(iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (tys 'lcfFirstTyped))) ,(fst (fst split))))
					(iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy (mp* 'sx_isLMode_lmRest `(Lsyl lcfNamesTy ,(is 'l))) (tys 'lcfRestTyped))) ,(snd (fst split))))
						,(snd split)))))

		# -- The numbers of the blocks: N itself, then those of A, then those of R
		(theorem F lcfNums ((N M O A R X class))
			#"((pNat N /\ (pNat A /\ pNat R)) /\ ((M = ms N /\ O = ms (pAdd N A)) /\ X = pAdd u2 (pAdd A R))) -> ((~ paLT M N /\ ~ paLT (pAdd N X) (pAdd M A)) /\ (~ paLT O N /\ ~ paLT (pAdd N X) (pAdd O R))) /\ ~ paLT O (pAdd M A)"
			(proof (by lia :cert (((((0 -1)) ((0 1) (2 -1))) (((1 -1)) ((2 -1) (1 1)))) ((0 1) (1 -1))))))
		(theorem F lcfSplit ((M A R L S G K F N T B class)) #"lcfKnow M A R L S G K F N T B -> ljSplit (sx_ldPair A R) N A (nat_inc N) R (lcfFrom A N)"
			(let* ((n (is 'n)) (size (λ (x) `(Lsyl natvNat (Lsyl lps_sizeTy ,(is x))))) (size-ty `(Lsyl lps_sizeTy ,(is 'a)))
					(nums `(Lsyl lcfNums (iand (iand (Lsyl natvNat ,n) (iand ,(size 'a) ,(size 'r)))
								(iand (iand (Lsyl sxa_incV ,n) ,(tr `(Lsyl sxa_incV ,(mp* 'nat_addTy n size-ty)) `(Lsyl Tsuceq ,(mp* 'sxa_addV n size-ty))))
									(Lsyl ljPair (iand ,(is 'a) ,(is 'r)))))))
					(a `(iand ,(is 'a) (Lsyl nat_incTy ,n))) (r `(iand ,(is 'r) (Lsyl lcfFromTy (iand ,(is 'a) ,n)))) (d `(iand ,(is 'datum) ,n)))
				`(iand (iand (Lsyl (!! ljSubOf b1) (iand (iand ,a ,d) ,(fst (fst nums)))) (Lsyl (!! ljSubOf b1) (iand (iand ,r ,d) ,(snd (fst nums)))))
					(Lsyl (!! ljApartOf b1) (iand (iand ,a ,r) ,(snd nums))))))

		# -- 1 scope, 1 program
		(theorem F lcfLetC ((X F O J class)) #"F = O -> yb_let X F J = yb_let X O J" (proof (by congr)))
		(theorem F lcfFrameTerm ((G K F N L J class))
			#"((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N)) /\ (sx_isList sxt_Nat L /\ sx_isLTerm J) -> lpd_term (sx_ltLet F (sx_loFrame N (sx_Cons G (sx_Cons K L))) J) = yb_let (natv F) (ll_frame (natv N) (sxd_from1 (sxd_nats (sx_Cons G (sx_Cons K L))))) (lpd_term J)"
			(let ((all (nats-ty (fst (fst 'anl)) (nats-ty (snd (fst 'anl)) (fst 'anr)))))
				(tr (mp* 'lpd_termLet (fst (snd 'anl)) (mp* 'sx_isLOp_loFrame (snd (snd 'anl)) all) (snd 'anr)) '(La1i (ax_mp lpd_opFrame lcfLetC)))))
		(def F local lcfRuns ((A R L S G F N E O Z U V class)) wff
			(str #"lcoWith U A S G F (nat_inc F) (nat_inc N) (sx_arg1 (lcfInner A S G F N)) (sx_arg2 (lcfInner A S G F N)) E Z /\ lcoRestWith V (lcfNames L) R S ("
				(sxb-lit 1) ") (" (sxb-lit 2) #") (lcsFree L) (lcfFrom A N) (sx_arg1 (lcfRest A R L S N)) (sx_arg2 (lcfRest A R L S N)) O Z"))
		(def F local lcfGiven ((M A R L S G K F N T B E O Z U V class)) wff #"lcfKnow M A R L S G K F N T B /\ lcfRuns A R L S G F N E O Z U V")
		(define split '(Lsyl lcfSplit anl))
		(define within `(iand ,(fst (fst 'anr)) ,(fst (snd 'anr))))
		(theorem F lcfWithin ((M A R L S G K F N T B E O Z U V class)) #"lcfGiven M A R L S G K F N T B E O Z U V -> lpc_within (lt_both U V) (sx_ldPair A R) N"
			`(Lsyl (!! ljTwoWithin b1 w1) (iand ,split ,within)))
		(theorem F lcfSpineC ((P M E S G K F L J H I class)) #"G = H /\ K = I -> (lpg_spine P M E S G K F L J <-> lpg_spine P M E S H I F L J)" (proof (by congr)))
		(theorem F lcfBlockC ((N P Q J R class)) #"P = Q -> (pr N (pr P J) e. R <-> pr N (pr Q J) e. R)" (proof (by congr)))
		(define frame-set '(ax_mp sxd_spSet sxd_from1Set))
		# the operand's code is Y, that of the rest is Z
		(def F local lcfTypes ((G K F N L class)) wff #"((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N)) /\ sx_isList sxt_Nat L")
		(theorem F lcfSpineBy ((G K F N L T B Y Z O class) (m p e z l set) (ho #"xSet O"))
			(str #"((lcfTypes G K F N L /\ lcfCode G K F N L T B Y Z) /\ pr (natv N) (pr (lpd_rest L) (lpd_term (sx_arg1 Z))) e. p) /\ "
				#"(lpg_expr p m e z (natv G) (natv F) (natv (nat_inc F)) (lpd_term (sx_arg1 Y)) /\ "
				#"lcoSpine m p (lcfNames L) (" (sxb-lit 1) ") (" (sxb-lit 2) ") (lcsFree L) (sx_arg1 Z) O z) -> lcoSpineOne m p L G K F T (lm_arg e O) z l")
			(let* ((of (λ (x h) (case x ((l) (snd h)) ((g) (fst (fst (fst h)))) ((k) (snd (fst (fst h)))) ((f) (fst (snd (fst h)))) (else (snd (snd (fst h)))))))
					(k (λ (x) (of x (fst (fst (fst (up 2))))))) (code (snd (fst (fst (up 2)))))
					(term (tr `(Lsyl lpaTermC ,(fst (snd (snd code)))) `(Lsyl lcfFrameTerm (iand (iand (iand ,(k 'g) ,(k 'k)) (iand ,(k 'f) ,(k 'n))) (iand ,(k 'l) ,(fst (snd (fst code))))))))
					(first (fst (fst (fst 'anl)))))
				`(exp ,(open `(Lsyl (!! lcsSaves r1) (iand (iand (iand ,(of 'g first) ,(of 'k first)) ,(of 'l first)) anr))
					(list '(r1)
						`(mpbird (Lsyl lcvSpineC ,term)
							(Lsyl (lpbArgFrameAt xSetS ho xSetS sxd_natvSet sxd_natvSet sxd_natvSet xSetS sxd_natvSet sxd_trSet sxd_trSet sxd_natvSet ,frame-set sxd_natvSet xSetS)
								(iand
									(iand
										(iand ,(fst (fst 'anr)) (iand (Lsyl natvNat ,(k 'n)) (mpbid (Lsyl lcfBlockC ,(snd (fst 'anr))) ,(snd (fst (up 2))))))
										(Lsyl sxa_incV ,(k 'f)))
									(iand ,(fst (snd (up 2)))
										(mpbid (La1i (ax_mp (iani ljOne ljTwo) lcfSpineC))
											(Lsyl (lcoSpineAt (xSetP xSetS (xSetN pZeroNat))) (iand ,(snd (snd (up 2))) ,(snd 'anr)))))))))))))
		(theorem F lcfTypesOf ((M A R L S G K F N T B class)) #"lcfKnow M A R L S G K F N T B -> lcfTypes G K F N L"
			`(iand (iand (iand ,(is 'g) ,(is 'k)) (iand ,(is 'f) ,(is 'n))) ,(is 'l)))
		(theorem F lcfRun ((M A R L S G K F N T B class) (bound m p set) (e o z v w set))
			#"lcfGiven M A R L S G K F N T B e o z v w -> lcoStep m p (lt_both v w) L (sx_ldPair A R) S G K F N T B (lm_arg e o) z"
			(let* ((h '(Lsyl anl anl)) (code `(Lsyl lcfCodeOf ,h)) (here '(Lsyl ljHere anr)) (runs '(Lsyl anr anl)) (y (snd (snd (fst code)))) (z (snd (snd (fst (snd code)))))
					(agrees `(Lsyl (!! ljTwoAgrees b1 w1) (iand (iand ,(down split) ,(down within)) ,(fst (fst here)))))
					(block (mp* 'sx_isLBlock_lbRest (know 'n h) (know 'l h) (fst (snd (fst (snd code))))))
					(blocks `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,block ,(mp* 'list_appendTy y z '(La1i sxt_LBlockSized)))) (mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) ,(snd (fst here)))))
					(parts `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,y ,z) ,(fst blocks))))
					(run `(Lmpd (Lsyl ljHereIn (iand (iand ,(fst agrees) ,(fst parts)) ,(snd here))) (Lsyl (!! lcoRunsAt m p) ,(snd (fst runs)))))
					(rest `(Lmpd (Lsyl ljHereIn (iand (iand ,(snd agrees) ,(snd parts)) ,(snd here))) (Lsyl (!! lcoStepsAt m p) ,(snd (snd runs))))))
				`(exp (iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst run) ,(fst rest)))
					(!! iald l1 (Lsyl (lcfSpineBy xSetS) (iand (iand (iand (Lsyl lcfTypesOf ,h) ,code) (sylc xElL (La1i lpd_blockRest) ,(snd blocks))) (iand ,(snd run) ,(snd rest)))))))))

		# -- The case
		(def F local lcfAlls ((A R L S G F N E O class)) wff
			(str #"lcoAll A S G F (nat_inc F) (nat_inc N) (sx_arg1 (lcfInner A S G F N)) (sx_arg2 (lcfInner A S G F N)) E /\ lcoRestAll (lcfNames L) R S ("
				(sxb-lit 1) ") (" (sxb-lit 2) #") (lcsFree L) (lcfFrom A N) (sx_arg1 (lcfRest A R L S N)) (sx_arg2 (lcfRest A R L S N)) O"))
		(theorem F lcfAllOf ((M A R L S G K F N T B class) (e o set) (bound z set))
			#"lcfKnow M A R L S G K F N T B /\ lcfAlls A R L S G F N e o -> lcoRestAll L (sx_ldPair A R) S G K F N T B (lm_arg e o)"
			`(!! iald z
				,(open `(Lsyl lcoAllSet ,(fst 'anr))
					(list '(v1)
						(open `(Lsyl lcoRestAllSet ,(down (snd 'anr)))
							(list '(w1)
								(let ((given `(iand ,(fst (up 2)) (iand ,(at 2 1) anr))))
									`(Lsyl (lcoRestDoesIn (lnBothSet xSetS xSetS))
										(iand (Lsyl lcfWithin ,given) (!! iald m1 (!! iald p1 (Lsyl (!! lcfRun m1 p1) ,given))))))))))))
		(theorem F lcfArg ((M A R L S G K F N T B class))
			#"lcfKnow M A R L S G K F N T B /\ (lpc_good A /\ lpc_good R) -> lpc_rest L (sx_ldPair A R) S G K F N T B"
			(let ((first `(Lsyl lcoExpr (iand (Lsyl lcfFirstTyped anl) (iand ,(fst 'anr) (Lsyl anl (Lsyl anl (Lsyl lcfCodeOf anl)))))))
					(rest `(Lsyl lcoRest (iand (Lsyl lcfRestTyped anl) (iand ,(snd 'anr) (iand (Lsyl lcfNamesTy ,(know 'l 'anl)) (Lsyl anl (Lsyl anl (Lsyl anr (Lsyl lcfCodeOf anl)))))))))
					(h (fst (up 2))) (e (at 2 1)))
				(open `(Lsyl (!! lcoExprOut e1) ,first)
					(list '(e1)
						(open `(Lsyl (!! lcoRestOut o1) ,(down rest))
							(list '(o1)
								`(Lsyl (lcoRestIn ,(tset '(7 e1 . o1)))
									(iand (Lsyl lcvMeans (iand (iand ,(know 'a h) ,(know 'r h)) (iand ,(fst e) ,(fst 'anr))))
										(Lsyl (!! lcfAllOf z1) (iand ,h (iand ,(snd e) ,(snd 'anr))))))))))))))
