# The names of the dialect in the environment of a block
(define-library (frontend lisp lower proof names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) meet clashed)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp lower proof sim) F) frontend/lisp/lower/proof/sim:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/names"))
		(import-unit F frontend/lisp/lower/proof/sim:F)
		(define V 'xSetS)
		(define TV (pS V V))

		# -- Numbers below a number
		(theorem F lzAddS ((A B class) (ha #"xSet A")) #"pNat B -> pAdd A (ms B) = ms (pAdd A B)"
			'(!! opsUse x (La1i ha) @ !! opsUseNat y anl @ !! opsUseSucc d @ !! opsUsePlus y u (anwl anrl) @ !! opsUseSucc v @
				!! opsAddStep x y d u v (anw4l anr) (anw3l anrr) (anw3l anrl) anllr anlr anr))
		(theorem F lzUnderNext ((N class) (x set)) #"paLT x N -> paLT x (ms N)"
			(uses '(d) '(Lsyl Lid Lid)
				'(word_ltI (Lsyl pSuccNat (Lsyl indNatCv (Lsyl anl anr))) (mEqTrd (Lsyl (lzAddS smMsSet) (Lsyl indNatCv (Lsyl anl anr))) (Lsyl Tsuceq (Lsyl anr anr))))))
		(theorem F lzPredNat ((a set)) #"pNat (ms a) -> pNat a"
			`(!! opsUse c (La1i ,V) (!! opsUse b (La1i successorExists) (mpbid (Lsyl bNatCong ,(at 2 1)) (Lsyl indNatCv
				(sylc finitePred anr (sylc (!! natSet n) (mpbird (Lsyl bNatCong (Lsyl Tsuceq ,(at 2 1))) ,(up 2)) (Lsyl mSuccBridge anr))))))))
		(theorem F lzUnderNat ((N class) (x set)) #"pNat N /\ paLT x (ms N) -> pNat x"
			`(Lsyl lzPredNat ,(uses '(d) '(Lsyl Lid anr)
				`(Lmpd (mpbird (Lsyl bNatCong ,(snd 'anr)) (Lsyl pSuccNat ,(fst 'anl))) (Lmpd (Lsyl indNatCv ,(fst 'anr))
					(Lsyl pAddNatL (mpbird (Lsyl (noteqd Teqeq1) ,(snd 'anr)) (Lsyl pPeano1 ,(fst 'anl)))))))))
		(theorem F lzNotOver ((N X class)) #"(pNat N /\ pNat X) /\ paLT X (ms N) -> ~ paLT N X" (proof (by lia :cert ((0 1)))))
		(theorem F lzLastOr ((N X class)) #"(pNat N /\ pNat X) /\ (paLT X (ms N) /\ ~ X = N) -> paLT X N"
			`(casesd (exp anr) (exp (sylc absurd ,(snd (snd 'anl))
				(Lsyl lzEqual (iand (iand ,(snd (fst 'anl)) ,(fst (fst 'anl))) (iand anr (Lsyl lzNotOver (iand ,(fst 'anl) ,(fst (snd 'anl)))))))))))

		(def F lz_free ((N class)) class #"pAdd N (Tb1 u1)")
		(theorem F lzFreeUnder ((N X class)) #"(pNat N /\ pNat X) /\ paLT X N -> paLT (lz_free X) (lz_free N)" (proof (by lia :cert ((0 1)))))
		(theorem F lzLessLeft ((A B N class)) #"A = B -> (paLT A N <-> paLT B N)" (proof (by congr)))
		(theorem F lzFreeNot ((N K class) (x set)) #"((pNat N /\ ~ paLT K (lz_free N)) /\ paLT x N) -> ~ lz_free x = K"
			`(Lsyl inot (exp (sylc absurd ,(snd (fst 'anl))
				(mpbid (Lsyl lzLessLeft anr)
					(Lsyl lzFreeUnder (iand (iand ,(fst (fst 'anl)) (Lsyl lzUnderNat (iand ,(fst (fst 'anl)) (Lsyl lzUnderNext ,(snd 'anl))))) ,(snd 'anl))))))))

		# -- What a block keeps
		(def F lz_keeps ((G E N class) (dummy x v set)) wff #"A. x A. v (paLT x N /\ skv_is G (lz_free x) v -> skv_is E (lz_free x) v)")
		(theorem F pub lz_keepsAll ((G N class)) #"lz_keeps G G N" '(!! ax_gen x (!! ax_gen v anr)))
		(theorem F lzKeepsOf ((G E N class) (bound x v set)) #"lz_keeps G E N -> paLT x N /\ skv_is G (lz_free x) v -> skv_is E (lz_free x) v" (all-of '(x v) 'Lid))
		(theorem F pub lz_keepsSet ((G E N K W class))
			#"(pNat N /\ ~ paLT K (lz_free N)) /\ lz_keeps G E N -> lz_keeps G (yb_set E K W) N"
			`(!! iald x (!! iald v (exp (Lsyl skv_there
				(iand (Lsyl lzFreeNot (iand ,(fst 'anl) ,(fst 'anr))) (Lmpd anr (Lsyl (!! lzKeepsOf x v) ,(snd 'anl)))))))))
		(theorem F lzKeepsC ((G X Y V W class)) #"X = Y /\ V = W -> (skv_is G (lz_free X) V <-> skv_is G (lz_free Y) W)" (proof (by congr)))
		(theorem F lzKeepsAt ((G E N X W class) (hX #"xSet X") (hW #"xSet W")) #"(lz_keeps G E N /\ paLT X N) /\ skv_is G (lz_free X) W -> skv_is E (lz_free X) W"
			(wits '((x1 hX) (v hW))
				(let ((same `(Lsyl lzKeepsC (iand ,(at 2 1) ,(at 2 2)))))
					`(mpbid ,same (Lmpd (iand (mpbird (Lsyl lzLessLeft ,(at 2 1)) ,(snd (fst (up 2)))) (mpbird ,same ,(snd (up 2)))) (Lsyl (!! lzKeepsOf x1 v) ,(fst (fst (up 2)))))))))

		# -- The types
		(def F lz_typed ((S G N class) (dummy x t v set)) wff
			(str "A. x (paLT x N -> E. t E. v (skv_is S x t /\\ skv_is G (lz_free x) (pr t v))) /\\ A. x A. t (pr x t e. S -> paLT x N)"))
		(def F local lzHasType ((S G X class) (dummy t v set)) wff #"E. t E. v (skv_is S X t /\ skv_is G (lz_free X) (pr t v))")
		(theorem F lzHasTypeE ((S G X class) (bound t v set)) #"lzHasType S G X -> E. t E. v (skv_is S X t /\ skv_is G (lz_free X) (pr t v))" 'Lid)
		(theorem F lzHasTypeC ((S G X T V class) (t v set)) #"t = T /\ v = V -> (skv_is S X t /\ skv_is G (lz_free X) (pr t v) <-> skv_is S X T /\ skv_is G (lz_free X) (pr T V))"
			(proof (by congr)))
		(theorem F lzHasTypeI ((S G X T V class) (hT #"xSet T") (hV #"xSet V")) #"skv_is S X T /\ skv_is G (lz_free X) (pr T V) -> lzHasType S G X"
			(put-as 't1 'hT (put-as 'v1 'hV `(mpbird (Lsyl lzHasTypeC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lzHasTypeSame ((S G X Y class)) #"X = Y -> (lzHasType S G X <-> lzHasType S G Y)" (proof (by congr)))
		(theorem F lzTypedE ((S G N class) (bound x t set)) #"lz_typed S G N -> A. x (paLT x N -> lzHasType S G x) /\ A. x A. t (pr x t e. S -> paLT x N)" 'Lid)
		(theorem F lzTypeOf ((S G N class) (bound x t set)) #"lz_typed S G N -> paLT x N -> lzHasType S G x" '(Lsyl (!! eal x) (Lsyl anl (!! lzTypedE x t))))
		(theorem F lzTypedUnder ((S G N class) (bound x t set)) #"lz_typed S G N -> pr x t e. S -> paLT x N" (all-of '(x t) '(Lsyl anr (!! lzTypedE x t))))
		(theorem F lzTypedI ((S G N class) (bound x t set)) #"A. x (paLT x N -> lzHasType S G x) /\ A. x A. t (pr x t e. S -> paLT x N) -> lz_typed S G N" 'Lid)
		(theorem F pub lz_typedKeep ((S G E N class)) #"lz_keeps G E N /\ lz_typed S G N -> lz_typed S E N"
			`(Lsyl (!! lzTypedI x t) (iand
				(!! iald x (exp ,(uses '(t2 v2) `(Lsyl (!! lzHasTypeE t2 v2) (Lmpd anr (Lsyl (!! lzTypeOf x t) ,(snd 'anl))))
					`(Lsyl (lzHasTypeI ,V ,V) (iand ,(fst 'anr) (Lsyl (lzKeepsAt ,V ,(pS V V)) (iand (iand ,(fst (up 2)) ,(at 2 1)) ,(snd 'anr))))))))
				(!! iald x (!! iald t (Lsyl (!! lzTypedUnder x t) anr))))))
		(theorem F pub lz_typedMore ((S G E N T V class) (hT #"xSet T") (hV #"xSet V"))
			#"(pNat N /\ lz_keeps G E N) /\ (lz_typed S G N /\ skv_is E (lz_free N) (pr T V)) -> lz_typed (yb_set S N T) E (ms N)"
			`(Lsyl (!! lzTypedI x t) (iand
				(!! iald x (exp (casesd
					(exp (mpbird (Lsyl lzHasTypeSame anr) (Lsyl (lzHasTypeI hT hV) (iand
						(Lsyl skv_here (iand (Lsyl lzWordSet ,(fst (fst (up 2)))) (La1i hT))) ,(snd (snd (up 2)))))))
					(exp ,(note `(Lsyl lzLastOr (iand (iand ,(fst (fst (up 2))) (Lsyl lzUnderNat (iand ,(fst (fst (up 2))) ,(at 2 1)))) (iand ,(at 2 1) anr)))
						(uses '(t2 v2) `(Lsyl (!! lzHasTypeE t2 v2) (Lmpd anr (Lsyl (!! lzTypeOf x t) ,(fst (snd (up 3))))))
							`(Lsyl (lzHasTypeI ,V ,V) (iand (Lsyl skv_there (iand ,(at 4 2) ,(fst 'anr)))
								(Lsyl (lzKeepsAt ,V ,(pS V V)) (iand (iand ,(snd (fst (up 4))) ,(at 4 3)) ,(snd 'anr)))))))))))
				(!! iald x (!! iald t (exp ,(split '(Lsyl (bi1i skvSetAt) anr)
					`(mpbird (Lsyl lzLessLeft ,(fst 'anr)) (Lsyl ordLtSuccSelf ,(fst (fst (up 2)))))
					`(Lsyl lzUnderNext (Lmpd ,(snd 'anr) (Lsyl (!! lzTypedUnder x t) ,(fst (snd (up 2)))))))))))))

		# -- A name
		(def F lz_nameIs ((Y C H G X T V class) (dummy z set)) wff
			(flat #"(T = yb_bv u1 /\ skv_is G (lz_free X) (pr T V)) \/ E. z (skv_is G (lz_free X) (pr yo_any z) /\
				(T = ll_value /\ lz_rep Y C H z V \/ (T = ll_env /\ lz_env Y C H z V \/ T = ll_cont /\ lz_cont Y C H z V)))"))
		(define (any-name z)
			(str "(skv_is G (lz_free X) (pr yo_any " z ") /\\ (T = ll_value /\\ lz_rep Y C H " z " V \\/ (T = ll_env /\\ lz_env Y C H " z " V \\/ T = ll_cont /\\ lz_cont Y C H " z " V)))"))
		(theorem F lzNameAnyC ((Y C H G X T V class) (z w set)) (str "w = z -> (" (any-name "w") " <-> " (any-name "z") ")") (proof (by congr)))
		(theorem F pub lz_nameAny ((Y C H G X T V class) (z set)) (str (any-name "z") " -> lz_nameIs Y C H G X T V")
			`(orrd ,(put-as 'w V '(mpbird (Lsyl lzNameAnyC anr) anl))))
		(theorem F pub lz_nameOne ((Y C H G X V class)) #"skv_is G (lz_free X) (pr (yb_bv u1) V) -> lz_nameIs Y C H G X (yb_bv u1) V"
			(with-dummies (d1) `(orld (iand ,refl Lid))))
		# a type is no other one
		(define (other a b) `(Lsyl ,(clashed (meet a b 'Lid)) anl))
		(define bit '(0 . 1))
		(define types '((3 . 0) (4 . 0) (5 . 0)))
		(define (by-type t yes) `(eori ,@(map (λ (o) (if (equal? o t) yes (other t o))) (list (car types))) (eori ,@(map (λ (o) (if (equal? o t) yes (other t o))) (cdr types)))))
		(theorem F lz_nameBit ((Y C H G X V class)) #"lz_nameIs Y C H G X (yb_bv u1) V -> skv_is G (lz_free X) (pr (yb_bv u1) V)"
			`(eori anr (!! eex z (Lsyl ,(by-type bit #false) anr))))
		(define (name-of t type rel)
			(list (str "lz_nameIs Y C H G X " type " V -> E. z (skv_is G (lz_free X) (pr yo_any z) /\\ " rel " Y C H z V)")
				`(eori ,(other t bit) (!! eximi z (anim2 ,(by-type t 'anr))))))
		(theorem F lz_nameValue ((Y C H G X V class) (bound z set)) (car (name-of '(3 . 0) "ll_value" "lz_rep")) (cadr (name-of '(3 . 0) "ll_value" "lz_rep")))
		(theorem F lz_nameEnv ((Y C H G X V class) (bound z set)) (car (name-of '(4 . 0) "ll_env" "lz_env")) (cadr (name-of '(4 . 0) "ll_env" "lz_env")))
		(theorem F lz_nameCont ((Y C H G X V class) (bound z set)) (car (name-of '(5 . 0) "ll_cont" "lz_cont")) (cadr (name-of '(5 . 0) "ll_cont" "lz_cont")))
		(theorem F lzNameIsC ((Y C H G X Z T S V W class)) #"X = Z /\ (T = S /\ V = W) -> (lz_nameIs Y C H G X T V <-> lz_nameIs Y C H G Z S W)" (proof (by congr)))
		(def F local lzHasName ((D X class) (dummy v set)) wff #"E. v pr X v e. D")
		(theorem F lzHasNameE ((D X class) (bound v set)) #"lzHasName D X -> E. v pr X v e. D" 'Lid)
		(theorem F lzHasNameI ((D X W class) (hW #"xSet W")) #"pr X W e. D -> lzHasName D X" (put-as 'v1 'hW '(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) anl)))
		(theorem F lzSetC ((D E N U W class) (x w set)) #"w = W -> ((pr x w e. E <-> (x = N /\ w = U \/ ~ x = N /\ pr x w e. D)) <-> (pr x W e. E <-> (x = N /\ W = U \/ ~ x = N /\ pr x W e. D)))"
			(proof (by congr)))
		(theorem F lzSetAt ((D N U W class) (x set) (hW #"xSet W")) #"pr x W e. yb_set D N U <-> (x = N /\ W = U \/ ~ x = N /\ pr x W e. D)"
			'(ax_mp tru (!! opsUse w (La1i hW) (mpbid (Lsyl lzSetC anr) (La1i skvSetAt)))))
		(def F local lzTaken ((D N class) (dummy x set)) wff #"A. x (paLT x N <-> lzHasName D x)")
		(def F local lzEach ((Y C H D G class) (dummy x t v set)) wff #"A. x A. t A. v (pr x (pr t v) e. D -> lz_nameIs Y C H G x t v)")
		(theorem F lzNamedAll ((Y C H D N G class)) #"lz_named Y C H D N G -> lz_single D /\ (lzTaken D N /\ lzEach Y C H D G)" 'Lid)
		(theorem F lzNamedE ((Y C H D N G class)) #"lz_named Y C H D N G -> lzTaken D N /\ lzEach Y C H D G" (snd 'lzNamedAll))
		(theorem F lzNamedOnce ((Y C H D N G class)) #"lz_named Y C H D N G -> lz_single D" (fst 'lzNamedAll))
		(theorem F lzNamedI ((Y C H D N G class)) #"lz_single D /\ (lzTaken D N /\ lzEach Y C H D G) -> lz_named Y C H D N G" 'Lid)
		(theorem F lzTakenOf ((D N class) (bound x set)) #"lzTaken D N -> (paLT x N <-> lzHasName D x)" (all-of '(x) 'Lid))
		(theorem F lzEachOf ((Y C H D G class) (bound x t v set)) #"lzEach Y C H D G -> pr x (pr t v) e. D -> lz_nameIs Y C H G x t v" (all-of '(x t v) 'Lid))
		(theorem F lzHasNameC ((D X Y class)) #"X = Y -> (lzHasName D X <-> lzHasName D Y)" (proof (by congr)))
		(theorem F lzEntryC ((D X Y V W class))#"X = Y /\ V = W -> (pr X V e. D <-> pr Y W e. D)" (proof (by congr)))
		(theorem F lzTakenAt ((D N class) (x set)) #"lzTaken D N -> (paLT x N <-> lzHasName D x)"
			(wits `((x1 ,V)) `(bitrd (Lsyl lzLessLeft (opsSym anr)) (bitrd (Lsyl (!! lzTakenOf x1) anl) (Lsyl lzHasNameC anr)))))
		(theorem F lzEachAt ((Y C H D G class) (x t v set)) #"lzEach Y C H D G /\ pr x (pr t v) e. D -> lz_nameIs Y C H G x t v"
			(wits `((x1 ,V) (t1 ,V) (v1 ,V))
				(let ((tv `(iand ,(at 3 2) ,(at 3 3))))
					`(mpbid (Lsyl lzNameIsC (iand ,(at 3 1) ,tv))
						(Lmpd (mpbird (Lsyl lzEntryC (iand ,(at 3 1) (sylc xPairEq ,@(cdr tv)))) ,(snd (up 3))) (Lsyl (!! lzEachOf x1 t1 v1) ,(fst (up 3))))))))
		(theorem F pub lz_namedAt ((Y C H D N G class) (x t v set)) #"lz_named Y C H D N G /\ pr x (pr t v) e. D -> paLT x N /\ lz_nameIs Y C H G x t v"
			`(iand (mpbird (Lsyl lzTakenAt ,(fst '(Lsyl lzNamedE anl))) (Lsyl (lzHasNameI ,TV) anr)) (Lsyl lzEachAt (iand ,(snd '(Lsyl lzNamedE anl)) anr))))
		(define F ((over-classes '(Y C H D N G)) F (list 'lz_namedAt '(x t v) "lz_named Y C H D N G /\\ pr x (pr t v) e. D -> paLT x N /\\ lz_nameIs Y C H G x t v")))
		(define (typed thm set) `(Lsyl ,thm (Lsyl anr (lz_namedAtAt hX ,set hV))))
		(theorem F pub lz_bitAt ((Y C H D N G X V class) (hX #"xSet X") (hV #"xSet V"))
			#"lz_named Y C H D N G /\ yb_at D X (yb_bv u1) V -> skv_is G (lz_free X) (pr (yb_bv u1) V)" (typed 'lz_nameBit (pS (num 0) (num 1))))
		(define (any-at type rel)
			(str "lz_named Y C H D N G /\\ yb_at D X " type " V -> E. z (skv_is G (lz_free X) (pr yo_any z) /\\ " rel " Y C H z V)"))
		(theorem F pub lz_valueAt ((Y C H D N G X V class) (bound z set) (hX #"xSet X") (hV #"xSet V")) (any-at "ll_value" "lz_rep") (typed '(!! lz_nameValue z) (pS (num 3) (num 0))))
		(theorem F pub lz_envAt ((Y C H D N G X V class) (bound z set) (hX #"xSet X") (hV #"xSet V")) (any-at "ll_env" "lz_env") (typed '(!! lz_nameEnv z) (pS (num 4) (num 0))))
		(theorem F pub lz_contAt ((Y C H D N G X V class) (bound z set) (hX #"xSet X") (hV #"xSet V")) (any-at "ll_cont" "lz_cont") (typed '(!! lz_nameCont z) (pS (num 5) (num 0))))

		(theorem F pub lz_keptAt ((Y C H D N G E X T V W class) (hX #"xSet X") (hT #"xSet T") (hV #"xSet V") (hW #"xSet W"))
			(flat #"(lz_named Y C H D N G /\ lz_keeps G E N) /\ (yb_at D X T V /\ skv_is G (lz_free X) W) -> skv_is E (lz_free X) W")
			`(Lsyl (lzKeepsAt hX hW) (iand (iand ,(snd 'anl) (Lsyl anl (Lsyl (lz_namedAtAt hX hT hV) (iand ,(fst 'anl) ,(fst 'anr))))) ,(snd 'anr))))

		# -- One more
		(theorem F lzTakenMore ((D N W class) (bound x v set) (hW #"xSet W")) #"pNat N /\ lzTaken D N -> lzTaken (yb_set D N W) (ms N)"
			`(!! iald x (ibid
				(exp (casesd
					(exp ,(put-as 'v 'hW `(Lsyl (bi2i skvSetAt) (orld (iand ,(at 2 1) anr)))))
					(exp ,(uses '(v)
						`(Lsyl (!! lzHasNameE v) (mpbid (Lsyl lzTakenAt ,(snd (up 2)))
							(Lsyl lzLastOr (iand (iand ,(fst (up 2)) (Lsyl lzUnderNat (iand ,(fst (up 2)) ,(at 2 1)))) (iand ,(at 2 1) anr)))))
						`(Lsyl (lzHasNameI ,V) (Lsyl (bi2i skvSetAt) (orrd (iand ,(at 2 1) anr))))))))
				(exp ,(uses '(v) '(Lsyl (!! lzHasNameE v) anr)
					(split '(Lsyl (bi1i skvSetAt) anr)
						`(mpbird (Lsyl lzLessLeft ,(fst 'anr)) (Lsyl ordLtSuccSelf ,(fst (up 3))))
						`(Lsyl lzUnderNext (mpbird (Lsyl lzTakenAt ,(snd (up 3))) (Lsyl (lzHasNameI ,V) ,(snd 'anr))))))))))
		(theorem F lzNameKept ((Y C H G E N class) (x t v set) (bound z set))
			#"(lz_keeps G E N /\ paLT x N) /\ lz_nameIs Y C H G x t v -> lz_nameIs Y C H E x t v"
			(let ((keep(λ (set p) `(Lsyl (lzKeepsAt ,V ,set) (iand anl ,p)))))
				`(imp (orimd
					(exp (iand ,(fst 'anr) ,(keep (pS V V) (snd 'anr))))
					(!! eximd z (exp (iand ,(keep (pS (pS (num 2) (num 0)) V) (fst 'anr)) ,(snd 'anr))))))))
		(theorem F lzEachMore ((Y C H D N G E T U class) (bound x t v set) (hT #"xSet T") (hU #"xSet U"))
			#"((lzTaken D N /\ lzEach Y C H D G) /\ lz_keeps G E N) /\ lz_nameIs Y C H E N T U -> lzEach Y C H (yb_set D N (pr T U)) E"
			`(!! iald x (!! iald t (!! iald v (exp ,(split `(Lsyl (bi1i (lzSetAt ,TV)) anr)
				`(mpbird (Lsyl lzNameIsC (iand ,(fst 'anr) (xInjD ,V ,V hT hU ,(snd 'anr)))) ,(snd (up 2)))
				(let ((known (fst (up 2))))
					`(Lsyl (!! lzNameKept z) (iand (iand ,(snd known) (mpbird (Lsyl lzTakenAt ,(fst (fst known))) (Lsyl (lzHasNameI ,TV) ,(snd 'anr))))
						(Lsyl lzEachAt (iand ,(snd (fst known)) ,(snd 'anr))))))))))))
		(theorem F lzSetHere ((D N U class) (x u set)) #"x = N -> (pr x u e. yb_set D N U <-> u = U)"
			`(bitrd (La1i skvSetAt) (ibid
				(exp ,(el2 'anr `(exp ,(snd 'anr)) `(exp (sylc absurd ,(fst 'anr) ,(up 2)))))
				(exp (orld (iand anl anr))))))
		(theorem F lzSetThere ((D N U class) (x u set)) #"~ x = N -> (pr x u e. yb_set D N U <-> pr x u e. D)"
			`(bitrd (La1i skvSetAt) (ibid
				(exp ,(el2 'anr `(exp (sylc absurd ,(up 2) ,(fst 'anr))) `(exp ,(snd 'anr))))
				(exp (orrd (iand anl anr))))))
		(theorem F lzEqRight ((A B class) (u set)) #"A = B -> (u = A <-> u = B)" (proof (by congr)))
		(def F local lzOne ((D X T V class) (dummy u set)) wff #"A. u (pr X u e. D <-> u = pr T V)")
		(theorem F lzOneE ((D X T V class) (bound u set)) #"lzOne D X T V -> (pr X u e. D <-> u = pr T V)" (all-of '(u) 'Lid))
		(theorem F lzOneI ((D X T V class) (bound u set)) #"A. u (pr X u e. D <-> u = pr T V) -> lzOne D X T V" 'Lid)
		(define single-text #"A. x A. w (pr x w e. D -> E. t E. v lzOne D x t v)")
		(theorem F lzSingleE ((D class) (bound x w t v set)) (str "lz_single D -> " single-text) 'Lid)
		(theorem F lzSingleI ((D class) (bound x w t v set)) (str single-text " -> lz_single D") 'Lid)
		(theorem F lzSingleSet ((D N T U class) (bound x w t v u set) (hT #"xSet T") (hU #"xSet U")) #"lz_single D -> lz_single (yb_set D N (pr T U))"
			`(Lsyl (!! lzSingleI x w t v) (!! iald x (!! iald w (exp ,(split '(Lsyl (bi1i skvSetAt) anr)
				(put-as 't 'hT (put-as 'v 'hU
					`(Lsyl (!! lzOneI u) (!! iald u (bitrd (Lsyl lzSetHere ,(fst (at 3 1))) (Lsyl lzEqRight (opsSym ,(cong2 (at 3 2) (at 3 3)))))))))
				(map-ex '(t v) `(Lmpd ,(snd 'anr) (Lsyl (!! eal w) (Lsyl (!! eal x) (Lsyl (!! lzSingleE x w t v) ,(up 2)))))
					`(Lsyl (!! lzOneI u) (!! iald u (bitrd (Lsyl lzSetThere ,(fst (at 2 1))) (Lsyl (!! lzOneE u) anr)))))))))))
		(theorem F lzSingleMore ((D N T U class) (hT #"xSet T") (hU #"xSet U")) #"lz_single D -> lz_single (yb_set D N (pr T U))" (named '(lzSingleSet hT hU)))
		(theorem F pub lz_namedMore ((Y C H D N G E T U class) (hT #"xSet T") (hU #"xSet U"))
			(flat #"((lz_named Y C H D N G /\ pNat N) /\ lz_keeps G E N) /\ lz_nameIs Y C H E N T U ->
				lz_named Y C H (yb_set D N (pr T U)) (ms N) E")
			(let ((named `(Lsyl lzNamedE ,(fst (fst 'anl)))))
				`(Lsyl lzNamedI (iand (Lsyl (lzSingleMore hT hU) (Lsyl lzNamedOnce ,(fst (fst 'anl)))) (iand
					(Lsyl (!! lzTakenMore x v (xSetP hT hU)) (iand ,(snd (fst 'anl)) ,(fst named)))
					(Lsyl (!! lzEachMore x t v hT hU) (iand (iand ,named ,(snd 'anl)) anr)))))))
		))
