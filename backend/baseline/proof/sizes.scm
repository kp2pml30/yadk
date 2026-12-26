# How many blocks a set of those still to start has: `blp_takes` builds it from none, and in any order
(define-library (backend baseline proof sizes)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open)
		(backend object proof tac)
		(only (backend baseline proof items) ind-none ind-one)
		(only (backend baseline proof made) on from sym)
		(prefix (only (backend baseline proof course) F) backend/baseline/proof/course:))
	(export F put)
	(begin
		(define F (unit "backend/baseline/proof/sizes"))
		(import-unit F backend/baseline/proof/course:F)
		(define (str . parts) (flat (apply string-append parts)))
		(define none (num 0))
		# T with the terms SETS for the names NAMES, from the congruence CONG of the row and the row SHOWN with them
		(define (put names sets cong shown)
			(let ((n (length names)))
				(let loop ((names names) (sets sets))
					(if (null? names)
						`(mpbird (Lsyl ,cong ,(foldr (λ (i p) (if p `(iand ,(at n i) ,p) (at n i))) #false (iota 1 1 (+ n 1)))) (Lsyl ,shown ,(up n)))
						`(!! xPut ,(car names) ,(car sets) ,(loop (cdr names) (cdr sets)))))))

		# --The sets with their sizes
		(define (more i y) (str "((pr t q e. " i #" /\ (blp_takes x s t /\ pNat q)) /\ " y " = pr s (pAdd u1 q))"))
		(define (row i y) (str y #" = pr mz mz \/ E. x E. s E. t E. q " (more i y)))
		(def F pub blj_sizeRule ((dummy i y x s t q set)) class (str "relationClass i y (" (row "i" "y") ")"))
		(def F pub blj_size ((D Q class)) wff "sx_ind blj_sizeRule (pr D Q)")
		(def F local blj_sizeRow ((I Y class) (dummy x s t q set)) wff (row "I" "Y"))
		(theorem F blj_sizeRowC ((I J X Y class)) #"I = J /\ X = Y -> (blj_sizeRow I X <-> blj_sizeRow J Y)" (proof (by congr)))
		(theorem F blj_sizeAt ((i y set)) "iterEdge i y blj_sizeRule <-> blj_sizeRow i y"
			(named `(!! relationAt i1 y1 @ exp @ Lsyl blj_sizeRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blj_noneRow ((i y set)) "y = pr mz mz -> blj_sizeRow i y" (named 'orl))
		(theorem F blj_moreRow ((i y set) (bound x s t q set)) (str (more "i" "y") " -> blj_sizeRow i y") (named `(orrd ,(ex '(x s t q) 'Lid))))
		(theorem F pub blj_sizeNone () "blj_size mz mz" `(ax_mp tru ,(ind-none 'blj_sizeAt `(xSetP ,none ,none) 'blj_noneRow)))
		(theorem F blj_sizeMore ((bound x s t q set)) #"blj_size t q /\ (blp_takes x s t /\ pNat q) -> blj_size s (pAdd u1 q)"
			(ind-one 'blj_sizeAt '(xSetP xSetS blm_addSet) 'anl
				'(Lsyl (!! blj_moreRow x s t q) (iand (iand (Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)) (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (Lsyl anr anl)))))
		(theorem F blj_sizeC ((S T Q R class)) #"S = T /\ Q = R -> (blj_size S Q <-> blj_size T R)" (proof (by congr)))
		(define (grown x s t q) (str "blj_size " t " " q #" /\ (blp_takes " x " " s " " t #" /\ pNat " q ")"))
		(theorem F blj_grownC ((X S T Q K L M N class)) (str #"X = K /\ (S = L /\ (T = M /\ Q = N)) -> (" (grown "X" "S" "T" "Q") " <-> " (grown "K" "L" "M" "N") ")") (proof (by congr)))
		(theorem F blj_grownTo ((S Q T R class)) #"S = T /\ Q = R -> (blj_size S (pAdd u1 Q) <-> blj_size T (pAdd u1 R))" (proof (by congr)))
		(theorem F pub blj_sizeStep ((X S T Q class) (hX "xSet X") (hS "xSet S") (hT "xSet T") (hQ "xSet Q")) (str (grown "X" "S" "T" "Q") " -> blj_size S (pAdd u1 Q)")
			(named `(!! opsUse x (La1i hX) (!! opsUse s (La1i hS) (!! opsUse t (La1i hT) (!! opsUse q (La1i hQ)
				(mpbid (Lsyl blj_grownTo (iand ,(at 4 2) ,(at 4 4))) (Lsyl (!! blj_sizeMore x s t q)
					(mpbird (Lsyl blj_grownC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) ,(up 4))))))))))

		# --Members
		(theorem F blj_isIn ((a b set)) "a e. b <-> a es. b" '(ibii (Lsyl (bi1i mMember) sx_elAt) (Lsyl sx_elOf (bi2i mMember))))
		(theorem F blj_insertIs ((a k b i set)) #"zInsert a k b -> (i e. b <-> (i = k \/ i e. a))"
			'(syl6bb (bitr orcomb (oreqi (bicom mSetEq) (bicom blj_isIn))) (syl5bb blj_isIn insertAt)))
		(theorem F blj_noMember ((A class) (Q wff)) "A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F blj_takesAt ((L S T class) (bound x set)) #"blp_takes L S T -> (x e. S <-> (x = L \/ x e. T))" (named '(Lsyl (!! eal x) anr)))
		(theorem F blj_takesNot ((L S T class)) "blp_takes L S T -> ~ L e. T" (named 'anl))
		(theorem F blj_memL ((A B S class)) "A = B -> (A e. S <-> B e. S)" (proof (by congr)))
		(theorem F blj_takesHas ((X S T class) (hX "xSet X")) "blp_takes X S T -> X e. S"
			(named '(!! opsUse z (La1i hX) (mpbid (Lsyl blj_memL anr) (mpbird (Lsyl (!! blj_takesAt z) anl) (orld anr))))))
		(theorem F blj_takesC ((K L S U T V class)) #"K = L /\ (S = U /\ T = V) -> (blp_takes K S T <-> blp_takes L U V)" (proof (by congr)))
		# x and then y are taken from s; with x put back into the rest r, u is what is left without y alone
		(define both #"(blp_takes x s t /\ blp_takes y t r) /\ zInsert r x u")
		(theorem F blj_swapFirst ((y s t r u set) (bound x set)) (str both " -> blp_takes x u r")
			(named `(iand (mtand (Lsyl blj_takesNot ,(on 'anl 'anl)) (mpbird (Lsyl (!! blj_takesAt x) ,(from 1 'anl 'anr)) (orrd anr)))
				(!! iald z (Lsyl blj_insertIs anr)))))
		(theorem F blj_swapNext ((x s t r u set) (bound y set)) (str both " -> blp_takes y s u")
			(named `(iand (mtand (Lsyl (bi2i notor) (iand
					(mtand (Lsyl blj_takesNot ,(on 'anl 'anl)) (mpbid (Lsyl blj_memL anr) (Lsyl (blj_takesHas xSetS) ,(from 1 'anl 'anr))))
					(Lsyl blj_takesNot ,(on 'anl 'anr))))
					(bi1a (Lsyl blj_insertIs anr)))
				(!! iald z (bitr4d (bitrd (Lsyl (!! blj_takesAt z) ,(on 'anl 'anl)) (syl6bb or12 (oreq2d (Lsyl (!! blj_takesAt z) ,(on 'anl 'anr))))) (oreq2d (Lsyl blj_insertIs anr)))))))

		# --What each of them has
		(define (drop x s q t p) (str "(blp_takes " x " " s " " t #" /\ ((blj_size " t " " p #" /\ pNat " p #") /\ " q " = pAdd u1 " p "))"))
		(def F local blj_drops ((S Q class) (dummy x t p set)) wff (str "A. x (x e. S -> E. t E. p " (drop "x" "S" "Q" "t" "p") ")"))
		(define (held s q) (str "(((blj_size " s " " q #" /\ pNat " q #") /\ (" s " = mz -> " q #" = mz)) /\ blj_drops " s " " q ")"))
		(theorem F blj_dropC ((X S Q T P U R class)) (str #"T = U /\ P = R -> (" (drop "X" "S" "Q" "T" "P") " <-> " (drop "X" "S" "Q" "U" "R") ")") (proof (by congr)))
		(theorem F blj_dropPut ((X S Q T P class) (bound t p set) (hT "xSet T") (hP "xSet P")) (str (drop "X" "S" "Q" "T" "P") " -> E. t E. p " (drop "X" "S" "Q" "t" "p"))
			(put '(t p) '(hT hP) 'blj_dropC 'Lid))
		(theorem F blj_dropsAt ((S Q class) (bound x t p set)) (str #"blj_drops S Q /\ x e. S -> E. t E. p " (drop "x" "S" "Q" "t" "p")) (named '(imp (!! eal x))))
		(theorem F blj_oneMoreNat ((Q class)) "pNat Q -> pNat (pAdd u1 Q)" `(sylc pAddNat (La1i ,(bkM-nat 1)) Lid))
		(theorem F blj_oneMoreC ((A B class)) "A = B -> pAdd u1 A = pAdd u1 B" 'Taddeq2)
		(theorem F blj_heldMore ((s t q set) (bound x y r p u set)) (str (held "t" "q") #" /\ blp_takes x s t -> " (held "s" "(pAdd u1 q)"))
			(let ((nat (on 'anl 'anl 'anl 'anr)) (size (on 'anl 'anl 'anl 'anl)))
				(named `(iand (iand (iand (Lsyl (blj_sizeStep xSetS xSetS xSetS xSetS) (iand ,size (iand anr ,nat))) (Lsyl blj_oneMoreNat ,nat))
						(exp (Lsyl xNone (iand anr (Lsyl (blj_takesHas xSetS) ,(from 1 'anr))))))
					(!! ialda y (Lmpd (bi1a (Lsyl (!! blj_takesAt y) anr)) (eord
						(exp (Lsyl (blj_dropPut xSetS xSetS) (iand (mpbird (Lsyl blj_takesC (iand anr (La1i (iani mEqId mEqId)))) ,(from 2 'anr))
							(iand (iand ,(from 2 'anl 'anl 'anl 'anl) ,(from 2 'anl 'anl 'anl 'anr)) (La1i mEqId)))))
						(exp ,(open `(Lsyl (!! blj_dropsAt y r p) (iand ,(from 2 'anl 'anr) anr)) (list '(r p)
							`(!! opsUse u (La1i insertExists)
								(Lsyl (blj_dropPut xSetS blm_addSet) (iand
									(Lsyl (!! blj_swapNext y) (iand (iand ,(from 4 'anr) ,(from 1 'anr 'anl)) anr))
									(iand (iand (Lsyl (blj_sizeStep xSetS xSetS xSetS xSetS) (iand ,(from 1 'anr 'anr 'anl 'anl) (iand (Lsyl (!! blj_swapFirst x) (iand (iand ,(from 4 'anr) ,(from 1 'anr 'anl)) anr)) ,(from 1 'anr 'anr 'anl 'anr))))
											(Lsyl blj_oneMoreNat ,(from 1 'anr 'anr 'anl 'anr)))
										(Lsyl blj_oneMoreC ,(from 1 'anr 'anr 'anr))))))))))))))))
		(theorem F blj_heldNone () (held "mz" "mz")
			(named `(iani (iani (iani blj_sizeNone ,(bkM-nat 0)) Lid) (!! ax_gen x blj_noMember))))
		(def F local blj_held ((Y class) (dummy s q set)) wff (str "E. s E. q (Y = pr s q /\\ " (held "s" "q") ")"))
		(theorem F blj_heldOf ((X Y class)) "X = Y -> (blj_held X <-> blj_held Y)" (proof (by congr)))
		(theorem F blj_heldC ((Y S Q T R class)) (str #"S = T /\ Q = R -> ((Y = pr S Q /\ " (held "S" "Q") #") <-> (Y = pr T R /\ " (held "T" "R") "))") (proof (by congr)))
		(theorem F blj_heldPut ((Y S Q class) (hS "xSet S") (hQ "xSet Q")) (str #"Y = pr S Q /\ " (held "S" "Q") " -> blj_held Y") (named (put '(s q) '(hS hQ) 'blj_heldC 'Lid)))
		(theorem F blj_heldEq ((S Q T R class)) (str #"S = T /\ Q = R -> (" (held "S" "Q") " <-> " (held "T" "R") ")") (proof (by congr)))
		(theorem F blj_heldIn ((S Q class) (hS "xSet S") (hQ "xSet Q")) (str "blj_held (pr S Q) -> " (held "S" "Q"))
			(named (open 'Lid (list '(s q) `(mpbird (Lsyl blj_heldEq (xInjD hS hQ xSetS xSetS ,(on 'anr 'anl))) ,(on 'anr 'anr))))))
		(theorem F blj_heldRow ((i y set) (bound o v x s t q set)) "blj_sizeRow i y -> A. o (o es. i -> o ec. {v | blj_held v}) -> y ec. {v | blj_held v}"
			(named `(exp (Lsyl sx_elAt (Lsyl (ax_mp xSetS (!! sx_abI v w6 blj_heldOf)) ,(open 'anl
				(list '() `(Lsyl (blj_heldPut ,none ,none) (iand anr (La1i blj_heldNone))))
				(list '(x s t q) `(Lsyl (blj_heldPut xSetS blm_addSet) (iand ,(on 'anr 'anr) (Lsyl (!! blj_heldMore x y2 r2 p2 u2) (iand
					(Lsyl (blj_heldIn xSetS xSetS) (Lsyl (!! sx_abE v w6 blj_heldOf) (Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! sxuSub o) ,(from 1 'anr)))))
					,(on 'anr 'anl 'anr 'anl))))))))))))
		(theorem F blj_sizeHeld ((S Q class) (bound i y o v set) (hS "xSet S") (hQ "xSet Q")) (str "blj_size S Q -> " (held "S" "Q"))
			(named '(Lsyl (blj_heldIn hS hQ) (Lsyl (!! sx_abE v w6 blj_heldOf) (!! sx_indInd2 i y o (Lcom12 (Lsyl (!! blj_heldRow o v x5 s5 t5 q5) (bi1i blj_sizeAt))))))))

		(theorem F pub blj_sizeNat ((S Q class) (hS "xSet S") (hQ "xSet Q")) "blj_size S Q -> pNat Q" (named '(Lsyl (Lsyl anr (Lsyl anl anl)) (!! blj_sizeHeld i1 y1 o1 v1 hS hQ))))
		(theorem F pub blj_sizeZero ((Q class) (hQ "xSet Q")) "blj_size mz Q -> Q = mz"
			(named `(Lmpd (La1i mEqId) (Lsyl (Lsyl anr anl) (!! blj_sizeHeld i1 y1 o1 v1 ,none hQ)))))
		# any member may be the next one that is taken
		(theorem F pub blj_sizeTake ((S Q class) (bound x t p set) (hS "xSet S") (hQ "xSet Q")) (str #"blj_size S Q /\ x e. S -> E. t E. p " (drop "x" "S" "Q" "t" "p"))
			(named '(Lsyl (!! blj_dropsAt x t p) (iand (Lsyl (Lsyl anr (!! blj_sizeHeld i1 y1 o1 v1 hS hQ)) anl) anr))))

		# --All numbers below N
		(define (below s n) (str "(A. x (x e. " s #" <-> (pNat x /\ paLT x " n #")) /\ blj_size " s " " n ")"))
		(theorem F blj_ltMore ((X Y class)) #"pNat Y /\ (pNat X /\ paLT X Y) -> pNat X /\ paLT X (ms Y)" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blj_ltC ((A B C class)) "A = B -> (paLT A C <-> paLT B C)" (proof (by congr)))
		(theorem F blj_ltSame((X Y class)) #"pNat Y /\ X = Y -> pNat X /\ paLT X (ms Y)"
			`(iand (mpbird (Lsyl bNatCong anr) anl) (mpbird (Lsyl blj_ltC anr) (Lsyl ordLtSuccSelf anl))))
		(theorem F blj_ltMs ((X Y class)) #"pNat Y /\ (pNat X /\ paLT X (ms Y)) -> X = Y \/ (pNat X /\ paLT X Y)"
			`(Lmpd (sylc ordSuccBound ,(on 'anr 'anl) ,(on 'anr 'anr)) (eord
				(exp (orld (mpbid (sylc pPeano2 ,(on 'anl 'anr 'anl) ,(on 'anl 'anl)) anr)))
				(exp (orrd (iand ,(on 'anl 'anr 'anl) (mpbid (sylc ordSucc ,(on 'anl 'anr 'anl) ,(on 'anl 'anl)) anr)))))))
		(theorem F blj_ltNext ((X Y class)) #"pNat Y -> ((X = Y \/ (pNat X /\ paLT X Y)) <-> (pNat X /\ paLT X (ms Y)))" '(ibid (eord (exp blj_ltSame) (exp blj_ltMore)) (exp blj_ltMs)))
		(theorem F blj_oneMoreIs ((Y class)) "pNat Y -> pAdd u1 Y = ms Y" (proof (by lia)))
		(def F local blj_numbers ((S N class) (dummy x set)) wff #"A. x (x e. S <-> (pNat x /\ paLT x N))")
		(theorem F blj_numbersAt ((S N class) (bound x set)) #"blj_numbers S N -> (x e. S <-> (pNat x /\ paLT x N))" (named '(!! eal x)))
		(theorem F blj_isBelowC ((X Y S N class)) #"X = Y -> ((X e. S <-> (pNat X /\ paLT X N)) <-> (Y e. S <-> (pNat Y /\ paLT Y N)))" (proof (by congr)))
		(theorem F blj_numbersIn ((S N X class) (hX "xSet X")) #"blj_numbers S N -> (X e. S <-> (pNat X /\ paLT X N))"
			(named '(!! opsUse x (La1i hX) (mpbid (Lsyl blj_isBelowC anr) (Lsyl (!! blj_numbersAt x) anl)))))
		(def F local blj_below ((N class) (dummy s set)) wff #"E. s (blj_numbers s N /\ blj_size s N)")
		(theorem F blj_belowC ((M N class)) "M = N -> (blj_below M <-> blj_below N)" (proof (by congr)))
		(theorem F blj_belowPutC ((S T N class)) #"S = T -> ((blj_numbers S N /\ blj_size S N) <-> (blj_numbers T N /\ blj_size T N))" (proof (by congr)))
		(theorem F blj_belowPut ((S N class) (hS "xSet S")) #"blj_numbers S N /\ blj_size S N -> blj_below N" (named '(!! xPut s hS (mpbird (Lsyl blj_belowPutC anr) anl))))
		(theorem F blj_numbersNone () "blj_numbers mz mz" (named '(!! ax_gen x (ibii blj_noMember (imp (Lsyl absurd ordZeroLeast))))))
		(theorem F blj_belowNone () "blj_below mz" `(ax_mp (iani blj_numbersNone blj_sizeNone) (blj_belowPut ,none)))
		(theorem F blj_belowMore ((bound y s u set)) "pNat y -> blj_below y -> blj_below (ms y)"
			(let ((nat (from 2 'anl)) (numbers (from 1 'anr 'anl)))
				(named `(exp ,(open 'anr (list '(s) `(!! opsUse u (La1i insertExists) (Lsyl (blj_belowPut xSetS) (iand
					(!! iald x (bitrd (Lsyl blj_insertIs anr) (bitrd (oreq2d (Lsyl (!! blj_numbersAt x) ,numbers)) (Lsyl blj_ltNext ,nat))))
					(mpbid (Lsyl blj_sizeC (iand ,same (Lsyl blj_oneMoreIs ,nat))) (Lsyl (blj_sizeStep xSetS xSetS xSetS xSetS) (iand ,(from 1 'anr 'anr)
						(iand (iand (mtand (Lsyl ordIrrefl ,nat) (Lsyl anr (bi1a (Lsyl (blj_numbersIn xSetS) ,numbers)))) (!! iald z (Lsyl blj_insertIs anr))) ,nat)))))))))))))
		(theorem F blj_belowIs ((N class)) "pNat N -> blj_below N" (named '(!! interpInd y z blj_belowC blj_belowC blj_belowC blj_belowC blj_belowNone (!! blj_belowMore z s u))))
		(theorem F pub blj_sizeBelow ((N class) (bound s x set)) (str "pNat N -> E. s " (below "s" "N")) (named 'blj_belowIs))
	))
