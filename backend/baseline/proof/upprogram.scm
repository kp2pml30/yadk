# Blocks with the numbers below N that all fit are the elements of a list that the lowering of the objects takes
(define-library (backend baseline proof upprogram)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof dectac) lst-cons)
		(only (backend baseline proof made) from same sym with)
		(prefix (only (backend object proof heads) F) backend/object/proof/heads:)
		(prefix (only (backend baseline proof upfitted) F) backend/baseline/proof/upfitted:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/upprogram"))
		(import-unit F backend/object/proof/heads:F)
		(import-unit F backend/baseline/proof/upfitted:F)
		(define str string-append)
		(define V 'xSetS)
		(define z (num 0))
		(define top (- (expt 2 64) 1))
		(define (opened names first body) (with (car names) first (foldr (λ (x b) (with x 'anr b)) body (cdr names))))
		(define block-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_oBlock_set)))
		(define cons-set `(ax_mp ws_setSet (ax_mp ,block-set sx_Cons_set)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((obq_fitsAllNil () ((sx_isList (sxt_OBlock) (sx_Nil))) (ol_fits_all (sx_Nil))) (obq_bothTrue () () (bool_and (sx_True) (sx_True)))))))

		# --The numbers
		(theorem F blp_progNatC ((A B class)) "A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F blp_progLtC ((A B N class)) "A = B -> (paLT A N <-> paLT B N)" (proof (by congr)))
		(theorem F blp_progPlusNone ((M I class)) #"pNat M /\ I = mz -> M = pAdd M I" (proof (by lia :cert ((0 -1)))))
		(theorem F blp_progNonePlus ((I class)) "pNat I -> pAdd mz I = I" (proof (by lia)))
		(theorem F blp_progPlusMore ((M I J class)) #"(pNat M /\ pNat J) /\ I = ms J -> pAdd (ms M) J = pAdd M I" (proof (by lia :cert ((0 -1)))))
		(theorem F blp_progLess ((M K N class)) #"(pNat M /\ pNat K) /\ pAdd M (ms K) = N -> paLT M N" (proof (by lia :cert ((0 1)))))
		(theorem F blp_progNotLess ((M I N class)) #"(pNat M /\ pNat I) /\ pAdd M mz = N -> ~ paLT (pAdd M I) N" (proof (by lia :cert ((0 -1)))))
		(theorem F blp_progMoved ((M K N class)) #"(pNat M /\ pNat K) /\ pAdd M (ms K) = N -> pAdd (ms M) K = N" (proof (by lia :cert ((0 1)))))
		(def F local blp_zeroOr ((I class) (dummy j set)) wff #"I = mz \/ E. j (pNat j /\ I = ms j)")
		(theorem F blp_zeroOrC ((I J class)) "I = J -> (blp_zeroOr I <-> blp_zeroOr J)" (proof (by congr)))
		(theorem F blp_zeroOrNext ((y set) (bound j set)) "pNat y -> E. j (pNat j /\\ ms y = ms j)" `(!! xPut j ,V (iand (mpbird (Lsyl blp_progNatC anr) anl) (Lsyl Tsuceq ,(sym 'anr)))))
		(theorem F blp_zeroOrAll ((I class)) "pNat I -> blp_zeroOr I"
			(named '(!! interpInd x1 y1 blp_zeroOrC blp_zeroOrC blp_zeroOrC blp_zeroOrC (ax_mp mEqId orl) (Lsyl ax_1 (Lsyl orr blp_zeroOrNext)))))

		# --The blocks X are those below N
		(define (one-block i x y) (str "(pr " i " " x #" e. X /\ pr " i " " y " e. X -> " x " = " y ")"))
		(def F blp_programCounts ((X N class) (dummy i x y set)) wff
			(str #"(A. i A. x (pr i x e. X -> pNat i /\ paLT i N) /\ A. i (paLT i N -> E. x pr i x e. X)) /\ A. i A. x A. y " (one-block "i" "x" "y")))
		(theorem F blp_countsBelowC ((X N I J Y Z class)) #"J = I /\ Y = Z -> ((pr J Y e. X -> pNat J /\ paLT J N) <-> (pr I Z e. X -> pNat I /\ paLT I N))" (proof (by congr)))
		(theorem F blp_countsBelow ((X N I class) (x set) (hI "xSet I")) #"blp_programCounts X N /\ pr I x e. X -> pNat I /\ paLT I N"
			(named `(!! opsUse i1 (La1i hI) (!! opsUse y1 (La1i ,V) (Lmpd ,(from 2 'anr) (mpbid (Lsyl blp_countsBelowC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal y1) (Lsyl (!! eal i1) ,(from 2 'anl 'anl 'anl)))))))))
		(theorem F blp_countsHasC ((X N class) (i j set) (bound x set)) "j = i -> ((paLT j N -> E. x pr j x e. X) <-> (paLT i N -> E. x pr i x e. X))" (proof (by congr)))
		(theorem F blp_countsHas ((X N class) (i set) (bound x set)) #"blp_programCounts X N /\ paLT i N -> E. x pr i x e. X"
			(named `(!! opsUse i1 (La1i ,V) (Lmpd ,(from 1 'anr) (mpbid (Lsyl (!! blp_countsHasC x) anr) (Lsyl (!! eal i1) ,(from 1 'anl 'anl 'anr)))))))
		(theorem F blp_countsOneC ((X I Y Z A B C class)) (str #"A = I /\ (B = Y /\ C = Z) -> (" (one-block "A" "B" "C") " <-> " (one-block "I" "Y" "Z") ")") (proof (by congr)))
		(theorem F blp_countsOne ((X N I Y Z class) (hI "xSet I") (hY "xSet Y") (hZ "xSet Z")) #"blp_programCounts X N /\ (pr I Y e. X /\ pr I Z e. X) -> Y = Z"
			(named `(!! opsUse i1 (La1i hI) (!! opsUse y1 (La1i hY) (!! opsUse w1 (La1i hZ) (Lmpd ,(from 3 'anr) (mpbid (Lsyl blp_countsOneC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (!! eal w1) (Lsyl (!! eal y1) (Lsyl (!! eal i1) ,(from 3 'anl 'anr)))))))))))
		(define fine #"(sx_isList sxt_OTy k /\ blp_fitTerm t)")
		(theorem F blp_progFineC ((y k t K T class)) #"k = K /\ t = T -> (y = pr k t /\ (sx_isList sxt_OTy k /\ blp_fitTerm t) <-> y = pr K T /\ (sx_isList sxt_OTy K /\ blp_fitTerm T))" (proof (by congr)))
		(theorem F blp_progBlock ((X class) (m y set) (bound k t set)) (str #"blp_fitBlocks X /\ pr m y e. X -> E. k E. t (y = pr k t /\ " fine ")")
			(named `(!! opsUse z1 (La1i (xSetP ,V ,V)) ,(opened '(b1 k1 t1) `(Lsyl (!! blp_fitBlock z1 b1 k1 t1) (iand ,(from 0 'anl 'anl) (sylc xElL ,(sym 'anr) ,(from 0 'anl 'anr))))
				`(!! xPut k ,V (!! xPut t ,V (mpbird (Lsyl blp_progFineC (iand ,(at 2 1) ,(at 2 2)))
					(iand ,(snd `(xInjD ,V ,V ,V (xSetP ,V ,V) ,(tr (sym (from 5 'anr)) (from 2 'anr 'anl)))) ,(from 2 'anr 'anr)))))))))

		# --The elements of a list, as pairs of their parts
		(define pair #"pr (sx_arg1 h) (sx_arg2 h)")
		(def F local blp_elem ((B I X class) (dummy h set)) wff (str #"E. h (pr I h e. sxd_elems B /\ X = " pair ")"))
		(theorem F blp_elemC ((B D I J X Y class)) #"B = D /\ (I = J /\ X = Y) -> (blp_elem B I X <-> blp_elem D J Y)" (proof (by congr)))
		(theorem F blp_elemOpen ((B I X class) (bound h set)) (str #"blp_elem B I X -> E. h (pr I h e. sxd_elems B /\ X = " pair ")") 'Lid)
		(theorem F blp_elemPut ((B I X class) (bound h set)) (str #"pr I h e. sxd_elems B /\ X = " pair " -> blp_elem B I X") (named '(!! iex h)))
		(theorem F blp_elemNil ((I X class) (Q wff)) "blp_elem sx_Nil I X -> Q" (named '(!! eex h (Lsyl xNone (iand (La1i sxd_elemsNil) anl)))))
		(theorem F blp_elemsCons ((H L class)) "sx_isOBlock H -> sx_isList sxt_OBlock L -> sxd_elems (sx_Cons H L) = sxd_cons H (sxd_elems L)"
			(lst-cons 'sxd_idEAt '(Lsyl sx_indSet anl) 'sxd_idEs '(Lsyl sx_isOBlock_el anl)))
		(theorem F blp_pairOf ((H K T class)) "H = sx_oBlock K T -> pr (sx_arg1 H) (sx_arg2 H) = pr K T"
			`(sylc xPairEq ,(tr 'sxx_arg1Eq '(La1i sx_arg1Node)) ,(tr 'sxx_arg2Eq '(La1i sx_arg2Node))))
		(def F local blp_later ((L I X class) (dummy j set)) wff #"E. j (I = ms j /\ blp_elem L j X)")
		(theorem F blp_laterOpen ((L I X class) (bound j set)) #"blp_later L I X -> E. j (I = ms j /\ blp_elem L j X)" 'Lid)
		(theorem F blp_laterPut ((L I X class) (bound j set)) #"I = ms j /\ blp_elem L j X -> blp_later L I X" (named '(!! iex j)))
		(define typed #"((sx_isList sxt_OTy k /\ sx_isOTerm t) /\ sx_isList sxt_OBlock l)")
		(define longer "(sx_Cons (sx_oBlock k t) l)")
		(define (block p) `(sylc sx_isOBlock_oBlock ,(fst (fst p)) ,(snd (fst p))))
		(define (elems p) `(Lsyl obl_elR (sylc blp_elemsCons ,(block p) ,(snd p))))
		(theorem F blp_elemHead ((k t l i x set)) (str typed #" /\ (i = mz /\ x = pr k t) -> blp_elem " longer " i x")
			(named `(!! opsUse h (La1i ,block-set) (Lsyl (!! blp_elemPut h) (iand (mpbird ,(elems (from 1 'anl)) (mpbird (Lsyl (obl_consZeroC ,V) ,(from 1 'anr 'anl)) anr)) ,(tr (from 1 'anr 'anr) (sym '(Lsyl blp_pairOf anr))))))))
		(theorem F blp_elemHere ((k t l set)) (str typed " -> blp_elem " longer " mz (pr k t)")
			(named `(!! opsUse i1 (La1i ,z) (!! opsUse x1 (La1i (xSetP ,V ,V)) (mpbid (Lsyl blp_elemC (iand ,same (iand ,(at 2 1) ,(at 2 2)))) (Lsyl blp_elemHead (iand ,(from 2) (iand ,(at 2 1) ,(at 2 2)))))))))
		(theorem F blp_elemNext ((k t l i j x set)) (str typed #" /\ (i = ms j /\ blp_elem l j x) -> blp_elem " longer " i x")
			(named (with 'h '(Lsyl (!! blp_elemOpen h) (Lsyl anr anr)) `(Lsyl (!! blp_elemPut h) (iand (mpbird ,(elems (from 1 'anl)) (mpbird (Lsyl (obl_consUpC ,V) ,(from 1 'anr 'anl)) (Lsyl anl anr))) (Lsyl anr anr))))))
		(theorem F blp_elemCases ((k t l i x set)) (str typed #" /\ blp_elem " longer #" i x -> (i = mz /\ x = pr k t) \/ blp_later l i x")
			(named (with 'h '(Lsyl (!! blp_elemOpen h) anr) `(Lmpd (Lsyl (bi1i (!! sxd_consAt j)) (mpbid ,(elems (from 1 'anl)) (Lsyl anl anr))) (eord
				(exp (orld (iand (Lsyl anl anr) ,(tr (from 1 'anr 'anr) '(Lsyl blp_pairOf (Lsyl anr anr))))))
				(exp ,(with 'j 'anr `(orrd (Lsyl (!! blp_laterPut j) (iand (Lsyl anl anr) (Lsyl (!! blp_elemPut h) (iand (Lsyl anr anr) ,(from 2 'anr 'anr)))))))))))))

		# --B is a list of the N blocks from M on
		(define part-row (λ (i x) (str "(blp_elem B " i " " x " <-> pNat " i #" /\ pr (pAdd M " i ") " x " e. X)")))
		(def F local blp_part ((X M N B class) (dummy i x set)) wff
			(str #"((sx_isList sxt_OBlock B /\ ol_fits_all B = sx_True) /\ natv (list_len B) = N) /\ A. i A. x " (part-row "i" "x")))
		(theorem F blp_partOk ((X M N B class)) #"blp_part X M N B -> (sx_isList sxt_OBlock B /\ ol_fits_all B = sx_True) /\ natv (list_len B) = N" (named 'anl))
		(theorem F blp_partC ((X M N B D class)) "B = D -> (blp_part X M N B <-> blp_part X M N D)" (proof (by congr)))
		(theorem F blp_partRowC ((X M B I J Y Z class)) (str #"I = J /\ Y = Z -> (" (part-row "I" "Y") " <-> " (part-row "J" "Z") ")") (proof (by congr)))
		(theorem F blp_partRow ((X M N B I Y class) (hI "xSet I") (hY "xSet Y")) (str "blp_part X M N B -> " (part-row "I" "Y"))
			(named `(!! opsUse i1 (La1i hI) (!! opsUse x1 (La1i hY) (mpbid (Lsyl blp_partRowC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal x1) (Lsyl (!! eal i1) ,(from 2 'anr))))))))
		(define more-given (str #"((pNat m /\ blp_programCounts X N) /\ " fine #") /\ (pr m (pr k t) e. X /\ blp_part X (ms m) n l)"))
		(theorem F blp_partCons ((X N class) (m n k t l set)) (str more-given " -> blp_part X m (ms n) " longer)
			(let* ((nat-m (λ (d) (from d 'anl 'anl 'anl))) (counts (λ (d) (from d 'anl 'anl 'anr))) (here (λ (d) (from d 'anr 'anl))) (rest (λ (d) (from d 'anr 'anr))) (ok `(Lsyl blp_partOk ,(rest 0)))
					(typ (λ (d) `(iand (iand ,(from d 'anl 'anr 'anl) ,(from d 'anl 'anr 'anr 'anl)) ,(fst (fst `(Lsyl blp_partOk ,(rest d)))))))
					(list-ty `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,(block (typ 0))) ,(snd (typ 0))))
					(below `(mpbid (Lsyl (blp_partRow ,V ,V) ,(rest 3)) (Lsyl anr anr)))
					(none (λ (d) `(Lsyl blp_progPlusNone (iand ,(nat-m d) ,(from 0 'anr)))))
					(more (λ (d j is) `(Lsyl blp_progPlusMore (iand (iand ,(nat-m d) ,j) ,is)))))
				(named `(iand (iand (iand ,list-ty
							(mEqTrd (Lsyl obq_fitsAllBlock ,list-ty) (mEqTrd (Lsyl ws_ifT ,(from 0 'anl 'anr 'anr 'anr)) ,(snd (fst ok)))))
						(mEqTrd (Lsyl obl_lenOCons (iand ,(block (typ 0)) ,(snd (typ 0)))) (Lsyl Tsuceq ,(snd ok))))
					(!! iald i (!! iald x (ibid
						(exp (Lmpd (Lsyl blp_elemCases (iand ,(typ 1) anr)) (eord
							(exp (iand (mpbird (Lsyl blp_progNatC (Lsyl anl anr)) (La1i pZeroNat))
								(sylc xElL (sylc xPairEq (Lsyl blp_progPlusNone (iand ,(nat-m 2) (Lsyl anl anr))) ,(sym '(Lsyl anr anr))) ,(here 2))))
							(exp ,(with 'j1 '(Lsyl (!! blp_laterOpen j1) anr)
								`(iand (mpbird (Lsyl blp_progNatC (Lsyl anl anr)) (Lsyl pSuccNat ,(fst below))) (sylc xElL (Lsyl xEq1 ,(more 3 (fst below) '(Lsyl anl anr))) ,(snd below))))))))
						(exp (Lmpd (Lsyl blp_zeroOrAll (Lsyl anl anr)) (eord
							(exp (Lsyl blp_elemHead (iand ,(typ 2) (iand anr (Lsyl (blp_countsOne ,V ,V (xSetP ,V ,V)) (iand ,(counts 2) (iand (sylc xElL (Lsyl xEq1 ,(sym (none 2))) ,(from 1 'anr 'anr)) ,(here 2))))))))
							(exp ,(with 'j1 'anr `(Lsyl blp_elemNext (iand ,(typ 3) (iand (Lsyl anr anr) (mpbird (Lsyl (blp_partRow ,V ,V) ,(rest 3))
								(iand (Lsyl anl anr) (sylc xElL (Lsyl xEq1 ,(sym (more 3 '(Lsyl anl anr) '(Lsyl anr anr)))) ,(from 2 'anr 'anr)))))))))))))))))))

		# --There is one for each number of blocks at the end, by induction
		(define parts-row (λ (m) (str "(pNat " m #" /\ pAdd " m " K = N -> E. b blp_part X " m " K b)")))
		(def F local blp_stretch ((X N K class) (dummy m b set)) wff (str "A. m " (parts-row "m")))
		(theorem F blp_stretchC ((X N K L class)) "K = L -> (blp_stretch X N K <-> blp_stretch X N L)" (proof (by congr)))
		(theorem F blp_stretchRowC ((X N K M L class) (bound b set)) (str "M = L -> (" (parts-row "M") " <-> " (parts-row "L") ")") (proof (by congr)))
		(theorem F blp_stretchAt ((X N K M class) (bound b set) (hM "xSet M")) #"blp_stretch X N K /\ (pNat M /\ pAdd M K = N) -> E. b blp_part X M K b"
			(named `(!! opsUse m1 (La1i hM) (Lmpd ,(from 1 'anr) (mpbid (Lsyl (!! blp_stretchRowC b) anr) (Lsyl (!! eal m1) ,(from 1 'anl)))))))
		(theorem F blp_stretchNone ((X N class)) "blp_programCounts X N -> blp_stretch X N mz"
			(named `(!! ialda m (!! xPut b sx_Nil_set (mpbird (Lsyl blp_partC anr) (iand (iand (iand (La1i sx_isList_Nil) (La1i (ax_mp sx_isList_Nil obq_fitsAllNil))) (La1i obl_lenNil))
				(!! iald i (!! iald x (ibid (exp (Lsyl blp_elemNil anr))
					(exp (sylc absurd (Lsyl blp_progNotLess (iand (iand ,(from 2 'anr 'anl) (Lsyl anl anr)) ,(from 2 'anr 'anr))) (Lsyl anr (Lsyl (blp_countsBelow blm_addSet) (iand ,(from 2 'anl) (Lsyl anr anr)))))))))))))))
		(theorem F blp_stretchMore ((X N class) (n set)) #"(blp_programCounts X N /\ blp_fitBlocks X) /\ pNat n -> blp_stretch X N n -> blp_stretch X N (ms n)"
			(let* ((given (λ (d . path) (apply from (append (list d 'anl 'anl 'anl) path)))) (nats (λ (d) `(iand ,(from d 'anr 'anl) ,(from d 'anl 'anl 'anr)))) (sum (λ (d) (from d 'anr 'anr))))
				(named `(exp (!! ialda m
					,(with 'x1 `(Lsyl (!! blp_countsHas x1) (iand ,(given 0 'anl) (Lsyl blp_progLess (iand ,(nats 0) ,(sum 0)))))
						(opened '(k1 t1) `(Lsyl (!! blp_progBlock k1 t1) (iand ,(given 1 'anr) anr))
							(with 'b1 `(Lsyl (!! blp_stretchAt b1 (obl_msSetC ,V)) (iand ,(from 3 'anl 'anr) (iand (Lsyl pSuccNat ,(from 3 'anr 'anl)) (Lsyl blp_progMoved (iand ,(nats 3) ,(sum 3))))))
								`(!! xPut b ,cons-set (mpbird (Lsyl blp_partC anr) (Lsyl blp_partCons (iand (iand (iand ,(from 5 'anr 'anl) ,(given 5 'anl)) ,(from 2 'anr 'anr))
									(iand (sylc xElL (Lsyl xEq2 ,(from 2 'anr 'anl)) ,(from 4 'anr)) ,(from 1 'anr))))))))))))))
		(theorem F blp_stretchAll ((X N class)) #"blp_programCounts X N /\ blp_fitBlocks X -> pNat N -> blp_stretch X N N"
			(named '(!! interpIndD x1 y1 blp_stretchC blp_stretchC blp_stretchC blp_stretchC (Lsyl blp_stretchNone anl) blp_stretchMore)))

		# --That of all blocks is a program
		(theorem F blp_partStarts ((X N class) (t b set)) #"(blp_part X mz N b /\ blp_programCounts X N) /\ (pr mz (pr sx_Nil t) e. X /\ (pNat N /\ paLT (ms N) word_mod64)) -> ol_starts b = sx_True"
			(let* ((part (λ (d) (from d 'anl 'anl))) (row (λ (d x-set) `(Lsyl (blp_partRow ,z ,x-set) ,(part d)))) (start-set `(xSetP sx_Nil_set ,V))
					(kind '(Lsyl anl anr)) (is '(Lsyl anr anr))
					(typ `(iand (iand (Lsyl sx_isList__OTyInst ,(pth kind 'anl 'anl)) ,(pth kind 'anl 'anr)) ,(snd kind)))
					(list-ty `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,(block typ)) ,(snd typ)))
					(none '(La1i (ax_mp pZeroNat blp_progNonePlus)))
					(first `(sylc xElL (Lsyl xEq1 ,none) ,(snd `(mpbid ,(row 4 `(xSetP ,V ,V)) (mpbird (Lsyl blp_elemC (iand ,is (iand ,same ,same))) (Lsyl blp_elemHere ,typ))))))
					(nil (fst `(xInjD ,V ,V sx_Nil_set ,V (Lsyl (blp_countsOne ,z (xSetP ,V ,V) ,start-set) (iand ,(from 4 'anl 'anr) (iand ,first ,(from 4 'anr 'anl)))))))
					(len (tr `(Lsyl sxa_incV (Lsyl obl_lenOTy ,(snd typ))) (sym `(Lsyl obl_lenOCons (iand ,(block typ) ,(snd typ)))) `(Lsyl natvEq (Lsyl list_lenEq ,(sym is))) (snd `(Lsyl blp_partOk ,(part 4)))))
					(few `(mpbird (sylc sxa_ltV (Lsyl nat_incTy (Lsyl obl_lenOTy ,(snd typ))) (La1i ,(sxb-isnat top)))
						(mpbird (Lsyl ordLtCongR ,(sxb-natv top)) (mpbird (Lsyl blp_progLtC ,len)
							(sylc obl_layLess (iand (La1i ,(bkM-nat top)) ,(from 4 'anr 'anr 'anl)) (iand ,(from 4 'anr 'anr 'anr) (La1i (ax_mp ,(bkM-suc top) Teqcom)))))))))
				(named `(Lmpd (Lsyl obl_headAll ,(fst (fst `(Lsyl blp_partOk ,(part 0))))) (eord
					(exp (Lsyl blp_elemNil (mpbid (Lsyl blp_elemC (iand anr (iand ,same ,same))) (mpbird ,(row 1 start-set) (iand (La1i pZeroNat) (sylc xElL (Lsyl xEq1 ,(sym none)) ,(from 1 'anr 'anl)))))))
					(exp ,(opened '(s1 t1 l1) 'anr
						`(mEqTrd (Lsyl ol_startsEq ,is) (mEqTrd (Lsyl obq_startsBlock ,list-ty) (mEqTrd (Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq ,nil) (La1i sx_headNode))) ,few))))))))))
		(theorem F blp_partProgram ((b set) (bound p set)) #"sx_isList sxt_OBlock b /\ (ol_starts b = sx_True /\ ol_fits_all b = sx_True) -> E. p ol_program b = sx_Some p"
			`(!! ble_putOn p (Lsyl sx_indSet (sylc sx_isList_Cons (La1i (ax_mp (ax_mp ,(sxb-isnat (expt 2 40)) ol_startTy) sx_isBBlock_el)) (Lsyl ol_blocksTy anl)))
				(mEqTrd (Lsyl ws_ifT (mEqTrd (sylc bool_andEq ,(from 1 'anr 'anl) ,(from 1 'anr 'anr)) (La1i obq_bothTrue))) (Lsyl sx_Some_eq ,(sym 'anr)))))
		(def F blp_programTakes ((X class) (dummy b p i x h set)) wff
			(str #"E. b ((sx_isList sxt_OBlock b /\ E. p ol_program b = sx_Some p) /\ A. i A. x (pr i x e. X <-> E. h (pr i h e. sxd_elems b /\ x = " pair ")))"))
		(theorem F blp_takesPut ((X class) (bound b p i x set)) #"(sx_isList sxt_OBlock b /\ E. p ol_program b = sx_Some p) /\ A. i A. x (pr i x e. X <-> blp_elem b i x) -> blp_programTakes X" (named '(!! iex b)))
		(theorem F blp_partWhole ((X N class) (b i x set)) #"blp_part X mz N b /\ blp_programCounts X N -> (pr i x e. X <-> blp_elem b i x)"
			(let ((nat-i `(Lsyl anl (Lsyl (blp_countsBelow ,V) (iand ,(from 1 'anr) anr)))) (row `(Lsyl (blp_partRow ,V ,V) ,(from 1 'anl))))
				`(ibid (exp (mpbird ,row (iand ,nat-i (sylc xElL (Lsyl xEq1 ,(sym `(Lsyl blp_progNonePlus ,nat-i))) anr))))
					(exp (sylc xElL (Lsyl xEq1 (Lsyl blp_progNonePlus ,(fst `(mpbid ,row anr)))) ,(snd `(mpbid ,row anr)))))))
		(theorem F pub blp_programTakesAll ((X N class) (t set))
			#"((blp_programCounts X N /\ blp_fitBlocks X) /\ (pNat N /\ paLT (ms N) word_mod64)) /\ pr mz (pr sx_Nil t) e. X -> blp_programTakes X"
			(named (with 'b1 `(Lsyl (!! blp_stretchAt b1 ,z) (iand (sylc blp_stretchAll ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl)) (iand (La1i pZeroNat) (Lsyl blp_progNonePlus ,(pth 'anl 'anr 'anl)))))
				(let ((counts (from 1 'anl 'anl 'anl)) (list-ty '(Lsyl anl (Lsyl anl (Lsyl blp_partOk anr)))))
					`(Lsyl (!! blp_takesPut b1 p1 i1 x1) (iand (iand ,list-ty (Lsyl blp_partProgram (iand ,list-ty (iand
							(Lsyl blp_partStarts (iand (iand anr ,counts) (iand ,(from 1 'anr) ,(from 1 'anl 'anr)))) (Lsyl anr (Lsyl anl (Lsyl blp_partOk anr)))))))
						(!! iald i1 (!! iald x1 (Lsyl blp_partWhole (iand anr ,counts))))))))))
	))
