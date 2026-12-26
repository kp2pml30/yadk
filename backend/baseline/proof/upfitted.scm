# The lowering of the objects takes each block that `blz_shows` has, whatever the items of rank 2 become
(define-library (backend baseline proof upfitted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with)
		(prefix (only (backend baseline proof bodies) F) backend/baseline/proof/bodies:)
		(prefix (only (backend baseline proof bodied) F) backend/baseline/proof/bodied:)
		(prefix (only (backend baseline proof upfits) F) backend/baseline/proof/upfits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/upfitted"))
		(import-unit F backend/baseline/proof/bodies:F)
		(import-unit F backend/baseline/proof/bodied:F)
		(import-unit F backend/baseline/proof/upfits:F)
		(define str string-append)
		(define V 'xSetS)
		(define z (num 0))
		(define (behind-all names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))

		# --The blocks of a set
		(define fine #"sx_isList sxt_OTy k /\ blp_fitTerm t")
		(define pair-set `(xSetP ,V (xSetP ,V ,V)))
		(define (some-block y) (str "E. b E. k E. t (" y #" = pr b (pr k t) /\ (" fine "))"))
		(def F blp_fitBlocks ((G class) (dummy y b k t set)) wff (str "A. y (y e. G -> " (some-block "y") ")"))
		(theorem F blp_fitBlock ((G class) (bound y b k t set)) (str #"blp_fitBlocks G /\ y e. G -> " (some-block "y")) '(Lmpd anr (Lsyl (!! eal y) anl)))
		(theorem F blp_inEither ((S T A class)) #"A e. blm_and S T -> A e. S \/ A e. T"
			(let ((in (λ (or) `(exp (,or (Lsyl (bi2i (!! df_clel z)) (Lsyl (!! iex z) (iand anll anr))))))))
				(named `(Lsyl (!! eex z (Lmpd (Lsyl blz_andAt anr) (eord ,(in 'orld) ,(in 'orrd)))) (bi1i (!! df_clel z))))))
		(theorem F blp_blockIs ((B K T X class)) "X e. blz_block B K T -> X = pr B (pr K T)"
			(named `(Lsyl (!! eex z ,(tr (sym 'anl) '(Lsyl (bi1i blz_blockAt) anr))) (bi1i (!! df_clel z)))))
		(theorem F blp_fitNo () "T. -> blp_fitBlocks mz" (named '(!! ialda y (Lsyl (!! blt_noEl u) anr))))
		(theorem F blp_fitBoth ((S T class)) #"blp_fitBlocks S /\ blp_fitBlocks T -> blp_fitBlocks (blm_and S T)"
			(let ((side (λ (s) `(exp (Lsyl (!! blp_fitBlock y b k t) (iand ,(from 1 'anl s) anr))))))
				(named `(!! ialda y (Lmpd (Lsyl blp_inEither anr) (eord ,(side 'anl) ,(side 'anr)))))))
		(theorem F blp_someC ((b k t o j s y set)) (str #"b = o /\ (k = j /\ t = s) -> (y = pr b (pr k t) /\ (" fine #") <-> y = pr o (pr j s) /\ (sx_isList sxt_OTy j /\ blp_fitTerm s))") (proof (by congr)))
		(theorem F blp_blockPut ((o j s y set) (bound b k t set)) (str #"y = pr o (pr j s) /\ (sx_isList sxt_OTy j /\ blp_fitTerm s) -> " (some-block "y"))
			`(!! xPut b ,V (!! xPut k ,V (!! xPut t ,V (mpbird (Lsyl blp_someC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))
		(theorem F blp_fitOne ((o j s set)) #"sx_isList sxt_OTy j /\ blp_fitTerm s -> blp_fitBlocks (blz_block o j s)"
			(named '(!! ialda y (Lsyl (!! blp_blockPut b k t) (iand (Lsyl blp_blockIs anr) anl)))))

		# --The blocks X with Q = 1, or else a body and the blocks of its arms
		(define body #"(X = pr t g /\ (blp_fitTerm t /\ blp_fitBlocks g))")
		(def F local blp_fitAt ((Q X class) (dummy t g set)) wff (str #"(Q = u1 -> blp_fitBlocks X) /\ (~ Q = u1 -> E. t E. g " body ")"))
		(theorem F blp_fitAtC ((Q X P Y class)) #"Q = P /\ X = Y -> (blp_fitAt Q X <-> blp_fitAt P Y)" (proof (by congr)))
		(theorem F blp_blocksAt ((X class)) "blp_fitBlocks X -> blp_fitAt u1 X" (named `(iand (exp anl) (exp (sylc absurd anr ,same)))))
		(theorem F blp_blocksOf ((X class)) "blp_fitAt u1 X -> blp_fitBlocks X" (named `(Lmpd ,same anl)))
		(define one-body (λ (t g) (str "(blp_fitTerm " t #" /\ blp_fitBlocks " g ")")))
		(theorem F blp_bodyAtC ((T G class) (t g set)) (str #"t = T /\ g = G -> ((pr T G = pr t g /\ " (one-body "t" "g") #") <-> (pr T G = pr T G /\ " (one-body "T" "G") "))") (proof (by congr)))
		(theorem F blp_bodyAt ((Q T G class) (hT "xSet T") (hG "xSet G")) (str (one-body "T" "G") #" /\ ~ Q = u1 -> blp_fitAt Q (pr T G)")
			(named `(iand (exp (sylc absurd ,(from 1 'anr) anr)) (exp (!! xPut t hT (!! xPut g hG (mpbird (Lsyl blp_bodyAtC (iand ,(at 2 1) ,(at 2 2))) (iand ,same ,(from 3 'anl)))))))))
		(theorem F blp_partsC ((T G class) (t g set)) (str #"t = T /\ g = G -> (" (one-body "t" "g") " <-> " (one-body "T" "G") ")") (proof (by congr)))
		(theorem F blp_bodyOf ((Q class) (t g set)) (str #"blp_fitAt Q (pr t g) /\ ~ Q = u1 -> " (one-body "t" "g"))
			(named (with 't1 '(Lmpd anr (Lsyl anr anl)) (with 'g1 'anr `(mpbid (Lsyl blp_partsC (xInjD ,V ,V ,V ,V ,(sym '(Lsyl anl anr)))) (Lsyl anr anr))))))

		# --The members of the relation that say so
		(define (ready-row y) (str "A. q A. h A. r A. x A. j (" y " = blz_is q h r x j -> blp_fitAt q x)"))
		(def F local blp_fitReady ((dummy y q h r x j set)) class (str "{y | " (ready-row "y") "}"))
		(theorem F blp_fitReadyC ((X class) (y set) (bound q h r x j set)) (str "y = X -> (" (ready-row "y") " <-> " (ready-row "X") ")") (proof (by congr)))
		(theorem F blp_fitReadyIn ((X class) (bound q h r x j set)) (str "X e. blp_fitReady -> " (ready-row "X")) (named '(!! sx_abE y z (!! blp_fitReadyC q h r x j))))
		(theorem F blp_isC ((Q H R X J q h r x j class)) #"((q = Q /\ h = H) /\ r = R) /\ (x = X /\ j = J) -> blz_is Q H R X J = blz_is q h r x j" (proof (by congr)))
		(theorem F blp_fitE ((Q H R X J class) (hQ "xSet Q") (hH "xSet H") (hR "xSet R") (hX "xSet X") (hJ "xSet J")) "blz_is Q H R X J e. blp_fitReady -> blp_fitAt Q X"
			(named `(!! opsUse q (La1i hQ) (!! opsUse h (La1i hH) (!! opsUse r (La1i hR) (!! opsUse x (La1i hX) (!! opsUse j (La1i hJ)
				(mpbid (Lsyl blp_fitAtC (iand ,(at 5 1) ,(at 5 4)))
					(Lmpd (Lsyl blp_isC (iand (iand (iand ,(at 5 1) ,(at 5 2)) ,(at 5 3)) (iand ,(at 5 4) ,(at 5 5)))) ,(behind-all '(q h r x j) `(Lsyl (!! blp_fitReadyIn q h r x j) ,(from 5))))))))))))
		(theorem F blp_fitMade ((Q H R X J class) (y set) (hQ "xSet Q") (hH "xSet H") (hR "xSet R") (hX "xSet X") (hJ "xSet J"))
			#"blp_fitAt Q X /\ y = blz_is Q H R X J -> y ec. blp_fitReady"
			(let ((halves `(xInjD (xSetP hQ (xSetP hH hR)) (xSetP hX hJ) ,pair-set (xSetP ,V ,V) anr)))
				(named `(sylc sx_elEq anr (sylc (!! sx_abI y1 z1 (!! blp_fitReadyC q h r x j)) (La1i (xSetP (xSetP hQ (xSetP hH hR)) (xSetP hX hJ)))
					(!! iald q (!! iald h (!! iald r (!! iald x (!! ialda j (mpbid (Lsyl blp_fitAtC (iand ,(fst `(xInjD hQ (xSetP hH hR) ,V (xSetP ,V ,V) ,(fst halves))) ,(fst `(xInjD hX hJ ,V ,V ,(snd halves)))))
						,(from 0 'anl 'anl))))))))))))
		(theorem F blp_branchNat ((F X class) (bound b set)) "blz_branch F X -> sx_isNat X" '(!! eex b (Lsyl anl (Lsyl anl anl))))

		# --1 more item. The context is what the row has, with y, before that the items behind are ready
		(define item-set `(xSetP ,(pS V V V) ,V))
		(define (form-set form arity) (fold (λ (p _) `(ax_mp ,V ,p)) form (iota 0 1 arity)))
		(define (row . path) (apply from (append '(0 anl anl) path)))
		(define (made q-set r-set x-set fit) `(exp (Lsyl (blp_fitMade ,q-set ,V ,r-set ,x-set ,V) (iand ,fit ,(from 0 'anl 'anr)))))
		(define (ready q-set x-set p) `(Lsyl (blp_fitE ,q-set ,V ,V ,x-set ,V) (Lsyl (!! ble_inFine o1) (iand anr ,p))))
		(define (parts p) `(Lsyl blp_bodyOf (iand ,(ready z `(xSetP ,V ,V) p) (La1i ,(ne 0 1)))))
		(define (body-made form term blocks blocks-set) (made z item-set `(xSetP ,form ,blocks-set) `(Lsyl (blp_bodyAt ,form ,blocks-set) (iand (iand ,term ,blocks) (La1i ,(ne 0 1))))))
		(define two-set `(blz_andSet ,V ,V))
		(theorem F blp_fitRow ((Rr En class) (i y set) (bound o1 set)) "blz_showsRow Rr En i y -> A. o1 (o1 es. i -> o1 ec. blp_fitReady) -> y ec. blp_fitReady"
			(let ((cases
						(list
							(list '(h f e x r t) (body-made V `(Lsyl blp_endFits ,(row)) '(La1i (ax_mp tru blp_fitNo)) z))
							(list '(h f e x r t g n o j) (body-made (form-set 'sx_oLet_set 3) `(Lsyl blp_fitTermLet (iand (Lsyl blp_letFits ,(row 'anr)) ,(fst (parts (row 'anl))))) (snd (parts (row 'anl))) V))
							(list '(h f e x r t g o j) (body-made (form-set 'sx_oDo_set 2) `(Lsyl blp_fitTermDo (iand (Lsyl blp_doFits ,(row 'anr)) ,(fst (parts (row 'anl))))) (snd (parts (row 'anl))) V))
							(list '(h f e x r t g n j u q m)
								(let ((arm `(Lsyl blp_bodyOf (iand ,(ready (num 2) `(xSetP ,V ,V) (row 'anr 'anl)) (La1i ,(ne 2 1))))) (first (parts (row 'anl))))
									(body-made (form-set 'sx_oBranch_set 3) `(Lsyl blp_fitTermBranch (iand (Lsyl (!! blp_branchNat b) ,(row 'anr 'anr)) (iand ,(fst first) ,(fst arm)))) `(Lsyl blp_fitBoth (iand ,(snd first) ,(snd arm))) two-set)))
							(list '(h r j u q m v)
								(let ((body (parts (row 'anr 'anl))))
									(made (num 2) V `(xSetP ,V ,two-set) `(Lsyl (blp_bodyAt ,V ,two-set) (iand (iand ,(fst body) (Lsyl blp_fitBoth (iand (Lsyl blp_blocksOf ,(ready (num 1) V (row 'anl))) ,(snd body)))) (La1i ,(ne 2 1)))))))
							(list '(h f x r j q k c) (made V `(xSetP ,V ,V) V (ready V V (row 'anl))))
							(list '(h r) (made (num 1) V z '(La1i (ax_mp (ax_mp tru blp_fitNo) blp_blocksAt))))
							(list '(h f e x r t g n o j m v k)
								(let ((body (parts (row 'anl))))
									(made (num 1) item-set `(blz_andSet (blz_oneSet ,V ,V ,V) ,two-set) `(Lsyl blp_blocksAt (Lsyl blp_fitBoth (iand
										(Lsyl blp_fitOne (iand (Lsyl anl (Lsyl anl ,(row 'anr 'anr 'anl 'anr))) ,(fst body)))
										(Lsyl blp_fitBoth (iand ,(snd body) (Lsyl blp_blocksOf ,(ready (num 1) V (row 'anr 'anl))))))))))))))
				(named (foldr (λ (c r) (let ((p (el-ex (car c) (cadr c)))) (if r `(eori ,p ,r) p))) #false cases))))
		(theorem F blp_fitAll ((Rr En X class)) "blz_shows Rr En X -> X e. blp_fitReady" (named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blp_fitRow o1) (bi1i blz_showsAt))))))
		(theorem F pub blp_showsFit ((Rr En H R G J class) (hH "xSet H") (hR "xSet R") (hG "xSet G") (hJ "xSet J")) "blz_shows Rr En (blz_is u1 H R G J) -> blp_fitBlocks G"
			`(Lsyl blp_blocksOf (Lsyl (blp_fitE ,(num 1) hH hR hG hJ) blp_fitAll)))
	))
