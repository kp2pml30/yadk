# Lists of items where a body, a program or the rest of one comes only behind the end of all others: `ontop` for these 3 ops of rank 2 alone
(define-library (backend baseline proof topitems)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open ex el-ex)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) ind-none ind-one)
		(only (backend baseline proof made) on from same sym)
		(prefix (only (backend baseline proof ontop) F) backend/baseline/proof/ontop:)
		(prefix (only (backend baseline proof passages) F) backend/baseline/proof/passages:))
	(export F source?)
	(begin
		(define F (unit "backend/baseline/proof/topitems"))
		(import-unit F backend/baseline/proof/ontop:F)
		(import-unit F backend/baseline/proof/passages:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define V 'xSetS)
		(define first-op (offset "blc_op-program"))
		(define last-op (offset "blc_op-rest"))
		(define (source? k) (and (>= k first-op) (<= k last-op)))

		# --The items
		(define (ranged i) (str "(~ paLT " i #" blc_op_program /\ ~ paLT blc_op_rest " i ")"))
		(define (source-row f i r x) (str "(" f " = pr (pr " i " " r ") " x #" /\ " (ranged i) ")"))
		(def F pub blp_isSource ((F class) (dummy i r x set)) wff (str "E. i E. r E. x " (source-row "F" "i" "r" "x")))
		(theorem F bpt_sourceAll ((F class) (bound i r x set)) (str "blp_isSource F -> E. i E. r E. x " (source-row "F" "i" "r" "x")) (named 'Lid))
		(theorem F bpt_sourceMade ((F class) (bound i r x set)) (str (source-row "F" "i" "r" "x") " -> blp_isSource F") (named (ex '(i r x) 'Lid)))
		(theorem F bpt_sourceC ((F G class)) "F = G -> (blp_isSource F <-> blp_isSource G)" (proof (by congr)))
		(theorem F bpt_rangedC ((I J class)) (str "I = J -> (" (ranged "I") " <-> " (ranged "J") ")") (proof (by congr)))
		(define pair `(xSetP ,V ,V))
		(theorem F bpt_sourceOp ((I R X class) (bound i r x set) (hI "xSet I")) (str "blp_isSource (pr (pr I R) X) -> " (ranged "I"))
			(named `(Lsyl ,(el-ex '(i r x) `(mpbird (Lsyl bpt_rangedC (Lsyl (xFst hI xSetS) (Lsyl (xFst (blt_leadSet hI) ,pair) anl))) anr)) (!! bpt_sourceAll i r x))))
		(define in-range `(iani (ordIrrefl ,(bkM-nat first-op)) (sxrLtAsym ,(bkM-nat first-op) ,(bkM-lt first-op last-op))))
		(theorem F bpt_programSource ((F class) (t e x set) (bound o set)) "F = blt_with (pr blc_op_program t) e x -> blp_isSource F"
			(named `(!! opsUse i (La1i ,(num first-op)) (!! opsUse r (La1i ,V) (!! opsUse o (La1i ,pair) (Lsyl (!! bpt_sourceMade i r o) (iand
				,(tr (up 3) `(sylc xPairEq (sylc xPairEq (opsSym ,(at 3 1)) (opsSym ,(at 3 2))) (opsSym ,(at 3 3)))) (mpbird (Lsyl bpt_rangedC ,(at 3 1)) (La1i ,in-range)))))))))
		(theorem F bpt_programAll ((F class) (bound t e x set)) "blp_isProgram F -> E. t E. e E. x F = blt_with (pr blc_op_program t) e x" (named 'Lid))
		(theorem F bpt_programIs ((F class) (bound t e x o set)) "blp_isProgram F -> blp_isSource F"
			(named (open '(!! bpt_programAll t e x) (list '(t e x) '(Lsyl (!! bpt_programSource o) anr)))))

		# --The lists
		(define (shut f r) (str "(blp_isSource " f " -> A. n (blt_awaits Wt (pr " f " " r ") n -> n = mz))"))
		(define rows (str #"y = mz \/ E. f E. r ((r e. i /\ " (shut "f" "r") #") /\ y = pr f r)"))
		(def F pub blp_topRule ((Wt class) (dummy i y f r n set)) class (str "relationClass i y (" rows ")"))
		(def F pub blp_tops ((Wt class) (dummy r set)) class "{r | sx_ind (blp_topRule Wt) r}")
		(def F local bpt_topRow ((Wt class) (i y set) (dummy f r n set)) wff rows)
		(theorem F bpt_topRowC ((Wt class) (i y j z set)) #"i = j /\ y = z -> (bpt_topRow Wt i y <-> bpt_topRow Wt j z)" (proof (by congr)))
		(theorem F bpt_topAt ((Wt class) (i y set)) "iterEdge i y (blp_topRule Wt) <-> bpt_topRow Wt i y"
			(named `(!! relationAt i1 y1 @ exp @ Lsyl bpt_topRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F bpt_topsPut ((Wt X class)) "sx_ind (blp_topRule Wt) X -> X e. blp_tops Wt" (named '(sylc (!! sx_abI z v sx_indCong) sx_indSet Lid)))
		(theorem F bpt_topsGet ((Wt X class)) "X e. blp_tops Wt -> sx_ind (blp_topRule Wt) X" (named '(!! sx_abE z v sx_indCong)))
		(theorem F bpt_topsIs ((Wt X Y class)) "X = Y -> (X e. blp_tops Wt <-> Y e. blp_tops Wt)" (proof (by congr)))
		(theorem F bpt_noneRow ((Wt class) (i y set)) "y = mz -> bpt_topRow Wt i y" (named 'orl))
		(theorem F bpt_indNone ((Wt class)) "T. -> sx_ind (blp_topRule Wt) mz" (named (ind-none 'bpt_topAt (num 0) 'bpt_noneRow)))
		(theorem F pub blp_topsNone ((Wt class)) "mz e. blp_tops Wt" '(ax_mp tru (Lsyl bpt_topsPut bpt_indNone)))
		(theorem F bpt_moreRow ((Wt class) (i y set) (bound f r n set)) (str #"(r e. i /\ " (shut "f" "r") #") /\ y = pr f r -> bpt_topRow Wt i y") (named `(orrd ,(ex '(f r) 'Lid))))
		(theorem F bpt_indMore ((Wt class) (bound f r n set)) (str #"sx_ind (blp_topRule Wt) r /\ " (shut "f" "r") " -> sx_ind (blp_topRule Wt) (pr f r)")
			(named (ind-one 'bpt_topAt pair 'anl
				`(Lsyl (!! bpt_moreRow f r n) (iand (iand (Lsyl blt_mem (iand ,(on 'anl 'anl 'anr) anr)) ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr))))))
		(define (more f r) (str "(" r #" e. blp_tops Wt /\ " (shut f r) ")"))
		(theorem F bpt_moreC ((Wt F G R T class) (bound n set)) (str #"F = G /\ R = T -> (" (more "F" "R") " <-> " (more "G" "T") ")") (proof (by congr)))
		(theorem F bpt_topsMore ((Wt F R class) (bound n set) (hF "xSet F") (hR "xSet R")) (str (more "F" "R") " -> pr F R e. blp_tops Wt")
			(named `(!! opsUse f (La1i hF) (!! opsUse r (La1i hR) (mpbid (Lsyl bpt_topsIs (sylc xPairEq ,(at 2 1) ,(at 2 2)))
				(Lsyl bpt_topsPut (Lsyl (!! bpt_indMore f r n) (Lsyl (iand (Lsyl bpt_topsGet anl) anr)
					(mpbird (Lsyl (!! bpt_moreC n) (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))))))
		(theorem F pub blp_topsOn ((Wt F R class) (hF "xSet F") (hR "xSet R")) #"R e. blp_tops Wt /\ ~ blp_isSource F -> pr F R e. blp_tops Wt"
			(named '(Lsyl (!! bpt_topsMore n hF hR) (iand anl (exp (sylc absurd (Lsyl anr anl) anr))))))

		# --What such a list says of its rest: each member is one, and says so of itself
		(define (parted x f r) (str "(" x " = pr " f " " r " -> " (more f r) ")"))
		(define told-text (str #"X e. blp_tops Wt /\ A. f A. r " (parted "X" "f" "r")))
		(def F local bpt_told ((Wt X class) (dummy f r n set)) wff told-text)
		(theorem F bpt_toldAll ((Wt X class) (bound f r n set)) (str "bpt_told Wt X -> " told-text) (named 'Lid))
		(theorem F bpt_toldC ((Wt X Y class)) "X = Y -> (bpt_told Wt X <-> bpt_told Wt Y)" (proof (by congr)))
		(theorem F bpt_toldIs ((Wt X class)) "bpt_told Wt X -> X e. blp_tops Wt" (named 'anl))
		(theorem F bpt_partedC ((Wt X F R G T class) (bound n set)) (str #"F = G /\ R = T -> (" (parted "X" "F" "R") " <-> " (parted "X" "G" "T") ")") (proof (by congr)))
		(theorem F bpt_toldFor ((Wt X F R class) (bound n set) (hF "xSet F") (hR "xSet R")) (str "bpt_told Wt X -> " (parted "X" "F" "R"))
			(named `(!! opsUse f (La1i hF) (!! opsUse r (La1i hR) (mpbid (Lsyl (!! bpt_partedC n) (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal r) (Lsyl (!! eal f) (Lsyl anr (Lsyl (!! bpt_toldAll f r n) ,(up 2))))))))))
		(define (alls p) `(!! iald f2 (!! iald r2 (exp ,p))))
		(theorem F bpt_toldNone ((Wt class) (y set)) "y = mz -> bpt_told Wt y"
			(named `(iand (mpbird (Lsyl bpt_topsIs Lid) (La1i blp_topsNone)) ,(alls `(sylc absurd (La1i (xPairNe ,V)) ,(tr (sym 'anr) 'anl))))))
		(theorem F bpt_toldMore ((Wt class) (y f r set) (bound n set)) (str #"(bpt_told Wt r /\ " (shut "f" "r") #") /\ y = pr f r -> bpt_told Wt y")
			(let ((known `(iand (Lsyl bpt_toldIs ,(on 'anl 'anl)) ,(on 'anl 'anr))) (is `(xInjD ,V ,V ,V ,V ,(tr (sym (on 'anl 'anr)) 'anr))))
				(named `(iand (mpbird (Lsyl bpt_topsIs anr) (Lsyl (!! bpt_topsMore n ,V ,V) ,known))
					,(alls `(mpbid (Lsyl (!! bpt_moreC n) (iand ,(fst is) ,(snd is))) (Lsyl ,known anl)))))))
		(define all #"A. o1 (o1 es. i -> o1 ec. {v | bpt_told Wt v})")
		(theorem F bpt_toldRow ((Wt class) (i y set) (bound o1 v f r n set)) (str "bpt_topRow Wt i y -> " all " -> y ec. {v | bpt_told Wt v}")
			(named `(exp (Lsyl sx_elAt (Lsyl (ax_mp xSetS (!! sx_abI v w6 bpt_toldC)) ,(open 'anl
				(list '() '(Lsyl bpt_toldNone anr))
				(list '(f r) `(Lsyl (!! bpt_toldMore n) (iand (iand
					(Lsyl (!! sx_abE v w6 bpt_toldC) (Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! sxuSub o1) ,(from 1 'anr)))) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr))))))))))
		(theorem F bpt_toldEach ((Wt X class) (bound i y o1 v set)) "X e. blp_tops Wt -> bpt_told Wt X"
			(named '(Lsyl (Lsyl (!! sx_abE v w6 bpt_toldC) (!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! bpt_toldRow o1 v f5 r5 n5) (bi1i bpt_topAt))))) bpt_topsGet)))
		(theorem F bpt_topsOut ((Wt F R class) (bound n set) (hF "xSet F") (hR "xSet R")) (str "pr F R e. blp_tops Wt -> " (more "F" "R"))
			(named `(Lmpd ,same (Lsyl (!! bpt_toldFor n hF hR) (!! bpt_toldEach i5 y5 o5 v5)))))
		(theorem F pub blp_topsRest ((Wt F R class) (hF "xSet F") (hR "xSet R")) "pr F R e. blp_tops Wt -> R e. blp_tops Wt" (named '(Lsyl anl (!! bpt_topsOut n hF hR))))
		(theorem F bpt_zeroC ((Wt R N class) (n set)) "n = N -> ((blt_awaits Wt R n -> n = mz) <-> (blt_awaits Wt R N -> N = mz))" (proof (by congr)))
		(theorem F pub blp_topsFirst ((Wt F R N class) (hF "xSet F") (hR "xSet R") (hN "xSet N"))
			#"(pr F R e. blp_tops Wt /\ blp_isSource F) /\ blt_awaits Wt (pr F R) N -> N = mz"
			(named `(!! opsUse n (La1i hN) (Lmpd ,(on 'anl 'anr) (mpbid (Lsyl bpt_zeroC anr)
				(Lsyl (!! eal n) (Lmpd ,(on 'anl 'anl 'anr) (Lsyl anr (Lsyl (!! bpt_topsOut n hF hR) ,(on 'anl 'anl 'anl))))))))))

		# --A list where any item that opens a body does so behind the end of all others is one of them
		(theorem F bpt_sourceOpens ((F class) (bound i r x set)) "blp_isSource F -> blt_opens F"
			(named (open '(!! bpt_sourceAll i r x) (list '(i r x) (ex '(i r x) '(iand (Lsyl anl anr) (orrd (orrd (orrd (Lsyl anr anr))))))))))
		(theorem F bpt_fromRow ((Wt class) (i y set) (bound o1 f r n set)) "blt_onTopRow Wt i y -> A. o1 (o1 es. i -> o1 ec. blp_tops Wt) -> y ec. blp_tops Wt"
			(named `(exp (Lsyl sx_elAt ,(open 'anl
				(list '() '(mpbird (Lsyl bpt_topsIs anr) (La1i blp_topsNone)))
				(list '(f r) `(mpbird (Lsyl bpt_topsIs ,(on 'anr 'anr)) (Lsyl (!! bpt_topsMore n ,V ,V) (iand (Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! sxuSub o1) ,(from 1 'anr)))
					(exp (Lmpd (Lsyl (!! bpt_sourceOpens i6 r6 x6) anr) ,(from 1 'anr 'anl 'anr))))))))))))
		(theorem F bpt_topsFromAll ((Wt X class) (bound i y o1 set)) "blt_onTop Wt X -> X e. blp_tops Wt"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! bpt_fromRow o1 f5 r5 n5) (bi1i blt_onTopAt))))))
		(theorem F pub blp_topsFrom ((Wt X class)) "blt_onTop Wt X -> X e. blp_tops Wt" (named '(!! bpt_topsFromAll i5 y5 o5)))
	))
