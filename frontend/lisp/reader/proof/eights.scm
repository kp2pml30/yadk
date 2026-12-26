# Records have a multiple of 8 octets, so the loop that copies them word by word meets their start
(define-library (frontend lisp reader proof eights)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(only (backend object proof simtac) congr)
		(prefix (only (frontend lisp reader proof carried) F) frontend/lisp/reader/proof/carried:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/eights"))
		(import-unit F frontend/lisp/reader/proof/carried:F)
		(define zero `(La1i ,(nat 0)))

		# -- From the cursor U to V
		(def F local lrlEightsTo ((P V class) (dummy j s set)) wff #"E. j E. s (pNat j /\ V = blv_at (pAdd P (pMul u8 j)) s)")
		(def F local lrlEightsAt ((U V P T class)) wff #"U = blv_at P T /\ pNat P -> lrlEightsTo P V")
		(def F local lrlEights ((U V class) (dummy p t set)) wff "A. p A. t lrlEightsAt U V p t")
		(theorem F lrlEightsAtC ((U V P T Q S class)) #"P = Q /\ T = S -> (lrlEightsAt U V P T <-> lrlEightsAt U V Q S)" (proof (by congr)))
		(theorem F lrlEightsUse ((U V class) (p t set)) "lrlEights U V -> lrlEightsAt U V p t" (use-all '(p1 t1) '(p t) 'lrlEightsAtC))
		(theorem F lrlEightsC ((U V A B class)) #"U = A /\ V = B -> (lrlEights U V <-> lrlEights A B)" (proof (by congr)))
		(theorem F lrlEightsPutC ((P V J S K R class)) #"J = K /\ S = R -> (pNat J /\ V = blv_at (pAdd P (pMul u8 J)) S <-> pNat K /\ V = blv_at (pAdd P (pMul u8 K)) R)" (proof (by congr)))
		(theorem F lrlEightsPut ((P V J S class) (hj "xSet J") (hs "xSet S")) #"pNat J /\ V = blv_at (pAdd P (pMul u8 J)) S -> lrlEightsTo P V"
			`(!! xPut j1 hj (!! xPut s1 hs (mpbird (Lsyl lrlEightsPutC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(define (all-places p) `(!! iald p1 (!! iald t1 (exp ,p))))
		(theorem F lrlEightsNoneLia ((P class)) "pNat P -> P = pAdd P (pMul u8 mz)" (proof (by lia)))
		(theorem F lrlEightsRecordLia ((P L class)) #"pNat P /\ pNat L -> pAdd (pAdd P u40) (pMul u8 L) = pAdd P (pMul u8 (pAdd u8 L)) /\ pNat (pAdd u8 L)" (proof (by lia)))
		(theorem F lrlEightsMoreLia ((P J K class)) #"pNat P /\ (pNat J /\ pNat K) -> pAdd (pAdd P (pMul u8 J)) (pMul u8 K) = pAdd P (pMul u8 (pAdd J K)) /\ (pNat (pAdd J K) /\ pNat (pAdd P (pMul u8 J)))" (proof (by lia)))
		(theorem F lrlEightsBaseC ((A B C class)) "A = B -> pAdd A C = pAdd B C" (proof (by congr)))
		(define (as-cursor is) `(Lsyl lrcAtC (iand ,is ,refl)))
		(theorem F lrlEightsNone ((u set)) "lrlEights u u"
			`(ax_mp tru ,(all-places `(Lsyl (lrlEightsPut ,(num-set 0) xSetS) (iand ,zero ,(tr (fst 'anr) (as-cursor `(Lsyl lrlEightsNoneLia ,(snd 'anr)))))))))
		(theorem F lrlEightsRecordTo ((O R L V U class) (p t set)) #"blv_record O U R L V /\ (U = blv_at p t /\ pNat p) -> lrlEightsTo p V"
			(let* ((is `(Lsyl (lrcRecordOfAt xSetS xSetS) (mpbid (Lsyl lrlRecordC ,(fst 'anr)) anl))) (lia `(Lsyl lrlEightsRecordLia (iand ,(snd 'anr) (Lsyl lrlRecordSize anl)))))
				`(Lsyl (lrlEightsPut lqaAddSet lqaAddSet) (iand ,(snd lia) ,(tr (snd is) (as-cursor (fst lia)))))))
		(theorem F lrlEightsRecord ((O U R L V class)) "blv_record O U R L V -> lrlEights U V" (all-places '(Lsyl lrlEightsRecordTo Lid)))
		(theorem F lrlEightsOn ((P V class) (j s w set)) #"((pNat P /\ pNat j) /\ w = blv_at (pAdd P (pMul u8 j)) s) /\ lrlEights w V -> lrlEightsTo P V"
			`(!! opsUse p2 (La1i lqaAddSet)
				,(let ((lia (λ (d k) `(Lsyl lrlEightsMoreLia (iand ,(downs d (fst (fst (fst 'anl)))) (iand ,(downs d (snd (fst (fst 'anl)))) ,k))))))
					(open `(Lmpd (iand ,(tr (snd (fst 'anl)) (as-cursor (sym 'anr))) (mpbird (Lsyl lrcNatC anr) ,(snd (snd (lia 0 zero))))) (Lsyl lrlEightsUse ,(snd 'anl)))
						(list '(j2 s2) (let ((m (lia 1 (fst 'anr))))
							`(Lsyl (lrlEightsPut lqaAddSet xSetS) (iand ,(fst (snd m)) ,(tr (snd 'anr) (as-cursor (tr `(Lsyl lrlEightsBaseC ,(down 'anr)) (fst m))))))))))))
		(theorem F lrlEightsTrans ((V class) (u w set)) #"lrlEights u w /\ lrlEights w V -> lrlEights u V"
			(all-places (open `(Lmpd anr (Lsyl lrlEightsUse ,(fst 'anl))) (list '(j1 s1)
				`(Lsyl lrlEightsOn (iand (iand (iand ,(down (snd 'anr)) ,(fst 'anr)) ,(snd 'anr)) ,(downs 2 (snd 'Lid))))))))

		# -- An op, whose group has a record for each lambda
		(define zeros-too (λ (o u n) (str "blv_zeros " o " " u " mz " n)))
		(define mate (str #"((~ j = h /\ pr j (pr q b) e. R) /\ ((pr b a e. C /\ blv_count q m) /\ (blv_record O u (blv_put (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) mz mz a X (ms j) m) N w /\ "
			(zeros-too "O" "u" "N") ")))"))
		(theorem F lrlEightsMate ((O C R X N class) (h u j w v q b a m set)) (str mate #" /\ lrlEights w v -> lrlEights u v")
			`(Lsyl lrlEightsTrans (iand (Lsyl lrlEightsRecord ,(fst (snd (snd 'anl)))) anr)))
		(define group-args '((O C R W N class) (h set)))
		(define group-tuple (λ (vs) (str "pr (pr " (car vs) " " (cadr vs) ") " (caddr vs))))
		(define group-claim (λ (vs) (str "lrlEights " (car vs) " " (caddr vs))))
		(define F (with-class F "lrlGroupEights" group-args '(u g v) group-tuple '((u . g) . v) group-claim))
		(theorem F lrlGroupEightsNext ((O C R X N class) (h w g v set)) "pr (pr w (ms g)) v e. lrlGroupEightsAll O C R X N h -> lrlEights w v"
			`(!! opsUse k (La1i smMsSet) (Lsyl lrlGroupEightsUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl anr) ,refl) ,refl)) anl))))
		(theorem F lrlGroupEightsStep ((O C R X N class) (h i y u g v set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlGroupEightsAll O C R X N h) /\ lrlGroupEdge O C R X N h i y) /\ y = pr (pr u g) v -> lrlEights u v"
			`(:steps (by decide lrlEights lrlGroupEightsAll blv_record blv_zeros blv_count (through lrlGroupEightsNext lrlEightsMate) (back lrlEightsNone)
				(same lrlRecordAllC lrlZerosAllC lrlCountC lrlEightsC))))
		(define F (in-class F "lrlGroupEights" group-args '(u g v) group-tuple group-claim "blv_groupRule O C R W N h" 'lrlGroupAt))
		(theorem F lrlEightsGroup ((O C R X N class) (h u v set)) "sx_ind (blv_groupRule O C R X N h) (pr (pr u mz) v) -> lrlEights u v"
			`(!! opsUse g1 (La1i ,(num-set 0)) (Lsyl lrlGroupEightsEach (mpbird (Lsyl lrlGroupC (iand ,refl (iand anr ,refl))) anl))))
		(theorem F lrlEightsOp ((O C L class) (n u f v set)) "blv_lispOp O C L n u f v -> lrlEights u v"
			(let ((one (λ (names p) (list names `(Lsyl lrlEightsRecord ,p)))))
				(open 'Lid (one '(c s) (snd (snd 'anr))) (one '(g i j) (fst (snd 'anr))) (one '(x) (snd 'anr)) (one '(q b g a m) (fst (snd (snd 'anr))))
					(list '(r g m w) `(Lsyl lrlEightsTrans (iand (Lsyl lrlEightsRecord ,(fst (snd (fst (snd 'anr))))) (Lsyl lrlEightsGroup ,(snd (snd 'anr))))))
					(one '(g x) (fst (snd 'anr))) (one '(b x a e) (fst (snd (snd 'anr)))))))

		# -- A body and a block
		(define code-args '((O C L class)))
		(define code-tuple (λ (vs) (str "blv_isCode " (car vs) " " (cadr vs) " " (caddr vs) " " (cadddr vs))))
		(define code-claim (λ (vs) (str "lrlEights " (car vs) " " (cadddr vs))))
		(define F (with-class F "lrlCodeEights" code-args '(u n k v) code-tuple '((u . n) k . v) code-claim))
		(theorem F lrlCodeEightsNext ((O C L class) (w n k v set)) "blv_isCode w (ms n) k v e. lrlCodeEightsAll O C L -> lrlEights w v"
			`(!! opsUse m (La1i smMsSet) (Lsyl lrlCodeEightsUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl anr) ,refl) ,refl)) anl))))
		(theorem F lrlEightsLet ((O C L class) (n u f v w set)) #"blv_lispOp O C L n u f w /\ lrlEights w v -> lrlEights u v" '(Lsyl lrlEightsTrans (anim1 lrlEightsOp)))
		(define branch "blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x mz mz mz) mz w")
		(theorem F lrlEightsBranch ((O class) (u v x w e set)) (str branch #" /\ (lrlEights w e /\ lrlEights e v) -> lrlEights u v")
			`(Lsyl lrlEightsTrans (iand (Lsyl lrlEightsTrans (iand (Lsyl lrlEightsRecord anl) ,(fst 'anr))) ,(snd 'anr))))
		(define opaque '(blv_lispOp blv_record blv_args blv_zeros))
		(theorem F lrlCodeEightsStep ((O C L class) (i y u n k v set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlCodeEightsAll O C L) /\ lrlCodeEdge O C L i y) /\ y = blv_isCode u n k v -> lrlEights u v"
			`(:steps (by decide lrlEights lrlCodeEightsAll ,@opaque (through lrlCodeEightsNext lrlCodeEightsUse lrlEightsLet lrlEightsBranch lrlEightsRecord)
				(same lrlOpC lrlRecordAllC lrlArgsAllC lrlZerosAllC lrlEightsC))))
		(define F (in-class F "lrlCodeEights" code-args '(u n k v) code-tuple code-claim "blv_codeRule O C L" 'lrlCodeAt))
		(theorem F lrlEightsCode ((O C L N V class) (w k set) (hn "xSet N") (hv "xSet V")) "blv_code O C L w N k V -> lrlEights w V"
			`(!! opsUse v1 (La1i hv) (!! opsUse n1 (La1i hn) (mpbid (Lsyl lrlEightsC (iand ,refl ,(at 2 1)))
				(Lsyl lrlCodeEightsEach (mpbird (Lsyl lrlCodeC (iand ,refl (iand ,(at 2 2) (iand ,refl ,(at 2 1))))) ,(up 2)))))))
		(theorem F lrlEightsBlock ((O W C L V class) (u b set) (hv "xSet V")) "blv_codeBlock O W C L u b V -> lrlEights u V"
			(let ((both (λ (record count) `(Lsyl lrlEightsTrans (iand (Lsyl lrlEightsRecord ,record) (Lsyl (lrlEightsCode ,count hv) ,(snd 'anr)))))))
				(open '(Lsyl lrlBlockIs Lid) (list '(a k w) (cases* (snd 'anr)
					(both (snd (fst 'anr)) (num-set 2))
					(open 'anr (list '(e) (both (fst (snd (fst 'anr))) 'lqaAddSet))))))))
		(theorem F lrlBlockFromC ((O W C L U B V X class)) "U = X -> (blv_codeBlock O W C L U B V <-> blv_codeBlock O W C L X B V)" (proof (by congr)))
		(def F local lrlEightsUp ((U V class) (dummy j set)) wff #"E. j (pNat j /\ V = pAdd U (pMul u8 j))")
		(theorem F lrlEightsBlockTo ((O W C L class) (u b v c set)) #"pNat u /\ blv_codeBlock O W C L (blv_at u mz) b (blv_at v c) -> lrlEightsUp u v"
			`(!! opsUse t1 (La1i ,(num-set 0)) (!! opsUse u1 (La1i (xSetP xSetS xSetS))
				,(let ((start (tr 'anr (list 'Lsyl 'lrcAtC (list 'iand refl (down 'anr))))))
					(open `(Lmpd (iand anr ,(fst (up 2))) (Lsyl lrlEightsUse (Lsyl (lrlEightsBlock (xSetP xSetS xSetS)) (mpbird (Lsyl lrlBlockFromC ,start) ,(snd (up 2))))))
						(list '(j s) (ex '(j) `(iand ,(fst 'anr) ,(fst `(xInjD xSetS xSetS lqaAddSet xSetS ,(snd 'anr)))))))))))
		(theorem F pub lrl_blockEights ((O W C L class) (u b v c set) (bound j set)) #"pNat u /\ blv_codeBlock O W C L (blv_at u mz) b (blv_at v c) -> E. j (pNat j /\ v = pAdd u (pMul u8 j))" 'lrlEightsBlockTo)
))
