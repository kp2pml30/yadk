# Maps with exactly 1 value at a name
(define-library (frontend sx baseline proof maps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof safe) F) frontend/sx/baseline/proof/safe:)
		(prefix (only (backend object proof stepinv) F) backend/object/proof/stepinv:)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/maps"))
		(import-unit F frontend/sx/baseline/proof/safe:F)
		(import-unit F backend/object/proof/stepinv:F)
		(import-unit F backend/object/proof/dec:F)
		(define V 'xSetS)
		(define eqs '(Lsyl (bi2i mSetEq) Lid))
		# what the pair of 2 sets in a relation of X and Y is, by P in x =s a /\ y =s b
		(define (edge-at x y p) `(ax_mp (!! relationAt ,x ,y (exp ,p)) (ax_mp xEdge bitr3)))

		(def F skv_is ((G N V class) (dummy w set)) wff #"(xSet N /\ xSet V) /\ A. w (pr N w e. G <-> w = V)")
		(theorem F skvElR ((A B C class)) #"A = B -> (C e. A <-> C e. B)" '(ibid xElR (Lsyl xElR (opsSym Lid))))
		(theorem F skvSetEq ((A B class)) #"A = B -> (xSet A <-> xSet B)" '(!! exeqd a Teqeq2))
		(theorem F skvOf ((A class) (x set)) #"x = A -> xSet A" '(!! xPut a xSetS (mEqTrd anr anl)))
		(theorem F pub skv_isEq ((G N V G2 N2 V2 class)) #"(G = G2 /\ N = N2) /\ V = V2 -> skv_is G N V -> skv_is G2 N2 V2"
			`(bi1d (aneqd (aneqd (Lsyl skvSetEq ,(pth 'anl 'anr)) (Lsyl skvSetEq anr))
				(!! aleqd w (bieqd (bitrd (Lsyl skrElL (Lsyl xEq1 ,(pth 'anl 'anr))) (Lsyl skvElR ,(pth 'anl 'anl))) (Lsyl Teqeq2 anr))))))
		(theorem F skvAt ((G N V class) (w set)) #"skv_is G N V -> (pr N w e. G <-> w = V)"
			`(Lsyl (!! get x (bi1d (bieqd (Lsyl skrElL (Lsyl xEq2 ,eqs)) (Lsyl Teqeq1 ,eqs)))) anr))
		(theorem F skvI ((Q wff) (G N V class) (bound n w set) (hn #"Q -> xSet N") (hv #"Q -> xSet V")
				(h #"Q /\ n = N -> (pr n w e. G <-> w = V)"))
			#"Q -> skv_is G N V"
			'(iand (iand hn hv) (!! iald w (!! opsUse n hn (bitrd (Lsyl skrElL (Lsyl xEq1 (opsSym anr))) h)))))
		(theorem F pub skv_name ((G N V class)) #"skv_is G N V -> xSet N" (with-dummies (w) '(Lsyl anl anl)))
		(theorem F pub skv_set ((G N V class)) #"skv_is G N V -> xSet V" (with-dummies (w) '(Lsyl anr anl)))
		(theorem F pub skv_val ((G N V class)) #"skv_is G N V -> pr N V e. G"
			'(!! opsUse v skv_set (Lmpd (mpbird (Lsyl skvAt anl) anr) (Lsyl xElL (Lsyl xEq2 anr)))))
		(theorem F pub skv_only ((G N V class) (w set)) #"skv_is G N V /\ pr N w e. G -> w = V" '(mpbid (Lsyl skvAt anl) anr))

		(theorem F skvYes ((a b c wff)) #"a -> (a /\ b \/ ~ a /\ c <-> b)"
			'(ibid (eord (La1i anr) (exp (sylc absurd anrl anl))) (exp (orld Lid))))
		(theorem F skvNo ((a b c wff)) #"~ a -> (a /\ b \/ ~ a /\ c <-> c)"
			'(ibid (eord (exp (sylc absurd anl anrl)) (La1i anr)) (exp (orrd Lid))))
		(theorem F skvSetAt ((G N V class) (a w set)) #"pr a w e. yb_set G N V <-> (a = N /\ w = V \/ ~ a = N /\ pr a w e. G)"
			(let ((x '(Lsyl (bi2i mSetEq) anl)) (y '(Lsyl (bi2i mSetEq) anr)))
				(edge-at 'x 'y `(oreqd (aneqd (Lsyl Teqeq1 ,x) (Lsyl Teqeq1 ,y)) (aneqd (noteqd (Lsyl Teqeq1 ,x)) (Lsyl skrElL ,(cong2 x y)))))))
		(theorem F pub skv_here ((G N V class)) #"xSet N /\ xSet V -> skv_is (yb_set G N V) N V"
			'(!! skvI n w anl anr (bitrd (La1i skvSetAt) (Lsyl skvYes anr))))
		(theorem F pub skv_there ((G N V X W class)) #"~ N = X /\ skv_is G N V -> skv_is (yb_set G X W) N V"
			`(!! skvI n w (Lsyl skv_name anr) (Lsyl skv_set anr)
				(bitrd (La1i skvSetAt) @ bitrd (Lsyl skvNo (mpbird (noteqd (Lsyl Teqeq1 anr)) ,(fst 'anl))) @
					bitrd (Lsyl skrElL (Lsyl xEq1 anr)) (Lsyl skvAt ,(snd 'anl)))))

		# The maps of lists
		(theorem F skvMsInj ((i j set)) #"ms i = ms j <-> i = j"
			`(ax_mp tru @ !! opsUse u (La1i successorExists) @ !! opsUse v (La1i successorExists) @ opsInj ,refl ,refl anlr anr))
		(theorem F skvMsNe ((i set)) #"~ ms i = mz"
			`(ax_mp tru @ !! opsUse u (La1i successorExists) @ !! opsUse z (La1i emptySet) @ opsNonzero ,refl anlr anr))
		(theorem F skvMsSet ((i set)) #"xSet (ms i)" '(!! eximi y mSuccBridge successorExists))
		(theorem F skvSucSet ((N class)) #"xSet N -> xSet (ms N)"
			'(!! opsUse n Lid (mpbid (Lsyl skvSetEq (Lsyl Tsuceq anr)) (La1i skvMsSet))))
		(theorem F skvShift ((M class) (i w y set) (bound j set)) #"y = ms i -> (E. j (y = ms j /\ pr j w e. M) <-> pr i w e. M)"
			`(ibid
				(!! opsElim j (exp @ sylc xElL (Lsyl xEq1 (Lsyl (bi1i skvMsInj) (mEqTrd (opsSym anrl) anl))) anrr))
				(exp @ !! xPut j xSetS (iand (mEqTrd anll (Lsyl Tsuceq (opsSym anr))) (sylc xElL (Lsyl xEq1 (opsSym anr)) anlr)))))
		(theorem F skvNoSuc ((M class) (w y set) (bound j set)) #"y = mz -> ~ E. j (y = ms j /\ pr j w e. M)"
			'(mtd (La1i (! skvMsNe y)) (!! opsElim j (exp @ sylc absurd (La1i skvMsNe) (mEqTrd (opsSym anrl) anl)))))
		(theorem F skvFromUp ((M class) (i w y set)) #"y = ms i -> (pr y w e. sxd_from1 M <-> pr i w e. M)"
			'(bitrd (La1i (!! sxd_from1At j)) (!! skvShift j)))
		(theorem F skvConsUp ((V M class) (i w y set)) #"y = ms i -> (pr y w e. sxd_cons V M <-> pr i w e. M)"
			'(bitrd (La1i (!! sxd_consAt j)) @ bitrd
				(ibid (eord (exp @ sylc absurd (La1i skvMsNe) (mEqTrd (opsSym anl) anrl)) (La1i Lid)) (La1i orr)) (!! skvShift j)))
		(theorem F skvConsZero ((V M class) (w y set)) #"y = mz -> (pr y w e. sxd_cons V M <-> w = V)"
			`(bitrd (La1i (!! sxd_consAt j)) @ ibid (eord (La1i anr) (exp @ sylc absurd (Lsyl (!! skvNoSuc j) anl) anr)) (exp @ orld (iand anl anr))))
		(theorem F pub skv_cons0 ((M V class)) #"xSet V -> skv_is (sxd_cons V M) mz V"
			`(!! skvI n w (La1i ,(num 0)) Lid (Lsyl skvConsZero anr)))
		(define (shifted up)
			`(!! skvI y w (Lsyl skvSucSet skv_name) skv_set
				(!! opsUse n (Lsyl skv_name anl)
					(bitrd (Lsyl ,up (mEqTrd anlr (Lsyl Tsuceq (opsSym anr)))) @ bitrd (Lsyl skrElL (Lsyl xEq1 anr)) (Lsyl skvAt anll)))))
		(theorem F pub skv_consS ((M N V W class)) #"skv_is M N V -> skv_is (sxd_cons W M) (ms N) V" (shifted 'skvConsUp))
		(theorem F pub skv_from1 ((M N V class)) #"skv_is M N V -> skv_is (sxd_from1 M) (ms N) V" (shifted 'skvFromUp))

		# Relations with the same pairs are equal
		(def F local skvRel ((R class) (dummy x p q set)) wff #"A. x (x ec. R -> E. p E. q x = pr p q)")
		(theorem F skvRelOf ((bound a b set) (P (wff a b))) #"skvRel (relationClass a b P)"
			`(ax_mp tru @ !! iald x @ La1i (Lsyl (!! eex a @ !! eex b @ !! xPut p ,V @ !! xPut q ,V @ mEqTrd (Lsyl (bi1i xOp) ,(pth 'anl 'anl 'anl))
				(sylc xPairEq (opsSym anlr) (opsSym anr))) (bi1i relationBit))))
		(theorem F skvRelMz () #"skvRel mz" (with-dummies (p q) '(ax_mp tru @ !! iald x @ exp (sylc absurd (La1i mNoBits) anr))))
		(theorem F skvSetEl ((A R class) (bound x set)) #"x = A /\ x ec. R -> A e. R" '(Lsyl (bi2i (!! df_clel x)) (!! iex x)))
		(theorem F skvElSet ((A R class) (x set)) #"x = A /\ A e. R -> x ec. R"
			(uses '(y) '(Lsyl (bi1i (!! df_clel y)) anr)
				`(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) (mEqTrd ,(fst 'anr) (opsSym ,(fst 'anl))))) ,(snd 'anr))))
		(theorem F skvRelSub ((Q wff) (R S class) (bound x p q set) (r #"skvRel R") (h #"Q -> pr p q e. R -> pr p q e. S")) #"Q -> x ec. R -> x ec. S"
			`(exp ,(uses '(p q) '(Lmpd anr (La1i (ax_mp r (!! eal x))))
				`(Lsyl skvElSet (iand anr (sylc h ,(up 2) (Lsyl (!! skvSetEl x) (iand anr ,(at 2 1)))))))))
		(theorem F skvRelEq ((Q wff) (R S class) (bound p q set) (r #"skvRel R") (s #"skvRel S") (h #"Q -> (pr p q e. R <-> pr p q e. S)"))
			#"Q -> R = S"
			'(Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ ibid (!! skvRelSub x p q r (bi1d h)) (!! skvRelSub x p q s (bi2d h))))
		(theorem F skvNoMz ((A class)) #"~ A e. mz" '(ax_mp (Lsyl xNone (iand (La1i mEqId) Lid)) inot))

		# The environment of a block jumped to, and its types
		(theorem F skvArgsAt ((G A class) (i w set) (bound x set)) #"pr i w e. yb_args G A <-> E. x (pr i x e. A /\ pr x w e. G)"
			(edge-at 'i1 'w1 `(!! exeqd x (aneqd (Lsyl skrElL (Lsyl xEq1 (Lsyl (bi2i mSetEq) anl))) (Lsyl skrElL (Lsyl xEq2 (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F skvTypesAt ((G class) (i t set) (bound x set)) #"pr i t e. yb_types G <-> E. x pr i (pr t x) e. G"
			(edge-at 'i1 't1 `(!! exeqd x (Lsyl skrElL ,(cong2 '(Lsyl (bi2i mSetEq) anl) '(Lsyl xEq1 (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F skvRelArgs ((G A class)) #"skvRel (yb_args G A)" (with-dummies (i w x) 'skvRelOf))
		(theorem F skvRelTypes ((G class)) #"skvRel (yb_types G)" (with-dummies (i w x) 'skvRelOf))
		(theorem F skvRelCons ((V M class)) #"skvRel (sxd_cons V M)" (with-dummies (i w x) 'skvRelOf))
		(theorem F skvRelFrom ((M class)) #"skvRel (sxd_from1 M)" (with-dummies (i w x) 'skvRelOf))
		(define (rel-eq r s p) `(!! skvRelEq i w ,r ,s ,p))
		(theorem F skvNoEx ((bound x set) (P (wff x)) (h #"~ P")) #"~ E. x P" '(mt (!! eex x (ax_mp h absurd)) (ax_mp tru notnot1)))
		(theorem F skvNoArgs ((G class) (i w set)) #"~ pr i w e. yb_args G mz"
			'(mt (bi1i (!! skvArgsAt x)) (!! skvNoEx x (mt anl skvNoMz))))
		(theorem F pub skv_argsNil ((G class)) #"yb_args G mz = mz"
			`(ax_mp tru ,(rel-eq 'skvRelArgs 'skvRelMz '(binthd (La1i skvNoArgs) (La1i skvNoMz)))))
		(theorem F pub skv_argsCons ((G N V M class)) #"skv_is G N V -> yb_args G (sxd_cons N M) = sxd_cons V (yb_args G M)"
			(rel-eq 'skvRelArgs 'skvRelCons
				`(ibid
					(exp ,(uses '(x) '(Lsyl (bi1i (!! skvArgsAt x)) anr)
						(split-ex '(Lsyl (bi1i (!! sxd_consAt j)) anrl)
							`(Lsyl (bi2i (!! sxd_consAt j)) (orld (iand ,(fst 'anr)
								(Lsyl skv_only (iand ,(up 3) (Lmpd ,(snd (at 2 1)) (Lsyl xElL (Lsyl xEq1 ,(snd 'anr)))))))))
							'(j)
							`(Lsyl (bi2i (!! sxd_consAt j)) (orrd (Lsyl (!! iex j) (iand ,(fst 'anr)
								(Lsyl (bi2i (!! skvArgsAt x)) (Lsyl (!! iex x) (iand ,(snd 'anr) ,(snd (at 2 1))))))))))))
					(exp ,(split-ex '(Lsyl (bi1i (!! sxd_consAt j)) anr)
						`(Lsyl (bi2i (!! skvArgsAt x)) (!! opsUse n (Lsyl skv_name ,(up 2)) ,(put-as 'x V
							`(iand (Lsyl (bi2i (!! sxd_consAt j)) (orld (iand ,(fst (at 3 1)) (mEqTrd anr ,(at 2 1)))))
								(mpbird (Lsyl skrElL ,(cong2 `(mEqTrd anr ,(at 2 1)) (snd (at 3 1)))) (Lsyl skv_val ,(up 4)))))))
						'(j)
						(uses '(x) '(Lsyl (bi1i (!! skvArgsAt x)) anrr)
							`(Lsyl (bi2i (!! skvArgsAt x)) (Lsyl (!! iex x)
								(iand (Lsyl (bi2i (!! sxd_consAt j)) (orrd (Lsyl (!! iex j) (iand ,(fst (at 2 1)) ,(fst 'anr))))) ,(snd 'anr))))))))))
		(theorem F pub skv_argsFrom ((G M class)) #"yb_args G (sxd_from1 M) = sxd_from1 (yb_args G M)"
			`(ax_mp tru ,(rel-eq 'skvRelArgs 'skvRelFrom
				`(ibid
					(exp ,(uses '(x) '(Lsyl (bi1i (!! skvArgsAt x)) anr)
						(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anrl)
							`(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(fst 'anr)
								(Lsyl (bi2i (!! skvArgsAt x)) (Lsyl (!! iex x) (iand ,(snd 'anr) ,(snd (at 2 1)))))))))))
					(exp ,(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anr)
						(uses '(x) '(Lsyl (bi1i (!! skvArgsAt x)) anrr)
							`(Lsyl (bi2i (!! skvArgsAt x)) (Lsyl (!! iex x)
								(iand (Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(fst (at 2 1)) ,(fst 'anr)))) ,(snd 'anr)))))))))))

		(theorem F pub skv_typesNil () #"yb_types mz = mz"
			`(ax_mp tru ,(rel-eq 'skvRelTypes 'skvRelMz
				'(binthd (La1i (mt (bi1i (!! skvTypesAt x)) (!! skvNoEx x skvNoMz))) (La1i skvNoMz)))))
		# the entries of these maps that are pairs
		(define (pair-at at)
			`(ax_mp tru @ !! opsUse w (La1i (xSetP ,V ,V)) @
				bitrd (Lsyl skrElL (Lsyl xEq2 (opsSym anr))) @ bitrd (La1i ,at) ,(if (eq? (cadr at) 'sxd_consAt)
					'(oreqd (aneq2d (Lsyl Teqeq1 anr)) (!! exeqd j (aneq2d (Lsyl skrElL (Lsyl xEq2 anr)))))
					'(!! exeqd j (aneq2d (Lsyl skrElL (Lsyl xEq2 anr)))))))
		(theorem F skvConsPair ((V M class) (i t y set) (bound j set))
			#"pr i (pr t y) e. sxd_cons V M <-> i = mz /\ pr t y = V \/ E. j (i = ms j /\ pr j (pr t y) e. M)" (pair-at '(!! sxd_consAt j)))
		(theorem F skvFromPair ((M class) (i t y set) (bound j set))
			#"pr i (pr t y) e. sxd_from1 M <-> E. j (i = ms j /\ pr j (pr t y) e. M)" (pair-at '(!! sxd_from1At j)))
		(theorem F skvTypesCons ((t x set) (M class)) #"yb_types (sxd_cons (pr t x) M) = sxd_cons t (yb_types M)"
			`(ax_mp tru ,(rel-eq 'skvRelTypes 'skvRelCons
				`(ibid
					(exp ,(uses '(y) '(Lsyl (bi1i (!! skvTypesAt y)) anr)
						(split-ex '(Lsyl (bi1i (!! skvConsPair j)) anr)
							`(Lsyl (bi2i (!! sxd_consAt j)) (orld (iand ,(fst 'anr) ,(fst `(xInjD ,V ,V ,V ,V ,(snd 'anr))))))
							'(j)
							`(Lsyl (bi2i (!! sxd_consAt j)) (orrd (Lsyl (!! iex j) (iand ,(fst 'anr)
								(Lsyl (bi2i (!! skvTypesAt y)) (Lsyl (!! iex y) ,(snd 'anr))))))))))
					(exp ,(split-ex '(Lsyl (bi1i (!! sxd_consAt j)) anr)
						`(Lsyl (bi2i (!! skvTypesAt y)) ,(put-as 'y V
							`(Lsyl (bi2i (!! skvConsPair j)) (orld (iand ,(fst '(Lsyl anr anl)) ,(cong2 (snd '(Lsyl anr anl)) 'anr))))))
						'(j)
						(uses '(y) '(Lsyl (bi1i (!! skvTypesAt y)) anrr)
							`(Lsyl (bi2i (!! skvTypesAt y)) (Lsyl (!! iex y)
								(Lsyl (bi2i (!! skvConsPair j)) (orrd (Lsyl (!! iex j) (iand ,(fst (at 2 1)) anr)))))))))))))
		(theorem F skvTypesConsEq ((T X T2 X2 M class)) #"T = T2 /\ X = X2 -> yb_types (sxd_cons (pr T X) M) = yb_types (sxd_cons (pr T2 X2) M)" (proof (by congr)))
		(theorem F pub skv_typesCons ((T X M class)) #"xSet T /\ xSet X -> yb_types (sxd_cons (pr T X) M) = sxd_cons T (yb_types M)"
			`(!! opsUse t anl @ !! opsUse x anlr @
				mEqTrd (Lsyl skvTypesConsEq (iand (opsSym anlr) (opsSym anr))) @ mEqTrd (La1i skvTypesCons) (sylc sxd_consEq anlr ,refl)))
		(theorem F pub skv_typesFrom ((M class)) #"yb_types (sxd_from1 M) = sxd_from1 (yb_types M)"
			`(ax_mp tru ,(rel-eq 'skvRelTypes 'skvRelFrom
				`(ibid
					(exp ,(uses '(y) '(Lsyl (bi1i (!! skvTypesAt y)) anr)
						(uses '(j) '(Lsyl (bi1i (!! skvFromPair j)) anr)
							`(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(fst 'anr) (Lsyl (bi2i (!! skvTypesAt y)) (Lsyl (!! iex y) ,(snd 'anr)))))))))
					(exp ,(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anr)
						(uses '(y) '(Lsyl (bi1i (!! skvTypesAt y)) anrr)
							`(Lsyl (bi2i (!! skvTypesAt y)) (Lsyl (!! iex y) (Lsyl (bi2i (!! skvFromPair j)) (Lsyl (!! iex j) (iand ,(fst (at 2 1)) anr))))))))))))

		(theorem F pub skv_okNil ((G class)) #"yb_argsOk G mz"
			(with-dummies (v) '(ax_mp tru (iand (!! iald i @ !! iald x @ La1i (ax_mp skvNoMz absurd))
				(!! iald i @ !! iald x @ !! iald y @ La1i (ax_mp skvNoMz absurd))))))
		(theorem F skvOkHas ((G A class) (bound i x v set)) #"yb_argsOk G A /\ pr i x e. A -> E. v pr x v e. G"
			(with-dummies (y) '(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal i) (Lsyl anl anl))))))
		(theorem F skvOkOne ((G A class) (bound i x y set)) #"(yb_argsOk G A /\ pr i x e. A) /\ pr i y e. A -> x = y"
			(with-dummies (v) '(Lmpd anr (Lmpd anlr (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal i) (Lsyl anr anll))))))))
		(theorem F skvOkI ((Q wff) (G A class) (bound i x y v set) (h #"(Q /\ pr i x e. A) -> E. v pr x v e. G")
				(k #"(Q /\ pr i x e. A) /\ pr i y e. A -> x = y"))
			#"Q -> yb_argsOk G A"
			'(iand (!! iald i @ !! iald x @ exp h) (!! iald i @ !! iald x @ !! iald y @ exp @ exp k)))
		(theorem F pub skv_okCons ((G N V M class)) #"skv_is G N V /\ yb_argsOk G M -> yb_argsOk G (sxd_cons N M)"
			(let ((first '(Lsyl (bi1i (!! sxd_consAt j)) anr)))
				`(!! skvOkI i x y v
					,(split-ex first
						`(!! opsUse u (Lsyl skv_set ,(fst (up 2))) ,(put-as 'v V
							`(mpbird (Lsyl skrElL ,(cong2 (snd (at 3 1)) `(mEqTrd anr ,(at 2 1)))) (Lsyl skv_val ,(fst (up 4))))))
						'(j) `(Lsyl (!! skvOkHas j x v) (iand ,(snd (up 2)) ,(snd 'anr))))
					,(split-ex '(Lsyl (bi1i (!! sxd_consAt j)) anlr)
						`(mEqTrd ,(snd 'anr) (opsSym (mpbid (Lsyl skvConsZero ,(fst 'anr)) ,(at 2 1))))
						'(j) `(Lsyl (!! skvOkOne j x y) (iand (iand ,(snd (up 3)) ,(snd 'anr)) (mpbid (Lsyl skvConsUp ,(fst 'anr)) ,(at 2 1))))))))
		(theorem F pub skv_okFrom ((G M class)) #"yb_argsOk G M -> yb_argsOk G (sxd_from1 M)"
			`(!! skvOkI i x y v
				,(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anr) `(Lsyl (!! skvOkHas j x v) (iand ,(up 2) ,(snd 'anr))))
				,(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anlr)
					`(Lsyl (!! skvOkOne j x y) (iand (iand ,(up 3) ,(snd 'anr)) (mpbid (Lsyl skvFromUp ,(fst 'anr)) ,(at 2 1)))))))

		(theorem F skvNoOne1 ((M class) (o set)) #"~ pr u1 o e. sxd_from1 (sxd_from1 M)"
			`(ax_mp ,(wits `((i ,(num 0)) (y ,(num 1)))
				`(sylc absurd (Lsyl (!! skvNoSuc j) ,(at 2 1)) (Lsyl (bi1i (!! sxd_from1At j))
					(mpbid (Lsyl skvFromUp (mEqTrd anr (opsSym (mEqTrd (Lsyl Tsuceq ,(at 2 1)) (La1i (Teqcom Tb10))))))
						(Lmpd ,(up 2) (Lsyl xElL (Lsyl xEq1 (opsSym anr)))))))) inot))
		(theorem F pub skv_noOne ((M class) (bound o set)) #"~ E. o pr u1 o e. sxd_from1 (sxd_from1 M)" '(!! skvNoEx o skvNoOne1))
		(theorem F skvRelSet ((G N V class)) #"skvRel (yb_set G N V)" (with-dummies (i w) 'skvRelOf))
		(define one '(La1i (Teqcom Tb10)))
		(theorem F skvTwoSuc ((i j k set)) #"i = ms j /\ j = ms k -> ~ i = u1"
			`(mtd (mtbird (Lsyl Teqeq1 anr) (La1i skvMsNe))
				(exp ,(wits `((z ,(num 0)))
					`(mEqTrd (Lsyl (bi1i skvMsInj) (mEqTrd (opsSym ,(fst (fst 'anl))) (mEqTrd ,(snd 'anl) (mEqTrd (opsSym ,one) (Lsyl Tsuceq (opsSym anr)))))) anr)))))
		(theorem F skvSetOne ((B W class)) #"yb_set (sxd_from1 (sxd_from1 B)) u1 W = sxd_from1 (sxd_cons W B)"
			`(ax_mp tru ,(rel-eq 'skvRelSet 'skvRelFrom
				`(ibid
					(exp ,(split '(Lsyl (bi1i skvSetAt) anr)
						`(Lsyl (bi2i (!! sxd_from1At j)) ,(put-as 'j (num 0)
							`(iand (mEqTrd ,(fst (at 2 1)) (mEqTrd (opsSym ,one) (Lsyl Tsuceq (opsSym anr))))
								(mpbird (Lsyl skvConsZero anr) ,(snd (at 2 1))))))
						(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anrr)
							(uses '(k) '(Lsyl (bi1i (!! sxd_from1At k)) anrr)
								`(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(fst (at 2 1))
									(Lsyl (bi2i (!! sxd_consAt k)) (orrd (Lsyl (!! iex k) anr))))))))))
					(exp ,(uses '(j) '(Lsyl (bi1i (!! sxd_from1At j)) anr)
						`(Lsyl (bi2i skvSetAt) ,(split-ex '(Lsyl (bi1i (!! sxd_consAt k)) anrr)
							`(orld (iand (mEqTrd ,(fst (at 2 1)) (mEqTrd (Lsyl Tsuceq ,(fst 'anr)) ,one)) ,(snd 'anr)))
							'(k)
							`(orrd (iand (Lsyl skvTwoSuc (iand ,(fst (at 2 1)) ,(fst 'anr)))
								(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(fst (at 2 1))
									(Lsyl (bi2i (!! sxd_from1At k)) (Lsyl (!! iex k) anr)))))))))))))))
		(theorem F skvSetEqMap ((G G2 N V class)) #"G = G2 -> yb_set G N V = yb_set G2 N V" (proof (by congr)))
		(theorem F pub skv_newArgs ((G M O class))
			#"yo_newArgs G (sxd_from1 (sxd_from1 M)) O = sxd_from1 (sxd_cons (pr yo_any (yo_ofObj O)) (yb_args G M))"
			'(Teqtr (ax_mp (Teqtr skv_argsFrom (ax_mp skv_argsFrom sxd_from1Eq)) skvSetEqMap) skvSetOne))
))
