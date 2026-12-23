(define-library (model yair link widen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq)
		(only (model yair link match) out-set)
		(only (model yair link rel) state-set wait-set types-set at-set ans-set ans-end or-in or-cases n-fits)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link run) F) model/yair/link/run:))
	(export F)
	(begin
		(define F (unit "model/yair/link/widen"))
		(import-unit F model/yair/link/run:F)
		(define (str . xs) (foldr string-append "" xs))
		(def F yl_part ((N X Q R M Y O S class) (dummy b c s x set)) wff
			#"A. b ((E. s E. c pr b (pr s c) e. N) -> A. s A. c (pr b (pr s c) e. N <-> pr b (pr s c) e. M)) /\ A. c ((E. b E. s pr b (pr s c) e. N) -> (c ec. X <-> c ec. Y) /\ A. x ((pr c x e. Q <-> pr c x e. O) /\ (pr c x e. R <-> pr c x e. S)))")
		(def F local ylWide ((P N X Q R M Y O S class) (dummy b s c k set)) wff
			#"yl_part N X Q R M Y O S /\ (A. b A. s A. c (pr b (pr s c) e. M -> ~ yl_has P b) /\ E. k pr mz (pr mz k) e. P)")
		(def F local ylLive ((T class) (dummy h m g k set)) wff #"T = mz \/ E. h E. m E. g E. k (T = yo_state h m g k /\ yl_fun g)")
		(def F local ylId ((dummy x p s set)) class #"{x | E. p E. s x = pr p (pr s p)}")
		(def F local ylName ((N B class) (dummy s c set)) wff #"E. s E. c pr B (pr s c) e. N")
		(define F (congr-lemmas F '((ylName 2 #t) (ylLive 1 #t))))
		(define eq '(bi2i mSetEq))
		(define has-b `(Lsyl congr_yl_has (iand ,same ,eq)))

		# The parts of `yl_part`, a contract of `N` by its row
		(theorem F ylPartAt ((N X Q R M Y O S class) (bound b c s x set)) #"yl_part N X Q R M Y O S <-> A. b ((E. s E. c pr b (pr s c) e. N) -> A. s A. c (pr b (pr s c) e. N <-> pr b (pr s c) e. M)) /\ A. c ((E. b E. s pr b (pr s c) e. N) -> (c ec. X <-> c ec. Y) /\ A. x ((pr c x e. Q <-> pr c x e. O) /\ (pr c x e. R <-> pr c x e. S)))" '(ibii Lid Lid))
		(theorem F ylNameAt ((N class) (b set) (bound s c set)) #"ylName N b <-> E. s E. c pr b (pr s c) e. N" '(ibii Lid Lid))
		(theorem F ylNameI ((N T class) (b c set) (ht #"xSet T")) #"pr b (pr T c) e. N -> ylName N b"
			(named (put-as 's1 'ht (put-as 'c1 V `(sylc xElL (opsSym (Lsyl xEq2 ,(cong2 (at 2 1) (at 2 2)))) ,(up 2))))))
		(theorem F ylPartB0 ((N X Q R M Y O S class) (b s c set) (bound b0 s0 c0 x set))
			#"yl_part N X Q R M Y O S /\ ylName N b -> (pr b (pr s c) e. N <-> pr b (pr s c) e. M)"
			(let ((row (λ (p) `(bieqd (Lsyl ylElL ,p) (Lsyl ylElL ,p)))) (in-s `(Lsyl xEq2 (Lsyl xEq1 ,eq))) (in-c `(Lsyl xEq2 (Lsyl xEq2 ,eq))) (in-b `(Lsyl xEq1 ,eq)))
				`(Lmpd (Lsyl (bi1i (!! ylNameAt s0 c0)) anr)
					(Lsyl (imim2i (Lsyl (!! get c0 (bi1d ,(row in-c))) (!! get s0 (bi1d (!! aleqd c0 ,(row in-s))))))
						(Lsyl (!! get b0 (bi1d (imeqd (!! exeqd s0 (!! exeqd c0 (Lsyl ylElL ,in-b))) (!! aleqd s0 (!! aleqd c0 ,(row in-b))))))
							,(fst '(Lsyl (bi1i (!! ylPartAt b0 c0 s0 x)) anl)))))))
		(define (by-row to)
			(named (wits '((s ht)) (let ((e (λ (p) `(Lsyl xEq2 (Lsyl xEq1 ,p))))) `(sylc xElL ,(e 'anr) (,(car to) (Lsyl ylPartB0 ,(cadr to)) (sylc xElL ,(e '(opsSym anr)) ,(caddr to))))))))
		(theorem F ylPartUp ((N X Q R M Y O S T class) (b c set) (ht #"xSet T")) #"yl_part N X Q R M Y O S /\ pr b (pr T c) e. N -> pr b (pr T c) e. M"
			(by-row `(mpbid (iand ,(fst 'anl) (Lsyl (ylNameI ht) ,(snd 'anl))) ,(snd 'anl))))
		(theorem F ylPartDown ((N X Q R M Y O S T class) (b c set) (ht #"xSet T")) #"(yl_part N X Q R M Y O S /\ ylName N b) /\ pr b (pr T c) e. M -> pr b (pr T c) e. N"
			(by-row `(mpbird ,(fst 'anl) ,(snd 'anl))))
		(theorem F ylRowAt ((N class) (c set) (bound b s set)) #"ylRow N c <-> E. b E. s pr b (pr s c) e. N" '(ibii Lid Lid))
		(theorem F ylPartC0 ((N X Q R M Y O S class) (c x set) (bound b c0 s x0 set))
			#"yl_part N X Q R M Y O S /\ ylRow N c -> (c ec. X <-> c ec. Y) /\ ((pr c x e. Q <-> pr c x e. O) /\ (pr c x e. R <-> pr c x e. S))"
			(let* ((e (λ (p) `(bieqd (Lsyl ylElL ,p) (Lsyl ylElL ,p)))) (rows (λ (p) `(aneqd ,(e p) ,(e p)))))
				`(Lmpd (Lsyl (bi1i (!! ylRowAt b s)) anr)
					(Lsyl (!! get c0 (bi1d (imeqd (!! exeqd b (!! exeqd s (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq2 ,eq)))))
									(aneqd (bieqd xClel xClel) ,(rows `(Lsyl xEq1 ,eq))))))
						(Lsyl (!! alimi c0 (imim2i (ax_mp (!! get x0 (bi1d ,(rows `(Lsyl xEq2 ,eq)))) anim2))) ,(snd '(Lsyl (bi1i (!! ylPartAt b c0 s x0)) anl)))))))
		(define (contract k side)
			(named (wits `((x ,k)) `(mpbid (bieqd (Lsyl ylElL (Lsyl xEq2 anr)) (Lsyl ylElL (Lsyl xEq2 anr))) (Lsyl ,(side (snd 'ylPartC0)) anl)))))
		(theorem F ylPartX ((N X Q R M Y O S class) (c set)) #"yl_part N X Q R M Y O S /\ ylRow N c -> (c ec. X <-> c ec. Y)" (named (fst '(!! ylPartC0 c0))))
		(theorem F ylPartQ ((N X Q R M Y O S K class) (c set) (hk #"xSet K")) #"yl_part N X Q R M Y O S /\ ylRow N c -> (pr c K e. Q <-> pr c K e. O)" (contract 'hk fst))
		(theorem F ylPartR ((N X Q R M Y O S K class) (c set) (hk #"xSet K")) #"yl_part N X Q R M Y O S /\ ylRow N c -> (pr c K e. R <-> pr c K e. S)" (contract 'hk snd))

		# Bodies. The parts of `ylWide` from P
		(define (w-part p) (fst p))
		(define wide-class '(P N X Q R M Y O S class))
		(theorem F ylWideNo ((P N X Q R M Y O S class) (b s c set) (W wff)) #"ylWide P N X Q R M Y O S -> yl_has P b -> pr b (pr s c) e. M -> W"
			(let ((row (λ (p) `(Lsyl ylElL ,p))))
				(named `(exp @ exp @ sylc absurd
						(Lmpd anr (Lsyl (!! get c0 (bi1d (imeq1d ,(row `(Lsyl xEq2 (Lsyl xEq2 ,eq))))))
								(Lsyl (!! get s0 (bi1d (!! aleqd c0 (imeq1d ,(row `(Lsyl xEq2 (Lsyl xEq1 ,eq)))))))
									(Lsyl (!! get b0 (bi1d (!! aleqd s0 (!! aleqd c0 (imeqd ,(row `(Lsyl xEq1 ,eq)) (noteqd ,has-b)))))) ,(fst (snd (fst 'anl)))))))
						anlr))))
		(theorem F ylWideUp ((P N X Q R M Y O S K class) (b set) (hk #"xSet K"))
			#"ylWide P N X Q R M Y O S /\ pr b K e. yl_open P N -> pr b K e. yl_open P M"
			(named (split-ex `(Lsyl (!! ylOpenE s1 c1 hk) anr) `(Lsyl (ylOpenL ,(pS V 'hk)) anr) '(s1 c1)
				`(sylc xElL (Lsyl xEq2 (opsSym ,(fst 'anr))) (Lsyl (ylOpenR ,V) (Lsyl (ylPartUp ,V) (iand ,(w-part (fst 'anl)) ,(snd 'anr))))))))
		(theorem F ylWideDown ((P N X Q R M Y O S K class) (b set) (hk #"xSet K"))
			#"(ylWide P N X Q R M Y O S /\ yl_has (yl_open P N) b) /\ pr b K e. yl_open P M -> pr b K e. yl_open P N"
			(named (split-ex `(Lsyl (!! ylOpenE s1 c1 hk) anr) `(Lsyl (ylOpenL ,(pS V 'hk)) anr) '(s1 c1)
				(uses '(x1) `(Lsyl (!! ylHasE x1) ,(snd (fst 'anl)))
					(split-ex `(Lsyl (!! ylOpenE s2 c2 ,V) anr)
						`(Lmpd ,(snd (at 3 1)) (Lmpd (Lsyl (yoHasI ,V) anr) (Lsyl ylWideNo ,(fst (fst (up 3))))))
						'(s2 c2)
						`(sylc xElL (Lsyl xEq2 (opsSym ,(fst (at 3 1)))) (Lsyl (ylOpenR ,V)
								(Lsyl (ylPartDown ,V) (iand (iand ,(w-part (fst (fst (up 3)))) (Lsyl (ylNameI ,V) ,(snd 'anr))) ,(snd (at 3 1)))))))))))

		# The match of 2 programs that have the same bodies
		(theorem F ylIdAt ((x set) (bound p s set)) #"x ec. ylId <-> E. p E. s x = pr p (pr s p)" '(!! mBeta x1 (!! exeqd p (!! exeqd s (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F ylIdI ((p s set)) #"T. -> pr p (pr s p) e. ylId"
			(named (wits `((x ,(vars 3))) `(Lsyl (!! ylMemR x) (iand anr (Lsyl (bi2i (!! ylIdAt p1 s1))
							,(put-as 'p1 V (put-as 's1 V `(mEqTrd ,(at 3 1) (opsSym ,(cong2 (at 3 2) (cong2 (at 3 3) (at 3 2)))))))))))))
		(theorem F ylIdE ((A class) (p q set) (ha #"xSet A")) #"pr p (pr A q) e. ylId -> p = q"
			(named (wits `((x ,(pS V 'ha V))) (uses '(p1 s1) `(Lsyl (bi1i (!! ylIdAt p1 s1)) (Lsyl ylMem (iand anr anl)))
				(let* ((e (inj V (pS 'ha V) V (vars 2) (tr2 (snd (up 1)) 'anr))) (f (inj 'ha V V V (snd e))))
					`(mEqTrd ,(fst e) (opsSym ,(snd f))))))))
		(define (match-of row)
			`(Lsyl (bi2i (!! yoMatchAt b s q p)) @ !! iald b @ !! iald s @ !! iald q @ exp @ exp
				(Lsyl (!! ylPutP p ,V) (iand ,row (La1i (ax_mp tru ylIdI))))))
		(theorem F ylMatchDown ((P N X Q R M Y O S class)) #"ylWide P N X Q R M Y O S -> yl_match (yl_open P M) (yl_open P N) ylId"
			(match-of `(Lsyl (ylWideDown ,(vars 2)) Lid)))
		(theorem F ylMatchUp ((P N X Q R M Y O S class)) #"ylWide P N X Q R M Y O S -> yl_match (yl_open P N) (yl_open P M) ylId"
			(match-of `(Lsyl (ylWideUp ,(vars 2)) (iand anll anr))))

		# States
		(theorem F ylLiveI ((T class) (h m g k set)) #"T = yo_state h m g k /\ yl_fun g -> ylLive T"
			(named `(orrd ,(put-as 'h1 V (put-as 'm1 V (put-as 'g1 V (put-as 'k1 V
				`(iand (mEqTrd ,(fst (up 4)) (opsSym ,(state-eq (at 4 1) (at 4 2) (at 4 3) (at 4 4)))) (mpbird (Lsyl congr_yl_fun ,(at 4 3)) ,(snd (up 4)))))))))))
		(theorem F ylEndsSame ((k r o set)) #"yl_ends k r o ylId -> o = r /\ ylLive r"
			(named (el 'Lid (el-or
				(el-and (el-or (leaf `(iand ,(at 2 1) (orld anr)))
					(el-ex '(h1 m1 g1 p1) (leaf `(iand ,(at 2 1) (Lsyl ylLiveI (iand ,(fst (fst 'anr)) ,(snd 'anr))))))))
				(el-ex '(h1 m1 g1 p1 w1) (leaf
					(let ((r (fst (fst 'anr))))
						`(iand (mEqTrd ,(snd (fst 'anr)) (mEqTrd ,(state-eq same same same `(Lsyl (ylIdE ,types-set) ,(snd (snd 'anr)))) (opsSym ,r)))
							(Lsyl ylLiveI (iand ,r ,(fst (snd 'anr))))))))))))
		(define (same-end p) (uses '(o) p `(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(fst `(Lsyl ylEndsSame ,(snd 'anr))))) ,(fst 'anr)) ,(snd `(Lsyl ylEndsSame ,(snd 'anr))))))

		# Steps of the program itself, calls, and answers; UP is from the small interface to the large one
		(theorem F ylOwnUp ((P N X Q R M Y O S class) (h m g k e r set))
			#"(ylWide P N X Q R M Y O S /\ yl_fun g) /\ pr (yo_state h m g k) (pr e r) e. yo_step (yl_open P N) -> pr (yo_state h m g k) (pr e r) e. yo_step (yl_open P M) /\ ylLive r"
			(named (same-end `(Lsyl (!! yl_stepTo b o)
					(iand (iand (iand (Lsyl ylMatchUp anll) ,(snd 'anl))
							(Lmpd (Lsyl (!! ylUses b) (iand ,(snd 'anl) anr))
								(!! alimd b (exp (exp ,(uses '(x) `(Lsyl (!! ylHasE x) (Lmpd anr ,(snd 'anl)))
												`(Lsyl (yoHasI ,V) (Lsyl (ylWideUp ,V) (iand ,(fst (fst (up 3))) anr)))))))))
						anr)))))
		(theorem F ylOwnDown ((P N X Q R M Y O S class) (h m g k d q e r set))
			#"((ylWide P N X Q R M Y O S /\ yl_fun g) /\ pr (yo_state h m g k) (pr d q) e. yo_step (yl_open P N)) /\ pr (yo_state h m g k) (pr e r) e. yo_step (yl_open P M) -> pr (yo_state h m g k) (pr e r) e. yo_step (yl_open P N) /\ ylLive r"
			(named (same-end `(Lsyl (!! yl_stepTo b o)
					(iand (iand (iand (Lsyl ylMatchDown ,(fst (fst 'anl))) ,(snd (fst 'anl))) (Lsyl (!! ylUses b) (iand ,(snd (fst 'anl)) ,(snd 'anl)))) anr)))))
		(define (row-of d) `(Lsyl (ylRowI ,types-set) ,d))
		(define (x-eq p) `(oreqd (aneq1d ,p) (aneq1d (noteqd ,p))))
		(theorem F ylOutWide ((P N X Q R M Y O S class) (h m g k e r set))
			#"ylWide P N X Q R M Y O S /\ ylOut N X Q h m g k e r -> ylOut M Y O h m g k e r"
			(named (el 'anr (el-ex '(b1 c1) (el-and (leaf
				(let ((con (λ (f) `(Lsyl ,f (iand ,(w-part (fst (up 2))) ,(row-of (snd (at 2 1))))))))
					(ex '(b1 c1)
						`(iand (iand ,(fst (at 2 1)) (Lsyl (ylPartUp ,types-set) (iand ,(w-part (fst (up 2))) ,(snd (at 2 1)))))
							(iand (mpbid ,(con `(ylPartQ ,(pS at-set V))) ,(fst 'anr)) (mpbid ,(x-eq (con 'ylPartX)) ,(snd 'anr))))))))))))
		(theorem F ylOutNarrow ((P N X Q R M Y O S class) (h m g k d q e r set))
			#"(ylWide P N X Q R M Y O S /\ ylOut N X Q h m g k d q) /\ ylOut M Y O h m g k e r -> ylOut N X Q h m g k e r"
			(named (el 'anr (el-ex '(b1 c1) (el-and (leaf
				(el (snd (fst (up 2))) (el-ex '(b2 c2) (leaf
					(let ((w (w-part (fst (fst (up 3))))) (b (snd (inj (num 13) V (num 13) V (tr2 (fst (fst 'anr)) (fst (at 3 1)))))))
						(note `(Lsyl (ylPartDown ,types-set) (iand (iand ,w (mpbid (Lsyl congr_ylName ,(iands same b)) (Lsyl (ylNameI ,types-set) ,(snd (fst 'anr))))) ,(snd (at 3 1))))
							(let ((con (λ (f) `(Lsyl ,f (iand ,(list 'Lsyl w 'anl) ,(row-of 'anr))))))
								(ex '(b1 c1)
									`(iand (iand ,(fst (at 4 1)) anr)
										(iand (mpbird ,(con `(ylPartQ ,(pS at-set V))) ,(fst (at 4 2))) (mpbird ,(x-eq (con 'ylPartX)) ,(snd (at 4 2))))))))))))))))))
		(theorem F ylOutLive ((N X Q class) (h m g k e r set)) #"yl_fun g /\ ylOut N X Q h m g k e r -> ylLive r"
			(named (el 'anr (el-ex '(b1 c1) (leaf
				(split (snd (snd 'anr)) `(orld ,(snd 'anr))
					(wits `((k2 ,wait-set)) `(Lsyl ylLiveI (iand (mEqTrd ,(snd (at 3 2)) ,(state-eq same same same '(opsSym anr))) ,(fst (up 3)))))))))))
		(define (back-of side) `(Lsyl (bi2i (!! ylBackAt j q)) ,side))
		(theorem F ylBackWide ((P N X Q R M Y O S class) (g k i n a t set))
			#"ylWide P N X Q R M Y O S /\ yl_back (yl_open P N) g k i n a t -> yl_back (yl_open P M) g k i n a t"
			(named (el '(Lsyl (bi1i (!! ylBackAt j q)) anr) (el-and (el-ex '(j q) (leaf
				(back-of `(iand ,(at 2 1) ,(ex '(j q) `(iand (iand ,(fst (fst 'anr)) (Lsyl (ylWideUp ,(pS types-set V)) (iand ,(fst (up 2)) ,(snd (fst 'anr))))) ,(snd 'anr)))))))))))
		(theorem F ylBackNarrow ((P N X Q R M Y O S class) (g k i n a r set) (bound t set))
			#"(ylWide P N X Q R M Y O S /\ yl_fun g) /\ (E. t yl_back (yl_open P N) g k i n a t /\ yl_back (yl_open P M) g k i n a r) -> yl_back (yl_open P N) g k i n a r /\ ylLive r"
			(named (el `(Lsyl (bi1i (!! ylBackAt j q)) ,(snd 'anr)) (el-and (el-ex '(j q) (leaf
				(let ((at-j (fst (fst 'anr))))
					`(iand
						,(back-of `(iand ,(at 2 1) ,(ex '(j q)
									`(iand (iand ,at-j (Lsyl (ylWideDown ,(pS types-set V))
												(iand (iand ,(fst (fst (up 2))) (sylc (!! ylBackHas t) ,(fst (snd (up 2))) (iand ,(snd (fst (up 2))) ,at-j))) ,(snd (fst 'anr)))))
										,(snd 'anr)))))
						(Lsyl ylLiveI (iand ,(snd 'anr) ,(at 2 1)))))))))))
		(theorem F ylReadyWide ((P N X Q R M Y O S class) (c h m g set))
			#"(ylWide P N X Q R M Y O S /\ ylRow N c) /\ yl_ready (yl_open P N) R c (pr h m) g -> yl_ready (yl_open P M) S c (pr h m) g"
			(named `(Lsyl (bi2i (!! ylReadyAt f k i n a t)) @ !! iald f @ !! iald k @ !! iald i @ !! iald n @ !! iald a @ exp
				(Lmpd (Lmpd (mpbird (Lsyl (ylPartR ,ans-end) (iand ,(w-part (fst (fst 'anl))) ,(snd (fst 'anl)))) anr) (Lsyl (!! ylReadyE t) ,(snd 'anl)))
					(!! eximd t (exp (Lsyl ylBackWide (iand ,(fst (fst (up 2))) anr))))))))
		# A step of the program with the large interface, where the small one is not undefined, is a step with the small one
		(theorem F ylStepUp ((P N X Q R M Y O S class) (k e r set) (bound h m g set))
			#"(ylWide P N X Q R M Y O S /\ yl_fun g) /\ pr (yo_state h m g k) (pr e r) e. yl_step P N X Q R -> pr (yo_state h m g k) (pr e r) e. yl_step P M Y O S"
			(named (el '(Lsyl ylStepE anr) (el-or
				(leaf `(Lsyl ylStepY ,(fst `(Lsyl ylOwnUp (iand ,(fst (up 1)) anr)))))
				(leaf `(Lsyl (!! ylStepO h m g) (Lsyl ylOutWide (iand ,(fst (fst (up 1))) anr))))
				(el-ex '(b1 c1) (el-and (el-and (el-ex '(k1 i1 n1 a1) (leaf
					(let* ((w (fst (fst (up 3)))) (row (row-of (snd (at 3 1)))))
						`(Lsyl (!! ylStepA h m g)
							,(ex '(b1 c1)
								`(iand (iand ,(fst (at 3 1)) (Lsyl (ylPartUp ,types-set) (iand ,(w-part w) ,(snd (at 3 1)))))
									(iand (Lsyl ylReadyWide (iand (iand ,w ,row) ,(at 3 2)))
										,(ex '(k1 i1 n1 a1)
											`(iand (mpbid (Lsyl (ylPartR ,ans-end) (iand ,(w-part w) ,row)) ,(fst 'anr)) (Lsyl ylBackWide (iand ,w ,(snd 'anr)))))))))))))))))))
		(theorem F ylAnsNarrow ((P N X Q R M Y O S class) (h m g k d q e r set))
			#"((ylWide P N X Q R M Y O S /\ yl_fun g) /\ ylAns (yl_open P N) N R h m g k d q) /\ ylAns (yl_open P M) M S h m g k e r -> ylAns (yl_open P N) N R h m g k e r /\ ylLive r"
			(named (el 'anr (el-ex '(b1 c1) (el-and (el-and (el-ex '(k1 i1 n1 a1) (leaf
				(el (snd (fst (up 3))) (el-ex '(b2 c2) (leaf
					(let*
						((w (λ (d) (fst (fst (fst (up d)))))) (k-eq (fst (at 4 1))) (bc (inj V V V V (snd (inj (num 14) (vars 2) (num 14) (vars 2) (tr2 (fst (fst 'anr)) k-eq))))))
						(note `(Lsyl (ylPartDown ,types-set) (iand (iand ,(w-part (w 4)) (mpbid (Lsyl congr_ylName ,(iands same (fst bc))) (Lsyl (ylNameI ,types-set) ,(snd (fst 'anr))))) ,(snd (at 4 1))))
							(note `(mpbird (Lsyl (ylPartR ,ans-end) (iand ,(w-part (w 5)) ,(row-of 'anr))) ,(fst (at 5 3)))
								(let ((ready `(mpbid (Lsyl congr_yl_ready ,(iands same same (list 'Lsyl (snd bc) (up 2)) same same)) ,(fst (snd (at 6 4))))))
									(note `(Lsyl (!! ylBackNarrow t1) (iand (iand ,(w 6) ,(snd (fst (fst (up 6))))) (iand (sylc (!! ylReadyE t1) ,ready anr) ,(snd (at 6 3)))))
										`(iand
											,(ex '(b1 c1) `(iand (iand ,(fst (at 7 1)) ,(at 7 5)) (iand ,(list 'Lsyl ready 'anl)
														,(ex '(k1 i1 n1 a1) `(iand ,(at 7 6) ,(fst 'anr))))))
											,(snd 'anr))))))))))))))))))
		(theorem F ylStepDown ((P N X Q R M Y O S class) (k d q e r set) (bound h m g set))
			#"((ylWide P N X Q R M Y O S /\ yl_fun g) /\ pr (yo_state h m g k) (pr d q) e. yl_step P N X Q R) /\ pr (yo_state h m g k) (pr e r) e. yl_step P M Y O S -> pr (yo_state h m g k) (pr e r) e. yl_step P N X Q R /\ ylLive r"
			(let ((all (fst (fst (up 1)))) (small (snd (fst (up 1)))) (large (snd (up 1))) (in (λ (rule) `(iand (Lsyl ,rule ,(fst 'anr)) ,(snd 'anr)))))
				(named (el `(Lsyl ylStepE ,(snd 'anl)) (el-or
					(leaf (el `(Lsyl ylStepE ,large) (el-or
						(leaf (note `(Lsyl ylOwnDown (iand (iand ,(list 'Lsyl all 'anl) ,(at 2 1)) anr)) (in 'ylStepY)))
						(el-ex '(b1 c1) (leaf `(Lsyl (ylNoYo ,V) (iand (orld ,(fst (fst 'anr))) ,(at 2 1)))))
						(el-ex '(b1 c1) (leaf `(Lsyl (ylNoYo ,(vars 2)) (iand (orrd ,(fst (fst 'anr))) ,(at 2 1))))))))
					(leaf (uses '(b1 c1) 'anr
						(note `(Lsyl ylOutNarrow (iand (iand ,(list 'Lsyl (fst all) 'anl) ,(at 2 1)) (Lsyl ylStepOut (iand ,(fst (fst 'anr)) ,(list 'Lsyl large 'anl)))))
							`(iand (Lsyl (!! ylStepO h m g) anr) (Lsyl ylOutLive (iand ,(list 'Lsyl (snd all) (up 2)) anr))))))
					(leaf (uses '(b1 c1) 'anr
						(note `(Lsyl ylAnsNarrow (iand (iand ,(list 'Lsyl all 'anl) ,(at 2 1)) (Lsyl (ylStepWait ,(vars 2)) (iand ,(fst (fst 'anr)) ,(list 'Lsyl large 'anl)))))
							(in '(!! ylStepA h m g))))))))))

		# The same of any state that a run can be in
		(theorem F ylLiveTo ((P N X Q R M Y O S class) (s e t set))
			#"((ylWide P N X Q R M Y O S /\ ylLive s) /\ ~ run_ub (yl_step P N X Q R) s) /\ pr s (pr e t) e. yl_step P M Y O S -> pr s (pr e t) e. yl_step P N X Q R /\ ylLive t"
			(named (el (snd (fst 'anl)) (el-or (leaf `(Lsyl (ylStepMz ,(vars 2)) (iand anr ,(snd (up 1)))))
				(el-ex '(h m g k) (leaf (uses '(d q) `(Lsyl (!! ylDef d q) (iand ,(snd (fst (up 1))) ,(fst 'anr)))
					(let ((state (λ (d) `(Lsyl xEq1 ,(list 'Lsyl (fst 'anr) (up d))))))
						(note `(Lsyl (!! ylStepDown h m g) (iand (iand (iand ,(fst (fst (fst (up 2)))) ,(snd (at 2 1))) anr) (sylc xElL ,(state 1) ,(snd (up 2)))))
							`(iand (sylc xElL (opsSym ,(state 2)) ,(fst 'anr)) ,(snd 'anr)))))))))))
		(theorem F ylLiveOk ((P N X Q R M Y O S class) (s set))
			#"(ylWide P N X Q R M Y O S /\ ylLive s) /\ ~ run_ub (yl_step P N X Q R) s -> ~ run_ub (yl_step P M Y O S) s"
			(named (el (snd 'anl) (el-or (leaf `(inotda (sylc absurd ,(fst 'anr) ,(snd 'anl))))
				(el-ex '(h m g k) (leaf (uses '(d q) `(Lsyl (!! ylDef d q) (iand ,(snd (up 1)) ,(fst 'anr)))
					`(Lsyl (ylDefI ,(vars 2)) (sylc xElL (Lsyl xEq1 (opsSym ,(fst (at 2 1)))) (Lsyl (!! ylStepUp h m g) (iand (iand ,(fst (fst (up 2))) ,(snd (at 2 1))) anr)))))))))))

		(define GIVEN "(ylWide P N X Q R M Y O S /\\ yl_safe (yl_start P N) (yl_step P N X Q R))")
		(define AT "(ylUR (yl_start P N) (yl_step P N X Q R) s l /\\ ylLive s)")
		(def F local ylWJ ((P N X Q R class) (dummy y s l set)) class #"{y | E. s E. l (y = pr s l /\ (ylUR (yl_start P N) (yl_step P N X Q R) s l /\ ylLive s))}")
		(theorem F ylWJAt ((P N X Q R class) (y set) (bound s l set)) (str "y ec. ylWJ P N X Q R <-> E. s E. l (y = pr s l /\\ " AT ")") '(!! mBeta y1 (!! exeqd s (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(define (ok-at given at) `(iand (iand ,(fst given) ,(snd at)) (Lsyl ylURok (iand ,(snd given) ,(fst at)))))
		(theorem F ylWJS ((P N X Q R M Y O S class) (bound v w set))
			(str "(" GIVEN " /\\ v ec. ylWJ P N X Q R) /\\ iterEdge v w (run_step (yl_step P M Y O S)) -> w ec. ylWJ P N X Q R")
			(named (el `(Lsyl (bi1i (!! ylWJAt s l)) ,(snd 'anl)) (el-ex '(s l) (leaf
				(let ((ok (ok-at (fst (fst (up 1))) (snd 'anr))))
					(uses '(e t k) `(Lsyl (!! ylRunE e t k) (iand (iand (Lsyl ylLiveOk ,ok) ,(fst 'anr)) ,(snd (up 1))))
						(note `(Lsyl ylLiveTo (iand ,(list 'Lsyl ok 'anl) ,(fst (snd 'anr))))
							`(Lsyl (bi2i (!! ylWJAt t k)) ,(ex '(t k)
									`(iand ,(fst (at 3 2)) (iand (Lsyl ylURS (iand (iand ,(fst (snd (at 3 1))) ,(fst 'anr)) ,(snd (snd (at 3 2))))) ,(snd 'anr)))))))))))))
		# the same for a run without its history
		(def F local ylWK ((P N X Q R class) (dummy s l set)) class #"{s | E. l (ylUR (yl_start P N) (yl_step P N X Q R) s l /\ ylLive s)}")
		(theorem F ylWKAt ((P N X Q R class) (s set) (bound l set)) (str "s ec. ylWK P N X Q R <-> E. l " AT) `(!! mBeta s1 (!! exeqd l (aneqd (Lsyl congr_ylUR ,(iands same same eq same)) (Lsyl congr_ylLive ,eq)))))
		(theorem F ylWKS ((P N X Q R M Y O S class) (bound v w set))
			(str "(" GIVEN " /\\ v ec. ylWK P N X Q R) /\\ iterEdge v w (yl_next (yl_step P M Y O S)) -> w ec. ylWK P N X Q R")
			(named (el `(Lsyl (bi1i (!! ylWKAt l)) ,(snd 'anl)) (el-ex '(l) (leaf
				(uses '(e) `(Lsyl (bi1i (!! ylNextAt e)) ,(snd (up 1)))
					(note `(Lsyl ylLiveTo (iand ,(ok-at (fst (fst (up 2))) (at 2 1)) anr))
						(let ((go (λ (set how) `(Lsyl (bi2i (!! ylWKAt k)) ,(put-as 'k set `(iand (Lsyl ylURS (iand (iand ,(fst (at 5 1)) ,(fst (at 5 3))) ,how)) ,(snd (at 5 3))))))))
							(split '(La1i em) (go V `(orld (iand ,(at 5 4) anr))) (go (vars 2) `(orrd (iand ,(at 5 4) anr))))))))))))

		# The start
		(theorem F ylStartRow ((P N X Q R M Y O S class) (k set))
			#"ylWide P N X Q R M Y O S -> (pr mz (pr mz k) e. yl_open P N <-> pr mz (pr mz k) e. yl_open P M)"
			(named (wits `((b ,nil-set))
				(let*
					((b-eq (λ (d) (at d 1))) (body (pS nil-set V)) (to-b (λ (d p) `(sylc xElL (Lsyl xEq1 (opsSym ,(b-eq d))) ,p))) (off-b (λ (d p) `(sylc xElL (Lsyl xEq1 ,(b-eq d)) ,p))))
					`(ibid
						(exp ,(off-b 2 `(Lsyl (ylWideUp ,body) (iand ,(up 2) ,(to-b 2 'anr)))))
						(exp ,(uses '(k0) (snd (snd (up 2)))
								(off-b 3 `(Lsyl (ylWideDown ,body)
										(iand (iand ,(up 3) (Lsyl (yoHasI ,body) ,(to-b 3 `(Lsyl (ylOpenL ,(pS nil-set nil-set V)) anr)))) ,(to-b 3 (at 3 2))))))))))))
		(theorem F ylStartOf ((P N X Q R M Y O S class) (s set)) #"ylWide P N X Q R M Y O S /\ s ec. yl_start P M -> s ec. yl_start P N /\ ylLive s"
			(named (uses '(k) `(Lsyl (bi1i (!! ylStartAt k)) anr)
				`(iand
					(Lsyl (bi2i (!! ylStartAt k)) ,(ex '(k) `(iand (mpbird (Lsyl ylStartRow ,(fst (up 1))) ,(fst 'anr)) ,(snd 'anr))))
					,(wits `((h1 ylStoreSet) (m1 ,nil-set))
						`(Lsyl ylLiveI (iand (mEqTrd ,(snd (at 3 1)) (opsSym ,(state-eq (at 3 2) (at 3 3) (at 3 3) same)))
								(mpbird (Lsyl congr_yl_fun ,(at 3 3)) (La1i ylFunNone)))))))))
		(theorem F ylStartUp ((P N X Q R M Y O S class) (s set)) #"ylWide P N X Q R M Y O S /\ s ec. yl_start P N -> s ec. yl_start P M"
			(named (uses '(k) `(Lsyl (bi1i (!! ylStartAt k)) anr)
				`(Lsyl (bi2i (!! ylStartAt k)) ,(ex '(k) `(iand (mpbid (Lsyl ylStartRow ,(fst (up 1))) ,(fst 'anr)) ,(snd 'anr)))))))
		(define wide '(La1i (iani (iani part (iani names start)) safe)))
		(theorem F ylWideTr ((P N X Q R M Y O S class) (h set))
			(str GIVEN " /\\ h ec. traces (yl_start P M) (yl_step P M Y O S) -> h ec. traces (yl_start P N) (yl_step P N X Q R)")
			(named (el '(Lsyl (bi1i (!! xTracesAt s1 t1 x1 y1 n1)) anr) (el-ex '(s1 t1 x1 y1 n1) (leaf
				(note `(Lsyl ylStartOf (iand ,(fst (fst (up 1))) ,(fst (fst 'anr))))
					(uses '(s l)
						`(Lsyl (bi1i (!! ylWJAt s l)) (Lsyl (!! ioInd v w ylWJS) (iand
										(iand ,(fst (up 2)) (Lsyl (bi2i (!! ylWJAt s1 l1)) ,(ex '(s1) (put-as 'l1 nil-set
														`(iand (mEqTrd ,(fst (snd (fst (at 3 1)))) (Lsyl xEq2 (opsSym anr)))
															(iand (mpbird (Lsyl congr_ylUR ,(iands same same same 'anr)) (Lsyl ylURI ,(fst (at 3 2)))) ,(snd (at 3 2))))))))
										,(ex '(n1) (snd (at 2 1))))))
						(let ((e (inj V V V V (tr2 (snd (snd (fst (at 3 1)))) (fst 'anr)))))
							`(mpbird (Lsyl xClel ,(set-eq (snd e))) (Lsyl ylURtr ,(fst (snd 'anr))))))))))))
		(theorem F pub yl_partId ((N X Q R class)) #"yl_part N X Q R N X Q R"
			(named '(iani (!! ax_gen b (La1i (!! ax_gen s (!! ax_gen c biid)))) (!! ax_gen c (La1i (iani biid (!! ax_gen x (iani biid biid))))))))

		# `yl_or` where only 1 side can hold A
		(define (or-to l r) (let ((or `(!! ylOrAt z x ha))) `(ibid (exp ,(l or)) (exp ,(r or)))))
		(define (left or no) (split `(Lsyl (bi1i ,or) anr) 'anr `(sylc absurd (Lsyl ,no ,(up 2)) anr)))
		(theorem F ylOrL ((A X Y class) (G wff) (ha #"xSet A") (no #"G -> ~ A e. Y")) #"G -> (A e. X <-> A e. yl_or X Y)"
			(named (or-to (λ (or) `(Lsyl (bi2i ,or) (orld anr))) (λ (or) (left or 'no)))))
		(theorem F ylOrR ((A X Y class) (G wff) (ha #"xSet A") (no #"G -> ~ A e. X")) #"G -> (A e. Y <-> A e. yl_or X Y)"
			(named (or-to (λ (or) `(Lsyl (bi2i ,or) (orrd anr))) (λ (or) (split `(Lsyl (bi1i ,or) anr) `(sylc absurd (Lsyl no ,(up 2)) anr) 'anr)))))
		(theorem F ylOrLC ((X Y class) (c set) (G wff) (no #"G -> ~ c ec. Y")) #"G -> (c ec. X <-> c ec. yl_or X Y)"
			`(ibid (exp (Lsyl (bi2i ylOrC) (orld anr))) (exp ,(split '(Lsyl (bi1i ylOrC) anr) 'anr `(sylc absurd (Lsyl no ,(up 2)) anr)))))
		(theorem F ylOrRC ((X Y class) (c set) (G wff) (no #"G -> ~ c ec. X")) #"G -> (c ec. Y <-> c ec. yl_or X Y)"
			`(ibid (exp (Lsyl (bi2i ylOrC) (orrd anr))) (exp ,(split '(Lsyl (bi1i ylOrC) anr) `(sylc absurd (Lsyl no ,(up 2)) anr) 'anr))))

		# Names and contracts of `N1` and of N are apart
		(theorem F ylNameNo ((P1 P2 N1 X1 Q1 R1 N X Q R class) (b s c d r set) (W wff)) #"yl_names P1 P2 N1 X1 Q1 R1 N X Q R -> pr b (pr s c) e. N1 -> pr b (pr r d) e. N -> W"
			`(exp @ exp @ Lmpd (Lsyl (yoHasI ,(vars 2)) anr) (sylc ylFits2N ,(n-fits (fst 'anl)) (sylc ylFitsH ,(n-fits (fst 'anl)) ,(snd 'anl)))))
		(theorem F ylHasNot ((Q K class) (c set) (hk #"xSet K")) #"~ yl_has Q c -> ~ pr c K e. Q" '(con3 (yoHasI hk)))
		# `yl_part` from its 2 halves, in the context with the name b and with the contract c
		(define (part-of name-case contract-case)
			(named `(iand
				(!! iald b (exp (Lsyl (!! iald s (!! iald c ,name-case)) (iand anl (Lsyl (bi2i (!! ylNameAt s c)) anr)))))
				(!! iald c (exp (Lsyl ,contract-case (iand anl (Lsyl (bi2i (!! ylRowAt b s)) anr))))))))
		(define (says x q r) `(iand ,x (!! iald x (iand ,q ,r))))
		(define ROW (vars 3))
		(theorem F pub yl_partLeft ((P1 P2 N1 X1 Q1 R1 N X Q R class))
			#"yl_names P1 P2 N1 X1 Q1 R1 N X Q R -> yl_part N1 X1 Q1 R1 (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)"
			(let*
				((not `(Lsyl ylNotLo Lid)) (no (λ (p) `(Lsyl (ylHasNot ,V) ,p))))
				(part-of
					(uses '(s1 c1) '(Lsyl (bi1i (!! ylNameAt s1 c1)) anr)
						`(ylOrL ,ROW (inotda (Lmpd anr (sylc ylNameNo ,(fst (up 2)) ,(at 3 2))))))
					(says `(ylOrLC ,(fst (fst not))) `(ylOrL ,(vars 2) ,(no (snd (fst not)))) `(ylOrL ,(vars 2) ,(no (snd not)))))))
		(theorem F pub yl_partJoin ((P1 P2 N1 X1 Q1 R1 N X Q R M Y O S class))
			#"(yl_names P1 P2 N1 X1 Q1 R1 N X Q R /\ yl_own M Y O S) /\ yl_part M Y O S N X Q R -> yl_part (yl_or N1 M) (yl_or X1 Y) (yl_or Q1 O) (yl_or R1 S) (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)"
			(let*
				(# in the context G, the name or contract, and the row: of `N1`, or of M
					(names (λ (d) (fst (fst (up d))))) (own (λ (d) (snd (fst (up d))))) (part (λ (d) (snd (up d))))
						(up-row (λ (d row) `(Lsyl (ylPartUp ,V) (iand ,(part d) ,row))))
						(no (λ (p) `(Lsyl (ylHasNot ,V) ,p)))
						(both (λ (rule l r) `(bitr3d ,l ,r)))
						(row1 '(Lsyl (ylRowI xSetS) anr))
						(lo `(Lsyl ylNotLo (iand ,(names 3) ,row1)))
						(small `(Lsyl ylOther (iand (inotda ,(uses '(b2 s2) '(Lsyl (bi1i (!! ylRowAt b2 s2)) anr)
												`(Lmpd (Lsyl (ylRowI ,V) ,(up-row 5 'anr)) (sylc ylApartE ,(fst (snd (names 5))) (Lsyl (ylRowI ,V) ,(at 5 3))))))
									,(own 3))))
						(high `(Lsyl ylNotUp (iand ,(names 3) (Lsyl (ylRowI ,V) ,(up-row 3 'anr)))))
						(same-of (λ (rule) `(Lsyl ,rule (iand ,(part 3) ,row1)))))
				(part-of
					(uses '(s1 c1) '(Lsyl (bi1i (!! ylNameAt s1 c1)) anr)
						(split (or-cases ROW 'anr)
							(both 'l `(ylOrL ,ROW (inotda (Lmpd ,(up-row 4 'anr) (sylc ylNameNo ,(names 4) ,(at 4 3)))))
								`(ylOrL ,ROW (inotda (Lmpd anr (sylc ylNameNo ,(names 4) ,(at 4 3))))))
							`(bitr3d (ylOrR ,ROW (inotda (Lmpd ,(up-row 4 (at 4 3)) (sylc ylNameNo ,(names 4) anr))))
								(bitrd (Lsyl ylPartB0 (iand ,(part 3) (Lsyl (ylNameI ,V) anr)))
									(ylOrR ,ROW (inotda (Lmpd ,(up-row 4 (at 4 3)) (sylc ylNameNo ,(names 4) anr))))))))
					(uses '(b1 s1) '(Lsyl (bi1i (!! ylRowAt b1 s1)) anr)
						(split (or-cases ROW 'anr)
							(says
								(both 'l `(ylOrLC ,(fst (fst small))) `(ylOrLC ,(fst (fst lo))))
								(both 'l `(ylOrL ,(vars 2) ,(no (snd (fst small)))) `(ylOrL ,(vars 2) ,(no (snd (fst lo)))))
								(both 'l `(ylOrL ,(vars 2) ,(no (snd small))) `(ylOrL ,(vars 2) ,(no (snd lo)))))
							(says
								`(bitr3d (ylOrRC ,(fst (fst high))) (bitrd ,(same-of 'ylPartX) (ylOrRC ,(fst (fst high)))))
								`(bitr3d (ylOrR ,(vars 2) ,(no (snd (fst high)))) (bitrd ,(same-of `(ylPartQ ,V)) (ylOrR ,(vars 2) ,(no (snd (fst high))))))
								`(bitr3d (ylOrR ,(vars 2) ,(no (snd high))) (bitrd ,(same-of `(ylPartR ,V)) (ylOrR ,(vars 2) ,(no (snd high)))))))))))

		(theorem F ylWideNil ((P N X Q R M Y O S class)) #"ylWide P N X Q R M Y O S -> mz e. yl_traces P N X Q R"
			(named (uses '(k0) (snd (snd 'Lid)) (wits `((h ,nil-set) (s ,(pS 'ylStoreSet nil-set nil-set V)))
				`(Lsyl (!! ylMemR h) (iand ,(at 3 2) (Lsyl xTrace0 (iand (Lsyl (bi2i (!! ylStartAt k)) ,(put-as 'k V
											`(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) (Lsyl (ylOpenL ,(pS nil-set nil-set V)) ,(at 4 1)))
												(mEqTrd ,(at 4 3) ,(state-eq same same same '(opsSym anr))))))
											,(at 3 2)))))))))
		(theorem F pub yl_widen ((P N X Q R M Y O S class) (bound b s c k set) (part #"yl_part N X Q R M Y O S") (names #"A. b A. s A. c (pr b (pr s c) e. M -> ~ yl_has P b)")
				(start #"E. k pr mz (pr mz k) e. P") (safe #"yl_safe (yl_start P N) (yl_step P N X Q R)"))
			#"refines (yl_traces P M Y O S) (yl_traces P N X Q R)"
			(named `(iani
				,(wits `((h ,nil-set))
					(el `(Lsyl (bi1i (!! xTracesAt s1 t1 x1 y1 n1)) (Lsyl ylMem (iand anr anl))) (el-ex '(s1 t1 x1 y1 n1) (leaf
						`(Lsyl (!! ylMemR h) (iand ,(at 2 1) (Lsyl xTrace0 (iand (Lsyl ylStartUp (iand ,(fst wide) ,(fst (fst 'anr)))) ,(at 2 1)))))))))
				(!! ax_gen h (Lsyl ylWideTr (iand ,wide Lid))))))
		(theorem F pub yl_widenSafe ((P N X Q R M Y O S class) (bound b s c k set) (part #"yl_part N X Q R M Y O S") (names #"A. b A. s A. c (pr b (pr s c) e. M -> ~ yl_has P b)")
				(start #"E. k pr mz (pr mz k) e. P") (safe #"yl_safe (yl_start P N) (yl_step P N X Q R)"))
			#"yl_safe (yl_start P M) (yl_step P M Y O S)"
			(named `(!! ax_gen a (!! ax_gen s (exp
				,(note `(Lsyl ylStartOf (iand ,(fst wide) anl))
					(uses '(l)
						`(Lsyl (bi1i (!! ylWKAt l)) (Lsyl (!! ioInd v w ylWKS) (iand
										(iand ,wide (Lsyl (bi2i (!! ylWKAt l1)) ,(put-as 'l1 nil-set `(iand (mpbird (Lsyl congr_ylUR ,(iands same same same 'anr)) (Lsyl ylURI ,(fst (at 2 1)))) ,(snd (at 2 1))))))
										,(snd (up 1)))))
						`(Lsyl ylLiveOk ,(ok-at wide 'anr)))))))))
))
