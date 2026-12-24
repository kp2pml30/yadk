# From a collection that made room for the new object to the program in its 1st target
(define-library (backend collector proof granted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst any-set halves)
		(only (backend collector proof walktac) bv64)
		(prefix (only (backend collector proof launched) F) backend/collector/proof/launched:)
		(prefix (only (backend collector proof making) F) backend/collector/proof/making:)
		(prefix (only (backend collector proof newroot) F) backend/collector/proof/newroot:)
		(prefix (only (backend collector proof ghosts) F) backend/collector/proof/ghosts:)
		(prefix (only (backend collector proof ahead) F) backend/collector/proof/ahead:)
		(prefix (only (backend collector proof rejoined) F) backend/collector/proof/rejoined:)
		(prefix (only (backend collector proof behind) F) backend/collector/proof/behind:)
		(prefix (only (backend collector proof carried) F) backend/collector/proof/carried:)
		(prefix (only (backend collector proof parted) F) backend/collector/proof/parted:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/granted"))
		(import-unit F backend/collector/proof/launched:F)
		(import-unit F backend/collector/proof/making:F)
		(import-unit F backend/collector/proof/newroot:F)
		(import-unit F backend/collector/proof/ghosts:F)
		(import-unit F backend/collector/proof/ahead:F)
		(import-unit F backend/collector/proof/rejoined:F)
		(import-unit F backend/collector/proof/behind:F)
		(import-unit F backend/collector/proof/carried:F)
		(import-unit F backend/collector/proof/parted:F)
		(define F (congr-lemmas F '((cgr_stored 9 #t) (cgr_shown 4 #t))))
		(define str string-append)
		(define set-at `(obl_setAt ,V ,V))
		(define obj-set (pS (num 1) V))
		(define with-obj (pS any-set (num 1) V))

		# --The arguments counted from 1, without the object
		(def F local cggr_past ((dummy i set)) class "{i | ~ i = u1}")
		(theorem F cggr_pastC ((a b set)) #"a = b -> (~ a = u1 <-> ~ b = u1)" '(noteqd Teqeq1))
		(theorem F cggr_pastAt ((i set)) #"i e. cggr_past <-> ~ i = u1"
			(named `(ibii (!! sx_abE q1 q2 cggr_pastC) (sylc (!! sx_abI q1 q2 cggr_pastC) (La1i ,V) Lid))))
		(define rest "(cgd_part (sxd_from1 M) cggr_past)")
		(theorem F cggr_restAt ((M class) (i w set)) (str "pr i w e. " rest #" <-> pr i w e. sxd_from1 M /\ ~ i = u1")
			'(ax_mp (ax_mp tru (aneqd (La1i xEdge) (La1i cggr_pastAt))) (ax_mp (ax_mp cgd_partAt (ax_mp (ax_mp xEdge bicom) bitr)) bitr)))
		(theorem F cggr_shift ((M N class)) (str "T. -> yb_set " rest " u1 N = sxd_from1 (yb_set M mz N)")
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i w) `(ibid
				(exp (Lmpd (Lsyl (bi1i ,set-at) anr) (eord
					(exp (Lsyl (bi2i (!! sxd_from1At j)) (!! xPut j ,(num 0) (iand
						(mEqTrd (Lsyl anl anlr) (mEqTrd (La1i Tb10) (Lsyl Tsuceq (opsSym anr))))
						(mpbird (La1i ,set-at) (orld (iand anr (Lsyl anr anlr))))))))
					(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) (Lsyl anl (Lsyl (bi1i cggr_restAt) anrr))) (!! opsElim j (exp
						(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand anrl (mpbird (La1i ,set-at) (orrd (iand
							(mpbid (noteqd (Lsyl cge_oneUp anrl)) (Lsyl anl anlr)) anrr)))))))))))))
				(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (mpbird (La1i ,set-at)
					(Lmpd (Lsyl (bi1i ,set-at) anrr) (eord
						(exp (orld (iand (mpbird (Lsyl cge_oneUp (Lsyl anl anlr)) anrl) anrr)))
						(exp (orrd (iand (mpbird (noteqd (Lsyl cge_oneUp (Lsyl anl anlr))) anrl)
							(Lsyl (bi2i cggr_restAt) (iand (Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand (Lsyl anl anlr) anrr)))
								(mpbird (noteqd (Lsyl cge_oneUp (Lsyl anl anlr))) anrl))))))))))))))))))
		(theorem F cggr_upNe ((M class) (i w set) (bound j l set)) #"pr i w e. sxd_from1 (sxd_from1 M) -> ~ i = u1"
			`(Lmpd (Lsyl (bi1i (!! sxd_from1At j)) Lid) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! sxd_from1At l)) anrr) (!! opsElim l (exp
				(mpbird (noteqd (Lsyl cge_oneUp (Lsyl anl anlr))) (mpbird (noteqd (Lsyl Teqeq1 anrl)) (La1i obl_msNe))))))))))
		(define behind "sxd_from1 (sxd_from1 M)")
		(define all-of "sxd_from1 (sxd_cons N M)")
		(theorem F cggr_tailTo ((M N class) (i w set)) (str "pr i w e. " behind " -> pr i w e. " all-of #" /\ ~ i = u1")
			(named `(iand (sylc xElR (La1i (ax_mp tru cge_setUp)) (mpbird (La1i ,set-at) (orrd (iand (!! cggr_upNe j l) Lid)))) (!! cggr_upNe j l))))
		(theorem F cggr_tailOf ((M N class) (i w set)) (str "pr i w e. " all-of #" /\ ~ i = u1 -> pr i w e. " behind)
			`(Lmpd (Lsyl (bi1i ,set-at) (sylc xElR (opsSym (La1i (ax_mp tru cge_setUp))) anl)) (eord
				(exp (sylc absurd anlr anrl)) (exp anrr))))
		(theorem F cggr_restEnv ((F N M T class)) "cgf_env F (sxd_cons N M) T -> cgf_env F (sxd_from1 (sxd_from1 M)) (cgd_part (sxd_from1 T) cggr_past)"
			(let ((up1 (λ (p) `(Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,p anrr))))))
				(named (halves 'i 'v 'w
					`(Lmpd (Lsyl (bi1i (!! sxd_from1At j)) (Lsyl anl (Lsyl cggr_tailTo anr))) (!! opsElim j (exp
						(Lmpd ,(mps '(!! cgf_envT j v w) (pth (up 2) 'Lid) 'anrr) (!! eximd w (exp (iand anrl
							(Lsyl (bi2i cggr_restAt) (iand ,(up1 '(Lsyl anl anlr)) (Lsyl (!! cggr_upNe k l) ,(at 3 1)))))))))))
					`(Lmpd (Lsyl (bi1i (!! sxd_from1At j)) (Lsyl anl (Lsyl (bi1i cggr_restAt) anr))) (!! opsElim j (exp
						(Lmpd ,(mps '(!! cgf_envF j v w) (pth (up 2) 'Lid) 'anrr) (!! eximd v (exp (iand anrl
							(Lsyl cggr_tailOf (iand ,(up1 '(Lsyl anl anlr)) (Lsyl anr (Lsyl (bi1i cggr_restAt) ,(at 3 1))))))))))))))))

		# --The object as the first argument
		(define granted-args "(yb_set T mz (pr yo_any (yo_ofObj o)))")
		(theorem F cggr_types ((T S class) (o set)) (str #"abp_ybMap S /\ (yb_types T = S /\ pr mz yo_any e. S) -> yb_types " granted-args " = S")
			(let ((pair-at `(obl_setAt ,V ,(pS V V))) (is (λ (d) (pth (up d) 'anr 'anl))) (first (λ (d) (pth (up d) 'anr 'anr))))
				(named `(mEqTrd (Lsyl (!! obl_relEq a b c d) ,(all '(i t) `(ibid
					(exp (Lmpd (Lsyl (bi1i (!! obl_typesAt x)) anr) (!! opsElim x (exp (Lmpd (Lsyl (bi1i ,pair-at) anr) (eord
						(exp (sylc xElR (opsSym ,(is 3)) (sylc xElL (sylc xPairEq (opsSym anrl) (opsSym ,(fst `(xInjD ,V ,V ,any-set ,obj-set anrr)))) ,(first 3))))
						(exp (Lsyl (bi2i (!! obl_typesAt x)) (Lsyl (!! iex x) anrr)))))))))
					(exp (Lsyl (bi2i (!! obl_typesAt x)) (casesd
						(exp (!! xPut x ,obj-set (mpbird (La1i ,pair-at) (orld (iand anlr (sylc xPairEq
							,(mps `(abpD_mapAt ,(num 0) ,V ,any-set) (pth (up 3) 'anl) `(sylc xElR ,(is 3) (sylc xElL (Lsyl xEq1 anlr) ,(at 3 1))) (first 3)) anr))))))
						(exp (Lmpd (Lsyl (bi1i (!! obl_typesAt x)) anlr) (!! eximd x (exp (mpbird (La1i ,pair-at) (orrd (iand anlr anr))))))))))))) anrl))))
		(theorem F cggr_others ((L A B T H class) (o set)) (str #"cgr_others L A T H /\ obl_more A B -> cgr_others L B " granted-args " H")
			(named (all '(j v) `(exp (Lmpd (Lsyl (bi1i ,set-at) anrl) (eord
				(exp (sylc absurd ,(pth (at 2 1) 'anr) (Lsyl (!! cge_isObj x) anrr)))
				(exp (Lmpd ,(mps '(!! cgr_othersAt j v x w) (pth (up 2) 'anl) `(iand anrr ,(pth (at 2 1) 'anr))) (!! eximd w (exp
					(iand ,(mps 'obl_valMore (pth (up 3) 'anr) 'anrl) anrr)))))))))))
		(theorem F cggr_addrOld1 ((I A class) (bound o u e set)) "E. u pr o u e. A -> cgc_addrs I A -> E. e pr o e e. I"
			`(!! eex u (exp (Lsyl anr ,(mps '(!! cgs_addrAt o u e) 'anr 'anl)))))
		(theorem F cggr_addrOld ((I A class) (o set) (bound u e set)) "E. u pr o u e. A -> cgc_addrs I A -> E. e pr o e e. I"
			(named (of-names `((q ,V)) '(imp (ex u (wcel (pr q u) A)) (imp (cgc_addrs I A) (ex e (wcel (pr q e) I)))) '(!! cggr_addrOld1 q u e))))
		(theorem F cggr_more ((I A R B J class) (o set) (bound u e set)) #"cgc_addrs I A /\ (yo_makes I R B o J /\ ~ (R = mz /\ B = mz)) -> pNat o /\ obl_more A (yb_set A o o)"
			`(Lmpd anrl (eord
				(exp (sylc absurd ,(pth 'anl 'anr 'anr) anrl))
				(exp (iand ,(pth 'anr 'anr 'anl 'anl) (Lsyl (!! obl_moreSet u) (mtd ,(pth 'anr 'anr 'anl 'anr)
					(exp ,(mps '(!! cggr_addrOld u e) 'anr (pth (up 2) 'anl))))))))))
		(theorem F cggr_entry ((W X M A class) (o set)) "mem_raw_storeRel W X u8 o M -> obl_entry (yb_set A o o) o o"
			`(iand (mpbid (Lsyl congr_yb_bits (iand (La1i ,(bkM-mul 8 8)) ,same)) ,(pth 'anr 'anl)) (mpbird (La1i ,set-at) (orld (iand ,same ,same)))))

		# --The roots of the 1st target: its first one is that of the object
		(define side #"(cgv_ranks cgr_isAny T F mz mz Z C /\ (pNat Z /\ yb_types E = T))")
		(define firsts #"(pr mz yo_any e. T /\ pr mz mz e. F)")
		(theorem F cggr_countAt ((T F Z C E class) (bound j k x t a b y set)) (str side #" /\ (pr j yo_any e. T /\ pr j k e. F) -> paLT k C")
			`(Lmpd ,(mps '(!! cgr_typeAny j t x) '(Lsyl anr anlr) 'anrl) (!! opsElim x (exp
				(Lsyl anr (Lsyl anr (Lsyl (!! cgpk_isAt j k t a b y) (iand anll (iand anr (Lsyl anr anlr))))))))))
		(theorem F cggr_countPos ((T F Z C E class)) (str side #" /\ " firsts " -> paLT mz C")
			(named (of-names `((j ,(num 0)) (k ,(num 0)))
				'(imp (and (and (cgv_ranks (cgr_isAny) T F (mz) (mz) Z C) (and (pNat Z) (= (yb_types E) T))) (and (wcel (pr j (yo_any)) T) (wcel (pr j k) F))) (paLT k C))
				'(!! cggr_countAt j k x t a b y))))
		(theorem F cggr_later ((T F Z C E class) (bound j x k set)) (str side #" /\ " firsts
				#" -> A. j A. x A. k ((pr j (pr yo_any x) e. E /\ pr j k e. F) /\ ~ j = mz -> pNat k /\ ~ k = mz)")
			(let ((it (λ (d) `(Lsyl (!! cgpk_isAt j k t a b y) (iand ,(pth (up d) 'anl) ,(pth (at d 1) 'anl))))))
				(named (all '(j x k) `(exp (iand ,(pth (it 1) 'anr 'anl) (mtd ,(pth (at 1 1) 'anr) (exp (!! opsUse h (La1i ,(num 0))
					(mEqTrd (Lsyl (!! cgpk_soleAny j h k t s) (iand (Lsyl anr (Lsyl cgv_ranksTurn ,(pth (up 3) 'anl 'anl)))
						(iand (iand ,(fst (it 3)) ,(pth (at 3 1) 'anl 'anr))
							(iand (sylc xElL (Lsyl xEq1 (opsSym anr)) ,(pth (up 3) 'anr 'anl)) (sylc xElL (sylc xPairEq (opsSym anr) (opsSym anlr)) ,(pth (up 3) 'anr 'anr)))))) anr))))))))))

		# --The program's step, with an object `o1` of its own, and the ghost behind it
		(define E-set `(abp_setSet ,V ,(pS (num 0) any-set (num 1) V)))
		(define args-set `(ax_mp ,E-set sxd_from1Set))
		(define new-set `(abp_setSet abj_argsSet ,(pS (num 1) any-set (num 1) V)))
		(theorem F cggr_steps ((P M0 N E0 class) (f b h m a r s j q c d x y k l i p f1 i1 T e1 o h1 m1 set) (bound s2 f2 z0 set) (hE "xSet E0"))
			(str #"(b = yo_state h m a (yo_new r s j q c d) /\ (cgh_asks P a r s j q c d x y k l /\ cgf_near f M0 h m (yb_args a q) i p (sxd_from1 (sxd_from1 E0)))) /\ "
				#"((cgf_heap f1 i i1 /\ cgf_env f1 (sxd_cons N E0) T) /\ (yo_makes i1 x y o h1 /\ obl_split m1 m e1)) -> E. s2 E. f2 E. z0 ("
				#"pr b (pr mz s2) e. yo_step P /\ (z0 = yo_state h1 m1 (sxd_from1 " granted-args #") k /\ cgf_states f2 e1 s2 z0))")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (near (λ eqs (apply congr (cons 'congr_cgf_near eqs))))
					(near0 `(mpbird ,(near same same same same (at 4 3) same same (at 4 1)) ,(g 4 'anl 'anr 'anr)))
					(env0 `(mpbird ,(congr 'congr_cgf_env same (at 4 1) (at 4 2)) (Lsyl cggr_restEnv ,(g 4 'anr 'anl 'anr))))
					(moved `(Lsyl cgh_nearMoved (iand (iand ,near0 (iand ,(g 4 'anr 'anl 'anl) ,env0)) ,(g 4 'anr 'anr 'anr))))
					(near1 `(mpbird ,(near (at 4 4) same same same `(opsSym ,(at 4 3)) same same same) ,moved))
					(args-is (λ (d) `(mEqTrd ,(congr 'congr_yb_set (list 'Lsyl (at 4 2) (up d)) same same) (La1i (ax_mp tru cggr_shift)))))
					(made (λ side (apply pth (cons (up 3) (cons 'anr side))))))
				(named `(!! opsUse t0 (La1i (ax_mp (ax_mp hE sxd_from1Set) sxd_from1Set)) (!! opsUse u0 (La1i (cgd_partSet (ax_mp ,V sxd_from1Set)))
					(!! opsUse g0 (La1i abj_argsSet) (!! opsUse a0 (La1i cgf_afterSet)
						(Lmpd (Lsyl (!! cgh_made o1 e3 f3) (iand (iand ,(g 4 'anl 'anr 'anl) ,near1) (iand ,(g 4 'anr 'anr 'anl) ,(g 4 'anr 'anr 'anr))))
							,(elim '(o1 e3 f3) `(!! xPut s2 ,(pS V V new-set V) (!! xPut f2 ,V (!! xPut z0 ,(pS V V args-set V) (iand
								(sylc xElL (sylc xPairEq (opsSym ,(g 8 'anl 'anl)) (Lsyl xEq2 (opsSym ,(at 3 1)))) ,(made 'anl))
								(iand anr (Lsyl (cgf_statesI ,new-set ,args-set ,V) (iand
									(mpbird ,(near (at 3 2) same same same same same same `(opsSym ,(args-is 4))) ,(made 'anr)) (iand ,(at 3 1) anr)))))))))))))))))

		# --The words of the 1st target, with the object as the first root in `x1`
		(define place "(pAdd X (pMul u8 mz))")
		(define kept-of (str #"((((cgv_target P D S H F K /\ sx_isList sxt_OTy S) /\ (cgr_shown L A E H /\ cgf_env f1 E T)) /\ ((abp_ybMap T /\ yb_types T = yod_ty S) /\ pr mz yo_any e. yod_ty S)) /\ "
			#"(((cgf_heap f1 i i1 /\ cgc_addrs i1 a1) /\ (cgc_sent w1 L f1 X Z R /\ cgc_fills Z R)) /\ ((cgr_rooted Z mz F E /\ cgr_spots " place #" F) /\ (obl_more a1 (yb_set a1 o o) /\ pNat X)))) /\ "
			#"(((obl_split n m1 x1 /\ mem_raw_storeRel w1 X u8 o x1) /\ (cgr_spots O K /\ cgr_filed w1 O cgr_notAny (yod_ty S) K H)) /\ (paLT mz R /\ ~ paLT O (pAdd X u8)))"))
		(theorem F cggr_stored ((P D S H F K L A E Z R X O class) (f1 i i1 a1 T o w1 x1 n m1 set) (bound h set))
			(str kept-of " -> E. h (cgr_stored P D n X O (yod_ty S) F K h /\\ cgr_shown L (yb_set a1 o o) " granted-args " h)")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (tgt (λ (d) (g d 'anl 'anl 'anl 'anl 'anl))) (list-of (λ (d) (g d 'anl 'anl 'anl 'anl 'anr)))
					(shown (g 2 'anl 'anl 'anl 'anr 'anl)) (env (λ (d) (g d 'anl 'anl 'anl 'anr 'anr))) (typed (λ (d) (g d 'anl 'anl 'anr 'anl))) (any-first (g 1 'anl 'anl 'anr 'anr))
					(heap (λ (d) (g d 'anl 'anr 'anl 'anl))) (sent (g 0 'anl 'anr 'anl 'anr)) (rooted (g 1 'anl 'anr 'anr 'anl 'anl)) (spots (g 1 'anl 'anr 'anr 'anl 'anr))
					(more (g 1 'anl 'anr 'anr 'anr 'anl)) (nat-x (λ (d) (g d 'anl 'anr 'anr 'anr 'anr)))
					(split (g 1 'anr 'anl 'anl 'anl)) (put (g 1 'anr 'anl 'anl 'anr)) (others-at (g 1 'anr 'anl 'anr 'anl)) (filed (g 1 'anr 'anl 'anr 'anr))
					(ranks (λ (side) (pth (tgt 1) 'anr side))) (rank (λ (side) (fst `(Lsyl cgv_ranksRank ,(ranks side)))))
					(counts (fst `(Lsyl cgpk_counts ,(list-of 1)))) (covers `(Lsyl cgv_targetCovers (iand ,(list-of 1) ,(tgt 1)))) (zero (pth covers 'anr 'anl))
					(side `(iand ,(ranks 'anl) (iand ,(fst counts) ,(snd (typed 1)))))
					(made `(Lsyl cgr_rootsMade (iand (iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anr 'anr) ,(g 1 'anr 'anr 'anl)))
						(iand (iand ,(nat-x 1) ,more) (iand (Lsyl cggr_entry ,put) ,put)))))
					(rooted2 (mps '(!! cgr_rootedMade j x k) `(iand (Lsyl cgr_rankMap ,(rank 'anl)) (iand ,zero
						(Lsyl cgr_rootedNew (iand (iand ,(fst (heap 1)) ,(fst 'anr)) (iand ,(env 1) ,rooted))))) `(Lsyl (!! cggr_later j x k) (iand ,side (iand ,any-first ,zero)))))
					(nat-o (fst others-at)) (nat-y `(sylc pMulNat (La1i ,(bkM-nat 8)) ,(pth counts 'anr 'anr)))
					(window `(iand ,nat-o ,nat-y)) (in-x (mps 'cgr_othersStore
						`(iand (iand (Lsyl cgv_targetInside (iand ,(tgt 1) (iand (Lsyl cgrf_same ,window) ,window))) ,window) (iand (iand ,(nat-x 1) (orrd ,(g 1 'anr 'anr 'anr))) ,put)) filed)))
				(named `(Lmpd (Lsyl (!! cgr_rootsNew z2) (iand ,sent ,(heap 0))) (!! opsElim z2 (exp (Lmpd
					(Lsyl (!! cgr_rootsStored h) (iand
						(iand (iand ,split ,(fst (tgt 1))) (iand (iand ,(rank 'anl) ,(rank 'anr)) (iand (iand (Lsyl (cgh_mapNew ,(num 0) ,with-obj) ,(fst (typed 1)))
							(Lsyl cggr_types (iand (Lsyl cgv_typesMap ,(list-of 1)) (iand ,(snd (typed 1)) ,any-first)))) (Lsyl cgpk_typesFill ,(list-of 1)))))
						(iand (iand ,made (iand (iand ,(nat-x 1) (La1i pZeroNat)) (iand (iand ,spots ,(pth covers 'anl 'anl)) ,rooted2)))
							(iand (iand ,others-at ,in-x) (Lsyl cggr_others (iand (Lsyl cgr_othersNew (iand ,(g 1 'anl 'anl 'anl 'anr 'anl) ,(env 1))) ,more))))))
					(!! eximd h (exp (iand (mpbid ,(congr 'congr_cgr_stored same same same `(Lsyl cge_placeZero (iand ,(nat-x 2) ,same)) same same same same same) anrl) anrr))))))))))

		# --Of what a collection leaves
		(define X "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(define VS1 "(sx_Cons sx_oAny VS)")
		(define E1 "(sxd_cons (pr yo_any (yo_ofObj mz)) E0)")
		(define RS (str "(pAdd (cgv_numAny " VS1 ") (cgv_numAny S2))"))
		(define O1 (str "(pAdd (pMul u8 (ms " RS ")) " X ")"))
		(define sizes "L (natv (sx_arg1 R)) (natv (sx_arg2 R))")
		(define collected (str "cgg_collected m W " sizes " A i B O P Q T x y W1 W2 C1 C2 " VS1 " H1 F1 G1 " E1 " S2 H2 F2 G2 E2 u w z n v g"))
		(theorem F cggr_collectedOf ((M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g class))
			(str "cgg_collected M W L C S A I B O P Q T R K W1 W2 C1 C2 S1 H1 F1 K1 E1 S2 H2 F2 K2 E2 u w z n v g -> cgr_rooted z mz F1 E1 /\\ cgc_fills z (pAdd (cgv_numAny S1) (cgv_numAny S2))")
			(named `(iand ,(pth 'anl 'anl 'anr 'anl) ,(pth 'anl 'anr 'anl 'anl 'anr 'anr 'anl 'anr))))
		(define body (str "((obl_store n2 m1 h1 L (yb_set a1 o o) e2 q2 /\\ (obl_split m1 m e1 /\\ cgm_extra e1 " sizes " (yb_set a1 o o) h1 e2 q2)) /\\ "
			#"((cgf_heap f1 i i1 /\ cgc_addrs i1 a1) /\ yo_makes i1 x y o h1)) /\ "
			"((cgm_both m U O P T (pAdd T (natv (sx_arg2 R))) " X " (pAdd (pMul u8 " RS #") u8) t1 w1 /\ cgc_sent w1 L f1 " X " z " RS ") /\\ (mem_raw_storeRel w1 " X #" u8 o x1 /\ obl_split n2 m x1))"))
		(define made (str "cgd_made m U " sizes " A i O P T " X " " RS " z x y n2 g o e2 q2"))
		(define body-names '(f1 i1 h1 a1 m1 e1 w1 x1 t1))
		(theorem F cggr_madeE ((U L R A O P T B VS S2 z g class) (m i x y n2 o e2 q2 set) (bound f1 i1 h1 a1 m1 e1 w1 x1 t1 set))
			(str made " -> E. f1 E. i1 E. h1 E. a1 E. m1 E. e1 E. w1 E. x1 E. t1 (" body ")") 'Lid)
		(define before (str #"((((cgm_matched X Y Z /\ yb_layout Z D) /\ (pr J (sxd_block (cg_reload " VS1 #")) e. Z /\ (pr J W1 e. D /\ pr (ms j) C1 e. D))) /\ "
			#"((b = yo_state h m a (yo_new r s j q c d) /\ (cgh_asks (yod_prog X) a r s j q c d x y k l /\ ~ (x = mz /\ y = mz))) /\ "
			"(cgf_near f M0 h m (yb_args a q) i p (sxd_from1 (sxd_from1 E0)) /\\ yo_enters (yod_prog X) j (sxd_from1 " E1 ") k))) /\\ "
			#"((((sx_isList sxt_OTy VS /\ sx_isList sxt_OTy S2) /\ paLT (pAdd (natv (list_len VS)) (natv (list_len S2))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))) /\ "
			#"((cgv_page B /\ (cgv_target Z D " VS1 #" H1 F1 G1 /\ cgv_target Z D S2 H2 F2 G2)) /\ "
			"(cgr_shown L A " E1 #" H1 /\ (abp_ybMap " E1 #" /\ yb_types " E1 " = yod_ty " VS1 #")))) /\ "
			"(" collected #" /\ mem_raw_storeRel n B u8 T U)))"))
		(define leads (str "cgr_leads Z D (cgmk_ahead (yod_prog X) (cgm_rel R Y L)) W1 n2 (sxd_from1 (cgr_w e2 (cgr_w q2 (cgr_w " X " (cgr_w " O1 " (cgr_w C1 mz)))))) b"))
		(theorem F cggr_offRoot ((X R class)) #"pNat X /\ pNat R -> ~ paLT (pAdd X (pMul u8 (ms R))) (pAdd X u8)" (proof (by lia)))
		(theorem F cggr_sumPos ((R N class)) #"(pNat R /\ pNat N) /\ paLT mz R -> paLT mz (pAdd R N)" (proof (by lia :cert ((0 1)))))
		(theorem F cggr_turned ((X R class)) #"pNat X /\ pNat R -> pAdd X (pMul u8 (ms R)) = pAdd (pMul u8 (ms R)) X" (proof (by lia)))
		(define word (pS bv64 V))
		(theorem F cggr_core ((X Y Z R D L J M0 W A B O P Q T W1 W2 C1 C2 VS H1 F1 G1 E0 S2 H2 F2 G2 E2 U class)
				(b h m a r s j q c d x y k l f i p u w z n v g n2 o e2 q2 f1 i1 h1 a1 m1 e1 w1 x1 t1 set) (hJ "xSet J") (hE "xSet E0") (hC "xSet C1"))
			(str before " /\\ (" body ") -> " leads)
			(let* ((g (λ (d . path) (apply pth (cons (up d) (cons 'anl path))))) (e (λ (d . path) (apply pth (cons (up d) (cons 'anr path)))))
					(lists (λ (d) (g d 'anr 'anl 'anl 'anl))) (list1 (λ (d) `(Lsyl cgpk_consList ,(fst (lists d))))) (tgts (λ (d) (g d 'anr 'anl 'anr 'anl 'anr))) (tgt (λ (d) (fst (tgts d))))
					(coll (λ (d) `(Lsyl cggr_collectedOf ,(g d 'anr 'anr 'anl)))) (typed1 (λ (d) (g d 'anr 'anl 'anr 'anr 'anr))) (shown (λ (d) (g d 'anr 'anl 'anr 'anr 'anl)))
					(heap (λ (d) (e d 'anl 'anr 'anl))) (sent (λ (d) (e d 'anr 'anl 'anr))) (makes (λ (d) (e d 'anl 'anr 'anr))) (split (λ (d) (e d 'anl 'anl 'anr 'anl)))
					(covers (λ (d) `(Lsyl cgv_targetCovers (iand ,(list1 d) ,(tgt d))))) (counts (λ (l) (fst `(Lsyl cgpk_counts ,l))))
					(any-first (λ (d) (pth `(Lsyl (!! cgsv_firstTypes d0 j0 t0 y0) ,(fst (lists d))) 'anl 'anr)))
					(nat-x (λ (d) `(sylc pAddNat ,(fst (g d 'anr 'anl 'anr 'anl 'anl)) (La1i ,(bkM-nat 88)))))
					(one (λ (d) (pth (counts (list1 d)) 'anr 'anl))) (two (λ (d) (pth (counts (snd (lists d))) 'anr 'anl))) (nat-r (λ (d) `(sylc pAddNat ,(one d) ,(two d))))
					(pos (λ (d) `(Lsyl cggr_sumPos (iand (iand ,(one d) ,(two d)) (Lsyl cggr_countPos (iand (iand ,(pth (tgt d) 'anr 'anl) (iand ,(fst (counts (list1 d))) ,(snd (typed1 d))))
						(iand ,(any-first d) ,(pth (covers d) 'anr 'anl))))))))
					(more (λ (d) (snd `(Lsyl (!! cggr_more u0 e0) (iand ,(snd (heap d)) (iand ,(makes d) ,(g d 'anl 'anr 'anl 'anr 'anr)))))))
					(lasting (λ (d) `(Lsyl cgrf_lasting (iand (iand ,(g d 'anr 'anl 'anl) ,(tgts d)) (iand ,(g d 'anr 'anr) ,(e d 'anr 'anl 'anl))))))
					(env (λ (d) (pth (at d 1) 'anl))) (typed (λ (d) (pth (at d 1) 'anr))) (v0 (at 4 4))
					(types2 `(Lsyl cggr_types (iand (Lsyl cgv_typesMap ,(list1 4)) (iand ,(snd (typed 4)) ,(any-first 4)))))
					(words `(ax_mp (ax_mp (ax_mp (ax_mp (ax_mp (ax_mp ,(num 0) (ax_mp ,(pS bv64 'hC) sxd_consSet)) (ax_mp ,(pS bv64 'cge_sumSet) sxd_consSet)) (ax_mp ,(pS bv64 'cge_sumSet) sxd_consSet)) (ax_mp ,word sxd_consSet)) (ax_mp ,word sxd_consSet)) sxd_from1Set))
					(types-is `(mEqTrd (Lsyl cgr_typesFrom ,(snd (typed1 4))) (opsSym (Lsyl cgr_typesFrom ,types2)))))
				(named `(Lmpd (Lsyl (!! cgrf_moved T0) (iand (iand (iand ,(heap 0) (iand ,(sent 0) ,(snd (coll 0)))) (iand (iand ,(fst (coll 0)) ,(pth (covers 0) 'anl 'anl)) ,(shown 0)))
						(iand ,(typed1 0) (Lsyl cgpk_typesFill ,(list1 0))))) (!! opsElim T0 (exp
					(Lmpd (Lsyl (!! cggr_steps s2 f2 z0 hE) (iand (iand ,(g 1 'anl 'anr 'anl 'anl) (iand ,(g 1 'anl 'anr 'anl 'anr 'anl) ,(g 1 'anl 'anr 'anr 'anl)))
						(iand (iand ,(fst (heap 1)) ,(env 1)) (iand ,(makes 1) ,(split 1))))) ,(elim '(s2 f2 z0)
						`(Lmpd (Lsyl (!! cggr_stored h2) (iand
							(iand (iand (iand (iand ,(tgt 2) ,(list1 2)) (iand ,(shown 2) ,(env 2))) (iand ,(typed 2) ,(any-first 2)))
								(iand (iand ,(heap 2) (iand ,(sent 2) ,(snd (coll 2)))) (iand (iand ,(fst (coll 2)) ,(pth (lasting 2) 'anr 'anl 'anl)) (iand ,(more 2) ,(nat-x 2)))))
							(iand (iand (iand ,(e 2 'anr 'anr 'anr) ,(e 2 'anr 'anr 'anl)) (iand ,(pth (lasting 2) 'anr 'anl 'anr) ,(pth (lasting 2) 'anl 'anl)))
								(iand ,(pos 2) (Lsyl cggr_offRoot (iand ,(nat-x 2) ,(nat-r 2))))))) (!! opsElim h2 (exp
						(!! opsUse v0 (La1i (abp_setSet ,V ,(pS V V))) (Lsyl (cgmk_aheadLeads ,V ,words) (iand ,(pth (at 4 2) 'anl)
							(Lsyl (cgrj_loaded ,V hJ ,E-set ,V cge_sumSet cge_sumSet hC) (iand
								(iand (iand ,(g 4 'anl 'anl 'anl) (iand
										(mpbird ,(congr 'congr_obl_store same same same same v0 same same) ,(e 4 'anl 'anl 'anl))
										(mpbird ,(congr 'congr_cgm_extra same same same same v0 same same same) ,(e 4 'anl 'anl 'anr 'anr))))
									(iand (iand ,(list1 4) ,(g 4 'anl 'anl 'anr 'anl)) ,(g 4 'anl 'anl 'anr 'anr)))
								(iand (iand (iand
										(mpbid ,(congr 'congr_cgr_stored same same same same `(Lsyl cggr_turned (iand ,(nat-x 4) ,(nat-r 4))) same same same same) ,(pth (at 4 3) 'anl))
										,(snd (covers 4)))
									(iand (mpbird ,(congr 'congr_cgr_shown same v0 same same) ,(pth (at 4 3) 'anr)) ,types2))
									(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,types-is)) ,(g 4 'anl 'anr 'anr 'anr)) ,(pth (at 4 2) 'anr)))))))))))))))))))
		(theorem F pub cggr_granted ((X Y Z R D L J M0 W A B O P Q T W1 W2 C1 C2 VS H1 F1 G1 E0 S2 H2 F2 G2 E2 U class)
				(b h m a r s j q c d x y k l f i p u w z n v g set) (bound n2 o e2 q2 set) (hJ "xSet J") (hE "xSet E0") (hC "xSet C1"))
			(str before " -> A. n2 A. o A. e2 A. q2 (" made " -> " leads ")")
			(named (all '(n2 o e2 q2) `(exp (Lmpd (Lsyl (!! cggr_madeE ,@body-names) anr) ,(elim body-names `(Lsyl (cggr_core hJ hE hC) (iand anll anr))))))))
		))
