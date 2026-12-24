# The runs of the output with 1 layout
(define-library (backend object proof runs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend object proof launch) F) backend/object/proof/launch:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/runs"))
		(import-unit F backend/object/proof/launch:F)
		(define str string-append)
		(define Z (num 0))
		(define N1 (num 1))
		(define N2 (num 2))
		(define from1 'sxd_from1Set)
		(define (front-set y) `(ax_mp (ax_mp (ax_mp ,Z (ax_mp ,y sxd_consSet)) (ax_mp ,N1 sxd_consSet)) ,from1))
		(define (jump-set y) (pS (num 8) `(obl_msSetC ,Z) (front-set y)))
		(define arena-set
			(pS (num 5) N2 (pS N1 Z N1 Z) (pS (num 5) Z (pS N1 (num 3) N2 N1) (pS (num 7) Z (pS (num 5) N1 (pS Z Z (num 64) Z) (jump-set N1)) (jump-set N2)))))
		(define launch-set (pS (num 5) Z (pS Z Z (num 64) '(xSetN hC)) (pS (num 5) N1 (pS (num 4) N2 Z) arena-set)))
		(define void-set `(abp_setSet ,Z (xSetP ,Z ,(pS (num 7) Z Z Z Z))))

		(def F obl_launch ((C class)) class #"yb_let mz (yb_const u40 C) (yb_let u1 (linux_amd64_mmap mz) obl_arena)")
		(def F obl_hasFirst ((Q class) (dummy k set)) wff #"E. k pr mz (pr mz k) e. Q")

		# --The relation: that of the bodies, and before the first of them the output waits for its arena
		(def F local obl_begins ((Q B class) (dummy k set)) wff #"E. k (pr mz (pr mz k) e. Q /\ B = yo_state obl_void mz mz k)")
		(define F (congr-lemmas F '((obl_waits 3 #t) (obl_begins 2 #t))))
		(define also-is "pr a b e. obl_rel L \\/ (obl_waits C a obl_arena /\\ obl_begins Q b)")
		(def F local obl_also ((C L Q class) (dummy a b set)) class (str "relationClass a b (" also-is ")"))
		(define (also-congr a b)
			`(oreqd (Lsyl obl_elL (sylc xPairEq ,a ,b)) (aneqd ,(congr 'congr_obl_waits same a same) ,(congr 'congr_obl_begins same b))))
		(theorem F obl_alsoI ((C L Q class) (a b set) (bound a1 b1 set)) (str also-is " -> pr a b e. obl_also C L Q")
			`(Lsyl (!! xRelI a1 b1 ,V ,V) (!! xPut a1 ,V (!! xPut b1 ,V (iand (iand anlr anr) (mpbird ,(also-congr 'anlr 'anr) ,(up 2)))))))
		(theorem F obl_alsoE ((C L Q class) (a b set) (bound a1 b1 set)) (str "pr a b e. obl_also C L Q -> " also-is)
			`(Lsyl (!! eex a1 (!! eex b1 (mpbid ,(also-congr 'anll 'anlr) anr))) (!! xRelE a1 b1 ,V ,V)))
		(theorem F obl_beginsAt ((P class) (b set)) #"b ec. yo_start P <-> obl_begins P b"
			(named '(!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F obl_relAt ((L class) (a b set) (bound a1 b1 set)) #"pr a b e. obl_rel L -> obl_rels L a b"
			`(Lsyl (!! eex a1 (!! eex b1 (mpbid ,(congr 'congr_obl_rels same 'anll 'anlr) anr))) (!! xRelE a1 b1 ,V ,V)))
		(theorem F obl_moreEnds ((S R R2 class) (c b set) (bound a set) (h #"pr a b e. R -> pr a b e. R2")) #"pr c b e. obl_expand S R -> pr c b e. obl_expand S R2"
			'(Lsyl (bi2i (!! obl_expandAt a)) (Lsyl (!! eximi a (iand anl (Lsyl h anr))) (bi1i (!! obl_expandAt a)))))
		(theorem F obl_alsoEnds ((C S L Q class) (c b set)) #"pr c b e. obl_expand S (obl_rel L) -> pr c b e. obl_expand S (obl_also C L Q)"
			(named '(!! obl_moreEnds a (Lsyl (!! obl_alsoI a1 b1) orl))))

		# --Steps
		(theorem F obl_stepNe ((P D class) (x y z set) (bound s t m g k e r set)) #"pr x (pr y z) e. yb_step P D -> ~ x = mz"
			(named `(Lsyl (!! eex s (!! eex t (imp ,(elim '(m g k e r)
				`(mpbird (noteqd (Lsyl Teqeq1 (mEqTrd (opsSym anll) ,(pth 'anr 'anl 'anl)))) (La1i (xPairNe ,V))))))) (!! xRelE s t ,V (xSetP ,V ,V)))))
		(theorem F obl_metAt ((P D Q L class) (a b set) (bound e c d set))
			#"obl_meets P D Q L a b -> pr a (pr e c) e. yb_step P D -> E. d (pr b (pr e d) e. yo_step Q /\ pr c d e. obl_expand (yb_step P D) (obl_rel L))"
			(named '(Lsyl (!! eal c) (Lsyl (!! eal e) anr))))
		# What the output does where the program may step, and else the program is stuck
		(theorem F obl_relMeets ((X U P D Q L class) (bound a b e s m t h n g v p q r set))
			#"obl_compiled X U P D Q L -> pr a b e. obl_rel L -> (a = mz /\ b = mz) \/ (run_ub (yo_step Q) b \/ obl_meets P D Q L a b)"
			(let ((typed (pth 'anr 'anl 'anl 'anl 'anl 'anl)))
				(named `(exp (Lmpd (Lsyl (!! obl_relAt a1 b1) anr) (eord (exp (orld anr)) ,(elim '(e s m t h n g v p q)
					`(orrd (casesda
						(imp (Lcom12 (!! eex r (Lcom12 (exp (orrd ,(mps '(!! obl_simsE a b e m t h n g v p q r)
							`(Lsyl (sylc obl_everyBody ,typed anll) anl) `(Lsyl (iand ,(pth 'anr 'anl 'anl) (iand ,(pth 'anr 'anl 'anr) anrr)) anl) 'anr)))))))
						(orld (iand (mpbird (noteqd (Lsyl Teqeq1 (Lsyl anrr anl))) (La1i (xPairNe ,V))) anr)))))))))))

		# --The simulation. What a run has is in the context as a pair of the relation, then the steps
		(define given "(((obl_matched X /\\ P = sxd_cons U (sxd_prog (ol_blocks X))) /\\ yb_layout P D) /\\ (U = pr mz (obl_launch C) /\\ obl_hasFirst (yod_prog X)))")
		(define target "(yb_step P D)")
		(define source "(yo_step (yod_prog X))")
		(define related "(obl_also C (obl_words X D) (yod_prog X))")
		(define (compiled p) `(iand (iand ,(pth p 'anl 'anl) (iand ,(pth p 'anl 'anr) ,same)) ,same))
		(define (launching p begins) `(iand ,(pth p 'anl) (Lsyl (bi2i obl_beginsAt) ,begins)))
		(define relation '(!! obl_relMeets a b e s m t h n g v p q r))
		(theorem F obl_mzRuns ((S class) (a set) (Q wff)) #"a = mz /\ run_ub S a -> Q" (named '(sylc absurd (Lsyl anl anr) anl)))
		(theorem F obl_stuckHere ((C X P U D class) (bound a b set) (hC #"pNat C"))
			(str given " -> pr a b e. " related " -> run_ub " target " a -> run_ub " source " b")
				(named `(exp (exp (Lmpd (Lsyl obl_alsoE anlr) (eord
					(exp (Lmpd ,(mps relation (compiled (up 3)) 'anr) (eord
						(exp (Lsyl obl_mzRuns (iand (Lsyl anl anr) ,(at 4 2))))
						(exp (Lmpd anr (eord (exp anr) (exp (sylc absurd (Lsyl anl anr) ,(at 5 2)))))))))
					(exp (sylc absurd (Lsyl (obl_waitsGo hC ,arena-set) anrl) anlr))))))))
		(theorem F obl_stepHere ((C X P U D class) (bound a b e c d set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str given " -> pr a b e. " related " -> pr a (pr e c) e. " target " -> (e = mz /\\ pr c b e. obl_expand " target " " related " \\/ E. d (pr b (pr e d) e. " source " /\\ pr c d e. obl_expand " target " " related ")) \\/ run_ub " source " b")
			(named `(exp (exp (Lmpd (Lsyl obl_alsoE anlr) (eord
				(exp (Lmpd ,(mps relation (compiled (up 3)) 'anr) (eord
					(exp (sylc absurd (Lsyl obl_stepNe ,(at 4 2)) (Lsyl anl anr)))
					(exp (Lmpd anr (eord (exp ,(dis 2 3 'anr))
						(exp ,(dis 1 3 `(Lmpd ,(mps '(!! obl_metAt e c d) 'anr (at 5 2)) (La1i (!! eximi d (iand anl (Lsyl obl_alsoEnds anr)))))))))))))
				(exp ,(dis 0 3 `(Lmpd ,(mps '(obl_launched hC hG hL) (launching (up 3) 'anrr) 'anrl 'anlr) (La1i (ax_mp obl_alsoEnds anim2)))))))))))

		(theorem F obl_blockZero ((P U M W class) (hW #"xSet W")) #"P = sxd_cons U M -> (pr mz W e. P <-> W = U)"
			`(ax_mp mEqId ,(of-names `((y ,Z)) '(imp (= y (mz)) (imp HERE (iff (wcel (pr y W) P) (= W U)))) '(exp (bitrd (Lsyl obl_elR anr) (Lsyl (obl_consZeroC hW) anl))))))
		(theorem F obl_startsHere ((C X P U D class) (bound a k set) (hC #"pNat C")) (str given " -> E. a a ec. yb_start P")
			`(!! xPut a ,(pS Z Z launch-set) (Lsyl (bi2i (!! abpD_startAt k)) (!! xPut k ,launch-set
				(iand (mpbird (Lsyl (obl_blockZero ,(pS Z V)) ,(pth (up 2) 'anl 'anl 'anr)) (mEqTrd (sylc xPairEq ,same anr) (opsSym ,(pth (up 2) 'anr 'anl))))
					(mEqTrd anlr ,(congr 'congr_yb_state same same '(opsSym anr))))))))
		(theorem F obl_beginsHere ((C X P U D class) (bound a b k k2 c set) (hC #"pNat C") (hL #"paLT C u1000000000000"))
			(str given " -> a ec. yb_start P -> E. b (b ec. yo_start (yod_prog X) /\\ pr a b e. obl_expand " target " " related ")")
			(let* ((g (up 4)) (k-is (snd `(xInjD ,Z ,V ,Z ,launch-set (mEqTrd (mpbid (Lsyl (obl_blockZero ,(pS Z V)) ,(pth g 'anl 'anl 'anr)) ,(fst (at 4 2))) ,(pth g 'anr 'anl)))))
					(begins `(Lsyl (!! iex k2) (iand ,(at 4 3) anr))))
				(named `(exp (Lmpd (Lsyl (bi1i (!! abpD_startAt k)) anr) (!! opsElim k (exp (Lmpd ,(pth (up 2) 'anr 'anr) (!! opsElim k2 (exp
					(!! xPut b ,(pS void-set Z Z V) (iand (Lsyl (bi2i obl_beginsAt) ,begins)
						,(mps `(obl_launchTo hC hL ,arena-set) (pth g 'anl 'anr) `(mEqTrd ,(snd (at 4 2)) ,(congr 'congr_yb_state same same k-is))
							`(!! iald c (exp (Lsyl (!! obl_alsoI a1 b1) (orrd (iand anr (Lsyl ,begins anl)))))))))))))))))))
		(theorem F obl_refinesAt1 ((C X P U D class) (bound a b c d e m set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str given " -> refines (traces (yb_start P) " target ") (traces (yo_start (yod_prog X)) " source ")")
			'(!! obl_simRefines a b c d e m (exp (Lsyl (!! obl_startsHere a k hC) anl)) (!! obl_beginsHere a b k k2 c hC hL) (!! obl_stuckHere m b hC) (!! obl_stepHere m b e c d hC hG hL)))
		(theorem F pub obl_refinesAt ((C X P U D class) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str given " -> refines (traces (yb_start P) " target ") (traces (yo_start (yod_prog X)) " source ")") (named '(obl_refinesAt1 hC hG hL)))
		))
