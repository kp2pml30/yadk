# A branch that nothing waits for as the 1st item of a body
(define-library (backend baseline proof forkruns)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(only (backend baseline proof lowruns) S g from run)
		(prefix (only (backend baseline proof fusedjumps) F) backend/baseline/proof/fusedjumps:)
		(prefix (only (backend baseline proof forkgoes) F) backend/baseline/proof/forkgoes:))
	(export F arm-sets arm-hyps arm-args arm-sums branch-goes)
	(begin
		(define F (unit "backend/baseline/proof/forkruns"))
		(import-unit F backend/baseline/proof/fusedjumps:F)
		(import-unit F backend/baseline/proof/forkgoes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (cut p body) `(Lmpd ,p (exp ,body)))
		(define fork (offset "blc_op-branch"))

		# --A branch has 1 name
		(theorem F bli_branchNat ((F X class)) "blt_branch F X -> sx_isNat X" (named (on 'anl 'anl)))
		(theorem F bli_putC ((N A X Y C D V class)) "X = Y -> blt_put blc_op_branch N A X C D V = blt_put blc_op_branch N A Y C D V" (proof (by congr)))
		(theorem F bli_branchPut ((F X class) (bound n a c d v z set)) #"blt_branch F X -> E. n E. a E. c E. d E. v E. z (F = blt_put blc_op_branch n a z c d v /\ z = natv X)"
			(named `(Lmpd anr ,(foldr (λ (x p) `(!! eximd ,x ,p))
				`(exp (Lmpd (Lsyl blr_natSet (Lsyl natvNat ,(on 'anl 'anl 'anl))) (!! eximd z (exp (iand (mEqTrd anlr (Lsyl bli_putC (opsSym anr))) anr))))) '(n a c d v)))))
		(define (sets k) (if (= k 1) 'xSetS `(xSetP xSetS ,(sets (- k 1)))))
		(define (behind k p) `(xInjD xSetS ,(sets k) xSetS ,(sets k) ,p))
		(theorem F bli_branchOne ((F X Y class) (bound n a c d v z i j k l m w set)) #"blt_branch F X /\ blt_branch F Y -> X = Y"
			(let ((eq `(mEqTrd (opsSym ,(on 'anl 'anr 'anl)) ,(on 'anr 'anl))))
				(named `(Lmpd (Lsyl (!! bli_branchPut n a c d v z) anl) ,(elim '(n a c d v z) `(exp (Lmpd (Lsyl (!! bli_branchPut i j k l m w) ,(on 'anl 'anr)) ,(elim '(i j k l m w) `(exp
					(Lmpd (mEqTrd (opsSym ,(on 'anl 'anr 'anr)) (mEqTrd ,(fst (behind 3 (snd (behind 4 (snd (behind 5 (snd `(xInjD ,(num fork) ,(sets 6) ,(num fork) ,(sets 6) ,eq)))))))) ,(on 'anr 'anr)))
						(sylc natvInj (Lsyl bli_branchNat ,(on 'anl 'anl 'anl)) (Lsyl bli_branchNat ,(on 'anl 'anl 'anr)))))))))))))

		# --What waits there
		(theorem F bli_allWaits ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class)) (str (all-of "V" "M" "G" "H" "W" "Z" "F" "Hw" "K" "Sr" "D" "I" "Q" "Rg") " -> bls_waits M A Hw")
			(named (on 'anl 'anl 'anr 'anl 'anr)))
		(define F (at-terms F "bli_unfusedAt" '(Hw T) '() "blr_unfused Hw T" '(x f) '() (λ (x f) (str "Hw = pr " x " " f " -> bl_fuse " x " " f " T = sx_Z"))))
		(define the-branch "(sx_bBranch Cx T1 T2)")
		(define F (add-closed F 'bli_forkWaits '((M A Hw Fi Cx T1 T2 class) (dummies x f p q r n a c d v z i j k l m w set))
			(str #"(bls_waits M A Hw /\ (blr_entered Hw Fi /\ blr_unfused Hw " the-branch #")) /\ blt_branch Fi Cx -> Hw = mz")
			# 0 is the premise, 1 the comparison that `enter` lets wait, 2 the one that is in the memory, 3 its kind
			(let* ((name-of `(Lsyl bli_branchNat ,(on 'anl 'anl 'anr 'anr))) (name-is `(Lsyl (!! bli_branchOne n a c d v z i j k l m w) (iand ,(on 'anl 'anl 'anr 'anr) ,(on 'anl 'anl 'anl 'anr))))
					(none `(mEqTrd (sxn_syl3 bl_fuseEq ,same ,same (sxn_syl3 sx_bBranch_eq ,name-is ,same ,same)) (Lmpd ,(on 'anl 'anl 'anr 'anl) (Lsyl (bli_unfusedAt xSetS xSetS) ,(on 'anl 'anl 'anl 'anl 'anr 'anr)))))
					(case-of (λ (kind)
						(let* ((node `(ax_mp ws_setSet (ax_mp ws_setSet ,(string->symbol (str "sx_b" (car kind) "_set"))))) (is (snd `(xInjD xSetS xSetS xSetS ,node (mEqTrd (opsSym ,(on 'anl 'anl 'anr 'anl)) ,(on 'anr 'anr)))))
								(jump `(Lsyl ,(string->symbol (str "blr_fusedJump" (car kind))) (iand ,name-of ,is))))
							`(exp (sylc absurd (La1i ,(ne (cdr kind) 0)) (mEqTrd (opsSym ,jump) (mEqTrd (Lsyl natvEq ,none) (La1i natv_Z)))))))))
				(named `(Lmpd ,(on 'anl 'anr 'anl) (eord (exp anr) (eord (exp (sylc absurd anr (Lsyl bli_forkLow ,(on 'anl 'anr)))) ,(elim '(x f)
					`(exp (Lmpd ,(on 'anl 'anl 'anl) (eord (exp ,(on 'anr 'anr)) ,(elim '(p q r) `(exp (Lmpd ,(on 'anr 'anr) (eord ,(case-of '("Eq" . #x85)) ,(case-of '("Ltu" . #x83)))))))))))))))))

		# --The premises that don't depend on the state where the branch is at work
		(define later "(pr (blt_with Fc Ec Wc) Rd)")
		(define past "(pAdd Z blc_size_branch)")
		(define (goes z eh s d ra i x js ij) (sp "Gi -> bli_goes J Vf A B C O S" z "Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev" eh "Lo Co Cc Cb Ct Cw P L R" s d "Y" ra i x js ij "b"))
		(define arm-sets '(A G H W Z F Y Ua Ub Uc Fi E X Sa Da Sb Db In Ib Im Ra Rb Fc Ec Wc Rd Js T1 T2 Na Nc N))
		(define arm-args '(J Vf A B C O S G H Sr D W Z F Ls Ad Nb Ka Ku Kp Kq Ke Zs Dp Ev Eg Eh Lo Cr Co Cc Cb Ct Cw Y Ua Ub Uc Fi E X Cx Xc Jc Sa Da Sb Db I In Ib Im Ij Fu Ra Rb Fc Ec Wc Rd Js T1 T2 Kw Na Nc P L R N))
		# where HW waits, with SV octets that the ledger kept for it
		(define (arm-hyps hw sv)
			`((hKs #"Gi -> pNat Ke /\ (pNat Ka /\ pNat Ku)") (hKp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw") (hF "Gi -> blt_branch Fi Cx") (hLater "Gi -> ~ blt_opens (blt_with Fc Ec Wc)")
				(hFork "Gi -> blt_fork Vf Ls Xc Jc I In Im") (hLink "Gi -> blr_links Eh") (hLinkIn "Gi -> blr_links Eg") (hFiner "Gi -> blr_finer Eg Eh")
				(hQuiet "Gi -> blr_quiet A B C S Nb Ev Eg Lo") (hLows "Gi -> blr_lowsGo Lo") (hUn "Gi -> blr_undoes A B C S Nb Ev Eg Lo Cr")
				(hCr ,(str "Gi -> A. u pr (pr u Ra) (pr (blm_and (blm_and u Ua) Ub) " later ") e. Cr"))
				(hT "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eh Lo Co Cc Cb P L R b") (hTIn "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eg Lo Co Cc Cb P L R b")
				(hClose "Gi -> bli_closes J Vf A B C O S Ls Ad Nb Zs Dp Ev Eg Lo Co Cc Cb Ke P L R b") (hMeet "Gi -> bli_meets J Vf A B C O S Ls Ad Nb Zs Dp Ev Eg Lo Co Cc Cb Kp Kq P L R b")
				(hRow ,(str "Gi -> A. a (pr (blt_with Fi E X) a e. Ct -> bli_branches J Vf A B C O S Ls Ad Nb Ka Ku (pAdd (blt_entering Kp Kq Fi E) (pAdd Ke (pAdd Ka Ku))) Co Cc Cb P L R Sr D I Fi E X " hw " Xc Jc Sa Da Sb Db In Im Fu " sv " a b)"))
				(hOne ,(goes past "Eg" "Sa" "Da" "Ra" "In" "(pr T1 Ua)" "Rb" "Ib")) (hGap ,(sp "Gi -> bli_gaps J Vf A B C O S" past "Ls Ad Nb Ku Zs Dp Ev Eg Lo Co Cc Cb Ct Cw P L R Rb Ib Ub" later "Im b")) (hTwo ,(goes "Z" "Eh" "Sb" "Db" later "Im" "(pr T2 Uc)" "Js" "Ij"))))
		(define arm-sums "(blm_and Ua (blm_and Ub Uc))")
		# `bli_forkGo` in a context D deep, with what is known of the state there, where the variables SMALL are sets
		(define (branch-goes d small state)
			(let ((is (λ (v) (if (memq v small) S (string->symbol (str "s" (symbol->string v)))))) (known (λ (h) (if (eq? h 'hCr) `(Lsyl (!! eal u) ,(g d h)) (g d h)))))
				`(!! bli_forkGo a ,@(map is '(M V K A G H W Z F Y U Ua Ub Uc Fi E X Sa Da Sb Db In Ib Im Ra Rb Fc Ec Wc Rd Js T1 T2 Na Nc N)) ,@(map known (map car (arm-hyps "mz" "mz"))) ,@state)))

		# --Where nothing waits
		(define waits `(Lsyl bli_forkWaits (iand (iand (Lsyl bli_allWaits ,(run 1 'all)) (iand ,(run 1 'entered) ,(from 1 1 'anl 'anl 'anr 'anl 'anl 'anr))) ,(g 1 'hF))))
		(define due-is `(Lsyl (!! bli_dueIs x2 f2 r2) (iand ,waits ,(run 1 'due))))
		(define state `(iand (mpbird (Lsyl bli_allC (iand ,(fst due-is) (iand ,(fst (snd due-is)) (opsSym ,waits)))) ,(run 1 'all)) ,(snd (snd due-is))))
		(define F (add-closed F 'bli_forkRuns
			`((Gi wff) (,@arm-args class) (b set) (bound a u set) (dummies m v k h s d i q g n o r x2 f2 r2 set)
				,@(map (λ (v) (list (string->symbol (str "s" (symbol->string v))) (str "xSet " (symbol->string v)))) arm-sets) ,@(arm-hyps "mz" "mz"))
			(sp "Gi -> blr_runs J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y" the-branch "Fi E X Ra I" arm-sums "Js Ij Na Nc P L R N b")
			`(Lsyl (!! bli_runsSet ,@runs-vars) ,(all-in runs-vars `(exp ,(cut state
				`(mpbid ,(congr 'congr_blp_ok same same same same same same same (from 2 2 'anr))
					,(branch-goes 2 '(M V K U) (list (run 2 'ready) `(iand ,(run 2 'rowed) ,(run 2 'says)) (run 2 'work) (run 2 'between) (run 2 'most) `(iand ,(run 2 'sum) ,(run 2 'sum-after)) (from 2 2 'anl) (run 2 'body) (run 2 'ends)
						`(Lsyl (!! bli_sparedNone x2 ,S) (iand (Lsyl bli_allRoom ,(from 2 2 'anl)) ,(snd (run 2 'body)))))))))))))
))
