# `elf_regStep` against `elf_step`: a state where the old relation has a step has no other one in the new
(define-library (backend amd64-baseline proof old)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model linux regs) F) model/linux/regs:)
		(prefix (only (backend amd64-bootstrap proof elf) F) backend/amd64-bootstrap/proof/elf:)
		(prefix (only (backend amd64-bootstrap proof sim refines) F) backend/amd64-bootstrap/proof/sim/refines:)
		(prefix (only (backend amd64-baseline proof apart) F) backend/amd64-baseline/proof/apart:)
		(prefix (only (backend amd64-baseline proof data) F) backend/amd64-baseline/proof/data:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/old"))
		(import-unit F model/linux/regs:F)
		(import-unit F backend/amd64-bootstrap/proof/elf:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/refines:F)
		(import-unit F backend/amd64-baseline/proof/apart:F)
		(import-unit F backend/amd64-baseline/proof/data:F)
		# the projection along STEPS, the first applied first
		(define (p . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(theorem F abl_add0 ((p set)) #"pAdd p mz = p"
			`(ax_mp tru (!! opsUse x (La1i xSetS) (!! opsUseZero z (!! opsUsePlus z c (Lsyl finiteZero anr)
				(!! opsAddBase x z c ,(p 'anl 'anl 'anr) anlr anr))))))
		(theorem F abl_callI ((V class) (p set)) #"x_byte V p = x_escape /\ a64_at V p u1 x_syscall -> abl_call V p"
			'(iand (mEqTrd (Lsyl congr_x_byte (iand (La1i mEqId) (La1i abl_add0))) anl) anr))
		# Where `cpu_reg` has a step the old relation has none
		(theorem F abl_none ((Z wff) (N class) (a p r k v q s m set) (bound w q2 r2 k2 set))
			#"E. w pr a w e. elf_step N -> cpu_reg v p r k q s m /\ (a = elf_state p r k /\ v = elf_image k N) -> Z"
			(let* ((image (p 'anl 'anr 'anr 'anr))
					(step `(sylc xElL (Lsyl congr_pr (iand ,(p 'anr 'anr 'anl) (La1i mEqId))) anl))
					# in 2 cases: the second octet is that of `syscall`, so the first is not, or it is not
					(esc `(mtd (Lsyl anr (Lsyl (! abl_apart v p r k q s m v v v v v) ,(p 'anl 'anr 'anl)))
						(exp (Lsyl abl_callI (iand (mEqTrd (Lsyl congr_x_byte (iand (Lsyl ,image anl) (La1i mEqId))) anr)
							(mpbird (Lsyl congr_a64_at (iand (Lsyl ,image anl) (iand (La1i mEqId) (iand (La1i mEqId) (La1i mEqId))))) ,(p 'anl 'anr)))))))
					(step2 `(casesd (exp (sylc (!! abp_elfOne q2 r2 k2) ,esc (Lsyl ,step anl)))
						(exp (sylc (!! abp_elfIns q2 r2 k2) anr (Lsyl ,step anl)))))
					(clash `(sylc absurd (Lsyl anl (Lsyl abl_apart ,(p 'anl 'anr 'anl)))
						(mpbid (Lsyl abp_insC (iand (iand (opsSym ,image) (La1i mEqId)) (iand (La1i mEqId) (La1i mEqId)))) ,(p 'anr 'anr 'anl)))))
				`(!! eex w (exp (Lmpd ,step2
					(Lcom12 ,(binds 'eex '(q2 r2 k2) `(Lcom12 (exp ,clash)))))))))
		(theorem F abl_dataNone ((Z wff) (N class) (a p r k v q s d set) (bound w q2 r2 k2 m set))
			#"E. w pr a w e. elf_step N -> cpu_reg v p r (elf_data k N) q s d /\ (a = elf_state p r k /\ v = elf_image k N) -> Z"
			`(exp (Lmpd (Lsyl (!! abl_dataReg m) ,(p 'anr 'anl)) (Lcom12 (!! eex m (Lcom12 (exp
				(sylc (!! abl_none w q2 r2 k2) ,(p 'anl 'anl) (iand ,(p 'anr 'anl) ,(p 'anl 'anr 'anr))))))))))
		(theorem F abl_only ((N T class) (a set) (bound w set) (ht #"xSet T"))
			#"E. w pr a w e. elf_step N -> pr a T e. elf_regStep N -> pr a T e. elf_step N"
			(let* (# the context: the old step, s = a /\ d = T, then (s = the state /\ d = pr e u) /\ v = the image
					# UP goes to it from the context and 1 case of the step
					(state (λ (up) `(mEqTrd (opsSym ,(p up 'anl 'anr 'anl)) ,(p up 'anr 'anl 'anl))))
					(run (λ (step none up) `(Lmpd ,step (eord (exp anr) (exp (sylc ,none ,(p up 'anl 'anl) (iand anr (iand ,(state up) ,(p up 'anr 'anr)))))))))
					(ins `(iand ,(run (p 'anr 'anr 'anl) '(!! abl_none w q3 r3 k3) (p 'anl 'anl 'anl))
						(sylc (!! eximd d2 (exp ,(run 'anr '(!! abl_dataNone w q3 r3 k3 m3) (p 'anl 'anl)))) ,(p 'anl 'anl) ,(p 'anr 'anr 'anr))))
					(on `(iand ,(p 'anr 'anl) (iand
						(Lmpd ,(p 'anr 'anr 'anl) (eord (exp (Lsyl orl (iand ,(p 'anr 'anl) ,ins))) (exp (Lsyl orr anr))))
						,(p 'anr 'anr 'anr))))
					(goes `(sylc ,(binds 'eximd '(q r2 k2) `(exp ,on)) (iand ,(p 'anl 'anl) ,(p 'anl 'anr 'anl)) anr))
					(body `(iand ,(p 'anr 'anl) (Lmpd ,(p 'anr 'anr) (eord (exp (Lsyl orl ,goes)) (exp (Lsyl orr anr))))))
					(keep (λ (vs k) `(sylc ,(binds 'eximd vs `(exp ,k)) (iand anl ,(p 'anr 'anl)) ,(p 'anr 'anr)))))
				`(exp (Lsyl (!! xRelI s d xSetS ht)
					(sylc ,(binds 'eximd '(s d) `(exp (iand ,(p 'anr 'anl) ,(keep '(p r k e u v) body))))
						anl (Lsyl (!! xRelE s d xSetS ht) anr))))))
		(theorem F abl_more ((N class) (a t set)) #"pr a t e. elf_step N -> pr a t e. elf_regStep N"
			`(Lsyl (!! xRelI s d xSetS xSetS) (Lsyl
				,(binds 'eximi '(s d) `(anim2 ,(binds 'eximi '(p r k e u v)
					`(anim2 (orim ,(binds 'eximi '(q r2 k2) '(anim2 (anim1 (orim (anim2 (anim orl (!! eximi d2 orl))) Lid)))) Lid)))))
				(!! xRelE s d xSetS xSetS))))
		(theorem F abl_state ((N T class) (a set) (ht #"xSet T")) #"pr a T e. elf_regStep N -> ~ a = mz"
			(let ((state `(mEqTrd (opsSym ,(p 'anl 'anl 'anl)) ,(p 'anl 'anr 'anl 'anl 'anl))))
				(with-dummies (q r2 k2 d2) `(Lsyl ,(binds 'eex '(s d) `(imp (Lcom12 ,(binds 'eex '(p r k e u v)
						`(Lcom12 (exp (mtd (La1i (xPairNe xSetS)) (exp (mEqTrd (opsSym ,state) anr)))))))))
					(!! xRelE s d xSetS ht)))))
		(theorem F abl_ubOld ((N class) (a set) (bound w set)) #"run_ub (elf_regStep N) a -> run_ub (elf_step N) a"
			'(anim2 (con3 (!! eximi w abl_more))))

		# Both machines are in the same state
		(def F local abl_same ((dummy a b set)) class #"relationClass a b (a = b)")
		(theorem F abl_sameE ((a b set)) #"pr a b e. abl_same -> a = b"
			`(Lsyl (!! eex x (!! eex y (mEqTrd (opsSym ,(p 'anl 'anl)) (mEqTrd anr ,(p 'anl 'anr))))) (!! xRelE x y xSetS xSetS)))
		(theorem F abl_sameI ((a b set)) #"a = b -> pr a b e. abl_same"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (Lsyl (!! xRelI x y xSetS xSetS)
				(Lsyl (!! iex x) (Lsyl (!! iex y) (iand (iand ,(p 'anl 'anr) anr)
					(mEqTrd ,(p 'anl 'anr) (mEqTrd ,(p 'anl 'anl) (opsSym anr))))))))))
		(theorem F abl_step ((N class) (a b c e set) (bound d w set))
			#"pr a b e. abl_same -> pr a (pr e c) e. elf_regStep N -> e = mz /\ pr c b e. abl_same \/ E. d (pr b (pr e d) e. elf_step N /\ pr c d e. abl_same) \/ run_ub (elf_step N) b"
			(let ((same (λ (path) `(Lsyl abl_sameE ,path))) (set2 '(xSetP xSetS xSetS)))
				`(exp (casesd
					(exp (Lsyl orl (Lsyl orr (!! xPut d xSetS (iand
						(sylc xElL (Lsyl congr_pr (iand ,(same (p 'anl 'anl 'anl)) (Lsyl congr_pr (iand (La1i mEqId) (opsSym anr)))))
							(sylc (!! abl_only w ,set2) ,(p 'anl 'anr) ,(p 'anl 'anl 'anr)))
						(Lsyl abl_sameI (opsSym anr)))))))
					(exp (Lsyl orr (mpbid (Lsyl abpS_ubCong ,(same (p 'anl 'anl)))
						(iand (Lsyl (abl_state ,set2) ,(p 'anl 'anr)) anr))))))))
		(theorem F pub abl_oldTraces ((X class)) #"refines (elf_regTraces X) (elf_traces X)"
			(let ((into '(mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) anl)))
				`(ax_mp tru (!! abp_simRefines a b c d e
					(La1i (!! eex b (!! xPut a xSetS ,into)))
					(La1i (!! xPut b xSetS (iand ,into (Lsyl abl_sameI (opsSym anr)))))
					(La1i (exp (mpbid (Lsyl abpS_ubCong (Lsyl abl_sameE anl)) (Lsyl (!! abl_ubOld w) anr))))
					(La1i (!! abl_step d w))))))))
