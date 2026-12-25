# The simulation of backend/amd64-baseline/proof/ahead.scm, where a step from related states may also keep the state of S2
(define-library (backend wasm proof ahead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up pth)
		(prefix (only (backend amd64-baseline proof ahead) F) backend/amd64-baseline/proof/ahead:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/ahead"))
		(import-unit F backend/amd64-baseline/proof/ahead:F)
		(define same '(La1i mEqId))
		(define (sets p) `(Lsyl (bi1i mSetEq) ,p))
		(define (case-ex x body) `(Lcom12 (!! eex ,x (Lcom12 (exp ,body)))))

		# v is the state of S2 to which `a` is related, and b the one to whose instruction S1 is sure to come
		(theorem F pub bwd_aheadRefines ((G wff) (I1 S1 I2 S2 R class) (bound a b c d e set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ abp_simAhead S1 S2 R a b)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> (e = mz /\ pr c b e. R \/ E. d (pr b (pr e d) e. S2 /\ abp_simAhead S1 S2 R c d)) \/ run_ub S2 b"))
			#"G -> refines (traces I1 S1) (traces I2 S2)"
			(let* ((rel (λ (p) `(Lsyl (bi1i ahhToAt) ,p)))
					# at u = b, by the run to b, what holds there
					(here (λ (run p) `(!! xPut u xSetS (iand (mpbird (Lsyl abl_silentEnd anr) (Lsyl ,run anl)) ,p))))
					(stuck (λ (p) `(mpbird (Lsyl abpS_ubCong anr) (Lsyl ,p anl)))) (behind (λ (d) `(Lsyl abl_behindE (Lsyl anr ,(up d)))))
					(split (λ (p l r) `(Lmpd ,p (eord (exp ,l) (exp ,r)))))
					(as (λ (p) `(Lsyl abl_behindI (mpbird (Lsyl abl_aheadC (iand ,same anr)) ,p)))))
				`(!! abp_simRefinesRun a v c e u p q
					(exp (Lmpd (Lsyl (!! eex v (!! xPut b xSetS (mpbird (Lsyl xClel ,(sets 'anr)) anl))) anr) (Lsyl st anl)))
					(exp (Lmpd (Lmpd anr (Lsyl hi anl)) ,(case-ex 'b `(!! xPut v xSetS (iand
						(mpbird (Lsyl xClel ,(sets 'anr)) ,(pth 'anl 'anr 'anl)) ,(as (pth 'anl 'anr 'anr)))))))
					(exp (exp (Lmpd ,(behind 1) ,(case-ex 'b (here (pth 'anr 'anl) (stuck (split (pth 'anr 'anr)
						`(Lmpd ,(pth 'anl 'anl 'anr) (sylc hu ,(pth 'anl 'anl 'anl 'anl) ,(rel `(Lsyl abl_sureUb (iand anr ,(pth 'anl 'anl 'anr))))))
						'anr)))))))
					(exp (exp (Lmpd ,(behind 1) ,(case-ex 'b (split (pth 'anr 'anr)
						`(casesd
							(exp (Lmpd (Lmpd ,(pth 'anl 'anl 'anl 'anr) (Lmpd ,(rel 'anr) (Lsyl hs ,(pth 'anl 'anl 'anl 'anl 'anl)))) (eord (eord
								# S2 stays at b
								(exp (orld ,(here (pth 'anl 'anl 'anl 'anr 'anl) `(orld (iand ,(pth 'anl 'anr 'anl)
									,(as `(Lsyl abl_aheadHere (Lsyl abl_sureNow (Lsyl (bi2i ahhToAt) ,(pth 'anl 'anr 'anr))))))))))
								# b steps to d, which is p and q
								,(case-ex 'd `(orrd (!! xPut u xSetS (!! xPut p xSetS (!! xPut q xSetS (iand
									(iand (iand (mpbird (Lsyl abl_silentEnd ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anl 'anl 'anl 'anl 'anr 'anl))
											(sylc xElL (sylc xPairEq (opsSym ,(pth 'anl 'anl 'anr)) (Lsyl xEq2 (opsSym ,(pth 'anl 'anr)))) ,(pth 'anl 'anl 'anl 'anr 'anl)))
										(Lsyl abp_simSilent0 (mEqTrd anr (opsSym anlr))))
									(orld ,(as (pth 'anl 'anl 'anl 'anr 'anr))))))))))
								(exp (orld ,(here (pth 'anl 'anl 'anl 'anr 'anl) `(orrd ,(stuck 'anr))))))))
							(exp (orld ,(here (pth 'anl 'anl 'anr 'anl) (let ((next `(Lsyl (Lsyl abl_sureNext (iand (iand anlr anr) ,(pth 'anl 'anl 'anl 'anr))) anl)))
								`(orld (iand (Lsyl anl ,next) ,(as `(Lsyl abl_aheadHere (Lsyl anr ,next))))))))))
						`(orld ,(here (pth 'anl 'anr 'anl) `(orrd ,(stuck 'anr))))))))))))))
