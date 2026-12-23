# A simulation where both machines run in silence between the related states
(define-library (backend amd64-baseline proof ahead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(prefix (only (backend amd64-baseline proof sure) F) backend/amd64-baseline/proof/sure:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/ahead"))
		(import-unit F backend/amd64-baseline/proof/sure:F)
		(define same '(La1i mEqId))
		(define (sets p) `(Lsyl (bi1i mSetEq) ,p))
		(define (case-ex x body) `(Lcom12 (!! eex ,x (Lcom12 (exp ,body)))))

		(def F abl_ahead ((S1 S2 R class) (a b set) (dummy q set)) wff
			#"E. q (abp_simSilentRun S2 b q /\ (abl_sure S1 (abl_to R q) a \/ run_ub S2 q))")
		(theorem F abl_silentC ((S class) (b d q set)) #"d = b -> (abp_simSilentRun S d q <-> abp_simSilentRun S b q)"
			`(!! exeqd n (Lsyl foldInit ,(sets 'Lid))))
		(theorem F abl_silentEnd ((S class) (b d q set)) #"d = q -> (abp_simSilentRun S b d <-> abp_simSilentRun S b q)"
			`(!! exeqd n (Lsyl foldR ,(sets 'Lid))))
		(theorem F abl_aheadC((S1 S2 R class) (a b x y set)) #"x = a /\ y = b -> (abl_ahead S1 S2 R x y <-> abl_ahead S1 S2 R a b)"
			'(!! exeqd q (aneqd (Lsyl abl_silentC anr) (oreqd (Lsyl abl_sureC anl) (La1i Lbiid)))))
		(def F local abl_behind ((S1 S2 R class) (dummy a b set)) class #"relationClass a b (abl_ahead S1 S2 R a b)")
		(theorem F abl_behindE ((S1 S2 R class) (a b set)) #"pr a b e. abl_behind S1 S2 R -> abl_ahead S1 S2 R a b"
			`(Lsyl (!! eex x (!! eex y (mpbid (Lsyl abl_aheadC anl) anr))) (!! xRelE x y xSetS xSetS)))
		(theorem F abl_behindI ((S1 S2 R class) (a b set)) #"abl_ahead S1 S2 R a b -> pr a b e. abl_behind S1 S2 R"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (Lsyl (!! xRelI x y xSetS xSetS) (Lsyl (!! iex x) (Lsyl (!! iex y)
				(iand (iand anlr anr) (mpbird (Lsyl abl_aheadC (iand anlr anr)) anll))))))))
		(theorem F pub abl_aheadHere ((S1 S2 R class) (a b set)) #"abl_sure S1 (abl_to R b) a -> abl_ahead S1 S2 R a b"
			`(!! xPut q xSetS (iand (Lsyl abp_simSilent0 anr) (orld (Lsyl abl_move (iand (iand ,same anr) anl))))))

		# v is the state of S2 to which `a` is related, and b the one to whose instruction S1 is sure to come
		(theorem F pub abl_aheadRefines ((G wff) (I1 S1 I2 S2 R class) (bound a b c d e set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ abl_ahead S1 S2 R a b)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. d (pr b (pr e d) e. S2 /\ abl_ahead S1 S2 R c d) \/ run_ub S2 b"))
			#"G -> refines (traces I1 S1) (traces I2 S2)"
			(let* ((rel (λ (p) `(Lsyl (bi1i abl_toAt) ,p)))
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
							(exp (Lmpd (Lmpd ,(pth 'anl 'anl 'anl 'anr) (Lmpd ,(rel 'anr) (Lsyl hs ,(pth 'anl 'anl 'anl 'anl 'anl)))) (eord
								# b steps to d, which is p and q
								,(case-ex 'd `(orrd (!! xPut u xSetS (!! xPut p xSetS (!! xPut q xSetS (iand
									(iand (iand (mpbird (Lsyl abl_silentEnd ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anl 'anl 'anl 'anl 'anr 'anl))
											(sylc xElL (sylc xPairEq (opsSym ,(pth 'anl 'anl 'anr)) (Lsyl xEq2 (opsSym ,(pth 'anl 'anr)))) ,(pth 'anl 'anl 'anl 'anr 'anl)))
										(Lsyl abp_simSilent0 (mEqTrd anr (opsSym anlr))))
									(orld ,(as (pth 'anl 'anl 'anl 'anr 'anr)))))))))
								(exp (orld ,(here (pth 'anl 'anl 'anl 'anr 'anl) `(orrd ,(stuck 'anr))))))))
							(exp (orld ,(here (pth 'anl 'anl 'anr 'anl) (let ((next `(Lsyl (Lsyl abl_sureNext (iand (iand anlr anr) ,(pth 'anl 'anl 'anl 'anr))) anl)))
								`(orld (iand (Lsyl anl ,next) ,(as `(Lsyl abl_aheadHere (Lsyl anr ,next))))))))))
						`(orld ,(here (pth 'anl 'anr 'anl) `(orrd ,(stuck 'anr))))))))))))))
