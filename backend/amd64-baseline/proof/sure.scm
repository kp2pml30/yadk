# How a machine is sure to come to a set of states: `abp_simSure` of the old backend, put together from steps
(define-library (backend amd64-baseline proof sure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(prefix (only (backend amd64-bootstrap proof sim halts) F) backend/amd64-bootstrap/proof/sim/halts:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/sure"))
		(import-unit F backend/amd64-bootstrap/proof/sim/halts:F)
		(define (sets p) `(Lsyl (bi1i mSetEq) ,p))
		# the parts of an edge of `abp_simQuiet`, and what is sure behind it
		(define (edge p) `(Lsyl (bi1i ahhQuietAt) ,p))
		(define (behind sure p) `(Lsyl ahhNext (iand (iand ,sure ,(fst (edge p))) ,(snd (edge p)))))

		(def F local abl_from ((R class) (a set) (dummy v set)) class #"{v | io_chain a R v}")
		(theorem F abl_fromAt ((R class) (a b set)) #"b ec. abl_from R a <-> io_chain a R b" '(!! mBeta x ioRC))
		(theorem F abl_chainOn ((R class) (a b c set)) #"io_chain a R b /\ io_chain b R c -> io_chain a R c"
			`(Lsyl (bi1i abl_fromAt) (Lsyl (!! ioInd v w (Lsyl (bi2i abl_fromAt) (Lsyl ioRS (iand (Lsyl (bi1i abl_fromAt) anlr) anr))))
				(iand (iand (La1i tru) (Lsyl (bi2i abl_fromAt) anl)) anr))))

		(theorem F abl_sureStops ((S X class) (a set)) #"abp_simSure S X a -> ~ run_endless (abp_simQuiet S X) a" (with-dummies (c) 'anr))
		(theorem F abl_liveOk ((S class) (a set)) #"abp_simLive S a -> ~ run_ub S a" (with-dummies (e d) 'anl))
		(theorem F pub abl_sureNow((S X class) (a set)) #"a ec. X -> abp_simSure S X a"
			`(iand (!! iald c (exp (orld (Lsyl (!! ioInd v w (sylc absurd ,(fst (edge 'anr)) anlr)) (iand (iand (La1i tru) anl) anr)))))
				(Lsyl (!! hlBackward y) (!! iald y (exp (sylc absurd ,(fst (edge 'anr)) anl))))))

		# The states that are `a` itself or sure
		(def F local abl_orSure ((S X class) (a set) (dummy v set)) class #"{v | v = a \/ abp_simSure S X v}")
		(theorem F abl_orSureAt ((S X class) (a b set)) #"b ec. abl_orSure S X a <-> b = a \/ abp_simSure S X b" '(!! mBeta x (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) ahhSureC)))
		(theorem F abl_sureEdge ((G wff) (S X class) (a set) (bound e d set) (hd #"G /\ pr a (pr e d) e. S -> e = mz /\ abp_simSure S X d"))
			#"G /\ iterEdge a d (abp_simQuiet S X) -> abp_simSure S X d"
			`(!! opsUse e (La1i (xSetN pZeroNat)) (Lsyl anr (Lsyl hd (iand ,(pth 'anl 'anl) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(snd (edge 'anlr))))))))
		(theorem F abl_orSureStep ((G wff) (S X class) (a set) (bound v e d set) (hd #"G /\ pr a (pr e d) e. S -> e = mz /\ abp_simSure S X d"))
			#"(G /\ v ec. abl_orSure S X a) /\ iterEdge v d (abp_simQuiet S X) -> d ec. abl_orSure S X a"
			`(Lsyl (bi2i abl_orSureAt) (orrd (Lmpd (Lsyl (bi1i abl_orSureAt) anlr) (eord
				(exp (Lsyl (!! abl_sureEdge e d hd) (iand ,(pth 'anl 'anl 'anl) (mpbid (Lsyl edgeL ,(sets 'anr)) anlr))))
				(exp ,(behind 'anr 'anlr)))))))
		(theorem F abl_liveI ((G wff) (S class) (a set) (bound p e d set) (hp #"G -> E. p pr a p e. S") (he #"G /\ pr a (pr e d) e. S -> e = mz"))
			#"G -> abp_simLive S a"
			'(iand (Lsyl (Lsyl (ax_mp anr con3) notnot1) hp) (!! iald e (!! iald d (exp he)))))
		(theorem F pub abl_sureStep ((G wff) (S X class) (a set) (bound p e d set) (hp #"G -> E. p pr a p e. S")
				(hd #"G /\ pr a (pr e d) e. S -> e = mz /\ abp_simSure S X d"))
			#"G -> abp_simSure S X a"
			`(iand
				(!! iald c (exp (Lmpd (Lsyl (bi1i abl_orSureAt) (Lsyl (!! ioInd v d (!! abl_orSureStep v e d hd))
						(iand (iand anl (La1i (ax_mp (ax_mp mEqId orl) (bi2i abl_orSureAt)))) anr))) (eord
					(exp (orrd (mpbird (Lsyl ahhLiveC ,(sets 'anr)) (Lsyl (!! abl_liveI p e d hp (Lsyl anl hd)) ,(pth 'anl 'anl)))))
					(exp (Lsyl ahhNow anr))))))
				(Lsyl (!! hlBackward d) (!! iald d (exp (Lsyl abl_sureStops (!! abl_sureEdge e d hd)))))))

		# The states that are sure to come to Y or to X
		(def F local abl_orVia ((S X Y class) (dummy v set)) class #"{v | abp_simSure S Y v \/ abp_simSure S X v}")
		(theorem F abl_orViaAt ((S X Y class) (b set)) #"b ec. abl_orVia S X Y <-> abp_simSure S Y b \/ abp_simSure S X b" '(!! mBeta x (oreqd ahhSureC ahhSureC)))
		(theorem F abl_orViaStep ((G wff) (S X Y class) (bound c w set) (hc #"G /\ c ec. Y -> abp_simSure S X c"))
			#"(G /\ c ec. abl_orVia S X Y) /\ iterEdge c w (abp_simQuiet S X) -> w ec. abl_orVia S X Y"
			`(Lsyl (bi2i abl_orViaAt) (Lmpd (Lsyl (bi1i abl_orViaAt) anlr) (eord
				(exp (casesd
					(exp (orrd ,(behind `(Lsyl hc (iand ,(pth 'anl 'anl 'anl 'anl) anr)) (pth 'anl 'anl 'anr))))
					(exp (orld (Lsyl ahhNext (iand (iand anlr anr) ,(snd (edge (pth 'anl 'anl 'anr)))))))))
				(exp (orrd ,(behind 'anr 'anlr)))))))
		(theorem F abl_viaNow ((G wff) (S X Y class) (b set) (bound c set) (hc #"G /\ c ec. Y -> abp_simSure S X c"))
			#"G /\ b ec. abl_orVia S X Y -> b ec. X \/ abp_simLive S b"
			`(Lmpd (Lsyl (bi1i abl_orViaAt) anr) (eord
				(exp (Lmpd (Lsyl ahhNow anr) (eord
					(exp (!! opsUse c (La1i xSetS) (Lsyl ahhNow (mpbid (Lsyl ahhSureC ,(sets 'anr))
						(Lsyl hc (iand ,(pth 'anl 'anl 'anl 'anl) (mpbird (Lsyl xClel ,(sets 'anr)) anlr)))))))
					(exp (orrd anr)))))
				(exp (Lsyl ahhNow anr)))))
		(def F local abl_ends ((R class) (dummy v set)) class #"{v | run_endless R v}")
		(theorem F abl_endsAt ((R class) (b set)) #"b ec. abl_ends R <-> run_endless R b" '(!! mBeta x hlEndC))
		(theorem F pub abl_sureVia ((G wff) (S X Y class) (a set) (bound c set) (ha #"G -> abp_simSure S Y a")
				(hc #"G /\ c ec. Y -> abp_simSure S X c"))
			#"G -> abp_simSure S X a"
			`(iand
				(!! iald x (exp (Lsyl (!! abl_viaNow c hc) (iand anl (Lsyl (!! ioInd c w (!! abl_orViaStep c w hc))
					(iand (iand anl (Lsyl (bi2i abl_orViaAt) (orld (Lsyl ha anl)))) anr))))))
				# a run that never stops has no state of Y, so it is one to Y as well
				(mtd (Lsyl abl_sureStops ha) (exp (Lsyl (!! run_endlessIn c w) (iand (Lsyl (bi2i abl_endsAt) anr) (!! iald c (exp
					(Lmpd (Lsyl (!! hlOnward w z) (Lsyl (bi1i abl_endsAt) anr)) (!! eximd w (exp (iand (Lsyl (bi2i abl_endsAt) ,(pth 'anr 'anr))
						(Lsyl (bi2i ahhQuietAt) (iand
							(mtd (Lsyl notnot1 (Lsyl (bi1i abl_endsAt) anlr)) (exp (Lsyl (Lsyl abl_sureStops hc) (iand ,(pth 'anl 'anl 'anl 'anl) anr))))
							,(snd (edge (pth 'anr 'anl)))))))))))))))))

		(theorem F abl_sureNext ((S X class) (a c e set))
			#"(abp_simSure S X a /\ ~ a ec. X) /\ pr a (pr e c) e. S -> e = mz /\ abp_simSure S X c"
			(let ((quiet `(Lsyl ahhLiveE (iand (Lmpd (Lsyl ahhNow anll) (eord (exp (sylc absurd ,(pth 'anl 'anl 'anr) anr)) (La1i Lid))) anr))))
				`(iand ,quiet (Lsyl ahhNext (iand anl (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,quiet)) anr))))))
		(theorem F abl_sureUb ((S X class) (a set)) #"abp_simSure S X a /\ run_ub S a -> a ec. X"
			`(Lmpd (Lsyl ahhNow anl) (eord (exp anr) (exp (sylc absurd (Lsyl abl_liveOk anr) ,(pth 'anl 'anr))))))
		(theorem F abl_move ((S R class) (a b x y set)) #"(x = a /\ y = b) /\ abp_simSure S (abp_simTo R b) a -> abp_simSure S (abp_simTo R y) x"
			`(!! abl_sureVia c (mpbird (Lsyl ahhSureC ,(sets 'anll)) anr)
				(Lsyl abl_sureNow (Lsyl (bi2i ahhToAt) (sylc xElL (Lsyl xEq2 (opsSym ,(pth 'anl 'anl 'anr))) (Lsyl (bi1i ahhToAt) anr))))))
))
