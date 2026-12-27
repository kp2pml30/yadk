# The words that the pair of a jump pushes are a set, whatever the words of the record are: those are 2 higher, which is their image by a function
(define-library (backend baseline proof downwords)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with)
		(only (backend baseline proof terms) str V)
		(prefix (only (bootstrap sx enc ind) F) bootstrap/sx/enc/ind:)
		(prefix (only (backend baseline proof made) F) backend/baseline/proof/made:)
		(prefix (only (backend baseline proof grows) F) backend/baseline/proof/grows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/downwords"))
		(import-unit F bootstrap/sx/enc/ind:F)
		(import-unit F backend/baseline/proof/made:F)
		(import-unit F backend/baseline/proof/grows:F)

		# --The word z is y, 2 higher
		(define (higher k v) (str "pr (pAdd u2 " k ") (pAdd " v " u2)"))
		(define (moved k v) (str "(y = pr " k " " v #" /\ z = " (higher k v) ")"))
		(define up-set '(xSetP blm_addSet blm_addSet))
		(def F local blq_moves ((y z set) (dummy k v set)) wff (str "E. k E. v " (moved "k" "v")))
		(theorem F blq_movedC ((y z i j k v set)) (str #"i = k /\ j = v -> (" (moved "i" "j") " <-> " (moved "k" "v") ")") (proof (by congr)))
		(theorem F blq_higherC ((i j k v set)) (str #"i = k /\ j = v -> " (higher "i" "j") " = " (higher "k" "v")) (proof (by congr)))
		(theorem F blq_movedTo ((z k v i j set)) (str #"pr k v = pr i j /\ z = " (higher "i" "j") " -> z = " (higher "k" "v"))
			(let ((eqs `(xInjD ,V ,V ,V ,V anl))) (tr 'anr `(Lsyl blq_higherC (iand ,(sym (fst eqs)) ,(sym (snd eqs)))))))
		(def F local blq_movesOne ((y set) (dummy x z set)) wff "E. x A. z (blq_moves y z -> z =s x)")
		(theorem F blq_someMoved ((y set) (bound k v x z set)) "E. k E. v y = pr k v -> blq_movesOne y"
			(named `(!! eex k (!! eex v (!! xPut x ,up-set (!! iald z (exp ,(with 'i1 'anr (with 'j1 'anr
				`(Lsyl (bi1i mSetEq) ,(tr `(Lsyl blq_movedTo (iand ,(tr (sym (from 3 'anl)) (fst 'anr)) ,(snd 'anr))) (sym (from 3 'anr)))))))))))))
		(theorem F blq_noneMoved ((y set) (bound k v x z set)) "~ E. k E. v y = pr k v -> blq_movesOne y"
			(named '(Lsyl (!! iex x) (!! iald z (exp (sylc absurd anl (Lsyl (!! eximi k (!! eximi v anl)) anr)))))))
		(theorem F blq_movesMost ((y set)) "T. -> blq_movesOne y" (named '(casesd (exp (Lsyl (!! blq_someMoved k1 v1 x1 z1) anr)) (exp (Lsyl (!! blq_noneMoved k1 v1 x1 z1) anr)))))
		(def F local blq_isImage ((h x set) (dummy y z set)) wff #"A. z (z es. x <-> E. y (y es. h /\ blq_moves y z))")
		(define image "blq_isImage h x")
		(theorem F blq_imageSet ((h set) (bound x y z set)) (str "T. -> E. x " image) '(Lsyl (!! ax_rep x y z) (!! iald y blq_movesMost)))
		(theorem F blq_memberC ((x z set) (A class)) "z = A -> (z e. x <-> A e. x)" (proof (by congr)))
		(theorem F blq_imageHas ((h x k v set) (bound y z set)) (str image #" /\ pr k v e. h -> " (higher "k" "v") " e. x")
			(named `(!! opsUse z (La1i ,up-set) (!! opsUse y (La1i (xSetP ,V ,V)) (mpbid (Lsyl blq_memberC ,(at 2 1))
				(Lsyl sx_elOf (Lsyl (bi2i mMember) (mpbird (Lsyl (!! eal z) ,(from 2 'anl)) (Lsyl (!! iex y)
					(iand (Lsyl (bi1i mMember) (Lsyl sx_elAt (mpbird (Lsyl blq_memberC anr) ,(from 2 'anr))))
						(!! xPut i1 ,V (!! xPut j1 ,V (mpbird (Lsyl blq_movedC (iand ,(at 4 3) ,(at 4 4))) (iand ,(at 4 2) ,(at 4 1)))))))))))))))

		# --With the 2 words in front of these
		(define words "(blr_listed u2 u1 u2 mz h u2)")
		(define all "(yb_set (yb_set x mz u1) u1 u2)")
		(def F local blq_isWord ((h j w set) (dummy k v set)) wff
			#"(paLT j u2 /\ (((j = mz /\ w = u1) \/ (j = u1 /\ w = u2)) \/ (j = u2 /\ w = mz))) \/ E. k E. v (((pNat k /\ pAdd u2 k = j) /\ pr k v e. h) /\ w = pAdd v u2)")
		(define row "blq_isWord h j w")
		(theorem F blq_zeroNotOne ((J class)) "J = mz -> ~ J = u1" (proof (by lia :cert (lt ((0 1))))))
		(theorem F blq_twoNotBelow ((J class)) "J = u2 -> ~ paLT J u2" (proof (by lia :cert ((0 -1)))))
		(theorem F blq_behindTwo ((J K class)) #"pNat K /\ pAdd u2 K = J -> ~ J = u1 /\ ~ J = mz" (proof (by lia :cert ((gt ((0 1))) (gt ((0 1)))))))
		(theorem F blq_placeC ((x j w set) (A B class)) #"A = j /\ w = B -> (pr A B e. x <-> pr j w e. x)" (proof (by congr)))
		(theorem F blq_rowIn ((h x j w set) (bound y z k v set)) (str image #" /\ " row " -> pr j w e. " all)
			(let ((outer (λ (p) `(Lsyl (bi2i (obl_setAt ,V ,V)) ,p))))
				(named `(Lmpd anr (eord
					(exp (Lmpd (Lsyl anr anr) (eord
						(eord (exp ,(outer `(orrd (iand (Lsyl blq_zeroNotOne ,(fst 'anr)) ,(outer '(orld anr)))))) (exp ,(outer '(orld anr))))
						(exp (sylc absurd (Lsyl blq_twoNotBelow ,(fst 'anr)) ,(from 1 'anr 'anl))))))
					(exp ,(with 'k 'anr (with 'v 'anr
						(let ((far `(Lsyl blq_behindTwo ,(pth 'anr 'anl 'anl))))
							(outer `(orrd (iand ,(fst far) ,(outer `(orrd (iand ,(snd far) (mpbid (Lsyl blq_placeC (iand ,(pth 'anr 'anl 'anl 'anr) ,(snd 'anr)))
								(Lsyl (!! blq_imageHas y z) (iand ,(from 3 'anl) ,(pth 'anr 'anl 'anr)))))))))))))))))))
		(theorem F blq_withinC ((t q set) (A C class)) #"t = A /\ q = C -> (t e. q <-> A e. C)" (proof (by congr)))
		(theorem F pub blq_wordsSet ((h set)) (str "xSet " words)
			(named `(ax_mp tru ,(with 'x1 '(Lsyl (!! blq_imageSet x1 y1 z1) (La1i tru))
				`(!! opsUse r1 (La1i (abp_setSet (abp_setSet ,V (xSetP ,(num 0) ,(num 1))) (xSetP ,(num 1) ,(num 2))))
					(Lsyl (!! bsSep s1 t1) (!! iald t1 (exp (Lmpd (Lsyl (bi1i (!! relationBit a1 b1)) anr) (!! opsElim a1 (!! opsElim b1 (exp
						(Lsyl (bi1i mMember) (Lsyl sx_elAt (mpbird (Lsyl blq_withinC (iand (Lsyl (bi1i xOp) ,(fst 'anr)) ,(from 1 'anl 'anr)))
							(Lsyl (!! blq_rowIn y1 z1 k1 v1) (iand ,(from 1 'anl 'anl 'anr) ,(snd 'anr))))))))))))))))))
	))
