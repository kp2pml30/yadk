# The words that `push-list` gives an item are a set, also where those of the item at work aren't known to be numbers: they are an image of these, and 3 more
(define-library (backend baseline proof listsets)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend baseline proof made) on from sym)
		(prefix (only (backend baseline proof words) F) backend/baseline/proof/words:)
		(prefix (only (backend baseline proof branched) F) backend/baseline/proof/branched:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/listsets"))
		(import-unit F backend/baseline/proof/words:F)
		(import-unit F backend/baseline/proof/branched:F)
		(define str string-append)
		(define V 'xSetS)

		# --The image
		(def F local blp_shifts ((G U class) (y z set) (dummy k v set)) wff #"E. k E. v (y = pr k v /\ z = pr (pAdd G k) (pAdd v U))")
		(def F local blp_shifted ((G U class) (y set) (dummy w set)) wff "E. w blp_shifts G U y w")
		(theorem F blp_listMoved ((G U class) (k v h j set)) #"k = h /\ v = j -> pr (pAdd G k) (pAdd v U) = pr (pAdd G h) (pAdd j U)" (proof (by congr)))
		(theorem F blp_shiftsOne ((G U class) (y z w set)) #"blp_shifts G U y z /\ blp_shifts G U y w -> z = w"
			(named (open 'anl (list '(k v) (open (from 1 'anr) (list '(h j)
				(tr (from 1 'anr 'anr) (tr `(Lsyl blp_listMoved (xInjD ,V ,V ,V ,V ,(tr (sym (from 1 'anr 'anl)) (on 'anr 'anl)))) (sym (on 'anr 'anr))))))))))
		(theorem F blp_shiftedOut ((G U class) (y set) (bound w set)) "blp_shifted G U y -> E. w blp_shifts G U y w" 'Lid)
		(theorem F blp_shiftsFun ((G U class) (bound x y z set)) "A. y E. x A. z (blp_shifts G U y z -> z =s x)"
			(named `(!! ax_gen y (cases
				,(open '(!! blp_shiftedOut w) (list '(w) `(!! xPut x ,V (!! iald z (exp (Lsyl (bi1i mSetEq) ,(tr `(Lsyl blp_shiftsOne (iand anr ,(from 2 'anr))) (sym (on 'anl 'anr)))))))))
				(!! xPut x (! xSetS y) (!! iald z (exp (sylc absurd ,(up 2) (Lsyl (!! iex z) anr)))))))))
		(def F local blp_isImage ((G U class) (x a set) (dummy y z set)) wff #"A. z (z es. a <-> E. y (y es. x /\ blp_shifts G U y z))")
		(theorem F blp_imageThere ((G U class) (x set) (bound a y z set)) "E. a blp_isImage G U x a" '(ax_mp (!! blp_shiftsFun a y z) (! ax_rep a y z x _)))
		(theorem F blp_shiftsC ((G U class) (y z w set)) "z = w -> (blp_shifts G U y z <-> blp_shifts G U y w)" (proof (by congr)))
		(theorem F blp_imageC ((G U class) (x a z w set) (bound y set))
			#"z = w -> ((z ec. a <-> E. y (y es. x /\ blp_shifts G U y z)) <-> (w ec. a <-> E. y (y es. x /\ blp_shifts G U y w)))"
			'(bieqd (Lsyl xClel (bi1i mSetEq)) (!! exeqd y (aneq2d blp_shiftsC))))
		(theorem F blp_imageIn ((G U class) (x a w set) (bound y z set)) #"blp_isImage G U x a -> E. y (y es. x /\ blp_shifts G U y w) -> w ec. a"
			'(Lsyl bi2 (Lsyl (!! get z (exp (mpbid (Lsyl (!! blp_imageC y) (Lsyl (bi2i mSetEq) anl)) (bitrd (La1i mMember) anr)))) Lid)))

		# --Each word is in it, or 1 of the first
		(define few "(blr_listed G X0 X1 X2 mz mz)")
		(define all "(blr_listed G X0 X1 X2 x U)")
		(theorem F blp_listedIn ((G X0 X1 X2 U class) (x a p t set) (bound j w k v y z set)) (str "(blp_isImage G U x a /\\ p = " few ") /\\ t ec. " all " -> t ec. a \\/ t ec. p")
			(let ((edge (λ (d) `(Lsyl (bi1i xOp) ,(from d 'anr 'anl)))))
				(named (open '(Lsyl (bi1i (!! relationBit j w)) anr) (list '(j w)
					(open '(Lsyl (!! blr_listOut k v) (Lsyl (bi2i blr_listAt) (Lsyl anr anr)))
						(list '() `(orrd (mpbird (Lsyl bCEval ,(from 2 'anl 'anr)) (Lsyl sx_elAt (sylc xElL ,(sym (edge 1)) (Lsyl blr_listFront anr))))))
						(list '(k v) `(orld (Lmpd
							(!! xPut y (xSetP ,V ,V) (iand (Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL ,(sym 'anr) ,(from 1 'anr 'anl 'anr))))
								(Lsyl (!! iex k) (Lsyl (!! iex v) (iand anr ,(tr (edge 2) `(sylc xPairEq ,(sym (from 1 'anr 'anl 'anl 'anr)) ,(from 1 'anr 'anr))))))))
							(Lsyl (!! blp_imageIn y z) ,(from 2 'anl 'anl)))))))))))
		(theorem F blp_twoSets ((a b set)) "xSet (blm_and a b)" 'blm_andSets)
		(theorem F pub blp_listedSet ((G X0 X1 X2 U class) (x set)) (str #"pNat G /\ (pNat X0 /\ (pNat X1 /\ pNat X2)) -> xSet " all)
			(named (open '(La1i (!! blp_imageThere a y z)) (list '(a)
				`(!! opsUse p (Lsyl blr_listedNone anl) (!! opsUse q (La1i blp_twoSets) (Lsyl (!! bsSep s t) (!! iald t (exp
					(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval ,(from 1 'anr)) (Lsyl (bi2i blm_andIs)
						(Lsyl (!! blp_listedIn j w k v y1 z1) (iand (iand ,(from 3 'anr) ,(from 2 'anr)) anr))))))))))))))
	))
