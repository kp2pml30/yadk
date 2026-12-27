# The 2 parts of the words of an item are sets: the front is within the words, and the rest is an image of them
(define-library (backend baseline proof partsets)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend baseline proof made) on from sym)
		(prefix (only (backend baseline proof listsets) F) backend/baseline/proof/listsets:)
		(prefix (only (backend baseline proof halves) F) backend/baseline/proof/halves:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/partsets"))
		(import-unit F backend/baseline/proof/listsets:F)
		(import-unit F backend/baseline/proof/halves:F)
		(define V 'xSetS)
		(define (is-pair d) `(Lsyl (bi1i xOp) ,(from d 'anr 'anl)))
		(define (member eq p) `(Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL ,(sym eq) ,p))))

		# --The front
		(theorem F blp_prefixIn ((V class) (x t set) (bound j w set)) "t ec. (blr_prefix x V) -> t es. x"
			(named (open '(bi1i (!! relationBit j w)) (list '(j w) (member (is-pair 0) (on 'anr 'anr 'anl))))))
		(theorem F pub blp_prefixSet ((V class) (x set)) "xSet (blr_prefix x V)"
			(named '(ax_mp tru (Lsyl (!! bsSep s t) (La1i (!! ax_gen t (!! blp_prefixIn j w)))))))

		# --The image that the rest is
		(def F local blp_lowers ((G class) (y z set) (dummy k v set)) wff #"E. k E. v (((pNat G /\ pNat k) /\ y = pr (pAdd G k) v) /\ z = pr k v)")
		(def F local blp_lowered ((G class) (y set) (dummy w set)) wff "E. w blp_lowers G y w")
		(theorem F blp_sameRest ((G K H class)) #"((pNat G /\ pNat K) /\ (pNat G /\ pNat H)) /\ pAdd G K = pAdd G H -> K = H" (proof (by lia)))
		(theorem F blp_lowersOne ((G class) (y z w set)) #"blp_lowers G y z /\ blp_lowers G y w -> z = w"
			(named (open 'anl (list '(k v) (open (from 1 'anr) (list '(h j)
				(let ((eqs `(xInjD blm_addSet ,V blm_addSet ,V ,(tr (sym (from 1 'anr 'anl 'anr)) (on 'anr 'anl 'anr)))))
					(tr (from 1 'anr 'anr) (tr `(sylc xPairEq (Lsyl blp_sameRest (iand (iand ,(from 1 'anr 'anl 'anl) ,(on 'anr 'anl 'anl)) ,(fst eqs))) ,(snd eqs)) (sym (on 'anr 'anr)))))))))))
		(theorem F blp_loweredOut ((G class) (y set) (bound w set)) "blp_lowered G y -> E. w blp_lowers G y w" 'Lid)
		(theorem F blp_lowersFun ((G class) (bound x y z set)) "A. y E. x A. z (blp_lowers G y z -> z =s x)"
			(named `(!! ax_gen y (cases
				,(open '(!! blp_loweredOut w) (list '(w) `(!! xPut x ,V (!! iald z (exp (Lsyl (bi1i mSetEq) ,(tr `(Lsyl blp_lowersOne (iand anr ,(from 2 'anr))) (sym (on 'anl 'anr)))))))))
				(!! xPut x (! xSetS y) (!! iald z (exp (sylc absurd ,(up 2) (Lsyl (!! iex z) anr)))))))))
		(def F local blp_isRest ((G class) (x a set) (dummy y z set)) wff #"A. z (z es. a <-> E. y (y es. x /\ blp_lowers G y z))")
		(theorem F blp_restThere ((G class) (x set) (bound a y z set)) "E. a blp_isRest G x a" '(ax_mp (!! blp_lowersFun a y z) (! ax_rep a y z x _)))
		(theorem F blp_lowersC ((G class) (y z w set)) "z = w -> (blp_lowers G y z <-> blp_lowers G y w)" (proof (by congr)))
		(theorem F blp_restC ((G class) (x a z w set) (bound y set))
			#"z = w -> ((z ec. a <-> E. y (y es. x /\ blp_lowers G y z)) <-> (w ec. a <-> E. y (y es. x /\ blp_lowers G y w)))"
			'(bieqd (Lsyl xClel (bi1i mSetEq)) (!! exeqd y (aneq2d blp_lowersC))))
		(theorem F blp_restIn ((G class) (x a w set) (bound y z set)) #"blp_isRest G x a -> E. y (y es. x /\ blp_lowers G y w) -> w ec. a"
			'(Lsyl bi2 (Lsyl (!! get z (exp (mpbid (Lsyl (!! blp_restC y) (Lsyl (bi2i mSetEq) anl)) (bitrd (La1i mMember) anr)))) Lid)))
		(theorem F blp_suffixIn ((G class) (x a t set) (bound j w y z k v set)) #"(pNat G /\ blp_isRest G x a) /\ t ec. (blr_suffix x G) -> t es. a"
			(named (open '(Lsyl (bi1i (!! relationBit j w)) anr) (list '(j w)
				`(Lsyl (bi1i mMember) (Lmpd
					(!! xPut y (xSetP blm_addSet ,V) (iand ,(member 'anr (from 1 'anr 'anr 'anr))
						(Lsyl (!! iex j) (Lsyl (!! iex w) (iand (iand (iand ,(from 2 'anl 'anl) ,(from 1 'anr 'anr 'anl)) anr) ,(is-pair 1))))))
					(Lsyl (!! blp_restIn y z) ,(from 1 'anl 'anr))))))))
		(theorem F pub blp_suffixSet ((V class) (x set)) "pNat V -> xSet (blr_suffix x V)"
			(named (open '(La1i (!! blp_restThere a y z)) (list '(a)
				'(Lsyl (!! bsSep s t) (!! iald t (exp (Lsyl (!! blp_suffixIn j w y1 z1 k v) Lid))))))))
	))
