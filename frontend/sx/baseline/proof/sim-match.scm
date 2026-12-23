# A spine of patterns against a list, by the form of its first pattern: what is left to match after it
(define-library (frontend sx baseline proof sim-match)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) sym)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-state) F) frontend/sx/baseline/proof/sim-state:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-match"))
		(import-unit F frontend/sx/baseline/proof/sim-state:F)
		(define V 'xSetS)

		(theorem F sksArgAt ((bound k set) (Q R W X class) (g y set) (hq #"xSet Q") (hr #"xSet R") (hw #"xSet W") (hx #"xSet X"))
			#"sxm_binds (sxm_pArg Q R) (pr W X) g y <-> E. k (sxm_binds Q W g k /\ sxm_binds R X k y)"
			`(ibii
				(Lsyl (!! eex v1 (!! eex w1 (!! eximi k ,(note `(xInjD hw hx ,V ,V anl)
						`(iand (mpbird (Lsyl smBindC (iand (iand ,refl ,(fst 'anr)) (iand ,refl ,refl))) (Lsyl (Lsyl anl anr) anl))
							(mpbird (Lsyl smBindC (iand (iand ,refl ,(snd 'anr)) (iand ,refl ,refl))) (Lsyl (Lsyl anr anr) anl)))))))
					(bi1i (!! smBindArg v1 w1 k hq hr (xSetP hw hx) ,V)))
				(!! eex k (sksBindArg hq hr hw hx ,V))))
		# a first pattern Q that matches in 1 way
		(theorem F sksSkip ((bound k set) (Q R W X J class) (g y set) (hq #"xSet Q") (hr #"xSet R") (hw #"xSet W") (hx #"xSet X") (hj #"xSet J")
				(one #"sxm_binds Q W g k -> k = J") (is #"sxm_binds Q W g J"))
			#"sxm_binds (sxm_pArg Q R) (pr W X) g y <-> sxm_binds R X J y"
			`(ibii (Lsyl (!! eex k (mpbid (Lsyl smBindC (iand (iand ,refl ,refl) (iand (Lsyl one anl) ,refl))) anr)) (bi1i (!! sksArgAt k hq hr hw hx)))
				(Lsyl (sksBindArg hq hr hw hx hj) (iand (La1i is) Lid))))
		(theorem F sksSkipAny ((R X class) (v g y set) (hr #"xSet R") (hx #"xSet X")) #"sxm_binds (sxm_pArg sxm_pAny R) (pr v X) g y <-> sxm_binds R X g y"
			`(!! sksSkip k ,(pS (num 0) (num 0)) hr ,V hx ,V srdBindAny sksBindAny))
		(theorem F sksSkipNil ((R X class) (g y set) (hr #"xSet R") (hx #"xSet X")) #"sxm_binds (sxm_pArg sxm_pNil R) (pr mz X) g y <-> sxm_binds R X g y"
			(let ((nil `(smBindNil ,(num 0) ,V))) `(!! sksSkip k ,(pS (num 3) (num 0)) hr ,(num 0) hx ,V (Lsyl anr (bi1i ,nil)) (ax_mp (iani mEqId mEqId) (bi2i ,nil)))))
		(theorem F sksSkipVar ((N R X class) (v g y set) (hn #"xSet N") (hr #"xSet R") (hx #"xSet X"))
			#"sxm_binds (sxm_pArg (sxm_pVar N) R) (pr v X) g y <-> sxm_binds R X (yb_set g N v) y"
			`(!! sksSkip k ,(pS (num 1) 'hn) hr ,V hx (smSetSet ,V (xSetP hn ,V)) (bi1i (smBindVar hn ,V ,V)) (sksBindVar hn)))
		# a spine as the first pattern is its patterns in front
		(theorem F sksSpread ((Q S R B X class) (v g y set) (hq #"xSet Q") (hs #"xSet S") (hr #"xSet R") (hb #"xSet B") (hx #"xSet X"))
			#"sxm_binds (sxm_pArg (sxm_pArg Q S) R) (pr (pr v B) X) g y <-> sxm_binds (sxm_pArg Q (sxm_pArg S R)) (pr v (pr B X)) g y"
			(let* ((arg (λ (a b) (pS (num 4) a b))) (first `(!! sksArgAt k ,(arg 'hq 'hs) hr (xSetP ,V hb) hx)) (rest `(!! sksArgAt j hq ,(arg 'hs 'hr) ,V (xSetP hb hx))))
				`(ibii
					(Lsyl (!! eex k ,(uses '(j) `(Lsyl (bi1i (!! sksArgAt j hq hs ,V hb)) anl)
							`(Lsyl (sksBindArg hq ,(arg 'hs 'hr) ,V (xSetP hb hx) ,V) (iand (Lsyl anl anr) (Lsyl (sksBindArg hs hr hb hx ,V) (iand (Lsyl anr anr) (Lsyl anr anl)))))))
						(bi1i ,first))
					(Lsyl (!! eex j ,(uses '(k) `(Lsyl (bi1i (!! sksArgAt k hs hr hb hx)) anr)
							`(Lsyl (sksBindArg ,(arg 'hq 'hs) hr (xSetP ,V hb) hx ,V) (iand (Lsyl (sksBindArg hq hs ,V hb ,V) (iand (Lsyl anl anl) (Lsyl anl anr))) (Lsyl anr anr)))))
						(bi1i ,rest)))))
		(theorem F sksSpreadAny ((S R B X class) (v g y set) (hs #"xSet S") (hr #"xSet R") (hb #"xSet B") (hx #"xSet X"))
			#"sxm_binds (sxm_pArg (sxm_pArg sxm_pAny S) R) (pr (pr v B) X) g y <-> sxm_binds (sxm_pArg S R) (pr B X) g y"
			`(bitr (sksSpread ,(pS (num 0) (num 0)) hs hr hb hx) (sksSkipAny ,(pS (num 4) 'hs 'hr) (xSetP hb hx))))
		# a constructor as the first pattern
		(theorem F sksConAt ((T Q B class) (g k set) (ht #"xSet T") (hq #"xSet Q") (hb #"xSet B")) #"sxm_binds (sxm_pCon T Q) (pr T B) g k <-> sxm_binds Q B g k"
			(let ((con `(!! smBindCon v1 ht hq (xSetP ht hb) ,V)))
				`(ibii (Lsyl (!! eex v1 (mpbird (Lsyl smBindC (iand (iand ,refl ,(snd `(xInjD ht hb ht ,V anl))) (iand ,refl ,refl))) anr)) (bi1i ,con))
					(Lsyl (bi2i ,con) (!! xPut v1 hb (iand (sylc xPairEq ,refl (opsSym anr)) (mpbird (Lsyl smBindC (iand (iand ,refl anr) (iand ,refl ,refl))) anl)))))))
		(theorem F sksSkipCon ((T Q R B X class) (g y set) (ht #"xSet T") (hq #"xSet Q") (hr #"xSet R") (hb #"xSet B") (hx #"xSet X"))
			#"sxm_binds (sxm_pArg (sxm_pCon T Q) R) (pr (pr T B) X) g y <-> sxm_binds (sxm_pArg Q R) (pr B X) g y"
			`(bitr (!! sksArgAt k ,(pS (num 2) 'ht 'hq) hr (xSetP ht hb) hx) (bitr4 (!! exeqi k (aneq1i (sksConAt ht hq hb))) (!! sksArgAt k hq hr hb hx))))

		(theorem F sksSameBy ((bound y set) (O U G S W H T X I class) (h #"sxm_binds S W H y <-> sxm_binds T X I y")) #"sksSame O U G S W H -> sksSame O U G T X I"
			'(bi1i (!! aleqi y (ax_mp tru (bieqd (La1i Lbiid) (La1i h))))))))
