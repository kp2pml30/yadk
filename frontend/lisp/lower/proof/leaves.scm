# A block that is left, by a step of its own
(define-library (frontend lisp lower proof leaves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/leaves"))
		(import-unit F frontend/lisp/lower/proof/linked:F)

		(def F lz_leaves ((U I T P Y C L H M G K S class) (dummy g set)) wff #"A. g skr_first I T P (lz_sim U P Y C L) H M G K (pr S (pr g g))")
		(theorem F pub lz_leavesGoes ((U I T P Y C L H M G K S class) (hK #"xSet K")) #"lz_leaves U I T P Y C L H M G K S -> lz_goes U I T P Y C L H M G K S"
			'(!! alimi g (skrFirstRun hK)))
		(theorem F pub skr_firstSets ((Q wff) (I T P R H M G K B class) (h #"Q /\ (xSet H /\ xSet M) -> skr_first I T P R H M G K B"))
			#"Q -> skr_first I T P R H M G K B"
			'(exp (Lmpd anr (Lsyl h (iand anl (Lsyl anl anr))))))
		(theorem F lzkGoesAt ((U I T P Y C L H M G K S class) (bound g set)) #"lz_goes U I T P Y C L H M G K S -> skr_run I T P (lz_sim U P Y C L) H M G K (pr S (pr g g))"
			'(!! eal g))
		(theorem F pub lz_leavesConst ((U I T P Y C L H M G X N V J S class) (hX #"xSet X") (hN #"xSet N") (hV #"xSet V") (hJ #"xSet J"))
			(str #"yb_bits N V /\ lz_goes U I T P Y C L H M (yb_set G X (pr (yb_bv N) V)) J S -> "
				"lz_leaves U I T P Y C L H M G (yb_let X (yb_const N V) J) S")
			`(!! iald g (skr_firstSets (skr_letFirst hX ,(pS (num 0) (num 0) 'hN 'hV) hJ
				(iand (Lsyl (skv_opConst hN) (iand anr ,(pth 'anl 'anl))) (La1i (xPairNe (xSetP ,(num 0) hN))))
				(Lsyl (!! lzkGoesAt g) ,(pth 'anl 'anr))))))
))
