# Transpiled from R2.5.1/source/span.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source span)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source trace) F) R2.5.1/source/trace:)
		(prefix (only (hello R2.3.2 yair state) F) R2.3.2/yair/state:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/span.mm1"))
		(import-unit F R2.5.1/source/trace:F)
		(import-unit F R2.3.2/yair/state:F)
		(def F src_raw ((P class) (c o tr set)) wff #"src_silent tr (yRun P c o)")
		(theorem F pub src_rawErase ((P class) (c o set) (bound tr set))
			#"E. tr src_raw P c o tr <-> yRun P c o"
			'(!! src_erase tr))
		(theorem F pub src_stepErase ((P class) (c d set) (bound o tr set))
			#"E. o ((E. tr src_raw P c o tr) /\ yJc o d) <-> yStep P c d"
			'(!! exeqi o @ aneq1i (!! src_rawErase tr)))
		(def F src_coreSafeAt ((P D class) (c set) (dummy d o tr set)) wff
			#"A. d (yReach P c d -> ~ (~ yHas D d \/ E. o ((E. tr src_raw P d o tr) /\ yU o)))")
		(theorem F pub src_safeErase ((P D class) (c set)) #"src_coreSafeAt P D c <-> ySafeAt P D c"
			(fresh '(!! aleqi d @ imeq2i @ noteqi @ oreq2i @ !! exeqi o @ aneq1i (!! src_rawErase tr))))
		(theorem F pub src_requestWords ((s h a n set) (B class))
			#"sys_request s h a n B -> (wW word_V c64 a /\ wW word_V c64 n)"
			(fresh '(iand (Lsyl (bi2i word_W64) an3l) (Lsyl (bi2i word_W64) anllr))))
		(theorem F src_resultFits ((B N R D class)) #"sys_response B N R D -> paLT R word_mod64"
			'(Lsyl (eor anllr anllr) anr))
		(theorem F pub src_responseWord ((B N R D class) (x set))
			#"sys_response B N R D -> x = R -> wW word_V c64 x"
			(fresh
				'(exp @ Lsyl (bi2i word_W64) @ iand
					(!! opsUseNat j (Lsyl sys_resultNat anl) @ mpbird (Lsyl bFin (sylc labelUnique anlr anrr))
						anrl) (mpbird (Lsyl word_ltCongL anr) (Lsyl src_resultFits anl)))))
		(theorem F src_readAddress ((m a i b set) (bound q set))
			#"sys_read m a i b -> E. q (pAdd a i = q /\ wW word_V c64 q /\ yOctet m q b)"
			(fresh '(!! eximi q @ iand (iand anll (Lsyl (bi2i word_W64) anlr)) anr)))
		(theorem F pub src_readableIndex ((s h a n set) (B class) (bound i b m q set))
			#"sys_request s h a n B -> word_below n i -> E. b (bytes_at B i b /\ wW word_V c8 b /\ E. m (state_mem s h m /\ E. q (pAdd a i = q /\ wW word_V c64 q /\ yOctet m q b)))"
			(fresh
				'(exp @ Lmpd (imp @ !! sys_requestIndex i b m) @ !! eximd b @ exp @ iand
					(iand anrl
						(Lsyl (bi2i word_W8) @ Lsyl anr @ sylc (!! bytes_bound i b) (Lsyl sys_requestSeq anll)
							anrl)) (Lsyl (!! eximi m @ anim2 (!! src_readAddress q)) anrr))))
		(theorem F src_scope ((bound x t tr set) (A (wff x t tr))) #"E. x E. t E. tr A -> E. tr E. x E. t A"
			'(Lsyl excom @ !! eximi x excom))
		(theorem F pub src_writeProgress
			((s h a n set) (B R D class) (bound tr x t set) (K (wff x t))
				(hk #"wW word_V c64 x -> x = R -> E. t K"))
			#"sys_request s h a n B -> sys_response B n R D -> E. tr src_write s h a n tr B R D x t K"
			(fresh
				'(exp @ !! opsUse e (imp sys_returning) @ Lsyl (!! eximi tr (!! iex e)) @ Lsyl
					(!! src_scope x t tr) @ Lmpd (Lsyl (!! eximi x anr) @ Lsyl sys_resultNat anlr) @ !! eximd
					x @ exp @ Lmpd (sylc hk (sylc src_responseWord anllr anr) anr) @ !! eximd t @ exp @ mpi
					(!! orderedPairExists tr) @ !! eximd tr @ exp @ iand (iand (iand (anwll anlr) anllr) anr)
					anlr)))
		(theorem F pub src_typedSafe
			((s h a n tr o set) (B R D Pc C Ct class) (bound x t set) (K (wff x t))
				(hk #"wW word_V c64 x -> K -> yGood Pc C Ct o"))
			#"src_write s h a n tr B R D x t K -> yGood Pc C Ct o"
			(fresh '(!! src_writeElim e x t @ sylc hk (sylc src_responseWord (Lsyl anllr an3l) anllr) anr)))))
