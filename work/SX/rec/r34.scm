# The worklist of R3.1.3 `top/defs` as an SX fuel loop: its stop, decoded, is `r34_fin`, given the step's bridge
(define-library (SX rec r34)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX rec loop) F) SX/rec/loop:)
		(prefix (only (R3.1.3 top step) F) R3.1.3/top/step:))
	(export F)
	(begin
		(define F (unit "SX/rec/r34"))
		(import-unit F SX/rec/loop:F)
		(import-unit F R3.1.3/top/step:F)

		(theorem F r34_RApp0 ((M class) (v set) (bound y w set)) #"rec_app (r34_R M) v = r34_next M v"
			'(ax_mp (r34t_nextS ir_setIsSet) @ !! eex y @
				mEqTrd (sylc (! rec_appVal _ v y w) (Lsyl (bi2i r34_RAt) Lid)
					(!! iald w @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl (bi1i r34_RAt) anr) (Lsyl Teqcom anl))) Lid))
		(theorem F pub r34_RApp ((M class) (v set)) #"rec_app (r34_R M) v = r34_next M v" (with-dummies (y w) (quote r34_RApp0)))
		(theorem F sxb_doneEq ((M A B class)) #"A = B -> (r34_done M A <-> r34_done M B)"
			'(aneqd (Teqeq1d (Lsyl bkSc_k_bk_fst_0 (Lsyl bkSc_k_bk_snd_0 Lid)))
				(noteqd (Lsyl word_ltCongL (Lsyl bkSc_k_bk_snd_0 (Lsyl bkSc_k_bk_snd_0 Lid))))))

		(theorem F pub sxb_r34Fin ((G A Dc W D F M class) (q set) (bound r f u y w z e t n k x set) (N (class u)) (Pd (class f))
				(hd #"sx_isNat f -> u ec. W -> u ec. D -> rec_app G (ws_pr A (ws_pr f u)) = u")
				(hz #"u ec. W -> ~ u ec. D -> rec_app G (ws_pr A (ws_pr sx_Z u)) = u")
				(hs #"sx_isNat f -> ~ f = sx_Z -> u ec. W -> ~ u ec. D -> rec_app G (ws_pr A (ws_pr f u)) = rec_app G (ws_pr A (ws_pr Pd N))")
				(hp #"sx_isNat f -> ~ f = sx_Z -> sx_isNat Pd /\ paLT (natv Pd) (natv f)")
				(hW #"u ec. W -> ~ u ec. D -> N e. W")
				(hb #"u ec. W -> ~ u ec. D -> rec_app Dc N = r34_next M (rec_app Dc u)"))
			#"sx_isNat F -> q ec. W -> r = rec_app Dc q -> r = r34_z0 -> r34_done M (rec_app Dc (rec_app G (ws_pr A (ws_pr F q)))) -> rec_app Dc (rec_app G (ws_pr A (ws_pr F q))) = r34_fin M"
			(lets ((xE '(Lsyl anl (Lsyl anr anl)))
					(fin `(Lmpd (mpbird (Lsyl sxb_doneEq ,xE) (Lsyl anr (Lsyl anl anl))) (Lmpd anr (Lsyl r34t_fin (Lsyl anr (Lsyl anl (Lsyl anl anl))))))))
				`(:steps
					(hb2 #"u ec. W -> ~ u ec. D -> y = rec_app Dc u -> E. w (w = rec_app Dc N /\ iterEdge y w (r34_R M))"
						(exp @ exp @ Lmpd (La1i (r34t_nextS ir_setIsSet)) @ !! eximd w @ exp @
							iand (mEqTrd anr (Lsyl Teqcom (mEqTrd (Lmpd (Lsyl anr (Lsyl anl anl)) (Lsyl hb (Lsyl anl (Lsyl anl anl))))
								(Lsyl r34t_nextEq (Lsyl Teqcom (Lsyl anr anl))))))
								(Lsyl (bi2i r34_RAt) anr)))
					(exp @ exp @ exp @ exp @
						Lmpd (Lmpd (Lsyl anr (Lsyl anl anl)) (Lmpd (Lsyl anr (Lsyl anl (Lsyl anl anl)))
							(Lsyl (!! rec_fuelFold f u y w z e t n k hd hz hs hp hW hb2) (Lsyl anl (Lsyl anl (Lsyl anl anl))))))
						@ !! opsElim x @ exp @ Lmpd (Lsyl (bi1i rec_reachAt) (Lsyl anr anr)) @ !! opsElim n @ exp
						(mEqTrd (Lsyl Teqcom ,xE) (Lsyl Teqcom ,fin))))))))
