# The code of the jumps to the targets of a `ref_new`, on to the state of the ghost
(define-library (backend collector proof arriving)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend collector proof walktac) bv64)
		(only (backend object proof text) decoder)
		(only (backend object proof simtac) V nat mps congr)
		(prefix (only (backend collector proof aims) F) backend/collector/proof/aims:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/arriving"))
		(import-unit F backend/collector/proof/aims:F)
		(define str string-append)
		(define extra "cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q")
		(define given #"((cgm_matched X Y Z /\ yb_layout Z D) /\ obl_fitsEnv g)")
		(define args "(sxd_from1 (sxd_nats c))")
		(define args2 "(sxd_from1 (sxd_from1 (sxd_nats c)))")

		# -- The text

		(define one '(sx_B1 (sx_Z)))
		(define two '(sx_B0 (sx_B1 (sx_Z))))
		(define (names a b rest) `(sx_Cons ,a (sx_Cons ,b ,rest)))
		(theorem F cgt_textMade ((N F O C class)) #"(sx_isNat N /\ (sx_isNat F /\ sx_isNat O)) /\ sx_isList sxt_Nat C -> sxd_term (ol_made N F O C) = yb_jump (ms (natv N)) (obl_front (natv F) u2 (sxd_cons (natv O) (sxd_nats (ol_xs C))))"
			(cdr ((decoder `((N . anll) (F . (Lsyl anl anlr)) (O . (Lsyl anr anlr)) (C . anr)) '(((nat_inc N) . (Lsyl sxa_incV anll))))
				`(sx_bJump (nat_inc N) ,(names 'F two '(sx_Cons O (ol_xs C)))))))
		(theorem F cgt_textFail ((N C class)) #"sx_isNat N /\ sx_isList sxt_Nat C -> sxd_term (ol_fail N C) = yb_jump (ms (natv N)) (obl_front u1 u2 (sxd_nats (ol_xs C)))"
			(cdr ((decoder '((N . anl) (C . anr)) '(((nat_inc N) . (Lsyl sxa_incV anl)))) `(sx_bJump (nat_inc N) ,(names one two '(ol_xs C))))))

		# -- The jumps

		(theorem F pub cgt_madeTo ((X Y Z R D L A N F O class) (w m h i n g v u p q k c o j set))
			(str "(" given #" /\ (obl_store m n i L v p q /\ " extra #")) /\ ((((obl_env L A g h u q /\ obl_more A v) /\ obl_entry v o o) /\ (yb_at h (natv F) (yb_bv u40) p /\ yb_at h (natv O) (yb_bv u40) o)) /\ "
				#"(((sx_isNat N /\ (sx_isNat F /\ sx_isNat O)) /\ natv O = ms (ms k)) /\ ((obl_avoid (sxd_nats c) k /\ sx_isList sxt_Nat c) /\ (yb_argsOk g " args2 #" /\ yo_enters (yod_prog X) (natv N) (yo_newArgs g " args2 " mz) j)))) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_made N F O c)) (yo_state i n (yo_newArgs g " args2 " o) j)")
			(let* ((env (pth 'anr 'anl 'anl 'anl 'anl)) (names (pth 'anr 'anr 'anl)) (jump (pth 'anr 'anr 'anr)) (o-is (snd names))
					(is `(mEqTrd (Lsyl cgt_textMade (iand ,(fst names) ,(pth jump 'anl 'anr)))
						,(congr 'congr_yb_jump same (congr 'congr_obl_front same same (congr 'congr_sxd_cons o-is same))))))
				(named `(mpbird ,(congr 'congr_cgr_goes same same same same same is same)
					(Lsyl (cgt_made ,nat ,nat ,(pS bv64 V)) (iand anl (iand
						(iand (iand (sylc obl_namesMore ,(pth 'anr 'anl 'anl 'anl 'anr) ,(pth env 'anl 'anr)) (iand ,(pth 'anr 'anl 'anr 'anl) ,(pth env 'anr 'anr)))
							(iand (Lsyl (obl_valObjI ,V ,V) ,(pth 'anr 'anl 'anl 'anr)) (mpbid ,(congr 'congr_yb_at same o-is same same) ,(pth 'anr 'anl 'anr 'anr))))
						,jump)))))))
		(theorem F pub cgt_failTo ((X Y Z R D L N class) (w m h i n g v p q c j set))
			(str "(" given #" /\ ((obl_store m n i L v p q /\ obl_env L v g h p q) /\ " extra #")) /\ ((sx_isNat N /\ sx_isList sxt_Nat c) /\ (yb_argsOk g " args #" /\ yo_enters (yod_prog X) (natv N) (yb_args g " args ") j)) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_fail N c)) (yo_state i n (yb_args g " args ") j)")
			(named `(mpbird ,(congr 'congr_cgr_goes same same same same same `(Lsyl cgt_textFail ,(pth 'anr 'anl)) same)
				(Lsyl (cgt_failed ,nat) (iand anl (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr)))))))
		))
