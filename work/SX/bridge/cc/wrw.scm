# Bridges of R3.3.1's writer functions over the instruction lists: `x_at`, `wr_sys`, `wr_insLen`, `wr_rip` .. `wr_image`
(define-library (SX bridge cc wrw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(SX bridge nat tac)
		(only (SX bridge bridge) sxb-isnat sxb-natv)
		(only (SX bridge nat arith) up)
		(only (SX bridge nat lsum) lst-all ih with-sets tsub ws-x)
		(prefix (only (SX bridge cc emitw) F) SX/bridge/cc/emitw:)
		(prefix (only (SX bridge nat xlen) F) SX/bridge/nat/xlen:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/wrw"))
		(import-unit F SX/bridge/cc/emitw:F)
		(import-unit F SX/bridge/nat/xlen:F)
		(define refl '(La1i mEqId))
		# `x_at` is `ws_at`, whose cons laws `ws_atCons0`, `ws_atConsS` give the lookup by induction on the list
		(theorem F sxw_xatWs ((M I class)) #"x_at M I = ws_at M I" 'mEqId)
		(theorem F sxw_atAt ((S I class) (x set) (bound i b set))
			#"x ec. ws_at S I <-> E. i E. b (i = I /\ bytes_at S i b /\ x es. b)"
			'(!! mBeta aux1 @ !! exeqd i @ !! exeqd b @ aneq2d elemEq))
		(theorem F sxw_atNil ((I class) (bound x i b set)) #"ws_at bytes_empty I = mz"
			'(!! ax_gen x (ibii (Lsyl (!! eex i (!! eex b (Lsyl (absurd bytes_emptyAt) anlr))) (bi1i (!! sxw_atAt i b)))
				(absurd mNoBits))))
		(define nat-hT '(Lsyl sx_natSized (!! sxb_natTE x)))
		(define b-seq '(!! sxb_bytesSeq i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1 (!! sxb_natTE a1) (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat (!! sxb_natTE a1))))))
		(define (at-psi) '(wceq (ws_at (sxb_bytes (ws_fst (cv p))) (natv (ws_snd (cv p)))) (natv (list_nth_or (ws_fst (cv p)) (ws_snd (cv p)) (sx_Z)))))
		(theorem F sxw_atL ((L K class)) #"sx_isList sxt_Nat L -> sx_isNat K -> ws_at (sxb_bytes L) (natv K) = natv (list_nth_or L K sx_Z)"
			(lets ((nthN (mp* 'sxa_nthN '(La1i sxa_nilSized) '(Lsyl sx_indSet Lid) '(La1i sx_Z_set)))
					(nil (tr `(sylc ws_atEq (La1i sxb_bytesNil) ,refl) '(La1i (!! sxw_atNil r s t)) (sym (tr `(Lsyl natvEq ,nthN) '(La1i natv_Z)))))
					# the step's context C: `((x ec. sxt_Nat /\ sx_isList sxt_Nat l) /\ IH) /\ sx_isNat y`, then the case of y
					(xN `(Lsyl (!! sxb_natTE x) ,(an 'l 'l 'l)))
					(lT (an 'l 'l 'r))
					(ceq (up `(sylc (!! sxb_bytesNCons i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1) ,xN ,lT)))
					(sq `(Lsyl ,b-seq ,lT))
					(ny '(Lsyl anr anl))
					(cz (tr `(sylc ws_atEq ,ceq ,(tr '(Lsyl natvEq anr) '(La1i natv_Z)))
						(up `(sylc ws_atCons0 (Lsyl ws_natSet (Lsyl natvNat ,xN)) ,sq))
						(sym `(Lsyl natvEq ,(tr `(Lmpd ,refl (sylc list_nth_orEq ,refl anr))
							`(Lmpd (La1i sx_Z_set) ,(up (with-sets 'sxa_nthZ '(sxt_Nat)))))))))
					(cs (tr `(sylc ws_atEq ,ceq ,(sym `(sylc sxa_predV ,ny anr)))
						(up `(sylc ws_atConsS (Lsyl natvNat (Lsyl nat_predTy anr)) ,sq))
						(up (ih (at-psi) '(Lsyl nat_predTy anr)))
						(sym `(Lsyl natvEq (Lmpd (sylc sxa_nzHead ,ny anr) (Lmpd ,ny (Lmpd (La1i sx_Z_set) ,(up (with-sets 'sxa_nthS '(sxt_Nat)))))))))))
				(tsub (lst-all (at-psi) '(sxt_Nat) nil `(casesda ,cz ,cs)) (list (cons 'hT nat-hT)))))
		# `c_x_at` is the old lookup everywhere: past the end both are `mz`; `c_x_atTy` types it
		(theorem F pub sxc_x_at ((T K class)) #"sx_isList sxt_Nat T -> sx_isNat K -> natv (c_x_at T K) = x_at (sxb_bytes T) (natv K)"
			'(exp @ Lsyl Teqcom @ mEqTrd (La1i sxw_xatWs) (imp sxw_atL)))
		(theorem F pub sxc_wr_sys ((T K class))
			#"sx_isList sxt_Nat T -> sx_isNat K -> (c_wr_sys T K = sx_True <-> wr_sys (sxb_bytes T) (natv K))"
			(lets ((aT '(sylc c_x_atTy anl anr)))
				`(exp @ bitrd (sylc sxa_eqV ,aT (La1i c_x_syscallTy))
					(bitrd (ibid (exp (Lsyl natvEq anr)) (exp (Lmpd anr (sylc natvInj ,(up aT) (La1i c_x_syscallTy)))))
						(Teqeqd (sylc sxc_x_at anl anr) (La1i sxc_x_syscall))))))
		(theorem F pub sxc_wr_insLen ((T K class))
			#"sx_isList sxt_Nat T -> sx_isNat K -> natv (c_wr_insLen T K) = wr_insLen (sxb_bytes T) (natv K)"
			(lets ((sys (up '(sylc sxc_wr_sys anl anr))))
				`(exp @ casesda
					,(tr '(Lsyl natvEq (Lsyl ws_ifT anr)) (sxb-natv 2) (sym `(Lsyl wr_insLenSys (mpbid ,sys anr))))
					,(tr '(Lsyl natvEq (Lsyl ws_ifF anr)) '(La1i sxc_x_lenMov) (sym `(Lsyl wr_insLenMov (mpbid (noteqd ,sys) anr)))))))))
