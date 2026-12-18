# Recursion on SX values: the decrease of `natv` at the argument of a `B0` or `B1` node, and a Nat demo
(define-library (SX rec sx)
	(import (owl toplevel)
		(core file)
		(only (SX rec gen) rec-fn rec-cong-table rec-cong-add)
		(prefix (only (SX rec fn) F) SX/rec/fn:)
		(prefix (only (SX enc enc) F) SX/enc/enc:))
	(export F sx-cong-table)
	(begin
		(define F (unit "SX/rec/sx"))
		(import-unit F SX/rec/fn:F)
		(import-unit F SX/enc/enc:F)

		# --Doubling grows a natural
		(theorem F pub rec_lt2 ((A class)) #"pNat A -> paLT A (ms (Tb0 A))"
			(proof
				(s #"pNat y /\ paLT y (ms (Tb0 y)) -> paLT (ms y) (ms (Tb0 (ms y)))"
					(mpbird (Lsyl ordLtCongR (Lsyl Tsuceq (mEqTrd (Lsyl Teqcom (Dsucb1 anl)) (Lsyl Tsuceq (Lsyl Teqcom (Dsucb0 anl))))))
						(Lmpd (Lsyl ordLtSuccSelf (Lsyl pSuccNat (Lsyl pSuccNat (Lsyl Tb0Nat anl))))
							(Lmpd (mpbird (sylc ordSucc anl (Lsyl pSuccNat (Lsyl Tb0Nat anl))) anr) (Lsyl ordTrans (Lsyl pSuccNat anl))))))
				(!! interpInd x y
					(bitrd word_ltCongL (Lsyl ordLtCongR (Lsyl Tsuceq Tb0eq)))
					(bitrd word_ltCongL (Lsyl ordLtCongR (Lsyl Tsuceq Tb0eq)))
					(bitrd word_ltCongL (Lsyl ordLtCongR (Lsyl Tsuceq Tb0eq)))
					(bitrd word_ltCongL (Lsyl ordLtCongR (Lsyl Tsuceq Tb0eq)))
					(mpbir (ordLtCongR (Tsuceq Tb00)) (ordLtSuccSelf pZeroNat))
					(exp s))))
		(theorem F pub rec_ltB0 ((A class)) #"pNat A -> ~ A = mz -> paLT A (Tb0 A)"
			(proof
				(eq #"(pNat A /\ ~ A = mz) /\ (pNat m /\ A = ms m) -> Tb0 A = ms (ms (Tb0 m))"
					(mEqTrd (Lsyl Tb0eq anrr) (mEqTrd (Lsyl Teqcom (Dsucb1 anrl)) (Lsyl Tsuceq (Lsyl Teqcom (Dsucb0 anrl))))))
				(exp (Lmpd (imp (!! rec_pdNz x y m)) (!! opsElim m (exp (mpbird (Lsyl word_ltCongL anrr) (mpbird (Lsyl ordLtCongR eq)
					(mpbird (sylc ordSucc anrl (Lsyl pSuccNat (Lsyl Tb0Nat anrl))) (Lsyl rec_lt2 anrl))))))))))
		# A natural measure moved along equations
		(theorem F pub rec_mdT ((A B C D class)) #"A = B -> C = D -> pNat B /\ paLT B D -> pNat A /\ paLT A C"
			'(exp @ exp @ iand (mpbird (Lsyl bNatCong anll) (Lsyl anl anr))
				(mpbird (Lsyl word_ltCongL anll) (mpbird (Lsyl ordLtCongR anlr) (Lsyl anr anr)))))

		# --`natv` decreases from a node to its argument
		(theorem F pub rec_natvB0 ((X class)) #"sx_isNat X -> ~ X = sx_Z -> pNat (natv X) /\ paLT (natv X) (natv (sx_B0 X))"
			(proof
				(nz #"sx_isNat X /\ ~ X = sx_Z -> ~ natv X = mz"
					(Lmpd anr (con3d (exp (Lmpd (sylc Teqtr4 anr (La1i natv_Z)) (sylc natvInj anll (La1i sx_isNat_Z)))))))
				(exp (iand (Lsyl natvNat anl) (mpbird (Lsyl ordLtCongR (imp natv_B0)) (Lmpd nz (Lsyl rec_ltB0 (Lsyl natvNat anl))))))))
		(theorem F pub rec_natvB1 ((X class)) #"sx_isNat X -> pNat (natv X) /\ paLT (natv X) (natv (sx_B1 X))"
			'(iand natvNat (mpbird (Lsyl ordLtCongR (mEqTrd natv_B1 (Lsyl Teqcom (Dsucb0 natvNat)))) (Lsyl rec_lt2 natvNat))))
		(theorem F pub rec_arg1Eq ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" '(Lsyl ws_fstEq sx_argsEq))
		(theorem F pub rec_natvArg0 ((X class) (bound a set))
			#"sx_isNat X -> sx_head X = sym_B0 -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
			(proof
				(cz #"(sx_isNat X /\ sx_head X = sym_B0) /\ X = sx_Z -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
					(sylc absurd (La1i sym_Z_ne_B0) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))) anlr)))
				(c0 #"(sx_isNat X /\ sx_head X = sym_B0) /\ (sx_isNat a /\ (~ a = sx_Z /\ X = sx_B0 a)) -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
					(Lmpd (sylc rec_natvB0 anrl (Lsyl anl (Lsyl anr anr)))
						(sylc rec_mdT (Lsyl natvEq (mEqTrd (Lsyl rec_arg1Eq (Lsyl anr (Lsyl anr anr))) (La1i sx_arg1Node)))
							(Lsyl natvEq (Lsyl anr (Lsyl anr anr))))))
				(c1 #"(sx_isNat X /\ sx_head X = sym_B0) /\ (sx_isNat a /\ X = sx_B1 a) -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
					(sylc absurd (La1i sym_B0_ne_B1) (mEqTrd (Lsyl Teqcom anlr) (mEqTrd (Lsyl sx_headEq anrr) (La1i sx_headNode)))))
				(exp (Lmpd (Lsyl (!! sx_isNatCases a) anl) (eord (eord (exp cz) (!! opsElim a (exp c0))) (!! opsElim a (exp c1)))))))
		(theorem F pub rec_natvArg1 ((X class) (bound a set))
			#"sx_isNat X -> sx_head X = sym_B1 -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
			(proof
				(cz #"(sx_isNat X /\ sx_head X = sym_B1) /\ X = sx_Z -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
					(sylc absurd (La1i sym_Z_ne_B1) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))) anlr)))
				(c0 #"(sx_isNat X /\ sx_head X = sym_B1) /\ (sx_isNat a /\ (~ a = sx_Z /\ X = sx_B0 a)) -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
					(sylc absurd (La1i sym_B0_ne_B1) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq (Lsyl anr (Lsyl anr anr))) (La1i sx_headNode))) anlr)))
				(c1 #"(sx_isNat X /\ sx_head X = sym_B1) /\ (sx_isNat a /\ X = sx_B1 a) -> pNat (natv (sx_arg1 X)) /\ paLT (natv (sx_arg1 X)) (natv X)"
					(Lmpd (Lsyl rec_natvB1 anrl)
						(sylc rec_mdT (Lsyl natvEq (mEqTrd (Lsyl rec_arg1Eq anrr) (La1i sx_arg1Node))) (Lsyl natvEq anrr))))
				(exp (Lmpd (Lsyl (!! sx_isNatCases a) anl) (eord (eord (exp cz) (!! opsElim a (exp c0))) (!! opsElim a (exp c1)))))))
		# The decrease at a call site `z = sx_arg1 x` under a Nat `x` with that head, for (SX rec gen)'s DECS
		(theorem F pub rec_natvDec0 ((x z set)) #"sx_isNat x /\ sx_head x = sym_B0 -> z = sx_arg1 x -> pNat (natv z) /\ paLT (natv z) (natv x)"
			'(exp @ Lmpd (Lsyl (imp (!! rec_natvArg0 a)) anl) (sylc rec_mdT (Lsyl natvEq anr) (La1i mEqId))))
		(theorem F pub rec_natvDec1 ((x z set)) #"sx_isNat x /\ sx_head x = sym_B1 -> z = sx_arg1 x -> pNat (natv z) /\ paLT (natv z) (natv x)"
			'(exp @ Lmpd (Lsyl (imp (!! rec_natvArg1 a)) anl) (sylc rec_mdT (Lsyl natvEq anr) (La1i mEqId))))

		# --Demo: the number of 1 bits of a Nat
		(define sx-cong-table (rec-cong-add rec-cong-table '((sx_head sx_headEq c) (sx_arg1 rec_arg1Eq c) (sx_isNat sx_indCong c) (natv natvEq c))))
		(generate F
			(λ (env m)
				(rec-fn env sx-cong-table 'popc
					'(ws_if (sx_isNat X)
						(ws_if (wceq (sx_head X) (sym_B0)) (rec_app R (sx_arg1 X))
							(ws_if (wceq (sx_head X) (sym_B1)) (ms (rec_app R (sx_arg1 X))) (mz)))
						(mz))
					'(natv X)
					'((imp (Lsyl rec_natvDec0 (iand anlr anr))) (imp (Lsyl rec_natvDec1 (iand (Lsyl anlr anl) anr))))
					#f)))))
