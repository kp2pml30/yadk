# Transpiled once from R3.2.2/stage/R2.1.1/cpu/bank.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.1.1 cpu bank)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 cpu host) F) R3.2.2/stage/R2.1.1/cpu/host:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.1.1/cpu/bank"))
		(import-unit F R3.2.2/stage/R2.1.1/cpu/host:F)
		(def F x_put ((R J V class) (dummy b i set)) class
			#"relationClass i b ((i = J /\ b = V) \/ (~ i = J /\ bytes_at R i b))")
		(theorem F bankEdge ((R J V class) (i b set))
			#"bytes_at (x_put R J V) i b <-> ((i = J /\ b = V) \/ (~ i = J /\ bytes_at R i b))"
			(fresh
				'(!! relationAt x y @ exp @ oreqd (aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))
					(aneqd (noteqd (Lsyl bEqSet1 anl)) (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr))))))
		(theorem F bankMiss ((p q r wff)) #"~ p -> ((p /\ q) \/ (~ p /\ r) <-> r)"
			'(bitrd (Lsyl bior1 (con3 anl)) bian1))
		(theorem F bankHit ((p q r wff)) #"p -> ((p /\ q) \/ (~ p /\ r) <-> q)"
			'(bitrd (Lsyl bior2 (Lcon2 anl)) bian1))
		(theorem F pub x_putFrame ((R J V class) (i set)) #"~ i = J -> x_at (x_put R J V) i = x_at R i"
			(fresh
				'(!! iald k @ bitr3g (bicom (!! x_atEdge b)) (bicom (!! x_atEdge b))
					(!! exeqd b @ aneq1d @ syl5bb bankEdge bankMiss))))
		(theorem F bankBit ((b set) (bound k set) (V class)) #"b = V -> (k es. b <-> k ec. V)"
			'(syl5bb (bicom mMember) eal))
		(theorem F bankUnion ((V class) (bound k b set)) #"pNat V -> (E. b (b = V /\ k es. b) <-> k ec. V)"
			(fresh
				'(ibid (La1i @ !! eex b @ mpbid (Lsyl bankBit anl) anr)
					(Lcom12 @ !! eximd b @ exp @ iand anrr (mpbird (Lsyl bankBit anrr) anl)))))
		(theorem F bankValueAt ((R J V class) (i set)) #"i = J /\ pNat V -> x_at (x_put R J V) i = V"
			(fresh
				'(!! iald k @ syl5bb (!! x_atEdge b) @ bitrd
					(!! exeqd b @ aneq1d @ syl5bb bankEdge (Lsyl bankHit anl)) (Lsyl (!! bankUnion k b) anr))))
		(theorem F bankValue ((R J V class)) #"pNat J -> pNat V -> x_at (x_put R J V) J = V"
			(fresh
				'(exp @ !! opsUseNat i anl @ mEqTrd (opsSym (Lsyl x_atCong anrr))
					(Lsyl bankValueAt (iand anrr anlr)))))
		(theorem F pub x_putMove ((R J V class)) #"pNat J -> pNat V -> x_movEffect R (x_put R J V) J V"
			(fresh '(exp @ iand (imp bankValue) (La1i (!! ax_gen j x_putFrame)))))
		(def F x_callBank ((R Z class) (dummy b i set)) class
			#"relationClass i b ((x_keep i /\ bytes_at R i b) \/ (~ x_keep i /\ b = Z))")
		(theorem F bankKeepCong ((A B class)) #"A = B -> (x_keep A <-> x_keep B)"
			'(aneqd (aneqd (noteqd Teqeq1) (noteqd Teqeq1)) (aneqd (noteqd Teqeq1) (noteqd Teqeq1))))
		(theorem F bankCallEdge ((R Z class) (i b set))
			#"bytes_at (x_callBank R Z) i b <-> ((x_keep i /\ bytes_at R i b) \/ (~ x_keep i /\ b = Z))"
			(fresh
				'(!! relationAt x y @ exp @ oreqd
					(aneqd (Lsyl bankKeepCong (Lsyl (bi2i mSetEq) anl))
						(bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)))
					(aneqd (noteqd (Lsyl bankKeepCong (Lsyl (bi2i mSetEq) anl))) (Lsyl bEqSet1 anr)))))
		(theorem F bankCallFrame ((R Z class) (i set)) #"x_keep i -> x_at (x_callBank R Z) i = x_at R i"
			(fresh
				'(!! iald k @ bitr3g (bicom (!! x_atEdge b)) (bicom (!! x_atEdge b))
					(!! exeqd b @ aneq1d @ syl5bb bankCallEdge bankHit))))
		(theorem F bankClobberAt ((R Z class) (i set)) #"~ x_keep i /\ pNat Z -> x_at (x_callBank R Z) i = Z"
			(fresh
				'(!! iald k @ syl5bb (!! x_atEdge b) @ bitrd
					(!! exeqd b @ aneq1d @ syl5bb bankCallEdge (Lsyl bankMiss anl))
					(Lsyl (!! bankUnion k b) anr))))
		(theorem F bankClobber ((R Z J class) (nat #"pNat J") (clob #"~ x_keep J"))
			#"x_word Z -> x_reg (x_callBank R Z) J = Z"
			(fresh
				'(!! opsUseNat i (La1i nat) @ mEqTrd (opsSym (Lsyl x_atCong anrr))
					(Lsyl bankClobberAt (iand (mpbird (noteqd (Lsyl bankKeepCong anrr)) (La1i clob)) anll)))))
		(theorem F bankClobberWord ((R Z J class) (nat #"pNat J") (clob #"~ x_keep J"))
			#"x_word Z -> x_word (x_reg (x_callBank R Z) J)"
			'(mpbird (Lsyl (aneqd bNatCong word_ltCongL) (bankClobber nat clob)) Lid))
		(theorem F bankRcxNat () #"pNat x_rcx"
			'(pSuccNat (Tb0Nat pZeroNat)))
		(theorem F bankR11Nat () #"pNat x_r11"
			'(pSuccNat (Tb0Nat (pSuccNat (Tb0Nat (Tb0Nat bankRcxNat))))))
		(theorem F bankFlagsNat () #"pNat x_flags"
			'(Tb0Nat (Tb0Nat (Tb0Nat (Tb0Nat bankRcxNat)))))
		(theorem F pub x_callBankEffect ((R Z class)) #"x_word Z -> x_callEffect R (x_callBank R Z) Z"
			(fresh
				'(iand
					(iand
						(iand (bankClobber pZeroNat (mt anll (notnot1 mEqId)))
							(bankClobberWord bankRcxNat (mt anlr (notnot1 mEqId))))
						(iand (bankClobberWord bankR11Nat (mt anrl (notnot1 mEqId)))
							(bankClobberWord bankFlagsNat (mt anrr (notnot1 mEqId)))))
					(La1i (!! ax_gen j bankCallFrame)))))))
