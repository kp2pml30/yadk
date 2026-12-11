# Transpiled once from R3.2.1/stage/R2.1.1/cpu/decode.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 cpu decode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 shared) F) R3.2.1/stage/R2.1.1/shared:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/cpu/decode"))
		(import-unit F R3.2.1/stage/R2.1.1/shared:F)
		# Instruction tags are the second opcode octet of the five canonical forms
		(def F x_movRax () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F x_movRdx () class #"Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F x_movRsi () class #"Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F x_movRdi () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2)))))")
		(def F x_syscall () class #"Tb1 u2")
		(def F x_rexW () class #"Tb0 (Tb0 (Tb0 (Tb1 u4)))")
		(def F x_escape () class #"Tb1 (Tb1 (Tb1 u1))")
		(def F x_lenMov () class #"Tb0 x_syscall")
		(def F x_movOp ((I class)) wff #"(I = x_movRax \/ I = x_movRdx) \/ (I = x_movRsi \/ I = x_movRdi)")
		(def F x_codeAt ((M P K class)) class #"x_byte M (pAdd P K)")
		(def F x_fetch ((M P class)) wff #"x_rx M P /\ pNat (x_byte M P) /\ paLT (x_byte M P) word_mod8")
		(def F x_fetchAt ((M P K class)) wff #"x_fetch M (pAdd P K)")
		(def F x_fetchTwo ((M P class)) wff #"x_fetch M P /\ x_fetchAt M P u1")
		(def F x_fetchImm ((M P class)) wff
			#"(x_fetchAt M P u2 /\ x_fetchAt M P (Tb1 u1) /\ x_fetchAt M P u4 /\ x_fetchAt M P (Tb1 u2)) /\ (x_fetchAt M P (Tb0 (Tb1 u1)) /\ x_fetchAt M P (Tb1 (Tb1 u1)) /\ x_fetchAt M P u8 /\ x_fetchAt M P (Tb1 u4))")
		(def F x_digit ((B H class)) class #"pAdd B (pMul word_mod8 H)")
		(def F x_le64 ((A B C D E F G H class)) class
			#"x_digit A (x_digit B (x_digit C (x_digit D (x_digit E (x_digit F (x_digit G H))))))")
		(def F x_imm ((M P class)) class
			#"x_le64 (x_codeAt M P u2) (x_codeAt M P (Tb1 u1)) (x_codeAt M P u4) (x_codeAt M P (Tb1 u2)) (x_codeAt M P (Tb0 (Tb1 u1))) (x_codeAt M P (Tb1 (Tb1 u1))) (x_codeAt M P u8) (x_codeAt M P (Tb1 u4))")
		(def F x_movPrefix ((M P I class)) wff
			#"((x_fetchTwo M P /\ x_fetchImm M P) /\ x_movOp I) /\ (x_byte M P = x_rexW /\ I = x_codeAt M P u1)")
		(def F x_sysPrefix ((M P class)) wff
			#"x_fetchTwo M P /\ (x_byte M P = x_escape /\ x_syscall = x_codeAt M P u1)")
		(def F x_fields ((I V L N J W K Q class)) wff #"(I = J /\ V = W) /\ (L = K /\ N = Q)")
		(def F x_decode ((M P I V L N class)) wff
			#"(x_movPrefix M P I /\ x_fields I V L N (x_codeAt M P u1) (x_imm M P) x_lenMov (pAdd P x_lenMov)) \/ (x_sysPrefix M P /\ x_fields I V L N x_syscall mz u2 (pAdd P u2))")
		(theorem F pub x_decodeMov ((M P I class))
			#"x_movPrefix M P I -> x_decode M P I (x_imm M P) x_lenMov (pAdd P x_lenMov)"
			'(orld (iand Lid (iand (iand anrr (La1i mEqId)) (iand (La1i mEqId) (La1i mEqId))))))
		(theorem F pub x_decodeSys ((M P class))
			#"x_sysPrefix M P -> x_decode M P x_syscall mz u2 (pAdd P u2)"
			'(orrd (iand Lid (iand (iand (La1i mEqId) (La1i mEqId)) (iand (La1i mEqId) (La1i mEqId))))))
		(theorem F x_sameFields
			((G wff) (I V L N J W K Q A B C D class) (h #"G -> x_fields I V L N A B C D")
				(k #"G -> x_fields J W K Q A B C D"))
			#"G -> x_fields I V L N J W K Q"
			'(iand (iand (sylc Teqtr4 (Lsyl anll h) (Lsyl anll k)) (sylc Teqtr4 (Lsyl anlr h) (Lsyl anlr k)))
				(iand (sylc Teqtr4 (Lsyl anrl h) (Lsyl anrl k)) (sylc Teqtr4 (Lsyl anrr h) (Lsyl anrr k)))))
		(theorem F x_fourCases
			((A B C D Z wff) (ac #"A /\ C -> Z") (ad #"A /\ D -> Z") (bc #"B /\ C -> Z") (bd #"B /\ D -> Z"))
			#"(A \/ B) /\ (C \/ D) -> Z"
			'(imp (eori (eord (exp ac) (exp ad)) (eord (exp bc) (exp bd)))))
		(theorem F x_prefixLt () #"paLT x_escape x_rexW"
			'(gLt (gd0 (gd0 (gd0 (gd1 (gd1 (gd1 pZeroNat))))))
				(Teqtr
					(Taddeq1
						(Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat))))
							(Tb0eq
								(Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))
					(Teqtr (Taddb00 (gd0 (gd0 (gd0 (gd1 pZeroNat)))) (gd0 (gd0 (gd1 (gd1 (gd1 pZeroNat))))))
						(Tb0eq
							(Teqtr (Taddb00 (gd0 (gd0 (gd1 pZeroNat))) (gd0 (gd1 (gd1 (gd1 pZeroNat)))))
								(Tb0eq (Teqtr (Taddb00 (gd0 (gd1 pZeroNat)) (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Taddb01 (gd1 pZeroNat) (gd1 (gd1 pZeroNat))) (Tb1eq (Teqtr (Taddb11 pZeroNat (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsuceq (Tadd01 (gd1 pZeroNat))) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))
		(theorem F x_prefixNe () #"~ x_escape = x_rexW"
			'(mt (mpbid (Lsyl ordLtCongR Teqcom) (La1i x_prefixLt))
				(ordIrrefl (gd1 (gd1 (gd1 (gd1 pZeroNat)))))))
		(theorem F x_impossible
			((G Z wff) (M P I class) (m #"G -> x_movPrefix M P I") (s #"G -> x_sysPrefix M P"))
			#"G -> Z"
			'(Lsyl (absurd x_prefixNe) (sylc Teqtr3 (Lsyl anrl s) (Lsyl anrl m))))
		(theorem F pub x_decodeUnique ((M P I V L N J W K Q class))
			#"x_decode M P I V L N /\ x_decode M P J W K Q -> x_fields I V L N J W K Q"
			'(x_fourCases (x_sameFields anlr anrr) (x_impossible anll anrl) (x_impossible anrl anll)
				(x_sameFields anlr anrr)))
		(def F x_immBytes ((M P A B C D E F G H class)) wff
			#"((A = x_codeAt M P u2 /\ B = x_codeAt M P (Tb1 u1)) /\ (C = x_codeAt M P u4 /\ D = x_codeAt M P (Tb1 u2))) /\ ((E = x_codeAt M P (Tb0 (Tb1 u1)) /\ F = x_codeAt M P (Tb1 (Tb1 u1))) /\ (G = x_codeAt M P u8 /\ H = x_codeAt M P (Tb1 u4)))")
		(theorem F x_digitEq ((T wff) (A B C D class) (l #"T -> A = C") (h #"T -> B = D"))
			#"T -> x_digit A B = x_digit C D"
			'(Taddeqd l (Tmuleq2d h)))
		(theorem F x_immValue ((M P A B C D E F G H class))
			#"x_immBytes M P A B C D E F G H -> x_le64 A B C D E F G H = x_imm M P"
			'(x_digitEq (Lsyl anl anll) @ x_digitEq (Lsyl anr anll) @ x_digitEq (Lsyl anl anlr) @ x_digitEq
				(Lsyl anr anlr) @ x_digitEq (Lsyl anl anrl) @ x_digitEq (Lsyl anr anrl) @ x_digitEq
				(Lsyl anl anrr) (Lsyl anr anrr)))
		(theorem F pub x_literalMov ((M P I A B C D E F G H class))
			#"x_movPrefix M P I /\ x_immBytes M P A B C D E F G H -> x_decode M P I (x_le64 A B C D E F G H) x_lenMov (pAdd P x_lenMov)"
			'(orld
				(iand anl (iand (iand (Lsyl anrr anl) (Lsyl x_immValue anr)) (iand (La1i mEqId) (La1i mEqId))))))
		(theorem F pub x_movPrefixUnique ((M P I A B C D E F G H J W K Q class))
			#"(x_movPrefix M P I /\ x_immBytes M P A B C D E F G H) /\ x_decode M P J W K Q -> x_fields J W K Q I (x_le64 A B C D E F G H) x_lenMov (pAdd P x_lenMov)"
			'(sylan x_decodeUnique anr (Lsyl x_literalMov anl)))
		(theorem F pub x_sysPrefixUnique ((M P J W K Q class))
			#"x_sysPrefix M P /\ x_decode M P J W K Q -> x_fields J W K Q x_syscall mz u2 (pAdd P u2)"
			'(sylan x_decodeUnique anr (Lsyl x_decodeSys anl)))))
