# Transpiled once from R3.2.2/stage/R2.1.1/loader/loader.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.1.1 loader loader)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 shared) F) R3.2.2/stage/R2.1.1/shared:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.1.1/loader/loader"))
		(import-unit F R3.2.2/stage/R2.1.1/shared:F)
		(def F x_elfHalf ((M I class)) class #"pAdd (x_at M I) (pMul u100 (x_at M (ms I)))")
		(def F x_elfWord ((M I class)) class #"pAdd (x_elfHalf M I) (pMul u10000 (x_elfHalf M (pAdd I u2)))")
		(def F x_elfQuad ((M I class)) class
			#"pAdd (x_elfWord M I) (pMul u100000000 (x_elfWord M (pAdd I u4)))")
		(def F x_elfF () class #"Tb1 (Tb1 (Tb1 u1))")
		(def F x_elf1c () class #"Tb0 (Tb0 (Tb1 (Tb1 u1)))")
		(def F x_elf38 () class #"Tb0 x_elf1c")
		(def F x_elf3e () class #"Tb0 (Tb1 x_elfF)")
		(def F x_elf78 () class #"Tb0 (Tb0 (Tb0 x_elfF))")
		(def F x_entry () class #"x_addr x_elf78")
		(def F x_elfIdent ((M class)) wff
			#"((x_at M mz = Tb1 (Tb1 (Tb1 x_elfF)) /\ x_at M u1 = Tb1 (Tb0 (Tb1 u8))) /\ (x_at M u2 = Tb0 (Tb0 (Tb1 (Tb1 u4))) /\ x_at M (Tb1 u1) = Tb0 (Tb1 (Tb1 u8)))) /\ (((x_at M u4 = u2 /\ x_at M (Tb1 u2) = u1) /\ (x_at M (Tb0 (Tb1 u1)) = u1 /\ x_at M (Tb1 (Tb1 u1)) = mz)) /\ x_elfQuad M u8 = mz)")
		(def F x_elfMachine ((M class)) class #"x_elfHalf M (Tb0 (Tb1 u4))")
		(def F x_elfMain ((M class)) wff
			#"((x_elfIdent M /\ x_elfHalf M u10 = u2) /\ (x_elfMachine M = x_elf3e /\ x_elfWord M (Tb0 (Tb0 (Tb1 u2))) = u1)) /\ ((x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 u1)))) = x_entry /\ x_elfQuad M u20 = u40) /\ (x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 u2)))) = mz /\ x_elfWord M (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = mz))")
		(def F x_elfTable ((M class)) wff
			#"((x_elfHalf M (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))) = u40 /\ x_elfHalf M (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) = x_elf38) /\ x_elfHalf M x_elf38 = u1) /\ (x_elfHalf M (Tb0 (ms x_elf1c)) = mz /\ (x_elfHalf M (Tb0 (Tb0 x_elfF)) = mz /\ x_elfHalf M x_elf3e = mz))")
		(def F x_elfFilesz ((M class)) class #"x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F x_elfMemsz ((M class)) class #"x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))")
		(def F x_elfSegment ((M class)) wff
			#"((x_elfWord M u40 = u1 /\ x_elfWord M (Tb0 (Tb0 (Tb1 u8))) = Tb1 u2) /\ (x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 u4)))) = mz /\ x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = u400000)) /\ (x_elfQuad M (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) = u400000 /\ x_elfQuad M (Tb0 x_elf38) = u1000)")
		(def F x_elfExtent ((M class)) wff #"x_elfFilesz M = x_len M /\ x_elfMemsz M = x_len M")
		(def F x_elfRange ((M class)) wff
			#"paLT x_elf78 (x_len M) /\ (paLT (x_addr (x_len M)) u800000000000 \/ x_addr (x_len M) = u800000000000)")
		(def F x_elf ((M class)) wff
			#"((x_seq M /\ x_elfRange M) /\ (x_elfMain M /\ x_elfTable M)) /\ (x_elfSegment M /\ x_elfExtent M)")
		(def F x_start ((M P class)) wff #"x_elf M /\ P = x_entry")
		(theorem F pub x_elfRecognize ((M class))
			#"x_seq M -> x_elfRange M -> x_elfMain M -> x_elfTable M -> x_elfSegment M -> x_elfFilesz M = x_len M -> x_elfMemsz M = x_len M -> x_elf M"
			'(exp @ exp @ exp @ exp @ exp @ exp @ iand (iand (iand an6l an5lr) (iand an4lr an3lr))
				(iand anllr (iand anlr anr))))
		(theorem F x_getMachine ((M class)) #"x_elf M -> x_elfMachine M = x_elf3e"
			'(anwl @ anwr @ anwl @ anwl anrl))
		(theorem F pub x_elfWrongMachine ((M class)) #"~ x_elfMachine M = x_elf3e -> ~ x_elf M"
			'(con3 x_getMachine))
		(theorem F pub x_elfWrongExtent ((M class)) #"~ x_elfFilesz M = x_len M -> ~ x_elf M"
			'(con3 (anwr anrl)))
		(theorem F x_elfLengthNat ((M class)) #"x_seq M -> pNat (x_len M)"
			(with-dummies (aux1 aux2 aux3 aux4) '(anwl an3l)))
		(theorem F pub x_elfPastEnd ((M class)) #"paLT (x_len M) (x_elfFilesz M) -> ~ x_elf M"
			'(Lcon2 (mtbird (Lsyl ordLtCongR (anwr anrl)) (Lsyl ordIrrefl (Lsyl x_elfLengthNat an3l)))))
		(theorem F pub x_elfWrongMemsz ((M class)) #"~ x_elfMemsz M = x_len M -> ~ x_elf M"
			'(con3 (anwr anrr)))
		(theorem F x_getEntryBound ((M class)) #"x_elf M -> paLT x_elf78 (x_len M)"
			'(anwll anrl))
		(theorem F pub x_elfNoEntry ((M class)) #"~ paLT x_elf78 (x_len M) -> ~ x_elf M"
			'(con3 x_getEntryBound))
		(theorem F pub x_elfStart ((M class)) #"x_elf M -> x_start M x_entry"
			'(iand Lid (La1i mEqId)))
		(theorem F x_elf78Nat () #"pNat x_elf78"
			'(gd0 (gd0 (gd0 (gd1 (gd1 (gd1 tu1)))))))
		(theorem F pub x_startExists ((M class) (bound p set)) #"x_elf M -> E. p x_start M p"
			'(Lmpd (La1i (word_setOfNat (pAddNat tu400000 x_elf78Nat))) (!! eximd p ian)))
		(theorem F pub x_startEntry ((M P class)) #"x_start M P -> P = x_entry"
			'anr)
		(theorem F pub x_startExecutable ((M P class)) #"x_start M P -> x_rx M x_entry"
			'(Lsyl (x_mapped x_elf78Nat) (anwl x_getEntryBound)))
		(theorem F pub x_startMapped ((M P I class))
			#"x_start M P -> pNat I -> paLT I (x_len M) -> (x_rx M (x_addr I) /\ x_byte M (x_addr I) = x_at M I)"
			'(La1i @ exp @ iand (Lmpd anr (Lsyl x_mapped anl)) (Lsyl x_atMapped anl)))))
