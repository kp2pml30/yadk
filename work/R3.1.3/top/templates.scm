(define-library (R3.1.3 top templates)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top gen) F) R3.1.3/top/gen:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/templates"))
		(import-unit F R3.1.3/top/gen:F)
		(theorem F pub r34_tOkEnd ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_S0 fe_tEnd -> tm_look L fe_aRet fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkConst ((L D J V X R class) (sV #"ir_isSet V") (sX #"ir_isSet X") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tConst X R) -> tm_lit X -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkAdd ((L D J V R class) (sV #"ir_isSet V") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tAdd R) -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkSub ((L D J V R class) (sV #"ir_isSet V") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tSub R) -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkEq ((L D J V R class) (sV #"ir_isSet V") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tEq u100000000 R) -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkEqz ((L D J V R class) (sV #"ir_isSet V") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tEqz u100000000 R) -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkGet ((L D J V I R class) (sV #"ir_isSet V") (sI #"ir_isSet I") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tGet I R) -> tm_lit I -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkSet ((L D J V I R class) (sV #"ir_isSet V") (sI #"ir_isSet I") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tSet I R) -> tm_lit I -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkBlock ((L D J V Kd N Bd R class) (sV #"ir_isSet V") (sKd #"ir_isSet Kd") (sN #"ir_isSet N") (sBd #"ir_isSet Bd") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tBlock Kd N Bd R) -> tm_lit Kd -> tm_lit N -> tm_look L Bd fe_S0 -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkBr0 ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_S0 fe_tBr0 -> tm_look L fe_aRet fe_S0 -> tm_look L fe_aCp fe_sCp -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkBrUp ((L D J V Br class) (sV #"ir_isSet V") (sBr #"ir_isSet Br"))
			#"bk_at L J = ir_block V fe_S0 (fe_tBrUp Br) -> tm_look L Br fe_S0 -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkBrIf ((L D J V R Br class) (sV #"ir_isSet V") (sR #"ir_isSet R") (sBr #"ir_isSet Br"))
			#"bk_at L J = ir_block V fe_S0 (fe_tBrIf R Br) -> tm_look L R fe_S0 -> tm_look L Br fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkCall ((L D J V Np Nl Nr Cc Bd R class) (sV #"ir_isSet V") (sNp #"ir_isSet Np") (sNl #"ir_isSet Nl") (sNr #"ir_isSet Nr") (sCc #"ir_isSet Cc") (sBd #"ir_isSet Bd") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tCall Np Nl Nr Cc Bd R) -> tm_lit Np -> tm_lit Nl -> tm_lit Nr -> tm_lit Cc -> tm_look L R fe_S0 -> tm_look L Bd fe_S0 -> tm_look L fe_aZf fe_sZf -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkRet ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_S0 fe_tRet -> tm_look L fe_aRet fe_S0 -> tm_look L fe_cRet fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkTrap ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_S0 fe_tTrap -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkZf ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_sZf fe_tZf -> tm_look L fe_aZf fe_sZf -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkCp ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_sCp fe_tCp -> tm_look L fe_aCp fe_sCp -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkHRet ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_S0 fe_tHRet -> tm_look L fe_aCp fe_sCp -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkInvoke ((L D J V class) (sV #"ir_isSet V"))
			#"bk_at L J = ir_block V fe_S0 fe_tInvoke -> tm_look L fe_cInvoke fe_S0 -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkLoad ((L D J V X Z R class) (sV #"ir_isSet V") (sX #"ir_isSet X") (sZ #"ir_isSet Z") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tLoad X Z R) -> tm_lit X -> tm_lit Z -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))
		(theorem F pub r34_tOkStore ((L D J V X Z R class) (sV #"ir_isSet V") (sX #"ir_isSet X") (sZ #"ir_isSet Z") (sR #"ir_isSet R"))
			#"bk_at L J = ir_block V fe_S0 (fe_tStore X Z R) -> tm_lit X -> tm_lit Z -> tm_look L R fe_S0 -> tm_declared D -> p4c_blockOk L D J /\ tm_small L J"
			(proof (by typed)))))
