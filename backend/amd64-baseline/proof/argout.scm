# The arguments for cells: each word goes to a cell of the second bank, and from there to its own
(define-library (backend amd64-baseline proof argout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(backend amd64-baseline proof tac)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof argvals) F) backend/amd64-baseline/proof/argvals:)
		(prefix (only (backend amd64-baseline proof argeqs) F) backend/amd64-baseline/proof/argeqs:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argout"))
		(import-unit F backend/amd64-baseline/proof/argvals:F)
		(import-unit F backend/amd64-baseline/proof/argeqs:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))

		# -- The arguments: names with cells and words

		(define (arg x) (s "((sx_isNat " x " /\\ paLT (natv " x ") u1000) /\\ E. u abl_has L Q R K " x " u)"))
		(def F abj_arg ((L Q R K class) (dummy x u set)) class (s "{x | " (arg "x") "}"))
		(theorem F abj_argCg ((L Q R K X Y class) (bound u set)) (s "X = Y -> (" (arg "X") " <-> " (arg "Y") ")") '(:steps (by congr)))
		(theorem F pub abj_argIs ((L Q R K X class) (bound u set)) (s "X e. abj_arg L Q R K -> " (arg "X")) '(!! sx_abE x v (!! abj_argCg u)))
		(theorem F pub abj_argI ((L Q R K X class) (bound u set)) (s "ws_isSet X -> " (arg "X") " -> X e. abj_arg L Q R K") '(!! sx_abI x v (!! abj_argCg u)))
		(theorem F pub abj_argsTy ((L Q R K A class)) #"sx_isList (abj_arg L Q R K) A -> sx_isList sxt_Nat A"
			`(Lmpd (iand Lid Lid) (La1i (ax_mp tru (!! abl_listBoth x (Lsyl sx_isNat_el ,(pth `(Lsyl (!! abj_argIs u) ,(pth 'anr 'anl)) 'anl 'anl)))))))

		# -- What is known of the argument x at the position i, for its word u

		(define (body i x) (s "((bl_place Q " x " = sx_pCell /\\ natv " x " = " i ") -> mem_raw_loadRel M (abp_cell " i ") u8 u) /\\ "
			"(~ (bl_place Q " x " = sx_pCell /\\ natv " x " = " i ") -> mem_raw_loadRel M (abp_cell (pAdd " i " u1000)) u8 u)"))
		(define (waits i x) (s "A. u (abl_has L Q R K " x " u -> " (body i x) ")"))
		(define (saves i x) (s "A. u (abl_has L Q R K " x " u -> mem_raw_loadRel M (abp_cell " i ") u8 u)"))
		(define (rel-is cg) `(bitr3 xEdge (!! relationAt y z (exp (Lsyl (!! ,cg u) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(def F abj_waits ((L Q R K M class) (dummy y z u set)) class (s "relationClass y z (" (waits "y" "z") ")"))
		(theorem F abj_waitsCg ((L Q R K M A B C D class) (bound u set)) (s "A = B /\\ C = D -> (" (waits "A" "C") " <-> " (waits "B" "D") ")") '(:steps (by congr)))
		(theorem F abj_waitsIs ((L Q R K M class) (i x set) (bound u set)) (s "pr i x e. abj_waits L Q R K M <-> " (waits "i" "x")) (rel-is 'abj_waitsCg))
		(def F abj_saves ((L Q R K M class) (dummy y z u set)) class (s "relationClass y z (" (saves "y" "z") ")"))
		(theorem F abj_savesCg ((L Q R K M A B C D class) (bound u set)) (s "A = B /\\ C = D -> (" (saves "A" "C") " <-> " (saves "B" "D") ")") '(:steps (by congr)))
		(theorem F abj_savesIs ((L Q R K M class) (i x set) (bound u set)) (s "pr i x e. abj_saves L Q R K M <-> " (saves "i" "x")) (rel-is 'abj_savesCg))
		# at a position I that is a class
		(define (rel-at is cg)
			`(Lmpd anr (!! opsUse i (Lsyl anl anl) (Lsyl (!! eal u) (mpbid (Lsyl (!! ,cg u) (iand anr ,same)) (Lsyl (bi1i (!! ,is u)) (mpbird (Lsyl abj_posCg anr) ,(pth 'anl 'anl 'anr))))))))
		(define (rel-to is cg)
			`(!! opsUse i hi (mpbid (Lsyl abj_posCg anr) (Lsyl (bi2i (!! ,is u)) (mpbird (Lsyl (!! ,cg u) (iand anr ,same)) (Lsyl (!! ialda u h) anl)))))
		)
		(theorem F pub abj_waitsAt ((L Q R K M I class) (x set) (bound u set)) (s "(xSet I /\\ pr I x e. abj_waits L Q R K M) /\\ abl_has L Q R K x u -> " (body "I" "x"))
			(rel-at 'abj_waitsIs 'abj_waitsCg))
		(theorem F pub abj_waitsI ((G wff) (L Q R K M I class) (x set) (bound u set) (hi #"G -> xSet I")
				(h #"G /\ abl_has L Q R K x u -> ((bl_place Q x = sx_pCell /\ natv x = I) -> mem_raw_loadRel M (abp_cell I) u8 u) /\ (~ (bl_place Q x = sx_pCell /\ natv x = I) -> mem_raw_loadRel M (abp_cell (pAdd I u1000)) u8 u)"))
			#"G -> pr I x e. abj_waits L Q R K M" (rel-to 'abj_waitsIs 'abj_waitsCg))
		(theorem F pub abj_savesAt ((L Q R K M I class) (x set) (bound u set)) #"(xSet I /\ pr I x e. abj_saves L Q R K M) /\ abl_has L Q R K x u -> mem_raw_loadRel M (abp_cell I) u8 u"
			(rel-at 'abj_savesIs 'abj_savesCg))
		(theorem F pub abj_savesI ((G wff) (L Q R K M I class) (x set) (bound u set) (hi #"G -> xSet I") (h #"G /\ abl_has L Q R K x u -> mem_raw_loadRel M (abp_cell I) u8 u"))
			#"G -> pr I x e. abj_saves L Q R K M" (rel-to 'abj_savesIs 'abj_savesCg))

		(theorem F pub abj_hasCell ((L Q R K X U class)) #"abl_has L Q R K X U /\ bl_place Q X = sx_pCell -> mem_raw_loadRel K (abp_cell (natv X)) u8 U"
			(let ((no (λ (c) `(!! opsElim d (exp (sylc absurd (La1i ,(sx-sym-ne 'pCell c))
						,(tr '(opsSym (La1i sx_headNode)) (sym '(Lsyl sx_headEq (Lsyl anr anl))) '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode))))))))
				`(Lmpd (Lsyl (bi1i (!! abl_heldIs d)) ,(pth 'anl 'anr)) (eord (eord ,(no 'pReg) (exp ,(pth 'anr 'anr 'anr))) (eord ,(no 'pConst) ,(no 'pLab))))))

		# -- An argument that is in its cell already

		(theorem F abj_eqTrue ((A B class)) #"A = B -> (A = sx_True <-> B = sx_True)" '(:steps (by congr)))
		(theorem F abj_headOf ((A B class)) #"A = B -> (sx_head A = sym_pCell <-> sx_head B = sym_pCell)" '(:steps (by congr)))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define nats #"(sx_isPlaces Q /\ (sx_isNat X /\ sx_isNat I))")
		(define nX (pth 'anl 'anr 'anl))
		(define nI (pth 'anl 'anr 'anr))
		(define sets (map set-of (list (pth 'anl 'anl) nX nI)))
		(theorem F abj_staysIn ((Q X I class)) (s nats " /\\ bl_place Q X = sx_pCell -> (bl_stays Q X I = sx_True <-> bl_place Q X = sx_pCell /\\ natv X = natv I)")
			`(bitrd (Lsyl abj_eqTrue ,(apply mp* (cons 'abj_staysCell (append sets '(anr))))) (bitrd (sylc sxa_eqV ,nX ,nI)
				(ibid (exp (iand (Lsyl anr anl) (Lsyl natvEq anr))) (exp ,(mp* 'natvInj `(Lsyl ,nX anl) `(Lsyl ,nI anl) '(Lsyl anr anr)))))))
		(theorem F abj_staysOut ((Q X I class)) (s nats " /\\ ~ sx_head (bl_place Q X) = sym_pCell -> (bl_stays Q X I = sx_True <-> bl_place Q X = sx_pCell /\\ natv X = natv I)")
			`(ibid (exp (sylc absurd (La1i obq_neFT) ,(tr `(opsSym (Lsyl ,(apply mp* (cons 'abj_staysNot (append sets '(anr)))) anl)) 'anr)))
				(exp (sylc absurd (Lsyl anr anl) ,(tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode))))))
		(theorem F pub abj_staysIff ((Q X I class)) (s nats " -> (bl_stays Q X I = sx_True <-> bl_place Q X = sx_pCell /\\ natv X = natv I)")
			(let ((other (λ (c) `(exp (Lsyl abj_staysOut (iand anl (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (La1i ,(sx-sym-ne c 'pCell)))))))))
				`(Lmpd (Lsyl sx_isPlaceInv (sylc bl_placeTy anl (Lsyl anl anr))) (eord (eord (eord (exp abj_staysIn) ,(other 'pReg)) ,(other 'pConst)) ,(other 'pLab)))))
))
