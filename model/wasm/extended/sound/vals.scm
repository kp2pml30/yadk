# Transpiled once from R2.2-zf.3/sound/vals.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound vals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended sound defs) F) model/wasm/extended/sound/defs:)
		(only (model wasm core cong) ws-cong ws-cong-add)
		(only (model wasm extended validation validation) ws-ccw)
		(prefix (only (model wasm extended validation validation) ws-cong-table ws-cw) validation:))
	(export F ws-vl-bin ws-vl-eqz ws-vl-sa ws-vl-sk ws-vl-wstk ws-vl-wat ws-vl-wsa ws-cong-table ws-cc ws-cw)
	(begin
		(define F (unit "model/wasm/extended/sound/vals"))
		(import-unit F model/wasm/extended/sound/defs:F)
		(theorem F ws_vlUnAt ((q U w p set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr))
					(iand (sylc memberFlip an3l anlr) anr)) anllr))
		(theorem F ws_vlCompIn ((t a p q U V set) (bound y z set))
			#"zOp t a p -> A. y (E. z (y es. z /\ z es. q) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> p es. q -> a es. V"
			'(!! eex s @ !! eex w @ exp @ exp @ exp @ Lmpd
				(Lmpd anr @ Lmpd (Lsyl upRight (Lsyl anr an3l)) @ Lsyl ws_vlUnAt anllr) @ Lmpd
				(Lsyl upRight (Lsyl anlr an3l)) @ Lsyl ws_vlUnAt anlr))
		(theorem F ws_vlProjSet
			((P C class) (bound a t p set) (R (wff t))
				(h #"a ec. C <-> E. t E. p (R /\ zOp t a p /\ p ec. P)"))
			#"ws_isSet P -> ws_isSet C"
			'(!! eex q @ !! opsUse U (La1i (! ax_un U y z q)) @ !! opsUse V (La1i (! ax_un V y z U)) @
				Lsyl (!! bsSep aux1) @ !! iald a @ exp @ Lmpd (Lsyl (bi1i h) anr) @ !! opsElim t @ !! opsElim p @
				exp @ Lmpd (Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl an3l anl)) (Lsyl anr anr))) @
				Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl ws_vlCompIn (Lsyl anlr anr)))
		# Components of a set pair are sets
		(theorem F pub ws_fstSet ((P class)) #"ws_isSet P -> ws_isSet (ws_fst P)"
			'(!! ws_vlProjSet aux1 aux2 aux3 ws_fstAt))
		(theorem F pub ws_sndSet ((P class)) #"ws_isSet P -> ws_isSet (ws_snd P)"
			'(!! ws_vlProjSet aux1 aux2 aux3 ws_sndAt))
		(theorem F ws_vlSetEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			'(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F pub ws_prSetL ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet A"
			'(Lsyl (ws_vlSetEq ws_fstPr) ws_fstSet))
		(theorem F pub ws_prSetR ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet B"
			'(Lsyl (ws_vlSetEq ws_sndPr) ws_sndSet))
		(theorem F ws_vlVtCong ((T X T2 X2 class)) #"T = T2 -> X = X2 -> (ws_vt T X <-> ws_vt T2 X2)"
			(mm1-proof (ws-ccw validation:ws-cw '(ws_vt T X) '(T X) '(T2 X2) 2)))
		(define ws-cong-table (ws-cong-add validation:ws-cong-table '((ws_vt ws_vlVtCong (0 1)))))
		(define-values (ws-cc ws-cw) (ws-cong ws-cong-table))
		(theorem F ws_vlElEq ((A B V class)) #"A = B -> A e. V -> B e. V"
			'(!! eximd aux1 @ exp @ iand (sylc Teqtr anrl anl) anrr))
		(theorem F ws_vlTySet ((T V class)) #"T e. V -> ws_isSet T"
			'(!! eximi aux1 anl))
		(theorem F ws_vlElSet ((a set) (V class)) #"a e. V -> a ec. V"
			'(!! eex aux1 @ sylc ax_8b (Lsyl (bi1i mSetEq) anl) anr))
		(theorem F ws_vlSetEl ((a set) (V class)) #"a ec. V -> a e. V"
			'(!! put aux1 @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc ax_8b (Lsyl eqcom anl) anr)))
		# Value typing
		(theorem F pub ws_vrelAt ((t x set)) #"iterEdge t x ws_vrel <-> ws_vt t x"
			'(!! relationAt aux1 aux2 @ exp @ sylc ws_vlVtCong (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))
		(theorem F pub ws_vtNat ((T X class)) #"ws_vt T X -> pNat X"
			'(eori (Lsyl anl anr) (Lsyl anl anr)))
		(theorem F pub ws_vtSet ((T X class)) #"ws_vt T X -> ws_isSet X"
			'(Lsyl ws_natSet ws_vtNat))
		(theorem F pub ws_vtTy ((T X class)) #"ws_vt T X -> T e. ws_types"
			'(eori (Lsyl (Lcom12 ws_vlElEq ws_tyI32) (Lsyl Teqcom anl))
				(Lsyl (Lcom12 ws_vlElEq ws_tyI64) (Lsyl Teqcom anl))))
		(theorem F pub ws_vt32 ((X class)) #"ws_w32 X -> ws_vt mz X"
			'(Lsyl orl (iand (La1i mEqId) Lid)))
		(theorem F pub ws_vt64 ((X class)) #"ws_w64 X -> ws_vt (ms mz) X"
			'(Lsyl orr (iand (La1i mEqId) Lid)))
		(theorem F pub ws_vtI32 ((X class)) #"ws_vt mz X -> ws_w32 X"
			'(eori anr (Lsyl (absurd (pPeano1 pZeroNat)) (Lsyl Teqcom anl))))
		(theorem F pub ws_vtI64 ((X class)) #"ws_vt (ms mz) X -> ws_w64 X"
			'(eori (Lsyl (absurd (pPeano1 pZeroNat)) anl) anr))
		(theorem F pub ws_w32Zero () #"ws_w32 mz"
			'(iani pZeroNat wasm_zeroLt32))
		(theorem F pub ws_w64Zero () #"ws_w64 mz"
			'(iani pZeroNat wasm_zeroLt64))
		(theorem F pub ws_vtZero ((T class)) #"T e. ws_types -> ws_vt T mz"
			'(!! eex aux1 @ Lmpd (Lsyl (bi1i ws_typesAt) anr) @ eord
				(exp @ orld @ iand (sylc Teqtr3 anll anr) (La1i ws_w32Zero))
				(exp @ orrd @ iand (sylc Teqtr3 anll anr) (La1i ws_w64Zero))))
		(theorem F ws_vlOct32 () #"paLT word_mod8 wasm_mod32"
			'(ordTrans tu100
				(ws_ltDbl tu100 tu8000 @ ws_ltDbl tu100 tu4000 @ ws_ltDbl tu100 tu2000 @ ws_ltDbl tu100 tu1000
					@ ws_ltDbl tu100 tu800 @ ws_ltDbl tu100 tu400 @ ws_ltDbl tu100 tu200 @ ws_ltSelfDbl tu100
					wasm_zeroLt8) ws_pageLt32))
		(theorem F ws_vlW32B ((r set)) #"word_below wasm_mod32 r -> ws_w32 r"
			'(iand (Lsyl indNatCv anl) anr))
		(theorem F ws_vlW32Oct ((b set)) #"word_below word_mod8 b -> ws_w32 b"
			'(iand (Lsyl indNatCv anl) (Lmpd (La1i ws_vlOct32) (sylc ordTrans (Lsyl indNatCv anl) anr))))
		(theorem F ws_vlW64B ((r set)) #"word_below word_mod64 r -> ws_w64 r"
			'(iand (Lsyl indNatCv anl) anr))
		(theorem F ws_vlBelow ((M A class) (x set)) #"finiteNat x /\ x = A -> paLT A M -> word_below M x"
			'(exp @ iand anll (mpbird (Lsyl word_ltCongL anlr) anr)))
		(theorem F ws_vlAddRead ((M A B class) (bound x y r a b c set) (nm #"pNat M"))
			#"x = A -> y = B -> word_addAt M x y r -> r = opsVal A B a b c (word_addAt M a b c)"
			'(exp @ exp @ opsAt
				(exp @ sylc (wasm_addUnique nm)
					(mpbid
						(word_addAtCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
							(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
					(Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (word_addAtCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F ws_vlSubRead ((M A B class) (bound x y r a b c set) (nm #"pNat M"))
			#"x = A -> y = B -> word_subAt M x y r -> r = opsVal A B a b c (word_subAt M a b c)"
			'(exp @ exp @ opsAt
				(exp @ sylc (wasm_subUnique nm)
					(mpbid
						(word_subAtCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
							(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
					(Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (word_subAtCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F ws_vlEqCong
			((G wff) (M class) (a b r x y s set) (h #"G -> a =s x") (k #"G -> b =s y") (l #"G -> r =s s"))
			#"G -> (wasm_eq M a b r <-> wasm_eq M x y s)"
			'(aneqd (aneqd (Lsyl word_belowCong h) (Lsyl word_belowCong k))
				(oreqd (aneqd (eqeqd h k) (Lsyl bEqSet1 l)) (aneqd (noteqd (eqeqd h k)) (Lsyl bEqSet1 l)))))
		(theorem F ws_vlEqRead ((M A B class) (bound x y r a b c set))
			#"x = A -> y = B -> wasm_eq M x y r -> r = opsVal A B a b c (wasm_eq M a b c)"
			'(exp @ exp @ opsAt
				(exp @ sylc wasm_eqUnique
					(mpbid
						(ws_vlEqCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
							(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
					(Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (ws_vlEqCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F ws_vlEqzCong ((M class) (a r x s set))
			#"a =s x -> r =s s -> (wasm_eqz M a r <-> wasm_eqz M x s)"
			'(exp @ aneqd (Lsyl word_belowCong anl)
				(oreqd (aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))
					(aneqd (noteqd (Lsyl bEqSet1 anl)) (Lsyl bEqSet1 anr)))))
		(theorem F ws_vlEqzRead ((bound x y r set) (M A class) (bound a b c set))
			#"x = A -> y = mz -> wasm_eqz M x r -> r = opsVal A mz a b c (wasm_eqz M a c)"
			'(exp @ exp @ opsAt
				(exp @ sylc wasm_eqzUnique
					(mpbid (sylc ws_vlEqzCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl)) eqidd)
						(Lsyl anr anr)) (Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (sylc ws_vlEqzCong (Lsyl anl anrr) anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(define (ws-vl-bin tot rd rng cng outb)
			(mm1-lazy
				(with-dummies (aux1 aux2 aux3)
					`(exp
						(!! opsUseNat x anll
							(!! opsUseNat y (Lsyl anrl anl)
								(!! opsUse r (sylc ,tot (sylc ws_vlBelow (Lsyl anr anl) (Lsyl anlr anll)) (sylc ws_vlBelow anr (Lsyl anrr anll))) (mpbird (Lsyl ,cng (opsSym (Lmpd anr (Lmpd (Lsyl anr (Lsyl anr anl)) (Lmpd (Lsyl anr (Lsyl anr anll)) (La1i ,rd)))))) (Lsyl ,outb (Lsyl ,rng anr))))))))))
		(define (ws-vl-eqz)
			(mm1-lazy
				(refine
					'(!! opsUseNat x anl
						(!! opsUse y (La1i emptySet)
							(!! opsUse r (Lsyl wasm_eqzTotal (sylc ws_vlBelow (Lsyl anr anl) (Lsyl anr anll)))
								(mpbird (Lsyl ws_w32Cong (opsSym (Lmpd anr (Lmpd (Lsyl mZeroBridge (Lsyl anr anl)) (Lmpd (Lsyl anr (Lsyl anr anll)) (La1i (!! ws_vlEqzRead _ _ _ aux1 aux2 aux3))))))) (Lsyl ws_vlW32B (Lsyl wasm_eqzI32 anr)))))))))
		(theorem F ws_vlTysT ((A class)) #"ws_tys A -> seq_of A (ws_len A) ws_types"
			'(!! eex aux1 @ mpbird (Lsyl seq_lenCong ws_lenOf) Lid))
		(theorem F ws_vlCatAssocAt ((A N B M C K V class) (i b set))
			#"pNat N -> pNat M -> seq_of C K V -> (bytes_at (bytes_cat (bytes_cat A N B) (pAdd N M) C) i b <-> bytes_at (bytes_cat A N (bytes_cat B M C)) i b)"
			'(exp @ exp @ ibid
				(exp @ !! bytes_catCases j anr
					(!! bytes_catCases k anr (Lsyl bytes_catL anr)
						(sylc bytes_catR (Lsyl bytes_catL anrl) anrr))
					(!! opsUseNat m
						(sylc pAddNat (Lsyl anlr anll)
							(Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anr anll) anrl)) @
						sylc bytes_catR (sylc bytes_catR (Lsyl anrl anl) (opsSym anrr)) @ mEqTrd
						(Taddeq2d anrr) @ mEqTrd
						(opsSym @ Daddass (Lsyl anll (Lsyl anll anl)) (Lsyl anlr (Lsyl anll anl))
							(Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anr (Lsyl anll anl)) (Lsyl anrl anl)))
						(Lsyl anrr anl)))
				(exp @ !! bytes_catCases j anr (Lsyl bytes_catL (Lsyl bytes_catL anr))
					(!! bytes_catCases k anrl (Lsyl bytes_catL (sylc bytes_catR anr (Lsyl anrr anl)))
						(sylc bytes_catR anrl @ mEqTrd
							(Daddass (Lsyl anll an3l) (Lsyl anlr an3l) (Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anr an3l) anrl))
							@ mEqTrd (Taddeq2d anrr) (Lsyl anrr anl))))))
		(theorem F ws_vlCatAssoc ((A N B M C K V class))
			#"seq_of A N V -> seq_of B M V -> seq_of C K V -> bytes_cat (bytes_cat A N B) (pAdd N M) C = bytes_cat A N (bytes_cat B M C)"
			'(exp @ exp @ Lmpd
				(!! iald i @ !! iald b @ Lmpd anr @ Lmpd (Lsyl seq_nat anlr) @ Lsyl ws_vlCatAssocAt
					(Lsyl seq_nat anll)) @ sylc seq_ext (sylc seq_catSeq (sylc seq_catSeq anll anlr) anr)
				(sylc seq_catSeq anll (sylc seq_catSeq anlr anr))))
		(theorem F ws_vlAssoc ((A N B M C K V class))
			#"seq_of A N V -> seq_of B M V -> seq_of C K V -> ws_app (ws_app A B) C = ws_app A (ws_app B C)"
			'(exp @ exp @ mEqTrd
				(Lmpd (La1i mEqId) @ sylc ws_catEq
					(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId) (Lsyl ws_lenOf anll))
					(Lsyl ws_lenOf (sylc ws_appSeq anll anlr))) @ mEqTrd
				(Lmpd anr @ Lmpd anlr @ Lsyl ws_vlCatAssoc anll) @ opsSym @ Lmpd
				(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId) (Lsyl ws_lenOf anlr)) @ sylc ws_catEq
				(La1i mEqId) (Lsyl ws_lenOf anll)))
		(theorem F ws_vlAppSingle ((X S class))
			#"ws_isSet X -> ws_app (seq_cons X bytes_empty) S = seq_cons X S"
			'(!! opsUse x Lid @ mEqTrd (sylc ws_appEq (Lsyl seq_consCongX (opsSym anr)) (La1i mEqId)) @
				mEqTrd (La1i (ws_appSingle (! ws_setSet x))) (Lsyl seq_consCongX anr)))
		# Type lists
		(theorem F pub ws_tysEmpty () #"ws_tys bytes_empty"
			'(!! ws_seqEx aux1 (! seq_emptySeq ws_types)))
		(theorem F pub ws_tysSeq ((A class)) #"ws_tys A -> seq_of A (ws_len A) seq_univ"
			'(Lsyl ws_univSeq ws_vlTysT))
		(theorem F pub ws_tysSet ((A class)) #"ws_tys A -> ws_isSet A"
			'(Lsyl ws_seqSet ws_vlTysT))
		(theorem F pub ws_tysCons ((T A class)) #"T e. ws_types -> ws_tys A -> ws_tys (seq_cons T A)"
			'(exp @ Lsyl (!! ws_seqEx aux1) @ sylc ws_consSeq anl (Lsyl ws_vlTysT anr)))
		(theorem F pub ws_tysApp ((A B class)) #"ws_tys A -> ws_tys B -> ws_tys (ws_app A B)"
			'(exp @ Lsyl (!! ws_seqEx aux1) @ sylc ws_appSeq (Lsyl ws_vlTysT anl) (Lsyl ws_vlTysT anr)))
		(theorem F pub ws_tysRev ((A class)) #"ws_tys A -> ws_tys (ws_rev A)"
			'(Lsyl (!! ws_seqEx aux1) @ Lsyl seq_revSeq ws_vlTysT))
		(theorem F pub ws_lenRev ((A class)) #"ws_tys A -> ws_len (ws_rev A) = ws_len A"
			'(Lsyl ws_lenOf @ Lsyl seq_revSeq ws_vlTysT))
		(theorem F pub ws_revRev ((A class)) #"ws_tys A -> ws_rev (ws_rev A) = A"
			'(mEqTrd (Lsyl (ws_revEqN mEqId) ws_lenRev) (Lsyl seq_revRev ws_vlTysT)))
		(theorem F pub ws_appCons ((X A B N V class))
			#"ws_isSet X -> ws_tys A -> seq_of B N V -> ws_app (seq_cons X A) B = seq_cons X (ws_app A B)"
			'(exp @ exp @ mEqTrd (sylc ws_appEq (opsSym (Lsyl ws_vlAppSingle anll)) (La1i mEqId)) @ mEqTrd
				(Lmpd (Lsyl ws_univSeq anr) @ Lmpd (Lsyl ws_tysSeq anlr) @ Lsyl ws_vlAssoc @ Lmpd
					(La1i (! seq_emptySeq seq_univ)) @ Lsyl ws_consSeq (Lsyl ws_univ anll))
				(Lsyl ws_vlAppSingle anll)))
		(theorem F pub ws_appAssoc ((A B C N V class))
			#"ws_tys A -> ws_tys B -> seq_of C N V -> ws_app (ws_app A B) C = ws_app A (ws_app B C)"
			'(exp @ exp @ Lmpd (Lsyl ws_univSeq anr) @ Lmpd (Lsyl ws_tysSeq anlr) @ Lsyl ws_vlAssoc
				(Lsyl ws_tysSeq anll)))
		(theorem F ws_vlStkCong ((A K B J class)) #"A = B -> K = J -> (ws_stk A K <-> ws_stk B J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-ccw ws-cw '(ws_stk A K) '(A K) '(B J) 2))))
		(theorem F ws_vlRepEq ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cc '(seq_rep X N) 'X))))
		(theorem F ws_vlZeroLt ((N class)) #"pNat N -> paLT mz (ms N)"
			'(Lmpd Lid @ !! eximd n @ exp @ iand (Lsyl anl anr)
				(mEqTrd (Dadd11 (Lsyl indNatCv (Lsyl anl anr))) (Tsuceqd (Lsyl anr anr)))))
		(theorem F ws_vlMk
			((G wff) (A K N class) (bound i a b set) (sa #"G -> seq_of A N seq_univ")
				(sk #"G -> seq_of K N seq_univ")
				(h #"G -> A. i A. a A. b (bytes_at A i a -> bytes_at K i b -> ws_vt a b)"))
			#"G -> ws_stk A K"
			'(Lmpd (Lsyl seq_nat sa) @ !! eximd n @ exp @ iand
				(iand (mpbid (Lsyl seq_lenCong (Lsyl Teqcom anrr)) (anwl sa))
					(mpbid (Lsyl seq_lenCong (Lsyl Teqcom anrr)) (anwl sk)))
				(!! iald i @ !! iald a @ !! iald b @ exp @ exp @ Lsyl (bi2i ws_vrelAt) @ Lmpd anr @ Lmpd
					anlr @ Lsyl (!! eal b) @ Lsyl (!! eal a) @ Lsyl (!! eal i) @ Lsyl h (Lsyl anl anll))))
		(theorem F ws_vlAt ((A K class) (i a b set))
			#"ws_stk A K -> bytes_at A i a -> bytes_at K i b -> ws_vt a b"
			'(!! eex n @ exp @ exp @ Lsyl (bi1i ws_vrelAt) @ Lmpd anr @ sylc seq_all2At anll anlr))
		(theorem F ws_vlSeqs ((A K class))
			#"ws_stk A K -> seq_of A (ws_len A) seq_univ /\ seq_of K (ws_len A) seq_univ"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(!! eex n @ iand (mpbird (Lsyl seq_lenCong (Lsyl ws_lenOf anll)) anll)
					(mpbird (Lsyl seq_lenCong (Lsyl ws_lenOf anll)) anlr))))
		(theorem F ws_vlAll2Stk ((A K N class)) #"seq_all2 ws_vrel A K N -> ws_stk A K"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(ws_vlMk anll anlr
					(!! iald i @ !! iald a @ !! iald b @ exp @ exp @ Lsyl (bi1i ws_vrelAt) @ Lmpd anr @ Lmpd
						anlr @ Lsyl seq_all2At anll))))
		(theorem F ws_vlTysOf ((A K class)) #"ws_stk A K -> seq_of A (ws_len A) ws_types"
			(mm1-proof
				(let* ((sa '(Lsyl anl ws_vlSeqs)) (sk '(Lsyl anr ws_vlSeqs)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(iand
							(iand (iand (Lsyl an3l ,sa) (Lsyl anllr ,sa))
								(!! iald i (!! iald b (exp (iand (Lsyl anl (sylc seq_bound (Lsyl ,sa anl) anr)) (!! opsUse c (sylc seq_total (Lsyl ,sk anl) (Lsyl anl (sylc seq_bound (Lsyl ,sa anl) anr))) (Lsyl ws_vlElSet (Lsyl ws_vtTy (Lmpd anr (sylc ws_vlAt anll anlr))))))))))
							(Lsyl anr ,sa))))))
		(theorem F ws_vlTail ((A K N class) (t x set))
			#"ws_stk (seq_cons t A) (seq_cons x K) -> seq_of A N seq_univ -> seq_of K N seq_univ -> ws_stk A K"
			(mm1-proof
				(let* ((fin '(Lsyl anl (Lsyl anl (sylc seq_bound (Lsyl anlr an3l) anllr)))))
					(refine
						`(exp
							(exp
								(ws_vlMk anlr anr (!! iald i (!! iald a (!! iald b (exp (exp (!! opsUse s (La1i successorExists) (Lmpd (mpbird (Lmpd (Lsyl mSuccBridge anr) (sylc seq_consTail (Lsyl anr an3l) ,fin)) anlr) (Lmpd (mpbird (Lmpd (Lsyl mSuccBridge anr) (sylc seq_consTail (Lsyl anlr an3l) ,fin)) anllr) (Lsyl ws_vlAt (Lsyl anll an3l)))))))))))))))))
		(theorem F ws_vlSplitL ((A B K class) (i a b set))
			#"ws_tys A -> ws_tys B -> ws_stk (ws_app A B) K -> bytes_at A i a -> bytes_at (seq_take K (ws_len A)) i b -> ws_vt a b"
			'(exp @ exp @ exp @ exp @ Lmpd (Lsyl anr @ Lsyl (bi1i seq_takeAt) anr) @ sylc ws_vlAt anllr @
				mpbird
				(sylc seq_catLeftAt (Lsyl ws_tysSeq @ Lsyl anr an3l)
					(Lsyl anl @ sylc seq_bound (Lsyl ws_tysSeq @ Lsyl anl an3l) anlr)) anlr))
		(theorem F ws_vlSplitR ((A B K class) (i a b set))
			#"ws_tys A -> ws_tys B -> ws_stk (ws_app A B) K -> bytes_at B i a -> bytes_at (seq_drop K (ws_len A)) i b -> ws_vt a b"
			(mm1-proof
				(let*
					((fin '(Lsyl anl (Lsyl anl (sylc seq_bound (Lsyl ws_tysSeq (Lsyl anr an3l)) anlr))))
						(sa '(Lsyl ws_tysSeq (Lsyl anl an3l))))
					(refine
						`(exp
							(exp
								(exp (exp (!! opsUseNat j (sylc pAddNat (Lsyl seq_nat ,sa) (Lsyl indNatCv ,fin)) (Lmpd (mpbid (sylc seq_dropIndex (anwl ,fin) (opsSym anrr)) (Lsyl anr anl)) (sylc ws_vlAt (Lsyl anllr anl) (mpbird (Lmpd (opsSym anrr) (Lmpd (anwl ,fin) (sylc seq_catRightAt (anwl ,sa) (anwl (Lsyl ws_tysSeq (Lsyl anr an3l)))))) (Lsyl anlr anl)))))))))))))
		(theorem F ws_vlRevPt ((A K class) (i a b set))
			#"ws_stk A K -> bytes_at (seq_rev A (ws_len A)) i a -> bytes_at (seq_rev K (ws_len A)) i b -> ws_vt a b"
			'(exp @ exp @ !! opsUse j (Lsyl anr @ Lsyl (bi1i seq_revAt) anlr) @ Lmpd
				(mpbid
					(Lmpd (Lsyl anlr anr) @ sylc seq_revIndex
						(Lsyl anl @ Lsyl anl @ Lsyl (bi1i (!! seq_revAt aux1)) @ Lsyl anlr anl) (Lsyl anll anr))
					(Lsyl anr anl)) @ sylc ws_vlAt (Lsyl anll anl) (Lsyl anr anr)))
		(theorem F ws_vlWritePt ((A K class) (k c x i a b set))
			#"ws_stk A K -> bytes_at A k c -> ws_vt c x -> bytes_at A i a -> bytes_at (seq_write K k (bytes_one x) (ms mz)) i b -> ws_vt a b"
			(mm1-proof
				(let* ((sa '(Lsyl anl (Lsyl ws_vlSeqs (Lsyl anl an3l)))))
					(refine
						`(exp
							(exp
								(exp (exp (Lmpd (Lsyl (bi1i seq_writeAt) anr) (eord (!! opsElim j (exp (mpbid (sylc ws_vlVtCong (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lmpd (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym (Lsyl anlr anr)) (mEqTrd (Taddeq2d (Lsyl anl (Lsyl (bi1i bytes_oneAt) (Lsyl anr anr)))) (Dadd02 (Lsyl indNatCv (Lsyl anl (Lsyl anl (sylc seq_bound (anwl ,sa) (Lsyl anr (Lsyl an3l anl))))))))))) (Lsyl anr (Lsyl an3l anl))) (sylc seq_unique (anwl ,sa) (Lsyl anlr anl))))) (opsSym (Lsyl anr (Lsyl (bi1i bytes_oneAt) (Lsyl anr anr))))) (Lsyl anllr anl)))) (exp (Lmpd (Lsyl anr anr) (sylc ws_vlAt (anwl (Lsyl anl an3l)) (Lsyl anlr anl))))))))))))))
		(theorem F ws_vlRepPt ((A class) (e i a b set))
			#"ws_tys A -> zEmpty e -> bytes_at A i a -> bytes_at (seq_rep e (ws_len A)) i b -> ws_vt a b"
			'(exp @ exp @ exp @ mpbid
				(sylc ws_vlVtCong (La1i mEqId)
					(opsSym @ mEqTrd (Lsyl anr @ Lsyl (bi1i seq_repAt) anr) (Lsyl mZeroBridge anllr)))
				(Lsyl ws_vtZero @ Lsyl ws_vlSetEl @ Lsyl anr @ sylc seq_bound (Lsyl ws_vlTysT an3l) anlr)))
		(define (ws-vl-sa g) `(Lsyl ws_tysSeq (Lsyl anr ,g)))
		(define (ws-vl-sk g)
			`(mpbid
				(Lsyl seq_lenCong
					(Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl anlr ,g)) ,(ws-vl-sa g))))
				(Lsyl anr (Lsyl ws_vlSeqs (Lsyl anll ,g)))))
		(define (ws-vl-wstk b) `(Lsyl anll (Lsyl anl (Lsyl anl ,b))))
		(define (ws-vl-wat b) `(Lsyl anlr (Lsyl anr ,b)))
		(define (ws-vl-wsa b) `(Lsyl anl (Lsyl ws_vlSeqs ,(ws-vl-wstk b))))
		# Typed stacks
		(theorem F pub ws_stkSeq ((A K class)) #"ws_stk A K -> seq_of K (ws_len A) seq_univ"
			'(Lsyl anr ws_vlSeqs))
		(theorem F pub ws_stkTys ((A K class)) #"ws_stk A K -> ws_tys A"
			'(Lsyl (!! ws_seqEx aux1) ws_vlTysOf))
		(theorem F pub ws_stkLen ((A K class)) #"ws_stk A K -> ws_len K = ws_len A"
			'(Lsyl ws_lenOf (Lsyl anr ws_vlSeqs)))
		(theorem F pub ws_stkSet ((A K class)) #"ws_stk A K -> ws_isSet K"
			'(Lsyl ws_seqSet (Lsyl anr ws_vlSeqs)))
		(theorem F pub ws_stkEmpty () #"ws_stk bytes_empty bytes_empty"
			'(ax_mp tru
				(ws_vlMk (La1i seq_emptySeq) (La1i seq_emptySeq)
					(La1i @ !! ax_gen i @ !! ax_gen a @ !! ax_gen b @ absurd bytes_emptyAt))))
		(theorem F pub ws_stkCons ((T X A K class))
			#"ws_vt T X -> ws_stk A K -> ws_stk (seq_cons T A) (seq_cons X K)"
			'(exp @ !! opsUse t (Lsyl ws_vlTySet (Lsyl ws_vtTy anl)) @ !! opsUse x (Lsyl ws_vtSet anll) @
				!! opsUse n (Lsyl anr anll) @ mpbid
				(sylc ws_vlStkCong (Lsyl seq_consCongX anllr) (Lsyl seq_consCongX anlr)) @ Lsyl
				ws_vlAll2Stk @ sylc seq_all2Cons anr @ Lsyl (bi2i ws_vrelAt) @ mpbid
				(sylc ws_vlVtCong (Lsyl Teqcom anllr) (Lsyl Teqcom anlr)) (Lsyl anl an3l)))
		(theorem F pub ws_stkUncons ((T A K class))
			#"ws_stk (seq_cons T A) K -> ws_isSet T -> ws_tys A -> K = seq_cons (ws_at K mz) (ws_pop K) /\ ws_vt T (ws_at K mz) /\ ws_stk A (ws_pop K)"
			(mm1-proof
				(let* ((sa (ws-vl-sa 'an3l)) (sk (ws-vl-sk 'an3l)))
					(let*
						((keq
								`(Lmpd anr (Lmpd (Lsyl mZeroBridge anlr) (sylc seq_split (Lsyl seq_nat ,sa) ,sk))))
							(at0 `(Lmpd (Lsyl mZeroBridge anlr) (sylc ws_atVal ,sk anr))))
						(refine
							`(exp
								(exp (!! opsUse t anlr (!! opsUse e (La1i emptySet) (!! opsUse x (sylc seq_total ,(ws-vl-sk 'anll) (lit_belowRep (La1i pZeroNat) (Lsyl ws_vlZeroLt (Lsyl seq_nat ,(ws-vl-sa 'anll))) (Lsyl mZeroBridge anr))) (iand (iand (mEqTrd ,keq (Lsyl seq_consCongX (opsSym ,at0))) (mpbid (sylc ws_vlVtCong anllr (opsSym ,at0)) (Lmpd anr (sylc ws_vlAt (Lsyl anll an3l) (mpbird (sylc seq_consHead ,sa (Lsyl mZeroBridge anlr)) anllr))))) (Lmpd (seq_tailSeq (Lsyl seq_nat ,sa) ,sk) (sylc ws_vlTail (mpbid (sylc ws_vlStkCong (Lsyl seq_consCongX (opsSym anllr)) ,keq) (Lsyl anll an3l)) ,sa)))))))))))))
		(theorem F pub ws_stkApp ((A K B J class))
			#"ws_stk A K -> ws_stk B J -> ws_stk (ws_app A B) (ws_app K J)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ !! opsUse n anl @ !! opsUse m (Lsyl anr anl) @ mpbid
					(sylc ws_vlStkCong
						(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId)
							(opsSym @ Lsyl ws_lenOf @ Lsyl anll anlr))
						(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId)
							(opsSym @ Lsyl ws_lenOf @ Lsyl anlr anlr)))
					(Lsyl ws_vlAll2Stk @ sylc seq_all2Cat anlr anr))))
		(theorem F pub ws_stkSplit ((A B K class))
			#"ws_tys A -> ws_tys B -> ws_stk (ws_app A B) K -> ws_stk A (seq_take K (ws_len A)) /\ ws_stk B (seq_drop K (ws_len A)) /\ K = ws_app (seq_take K (ws_len A)) (seq_drop K (ws_len A))"
			(mm1-proof
				(let*
					((sa '(Lsyl ws_tysSeq anll)) (sb '(Lsyl ws_tysSeq anlr))
						(sk
							'(mpbid
								(Lsyl seq_lenCong (Lsyl ws_lenOf (sylc ws_appSeq (Lsyl ws_tysSeq anll) (Lsyl ws_tysSeq anlr))))
								(Lsyl anr (Lsyl ws_vlSeqs anr)))))
					(let*
						((pre
								(lambda (l) `(Lmpd (La1i mEqId) (Lmpd (Lsyl seq_nat ,sb) (sylc ,l ,sk (Lsyl seq_nat ,sa)))))))
						(refine
							`(exp
								(exp (iand (iand (ws_vlMk ,sa ,(pre 'seq_takeSeq) (!! iald i (!! iald a (!! iald b (Lmpd anr (sylc ws_vlSplitL anll anlr)))))) (ws_vlMk ,sb ,(pre 'seq_dropSeq) (!! iald i (!! iald a (!! iald b (Lmpd anr (sylc ws_vlSplitR anll anlr))))))) (mEqTrd (opsSym ,(pre 'seq_takeDrop)) (Lmpd (La1i mEqId) (sylc ws_catEq (La1i mEqId) (opsSym (Lsyl ws_lenOf ,(pre 'seq_takeSeq))))))))))))))
		(theorem F pub ws_stkRev ((A K class)) #"ws_stk A K -> ws_stk (ws_rev A) (ws_rev K)"
			'(mpbid
				(sylc ws_vlStkCong (La1i mEqId)
					(sylc ws_revEqN (La1i mEqId) (opsSym @ Lsyl ws_lenOf @ Lsyl anr ws_vlSeqs)))
				(ws_vlMk (Lsyl seq_revSeq @ Lsyl anl ws_vlSeqs) (Lsyl seq_revSeq @ Lsyl anr ws_vlSeqs)
					(!! iald i @ !! iald a @ !! iald b ws_vlRevPt))))
		(theorem F pub ws_stkAt ((A K I T class)) #"ws_stk A K -> ws_nth A I T -> ws_vt T (ws_at K I)"
			(mm1-proof
				(let* ((stk '(Lsyl anl anl)) (ata '(Lsyl anlr anr)))
					(refine
						`(exp
							(Lmpd anr
								(!! opsElim i (!! opsElim b (exp (!! opsUse c (sylc seq_total (Lsyl anr (Lsyl ws_vlSeqs ,stk)) (Lsyl anl (sylc seq_bound (Lsyl anl (Lsyl ws_vlSeqs ,stk)) ,ata))) (mpbid (sylc ws_vlVtCong (anwl (Lsyl anr anr)) (opsSym (Lmpd (anwl (Lsyl anll anr)) (sylc ws_atVal (anwl (Lsyl anr (Lsyl ws_vlSeqs ,stk))) anr)))) (Lmpd anr (sylc ws_vlAt (anwl ,stk) (anwl ,ata))))))))))))))
		(theorem F pub ws_stkWrite ((A K I T X class))
			#"ws_stk A K -> ws_nth A I T -> ws_vt T X -> ws_stk A (seq_write K I (bytes_one X) (ms mz))"
			(mm1-proof
				(let*
					((g1 '(Lsyl anl anl)) (p '(Lsyl anr anl))
						(nk
							`(Lsyl indNatCv
								(Lsyl anl (Lsyl anl (sylc seq_bound ,(ws-vl-wsa 'anl) ,(ws-vl-wat 'anl)))))))
					(let*
						((vtcx
								`(mpbid (sylc ws_vlVtCong (opsSym (Lsyl anr ,p)) (opsSym (Lsyl anr ,g1))) (Lsyl anr (Lsyl anl ,g1))))
							(sw
								`(Lmpd (mEqTrd (Taddeqd (Dadd12 ,nk) (La1i mEqId)) (Lsyl anr anr)) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (Lmpd ,nk (sylc seq_writeSeq (Lsyl anr (Lsyl ws_vlSeqs ,(ws-vl-wstk 'anl))) (La1i (seq_oneSeq seq_univAt))))))))
						(refine
							`(exp
								(exp (!! opsUse x (Lsyl ws_vtSet anr) (Lmpd (Lsyl anlr anl) (!! opsElim k (!! opsElim c (exp (!! opsUse d (Lsyl anr (Lsyl anl (sylc seq_bound ,(ws-vl-wsa 'Lid) ,(ws-vl-wat 'Lid)))) (mpbid (sylc ws_vlStkCong (La1i mEqId) (Lmpd (Lsyl seq_oneCong (Lsyl anr ,g1)) (sylc ws_writeEq (La1i mEqId) (Lsyl anll ,p)))) (ws_vlMk ,(ws-vl-wsa 'anl) ,sw (!! iald i (!! iald a (!! iald b (Lmpd ,vtcx (sylc ws_vlWritePt ,(ws-vl-wstk 'anl) ,(ws-vl-wat 'anl)))))))))))))))))))))
		(theorem F pub ws_stkRep ((A class)) #"ws_tys A -> ws_stk A (seq_rep mz (ws_len A))"
			'(!! opsUse e (La1i emptySet) @ mpbid
				(sylc ws_vlStkCong (La1i mEqId) (Lsyl ws_vlRepEq @ Lsyl mZeroBridge anr))
				(ws_vlMk (Lsyl ws_tysSeq anl)
					(sylc seq_repSeq (Lsyl seq_nat @ Lsyl ws_tysSeq anl) (La1i seq_univAt))
					(!! iald i @ !! iald a @ !! iald b @ sylc ws_vlRepPt anl anr))))
		# Instruction results are values
		(theorem F pub ws_w32Add ((A B class)) #"ws_w32 A -> ws_w32 B -> ws_w32 (ws_add32 A B)"
			(mm1-proof
				(ws-vl-bin 'i32_addTotal '(ws_vlAddRead wasm_mod32Nat) 'i32_addRange 'ws_w32Cong 'ws_vlW32B)))
		(theorem F pub ws_w32Sub ((A B class)) #"ws_w32 A -> ws_w32 B -> ws_w32 (ws_sub32 A B)"
			(mm1-proof
				(ws-vl-bin 'i32_subTotal '(ws_vlSubRead wasm_mod32Nat) 'i32_subRange 'ws_w32Cong 'ws_vlW32B)))
		(theorem F pub ws_w64Add ((A B class)) #"ws_w64 A -> ws_w64 B -> ws_w64 (ws_add64 A B)"
			(mm1-proof
				(ws-vl-bin 'i64_addTotal '(ws_vlAddRead word_mod64Nat) 'i64_addRange 'ws_w64Cong 'ws_vlW64B)))
		(theorem F pub ws_w64Sub ((A B class)) #"ws_w64 A -> ws_w64 B -> ws_w64 (ws_sub64 A B)"
			(mm1-proof
				(ws-vl-bin 'i64_subTotal '(ws_vlSubRead word_mod64Nat) 'i64_subRange 'ws_w64Cong 'ws_vlW64B)))
		(theorem F pub ws_w32Eq ((A B class)) #"ws_w32 A -> ws_w32 B -> ws_w32 (ws_eq32 A B)"
			(mm1-proof (ws-vl-bin 'wasm_eqTotal 'ws_vlEqRead 'wasm_eqI32 'ws_w32Cong 'ws_vlW32B)))
		(theorem F pub ws_w32Eq64 ((A B class)) #"ws_w64 A -> ws_w64 B -> ws_w32 (ws_eq64 A B)"
			(mm1-proof (ws-vl-bin 'wasm_eqTotal 'ws_vlEqRead 'wasm_eqI32 'ws_w32Cong 'ws_vlW32B)))
		(theorem F pub ws_w32Eqz ((A class)) #"ws_w32 A -> ws_w32 (ws_eqz32 A)"
			(mm1-proof (ws-vl-eqz)))
		(theorem F pub ws_w32Eqz64 ((A class)) #"ws_w64 A -> ws_w32 (ws_eqz64 A)"
			(mm1-proof (ws-vl-eqz)))
		(theorem F pub ws_w32M32 () #"ws_w32 ws_m32"
			'(iani ws_m32Nat ws_m32Lt))
		(theorem F pub ws_w32Octet ((S N I class))
			#"bytes_seq S N -> pNat I -> paLT I N -> ws_w32 (ws_at S I)"
			'(exp @ exp @ !! opsUseNat i anlr @ !! opsUse b
				(sylc seq_total (Lsyl (bi1i seq_bytes) an3l)
					(iand anrl (mpbird (Lsyl word_ltCongL anrr) anlr))) @ mpbird
				(Lsyl ws_w32Cong @ Lmpd (Lsyl anrr anl) @ Lmpd anr @ Lsyl ws_atVal
					(Lsyl (bi1i seq_bytes) (Lsyl an3l anl)))
				(Lsyl ws_vlW32Oct @ Lsyl (bi1i seq_octetsAt) @ Lsyl anr @ sylc seq_bound
					(Lsyl (bi1i seq_bytes) (Lsyl an3l anl)) anr)))
		(theorem F pub ws_w32Pages ((P class)) #"pNat P -> ws_le P u10000 -> ws_w32 P"
			'(exp @ iand anl @ Lmpd (La1i (ordSuccBound tu10000 ws_pageLt32)) @ eord
				(exp @ mpbid (Lsyl word_paLtRight anr) anlr) (exp @ Lmpd anr @ Lmpd anlr @ Lsyl ordTrans anll)))))
