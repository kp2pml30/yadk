# Transpiled once from R3.1.3/stage/R3.1.2/fg/ty.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg ty)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc ws-cw)
		(only (R3.1.1 stage R2.2-zf.1b run step) ws-nat ws-ne)
		(only (R3.1.1 stage R2.2-zf.1b validation validation) ws-mcw))
	(export F fgt-exps fgt-ccw fgt-sa fgt-sk fgt-wstk fgt-wat fgt-wsa fgt-seq fgt-hall fgt-na fgt-bef fgt-fin fgt-pk0 fgt-pk4 fgt-pk5 fgt-cat fgt-fstName fgt-sndn fgt-field fgt-conj fgt-der fgt-rule fgt-bder fgt-dna fgt-ne fgt-inj fgt-eoris fgt-sdis fgt-simp-inv fgt-lhs fgt-ox fgt-vi fgt-br fgt-bad fgt-c1 fgt-c2 fgt-c5 fgt-c4 fgt-rcases fgt-blk-case fgt-up fgt-core fgt-S fgt-si fgt-tk fgt-closeQ fgt-c32 fgt-k1 fgt-k2 fgt-kk fgt-tt fgt-blk-core fgt-bin-aeq fgt-one-eq fgt-bin-x fgt-one-x)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/ty"))
		(import-unit F R3.1.3/fg/defs:F)
		(define (fgt-exps m p) (if (= m 1) p (list 'exp (fgt-exps (- m 1) p))))
		(define (fgt-ccw p vs ws n)
			(mm1-lazy (tac-bind (ws-mcw p vs ws n) (lambda (%v2) (tac-return (fgt-exps n %v2))))))
		(theorem F fgt_unAt ((q U w p set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr))
					(iand (sylc memberFlip an3l anlr) anr)) anllr))
		(theorem F fgt_compIn ((t a p q U V set) (bound y z set))
			#"zOp t a p -> A. y (E. z (y es. z /\ z es. q) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> p es. q -> a es. V"
			'(!! eex s @ !! eex w @ exp @ exp @ exp @ Lmpd
				(Lmpd anr @ Lmpd (Lsyl upRight (Lsyl anr an3l)) @ Lsyl fgt_unAt anllr) @ Lmpd
				(Lsyl upRight (Lsyl anlr an3l)) @ Lsyl fgt_unAt anlr))
		(theorem F fgt_projSet
			((P C class) (bound a t p set) (R (wff t))
				(h #"a ec. C <-> E. t E. p (R /\ zOp t a p /\ p ec. P)"))
			#"ws_isSet P -> ws_isSet C"
			'(!! eex q @ !! opsUse U (La1i (! ax_un U y z q)) @ !! opsUse V (La1i (! ax_un V y z U)) @
				Lsyl (!! bsSep aux1) @ !! iald a @ exp @ Lmpd (Lsyl (bi1i h) anr) @ !! opsElim t @ !! opsElim p @
				exp @ Lmpd (Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl an3l anl)) (Lsyl anr anr))) @
				Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl fgt_compIn (Lsyl anlr anr)))
		(theorem F fgt_fstSet ((P class)) #"ws_isSet P -> ws_isSet (ws_fst P)"
			'(!! fgt_projSet aux1 aux2 aux3 ws_fstAt))
		(theorem F fgt_sndSet ((P class)) #"ws_isSet P -> ws_isSet (ws_snd P)"
			'(!! fgt_projSet aux1 aux2 aux3 ws_sndAt))
		(theorem F fgt_setEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			'(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F fgt_prSetL ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet A"
			'(Lsyl (fgt_setEq ws_fstPr) fgt_fstSet))
		(theorem F fgt_prSetR ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet B"
			'(Lsyl (fgt_setEq ws_sndPr) fgt_sndSet))
		(theorem F fgt_vtCong ((T X T2 X2 class)) #"T = T2 -> X = X2 -> (fg_vt T X <-> fg_vt T2 X2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (fgt-ccw '(fg_vt T X) '(T X) '(T2 X2) 2))))
		(theorem F fgt_tysCong ((X X2 class)) #"X = X2 -> (ws_tys X <-> ws_tys X2)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(ws_tys X) 'X))))
		(theorem F fgt_w32Cong ((X X2 class)) #"X = X2 -> (ws_w32 X <-> ws_w32 X2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_w32 X) 'X))))
		(theorem F fgt_nthCong ((L V X L2 V2 X2 class))
			#"L = L2 -> V = V2 -> X = X2 -> (ws_nth L V X <-> ws_nth L2 V2 X2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (fgt-ccw '(ws_nth L V X) '(L V X) '(L2 V2 X2) 3))))
		(theorem F fgt_elEq ((A B V class)) #"A = B -> A e. V -> B e. V"
			'(!! eximd aux1 @ exp @ iand (sylc Teqtr anrl anl) anrr))
		(theorem F fgt_tySet ((T V class)) #"T e. V -> ws_isSet T"
			'(!! eximi aux1 anl))
		(theorem F fgt_elSet ((a set) (V class)) #"a e. V -> a ec. V"
			'(!! eex aux1 @ sylc ax_8b (Lsyl (bi1i mSetEq) anl) anr))
		(theorem F fgt_setEl ((a set) (V class)) #"a ec. V -> a e. V"
			'(!! put aux1 @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc ax_8b (Lsyl eqcom anl) anr)))
		(theorem F fgt_vrelAt ((t x set)) #"iterEdge t x fg_vrel <-> fg_vt t x"
			'(!! relationAt aux1 aux2 @ exp @ sylc fgt_vtCong (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))
		(theorem F fgt_tyI64 () #"ms mz e. ws_types"
			'(!! eximi a (iand Lid (Lsyl (bi2i ws_typesAt) orr)) (ws_natSet (pSuccNat pZeroNat))))
		(theorem F fgt_tyIn ((T class)) #"T = mz \/ T = ms mz -> T e. ws_types"
			'(eori (Lsyl (Lcom12 fgt_elEq ws_tyI32) Teqcom) (Lsyl (Lcom12 fgt_elEq fgt_tyI64) Teqcom)))
		(theorem F fgt_tyOut ((T class)) #"T e. ws_types -> T = mz \/ T = ms mz"
			'(!! eex aux1 @ Lmpd (Lsyl (bi1i ws_typesAt) anr) @ eord (exp @ orld @ sylc Teqtr3 anll anr)
				(exp @ orrd @ sylc Teqtr3 anll anr)))
		(theorem F fgt_w32Zero () #"ws_w32 mz"
			'(iani pZeroNat wasm_zeroLt32))
		(theorem F fgt_w64Zero () #"ws_w64 mz"
			'(iani pZeroNat wasm_zeroLt64))
		# Values
		(theorem F pub fg_vtNat ((T X class)) #"fg_vt T X -> pNat X"
			'(eori (Lsyl anl anr) (Lsyl anl anr)))
		(theorem F pub fg_vtSet ((T X class)) #"fg_vt T X -> ws_isSet X"
			'(Lsyl ws_natSet fg_vtNat))
		(theorem F pub fg_vtTy ((T X class)) #"fg_vt T X -> T = mz \/ T = ms mz"
			'(eori (Lsyl orl anl) (Lsyl orr anl)))
		(theorem F pub fg_vt32 ((X class)) #"ws_w32 X -> fg_vt mz X"
			'(Lsyl orl (iand (La1i mEqId) Lid)))
		(theorem F pub fg_vt64 ((X class)) #"ws_w64 X -> fg_vt (ms mz) X"
			'(Lsyl orr (iand (La1i mEqId) Lid)))
		(theorem F pub fg_vtI32 ((X class)) #"fg_vt mz X -> ws_w32 X"
			'(eori anr (Lsyl (absurd (pPeano1 pZeroNat)) (Lsyl Teqcom anl))))
		(theorem F pub fg_vtI64 ((X class)) #"fg_vt (ms mz) X -> ws_w64 X"
			'(eori (Lsyl (absurd (pPeano1 pZeroNat)) anl) anr))
		(theorem F pub fg_vtZero ((T class)) #"T = mz \/ T = ms mz -> fg_vt T mz"
			'(eori (Lsyl orl (iand Lid (La1i fgt_w32Zero))) (Lsyl orr (iand Lid (La1i fgt_w64Zero)))))
		(theorem F fgt_vtIn ((T X class)) #"fg_vt T X -> T e. ws_types"
			'(Lsyl fgt_tyIn fg_vtTy))
		(theorem F fgt_tysT ((A class)) #"ws_tys A -> seq_of A (ws_len A) ws_types"
			'(!! eex aux1 @ mpbird (Lsyl seq_lenCong ws_lenOf) Lid))
		(theorem F fgt_isSeqLen ((A class)) #"fg_isSeq A -> seq_of A (ws_len A) seq_univ"
			'(!! eex aux1 @ mpbird (Lsyl seq_lenCong ws_lenOf) Lid))
		(theorem F fgt_isSeqI ((S N V class)) #"seq_of S N V -> fg_isSeq S"
			'(Lsyl (!! ws_seqEx aux1) ws_univSeq))
		(theorem F fgt_catAssocAt ((A N B M C K V class) (i b set))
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
		(theorem F fgt_catAssoc ((A N B M C K V class))
			#"seq_of A N V -> seq_of B M V -> seq_of C K V -> bytes_cat (bytes_cat A N B) (pAdd N M) C = bytes_cat A N (bytes_cat B M C)"
			'(exp @ exp @ Lmpd
				(!! iald i @ !! iald b @ Lmpd anr @ Lmpd (Lsyl seq_nat anlr) @ Lsyl fgt_catAssocAt
					(Lsyl seq_nat anll)) @ sylc seq_ext (sylc seq_catSeq (sylc seq_catSeq anll anlr) anr)
				(sylc seq_catSeq anll (sylc seq_catSeq anlr anr))))
		(theorem F fgt_assoc ((A N B M C K V class))
			#"seq_of A N V -> seq_of B M V -> seq_of C K V -> ws_app (ws_app A B) C = ws_app A (ws_app B C)"
			'(exp @ exp @ mEqTrd
				(Lmpd (La1i mEqId) @ sylc ws_catEq
					(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId) (Lsyl ws_lenOf anll))
					(Lsyl ws_lenOf (sylc ws_appSeq anll anlr))) @ mEqTrd
				(Lmpd anr @ Lmpd anlr @ Lsyl fgt_catAssoc anll) @ opsSym @ Lmpd
				(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId) (Lsyl ws_lenOf anlr)) @ sylc ws_catEq
				(La1i mEqId) (Lsyl ws_lenOf anll)))
		(theorem F fgt_oneSeqX ((X class) (h #"ws_isSet X")) #"seq_of (bytes_one X) (ms mz) seq_univ"
			'(ax_mp h @ !! eex x @ mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong Lid))
				(La1i (seq_oneSeq seq_univAt))))
		(theorem F fgt_consOne ((X class) (h #"ws_isSet X")) #"seq_cons X bytes_empty = bytes_one X"
			'(mEqTr (ws_catEq mEqId (Teqcom @ ws_lenOf @ fgt_oneSeqX h) mEqId) (ws_appEmptyR (fgt_oneSeqX h))))
		(theorem F fgt_appSingleH ((X S class) (h #"ws_isSet X"))
			#"ws_app (seq_cons X bytes_empty) S = seq_cons X S"
			'(ws_catEq (fgt_consOne h) (ws_lenOf @ ws_consSeq (ws_univ h) (! seq_emptySeq seq_univ)) mEqId))
		(theorem F fgt_appSingle ((X S class))
			#"ws_isSet X -> ws_app (seq_cons X bytes_empty) S = seq_cons X S"
			'(!! opsUse x Lid @ mEqTrd (sylc ws_appEq (Lsyl seq_consCongX (opsSym anr)) (La1i mEqId)) @
				mEqTrd (La1i (fgt_appSingleH (! ws_setSet x))) (Lsyl seq_consCongX anr)))
		(theorem F fgt_lenOne ((X class) (h #"ws_isSet X")) #"ws_len (seq_cons X bytes_empty) = ms mz"
			'(ws_lenOf (ws_consSeq (ws_univ h) (! seq_emptySeq seq_univ))))
		(theorem F fgt_revEmpty () #"ws_rev bytes_empty = bytes_empty"
			'(mEqTr (ws_revEqN mEqId ws_lenEmpty) @ mEqTr
				(Teqcom @ ws_takeAll @ seq_revSeq (! seq_emptySeq seq_univ)) ws_takeZero))
		# Type lists
		(theorem F pub fg_tysEmpty () #"ws_tys bytes_empty"
			'(!! ws_seqEx aux1 (! seq_emptySeq ws_types)))
		(theorem F pub fg_tysSeq ((A class)) #"ws_tys A -> seq_of A (ws_len A) seq_univ"
			'(Lsyl ws_univSeq fgt_tysT))
		(theorem F pub fg_tysSet ((A class)) #"ws_tys A -> ws_isSet A"
			'(Lsyl ws_seqSet fgt_tysT))
		(theorem F fgt_tysConsIn ((T A class)) #"T e. ws_types -> ws_tys A -> ws_tys (seq_cons T A)"
			'(exp @ Lsyl (!! ws_seqEx aux1) @ sylc ws_consSeq anl (Lsyl fgt_tysT anr)))
		(theorem F pub fg_tysCons ((T A class)) #"T = mz \/ T = ms mz -> ws_tys A -> ws_tys (seq_cons T A)"
			'(Lsyl fgt_tysConsIn fgt_tyIn))
		(theorem F fgt_consIn ((T A N V W class))
			#"seq_of (seq_cons T A) (ms N) V -> seq_of A N W -> ws_isSet T -> T e. V /\ seq_of A N V"
			'(exp @ exp @ !! opsUse t anr @ !! opsUse i (La1i emptySet) @ iand
				(Lsyl (!! iex t) @ iand (Lsyl anr anl) @ Lsyl anr @ sylc seq_bound (Lsyl an3l anl) @
					mpbird (sylc seq_consHead (Lsyl anllr anl) (Lsyl mZeroBridge anr)) (Lsyl anr anl))
				(mpbid (Lsyl seq_ofCong (Lsyl ws_popCons (Lsyl anllr anl)))
					(seq_tailSeq (Lsyl seq_nat (Lsyl anllr anl)) (Lsyl an3l anl)))))
		(theorem F pub fg_tysUncons ((T A class))
			#"ws_tys (seq_cons T A) -> ws_isSet T -> fg_isSeq A -> (T = mz \/ T = ms mz) /\ ws_tys A"
			(mm1-proof
				(let*
					((sa '(Lsyl fgt_isSeqLen anr))
						(sc '(sylc ws_consSeq (Lsyl ws_univ anlr) (Lsyl fgt_isSeqLen anr))))
					(refine
						`(exp
							(exp
								(Lsyl (iand (Lsyl fgt_tyOut anl) (Lsyl (!! ws_seqEx aux1) anr)) (Lmpd anlr (Lmpd ,sa (Lsyl fgt_consIn (mpbid (Lsyl seq_lenCong (Lsyl ws_lenOf ,sc)) (Lsyl fgt_tysT anll))))))))))))
		(theorem F pub fg_tysApp ((A B class)) #"ws_tys A -> ws_tys B -> ws_tys (ws_app A B)"
			'(exp @ Lsyl (!! ws_seqEx aux1) @ sylc ws_appSeq (Lsyl fgt_tysT anl) (Lsyl fgt_tysT anr)))
		(theorem F pub fg_tysSig ((A class)) #"ws_sig A -> ws_tys A"
			'(eori
				(eori (mpbird fgt_tysCong (La1i fg_tysEmpty))
					(mpbird fgt_tysCong (La1i (fg_tysCons (orl mEqId) fg_tysEmpty))))
				(mpbird fgt_tysCong (La1i (fg_tysCons (orr mEqId) fg_tysEmpty)))))
		(theorem F pub fg_lenCons ((T A class))
			#"ws_isSet T -> fg_isSeq A -> ws_len (seq_cons T A) = ms (ws_len A)"
			'(exp @ Lsyl ws_lenOf @ sylc ws_consSeq (Lsyl ws_univ anl) (Lsyl fgt_isSeqLen anr)))
		(theorem F pub fg_lenApp ((A B class))
			#"fg_isSeq A -> fg_isSeq B -> ws_len (ws_app A B) = pAdd (ws_len A) (ws_len B)"
			'(exp @ Lsyl ws_lenOf @ sylc ws_appSeq (Lsyl fgt_isSeqLen anl) (Lsyl fgt_isSeqLen anr)))
		(theorem F pub fg_appCons ((X A B class))
			#"ws_isSet X -> fg_isSeq A -> fg_isSeq B -> ws_app (seq_cons X A) B = seq_cons X (ws_app A B)"
			'(exp @ exp @ mEqTrd (sylc ws_appEq (opsSym (Lsyl fgt_appSingle anll)) (La1i mEqId)) @ mEqTrd
				(Lmpd (Lsyl fgt_isSeqLen anr) @ Lmpd (Lsyl fgt_isSeqLen anlr) @ Lsyl fgt_assoc @ Lmpd
					(La1i (! seq_emptySeq seq_univ)) @ Lsyl ws_consSeq (Lsyl ws_univ anll))
				(Lsyl fgt_appSingle anll)))
		(theorem F pub fg_appNil ((B class)) #"fg_isSeq B -> ws_app bytes_empty B = B"
			'(Lsyl ws_appEmptyL fgt_isSeqLen))
		(theorem F pub fg_tysIsSeq ((A class)) #"ws_tys A -> fg_isSeq A"
			'(Lsyl fgt_isSeqI fgt_tysT))
		(theorem F fgt_lt02 () #"paLT mz (ms (ms mz))"
			'(ordTrans pZeroNat (ordLtSuccSelf pZeroNat) (ordLtSuccSelf (pSuccNat pZeroNat))))
		(theorem F pub fg_sigLen ((A class)) #"ws_sig A -> ws_le (ws_len A) (ms mz)"
			'(eori
				(eori (mpbird (Lsyl word_ltCongL (mEqTrd ws_lenEq (La1i ws_lenEmpty))) (La1i fgt_lt02))
					(mpbird (Lsyl word_ltCongL (mEqTrd ws_lenEq (La1i (fgt_lenOne (ws_natSet pZeroNat)))))
						(La1i (ordLtSuccSelf (pSuccNat pZeroNat)))))
				(mpbird
					(Lsyl word_ltCongL (mEqTrd ws_lenEq (La1i (fgt_lenOne (ws_natSet (pSuccNat pZeroNat))))))
					(La1i (ordLtSuccSelf (pSuccNat pZeroNat))))))
		# Lookups
		(theorem F fgt_nthSet ((L V X class)) #"ws_nth L V X -> ws_isSet V /\ ws_isSet X"
			'(!! eex i @ !! eex b @ iand (Lsyl (!! iex i) anll) (Lsyl (!! iex b) anr)))
		(theorem F fgt_nthAtEq ((L N W V X class)) #"seq_of L N W -> ws_nth L V X -> ws_at L V = X"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ mEqTrd
				(Lmpd (Lsyl anll anr) (sylc ws_atVal anl (Lsyl anlr anr))) (Lsyl anr anr)))
		(theorem F fgt_nthTail ((X S N W D Y class))
			#"seq_of S N W -> pNat D -> ws_nth (seq_cons X S) (ms D) Y -> ws_nth S D Y"
			'(exp @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ !! opsUseNat j (Lsyl anr anl) @ Lsyl
				(!! iex j) @ Lsyl (!! iex b) @ iand
				(iand anrr
					(mpbid
						(Lmpd (mEqTrd (Lsyl anll (Lsyl anr anl)) (Tsuceqd (opsSym anrr)))
							(sylc ws_consTail (Lsyl anll anl) anrl)) (Lsyl anlr (Lsyl anr anl))))
				(Lsyl anr (Lsyl anr anl))))
		(theorem F pub fg_nthCons0 ((T G class)) #"ws_isSet T -> fg_isSeq G -> ws_nth (seq_cons T G) mz T"
			'(exp @ sylc ws_nthCons0 anl (Lsyl fgt_isSeqLen anr)))
		(theorem F pub fg_nthConsS ((T G D F class))
			#"fg_isSeq G -> pNat D -> (ws_nth (seq_cons T G) (ms D) F <-> ws_nth G D F)"
			'(exp @ ibid (sylc fgt_nthTail (Lsyl fgt_isSeqLen anl) anr)
				(Lsyl ws_nthConsS (Lsyl fgt_isSeqLen anl))))
		# Corrected `fg_nthNat` (needs `G` a sequence)
		(theorem F fgt_nthNat ((G D F class))
			#"fg_isSeq G -> ws_nth G D F -> pNat D /\ paLT D (ws_len G) /\ ws_isSet F"
			(mm1-proof
				(let* ((bd '(sylc seq_bound (Lsyl fgt_isSeqLen anl) (Lsyl anlr anr))))
					(refine
						`(Lcom12
							(!! eex i
								(!! eex b (Lcom12 (exp (iand (iand (opsNatI (Lsyl anl (Lsyl anl ,bd)) (Lsyl anll anr)) (mpbid (Lsyl word_ltCongL (Lsyl anll anr)) (Lsyl anr (Lsyl anl ,bd)))) (Lsyl (!! iex b) (Lsyl anr anr))))))))))))
		# Corrected `fg_nthAt` (needs `G` a sequence)
		(theorem F fgt_nthAt ((G D F class)) #"fg_isSeq G -> ws_nth G D F -> ws_at G D = F"
			'(Lsyl fgt_nthAtEq fgt_isSeqLen))
		(theorem F fgt_stkCong ((A K B J class)) #"A = B -> K = J -> (fg_stk A K <-> fg_stk B J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (fgt-ccw '(fg_stk A K) '(A K) '(B J) 2))))
		(theorem F fgt_repEq ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cc '(seq_rep X N) 'X))))
		(theorem F fgt_zeroLt ((N class)) #"pNat N -> paLT mz (ms N)"
			'(Lmpd Lid @ !! eximd n @ exp @ iand (Lsyl anl anr)
				(mEqTrd (Dadd11 (Lsyl indNatCv (Lsyl anl anr))) (Tsuceqd (Lsyl anr anr)))))
		(theorem F fgt_mk
			((G wff) (A K N class) (bound i a b set) (sa #"G -> seq_of A N seq_univ")
				(sk #"G -> seq_of K N seq_univ")
				(h #"G -> A. i A. a A. b (bytes_at A i a -> bytes_at K i b -> fg_vt a b)"))
			#"G -> fg_stk A K"
			'(Lmpd (Lsyl seq_nat sa) @ !! eximd n @ exp @ iand
				(iand (mpbid (Lsyl seq_lenCong (Lsyl Teqcom anrr)) (anwl sa))
					(mpbid (Lsyl seq_lenCong (Lsyl Teqcom anrr)) (anwl sk)))
				(!! iald i @ !! iald a @ !! iald b @ exp @ exp @ Lsyl (bi2i fgt_vrelAt) @ Lmpd anr @ Lmpd
					anlr @ Lsyl (!! eal b) @ Lsyl (!! eal a) @ Lsyl (!! eal i) @ Lsyl h (Lsyl anl anll))))
		(theorem F fgt_at ((A K class) (i a b set))
			#"fg_stk A K -> bytes_at A i a -> bytes_at K i b -> fg_vt a b"
			'(!! eex n @ exp @ exp @ Lsyl (bi1i fgt_vrelAt) @ Lmpd anr @ sylc seq_all2At anll anlr))
		(theorem F fgt_seqs ((A K class))
			#"fg_stk A K -> seq_of A (ws_len A) seq_univ /\ seq_of K (ws_len A) seq_univ"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(!! eex n @ iand (mpbird (Lsyl seq_lenCong (Lsyl ws_lenOf anll)) anll)
					(mpbird (Lsyl seq_lenCong (Lsyl ws_lenOf anll)) anlr))))
		(theorem F fgt_all2Stk ((A K N class)) #"seq_all2 fg_vrel A K N -> fg_stk A K"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(fgt_mk anll anlr
					(!! iald i @ !! iald a @ !! iald b @ exp @ exp @ Lsyl (bi1i fgt_vrelAt) @ Lmpd anr @ Lmpd
						anlr @ Lsyl seq_all2At anll))))
		(theorem F fgt_vtZeroIn ((T class)) #"T e. ws_types -> fg_vt T mz"
			'(Lsyl fg_vtZero fgt_tyOut))
		(theorem F fgt_tysOf ((A K class)) #"fg_stk A K -> seq_of A (ws_len A) ws_types"
			(mm1-proof
				(let* ((sa '(Lsyl anl fgt_seqs)) (sk '(Lsyl anr fgt_seqs)))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(iand
							(iand (iand (Lsyl an3l ,sa) (Lsyl anllr ,sa))
								(!! iald i (!! iald b (exp (iand (Lsyl anl (sylc seq_bound (Lsyl ,sa anl) anr)) (!! opsUse c (sylc seq_total (Lsyl ,sk anl) (Lsyl anl (sylc seq_bound (Lsyl ,sa anl) anr))) (Lsyl fgt_elSet (Lsyl fgt_vtIn (Lmpd anr (sylc fgt_at anll anlr))))))))))
							(Lsyl anr ,sa))))))
		(theorem F fgt_tail ((A K N class) (t x set))
			#"fg_stk (seq_cons t A) (seq_cons x K) -> seq_of A N seq_univ -> seq_of K N seq_univ -> fg_stk A K"
			(mm1-proof
				(let* ((fin '(Lsyl anl (Lsyl anl (sylc seq_bound (Lsyl anlr an3l) anllr)))))
					(refine
						`(exp
							(exp
								(fgt_mk anlr anr (!! iald i (!! iald a (!! iald b (exp (exp (!! opsUse s (La1i successorExists) (Lmpd (mpbird (Lmpd (Lsyl mSuccBridge anr) (sylc seq_consTail (Lsyl anr an3l) ,fin)) anlr) (Lmpd (mpbird (Lmpd (Lsyl mSuccBridge anr) (sylc seq_consTail (Lsyl anlr an3l) ,fin)) anllr) (Lsyl fgt_at (Lsyl anll an3l)))))))))))))))))
		(theorem F fgt_splitL ((A B K class) (i a b set))
			#"ws_tys A -> ws_tys B -> fg_stk (ws_app A B) K -> bytes_at A i a -> bytes_at (seq_take K (ws_len A)) i b -> fg_vt a b"
			'(exp @ exp @ exp @ exp @ Lmpd (Lsyl anr @ Lsyl (bi1i seq_takeAt) anr) @ sylc fgt_at anllr @
				mpbird
				(sylc seq_catLeftAt (Lsyl fg_tysSeq @ Lsyl anr an3l)
					(Lsyl anl @ sylc seq_bound (Lsyl fg_tysSeq @ Lsyl anl an3l) anlr)) anlr))
		(theorem F fgt_splitR ((A B K class) (i a b set))
			#"ws_tys A -> ws_tys B -> fg_stk (ws_app A B) K -> bytes_at B i a -> bytes_at (seq_drop K (ws_len A)) i b -> fg_vt a b"
			(mm1-proof
				(let*
					((fin '(Lsyl anl (Lsyl anl (sylc seq_bound (Lsyl fg_tysSeq (Lsyl anr an3l)) anlr))))
						(sa '(Lsyl fg_tysSeq (Lsyl anl an3l))))
					(refine
						`(exp
							(exp
								(exp (exp (!! opsUseNat j (sylc pAddNat (Lsyl seq_nat ,sa) (Lsyl indNatCv ,fin)) (Lmpd (mpbid (sylc seq_dropIndex (anwl ,fin) (opsSym anrr)) (Lsyl anr anl)) (sylc fgt_at (Lsyl anllr anl) (mpbird (Lmpd (opsSym anrr) (Lmpd (anwl ,fin) (sylc seq_catRightAt (anwl ,sa) (anwl (Lsyl fg_tysSeq (Lsyl anr an3l)))))) (Lsyl anlr anl)))))))))))))
		(theorem F fgt_writePt ((A K class) (k c x i a b set))
			#"fg_stk A K -> bytes_at A k c -> fg_vt c x -> bytes_at A i a -> bytes_at (seq_write K k (bytes_one x) (ms mz)) i b -> fg_vt a b"
			(mm1-proof
				(let* ((sa '(Lsyl anl (Lsyl fgt_seqs (Lsyl anl an3l)))))
					(refine
						`(exp
							(exp
								(exp (exp (Lmpd (Lsyl (bi1i seq_writeAt) anr) (eord (!! opsElim j (exp (mpbid (sylc fgt_vtCong (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lmpd (mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym (Lsyl anlr anr)) (mEqTrd (Taddeq2d (Lsyl anl (Lsyl (bi1i bytes_oneAt) (Lsyl anr anr)))) (Dadd02 (Lsyl indNatCv (Lsyl anl (Lsyl anl (sylc seq_bound (anwl ,sa) (Lsyl anr (Lsyl an3l anl))))))))))) (Lsyl anr (Lsyl an3l anl))) (sylc seq_unique (anwl ,sa) (Lsyl anlr anl))))) (opsSym (Lsyl anr (Lsyl (bi1i bytes_oneAt) (Lsyl anr anr))))) (Lsyl anllr anl)))) (exp (Lmpd (Lsyl anr anr) (sylc fgt_at (anwl (Lsyl anl an3l)) (Lsyl anlr anl))))))))))))))
		(theorem F fgt_repPt ((A class) (e i a b set))
			#"ws_tys A -> zEmpty e -> bytes_at A i a -> bytes_at (seq_rep e (ws_len A)) i b -> fg_vt a b"
			'(exp @ exp @ exp @ mpbid
				(sylc fgt_vtCong (La1i mEqId)
					(opsSym @ mEqTrd (Lsyl anr @ Lsyl (bi1i seq_repAt) anr) (Lsyl mZeroBridge anllr)))
				(Lsyl fgt_vtZeroIn @ Lsyl fgt_setEl @ Lsyl anr @ sylc seq_bound (Lsyl fgt_tysT an3l) anlr)))
		(define (fgt-sa g) `(Lsyl fgt_isSeqLen (Lsyl anr ,g)))
		(define (fgt-sk g)
			`(mpbid
				(Lsyl seq_lenCong (Lsyl ws_lenOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl anlr ,g)) ,(fgt-sa g))))
				(Lsyl anr (Lsyl fgt_seqs (Lsyl anll ,g)))))
		(define (fgt-wstk b) `(Lsyl anll (Lsyl anl (Lsyl anl ,b))))
		(define (fgt-wat b) `(Lsyl anlr (Lsyl anr ,b)))
		(define (fgt-wsa b) `(Lsyl anl (Lsyl fgt_seqs ,(fgt-wstk b))))
		# Typed values
		(theorem F pub fg_stkSeq ((A K class)) #"fg_stk A K -> seq_of K (ws_len A) seq_univ"
			'(Lsyl anr fgt_seqs))
		(theorem F pub fg_stkTys ((A K class)) #"fg_stk A K -> ws_tys A"
			'(Lsyl (!! ws_seqEx aux1) fgt_tysOf))
		(theorem F pub fg_stkLen ((A K class)) #"fg_stk A K -> ws_len K = ws_len A"
			'(Lsyl ws_lenOf (Lsyl anr fgt_seqs)))
		(theorem F pub fg_stkSet ((A K class)) #"fg_stk A K -> ws_isSet K"
			'(Lsyl ws_seqSet (Lsyl anr fgt_seqs)))
		(theorem F pub fg_stkEmpty () #"fg_stk bytes_empty bytes_empty"
			'(ax_mp tru
				(fgt_mk (La1i seq_emptySeq) (La1i seq_emptySeq)
					(La1i @ !! ax_gen i @ !! ax_gen a @ !! ax_gen b @ absurd bytes_emptyAt))))
		(theorem F pub fg_stkNil ((K class)) #"fg_stk bytes_empty K -> K = bytes_empty"
			'(mEqTrd (opsSym @ Lsyl ws_takeAll @ mpbid (La1i (seq_lenCong ws_lenEmpty)) fg_stkSeq)
				(La1i ws_takeZero)))
		(theorem F pub fg_stkCons ((T X A K class))
			#"fg_vt T X -> fg_stk A K -> fg_stk (seq_cons T A) (seq_cons X K)"
			'(exp @ !! opsUse t (Lsyl fgt_tySet (Lsyl fgt_vtIn anl)) @ !! opsUse x (Lsyl fg_vtSet anll) @
				!! opsUse n (Lsyl anr anll) @ mpbid
				(sylc fgt_stkCong (Lsyl seq_consCongX anllr) (Lsyl seq_consCongX anlr)) @ Lsyl fgt_all2Stk
				@ sylc seq_all2Cons anr @ Lsyl (bi2i fgt_vrelAt) @ mpbid
				(sylc fgt_vtCong (Lsyl Teqcom anllr) (Lsyl Teqcom anlr)) (Lsyl anl an3l)))
		(theorem F pub fg_stkUncons ((T A K class))
			#"fg_stk (seq_cons T A) K -> ws_isSet T -> fg_isSeq A -> K = seq_cons (ws_at K mz) (ws_pop K) /\ fg_vt T (ws_at K mz) /\ fg_stk A (ws_pop K)"
			(mm1-proof
				(let* ((sa (fgt-sa 'an3l)) (sk (fgt-sk 'an3l)))
					(let*
						((keq
								`(Lmpd anr (Lmpd (Lsyl mZeroBridge anlr) (sylc seq_split (Lsyl seq_nat ,sa) ,sk))))
							(at0 `(Lmpd (Lsyl mZeroBridge anlr) (sylc ws_atVal ,sk anr))))
						(refine
							`(exp
								(exp (!! opsUse t anlr (!! opsUse e (La1i emptySet) (!! opsUse x (sylc seq_total ,(fgt-sk 'anll) (lit_belowRep (La1i pZeroNat) (Lsyl fgt_zeroLt (Lsyl seq_nat ,(fgt-sa 'anll))) (Lsyl mZeroBridge anr))) (iand (iand (mEqTrd ,keq (Lsyl seq_consCongX (opsSym ,at0))) (mpbid (sylc fgt_vtCong anllr (opsSym ,at0)) (Lmpd anr (sylc fgt_at (Lsyl anll an3l) (mpbird (sylc seq_consHead ,sa (Lsyl mZeroBridge anlr)) anllr))))) (Lmpd (seq_tailSeq (Lsyl seq_nat ,sa) ,sk) (sylc fgt_tail (mpbid (sylc fgt_stkCong (Lsyl seq_consCongX (opsSym anllr)) ,keq) (Lsyl anll an3l)) ,sa)))))))))))))
		(theorem F pub fg_stkApp ((A K B J class))
			#"fg_stk A K -> fg_stk B J -> fg_stk (ws_app A B) (ws_app K J)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ !! opsUse n anl @ !! opsUse m (Lsyl anr anl) @ mpbid
					(sylc fgt_stkCong
						(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId)
							(opsSym @ Lsyl ws_lenOf @ Lsyl anll anlr))
						(Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId)
							(opsSym @ Lsyl ws_lenOf @ Lsyl anlr anlr)))
					(Lsyl fgt_all2Stk @ sylc seq_all2Cat anlr anr))))
		(theorem F pub fg_stkSplit ((A B K class))
			#"ws_tys A -> ws_tys B -> fg_stk (ws_app A B) K -> fg_stk A (seq_take K (ws_len A)) /\ fg_stk B (seq_drop K (ws_len A)) /\ K = ws_app (seq_take K (ws_len A)) (seq_drop K (ws_len A))"
			(mm1-proof
				(let*
					((sa '(Lsyl fg_tysSeq anll)) (sb '(Lsyl fg_tysSeq anlr))
						(sk
							'(mpbid
								(Lsyl seq_lenCong (Lsyl ws_lenOf (sylc ws_appSeq (Lsyl fg_tysSeq anll) (Lsyl fg_tysSeq anlr))))
								(Lsyl anr (Lsyl fgt_seqs anr)))))
					(let*
						((pre
								(lambda (l) `(Lmpd (La1i mEqId) (Lmpd (Lsyl seq_nat ,sb) (sylc ,l ,sk (Lsyl seq_nat ,sa)))))))
						(refine
							`(exp
								(exp (iand (iand (fgt_mk ,sa ,(pre 'seq_takeSeq) (!! iald i (!! iald a (!! iald b (Lmpd anr (sylc fgt_splitL anll anlr)))))) (fgt_mk ,sb ,(pre 'seq_dropSeq) (!! iald i (!! iald a (!! iald b (Lmpd anr (sylc fgt_splitR anll anlr))))))) (mEqTrd (opsSym ,(pre 'seq_takeDrop)) (Lmpd (La1i mEqId) (sylc ws_catEq (La1i mEqId) (opsSym (Lsyl ws_lenOf ,(pre 'seq_takeSeq))))))))))))))
		(theorem F pub fg_stkAt ((A K I T class)) #"fg_stk A K -> ws_nth A I T -> fg_vt T (ws_at K I)"
			(mm1-proof
				(let* ((stk '(Lsyl anl anl)) (ata '(Lsyl anlr anr)))
					(refine
						`(exp
							(Lmpd anr
								(!! opsElim i (!! opsElim b (exp (!! opsUse c (sylc seq_total (Lsyl anr (Lsyl fgt_seqs ,stk)) (Lsyl anl (sylc seq_bound (Lsyl anl (Lsyl fgt_seqs ,stk)) ,ata))) (mpbid (sylc fgt_vtCong (anwl (Lsyl anr anr)) (opsSym (Lmpd (anwl (Lsyl anll anr)) (sylc ws_atVal (anwl (Lsyl anr (Lsyl fgt_seqs ,stk))) anr)))) (Lmpd anr (sylc fgt_at (anwl ,stk) (anwl ,ata))))))))))))))
		(theorem F pub fg_stkWrite ((A K I T X class))
			#"fg_stk A K -> ws_nth A I T -> fg_vt T X -> fg_stk A (seq_write K I (bytes_one X) (ms mz))"
			(mm1-proof
				(let*
					((g1 '(Lsyl anl anl)) (p '(Lsyl anr anl))
						(nk
							`(Lsyl indNatCv
								(Lsyl anl (Lsyl anl (sylc seq_bound ,(fgt-wsa 'anl) ,(fgt-wat 'anl)))))))
					(let*
						((vtcx
								`(mpbid (sylc fgt_vtCong (opsSym (Lsyl anr ,p)) (opsSym (Lsyl anr ,g1))) (Lsyl anr (Lsyl anl ,g1))))
							(sw
								`(Lmpd (mEqTrd (Taddeqd (Dadd12 ,nk) (La1i mEqId)) (Lsyl anr anr)) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (Lmpd ,nk (sylc seq_writeSeq (Lsyl anr (Lsyl fgt_seqs ,(fgt-wstk 'anl))) (La1i (seq_oneSeq seq_univAt))))))))
						(refine
							`(exp
								(exp (!! opsUse x (Lsyl fg_vtSet anr) (Lmpd (Lsyl anlr anl) (!! opsElim k (!! opsElim c (exp (!! opsUse d (Lsyl anr (Lsyl anl (sylc seq_bound ,(fgt-wsa 'Lid) ,(fgt-wat 'Lid)))) (mpbid (sylc fgt_stkCong (La1i mEqId) (Lmpd (Lsyl seq_oneCong (Lsyl anr ,g1)) (sylc ws_writeEq (La1i mEqId) (Lsyl anll ,p)))) (fgt_mk ,(fgt-wsa 'anl) ,sw (!! iald i (!! iald a (!! iald b (Lmpd ,vtcx (sylc fgt_writePt ,(fgt-wstk 'anl) ,(fgt-wat 'anl)))))))))))))))))))))
		(theorem F pub fg_stkRep ((A class)) #"ws_tys A -> fg_stk A (seq_rep mz (ws_len A))"
			'(!! opsUse e (La1i emptySet) @ mpbid
				(sylc fgt_stkCong (La1i mEqId) (Lsyl fgt_repEq @ Lsyl mZeroBridge anr))
				(fgt_mk (Lsyl fg_tysSeq anl)
					(sylc seq_repSeq (Lsyl seq_nat @ Lsyl fg_tysSeq anl) (La1i seq_univAt))
					(!! iald i @ !! iald a @ !! iald b @ sylc fgt_repPt anl anr))))
		(theorem F fgt_rev1T ((T K class))
			#"T = mz \/ T = ms mz -> fg_stk (seq_cons T bytes_empty) K -> ws_rev K = K"
			(let*
				((u
						'(Lmpd (La1i (fgt_isSeqI (! seq_emptySeq seq_univ)))
							(Lmpd (Lsyl fgt_tySet (Lsyl fgt_tyIn anl)) (Lsyl fg_stkUncons anr)))))
				(let*
					((keq
							`(mEqTrd (Lsyl anl (Lsyl anl ,u))
								(Lsyl seq_consCong (Lsyl fg_stkNil (Lsyl anr ,u))))))
					`(exp
						(mEqTrd (Lsyl ws_revEq ,keq)
							(mEqTrd (Lsyl ws_revOne (Lsyl fg_vtSet (Lsyl anr (Lsyl anl ,u)))) (opsSym ,keq)))))))
		(theorem F pub fg_stkRev1 ((A K class)) #"ws_sig A -> fg_stk A K -> ws_rev K = K"
			(let* ((st '(mpbid (sylc fgt_stkCong anl (La1i mEqId)) anr)))
				`(eori
					(eori
						(exp
							(mEqTrd (Lsyl ws_revEq (Lsyl fg_stkNil ,st))
								(mEqTrd (La1i fgt_revEmpty) (opsSym (Lsyl fg_stkNil ,st)))))
						(exp (sylc fgt_rev1T (La1i (orl mEqId)) ,st)))
					(exp (sylc fgt_rev1T (La1i (orr mEqId)) ,st)))))
		(theorem F pub fg_atWriteSame ((K I X class))
			#"ws_isSet X -> pNat I -> ws_at (seq_write K I (bytes_one X) (ms mz)) I = X"
			'ws_atWrite)
		(theorem F fgt_winOne ((I J class) (i set)) #"pNat I -> ~ J = I -> i = J -> ~ seq_win I (ms mz) i"
			'(exp @ exp @ mtd anlr @ !! opsElim j @ exp @ mEqTrd (opsSym (Lsyl anr anl)) @ mEqTrd
				(opsSym anrr) @ mEqTrd (Taddeq2d (Lsyl lit_zeroIndex anrl)) (Lsyl pAdd0 (Lsyl anll anl))))
		(theorem F fgt_atPw
			((G wff) (S T J class) (bound i b set) (h #"G -> i = J -> (bytes_at S i b <-> bytes_at T i b)"))
			#"G -> ws_at S J = ws_at T J"
			(mm1-proof
				(let* ((sp '(Lmpd anrl (Lsyl h anl))))
					(refine
						`(!! iald x
							(bitrd (La1i (!! ws_atAt i b))
								(bitr4d (!! exeqd i (!! exeqd b (aneq1d (ibid (exp (iand anrl (mpbid ,sp anrr))) (exp (iand anrl (mpbird ,sp anrr))))))) (La1i (!! ws_atAt i b)))))))))
		(theorem F pub fg_atWriteOther ((K I J X class))
			#"pNat I -> pNat J -> ~ J = I -> ws_at (seq_write K I (bytes_one X) (ms mz)) J = ws_at K J"
			'(exp @ exp @ !! fgt_atPw aux2 aux1 @ exp @ Lsyl seq_writeOut @ Lmpd anr @ Lmpd anlr @ Lsyl fgt_winOne an3l))
		(theorem F fgt_oneSeq ((X class)) #"ws_isSet X -> seq_of (bytes_one X) (ms mz) seq_univ"
			'(!! eex x @ mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong Lid)) (La1i (seq_oneSeq seq_univAt))))
		# Corrected `fg_lenWrite` (needs `pNat I`: `paLT I mz` holds for a proper class `I`)
		(theorem F fgt_lenWrite ((A K I X class))
			#"fg_stk A K -> pNat I -> paLT I (ws_len K) -> ws_isSet X -> ws_len (seq_write K I (bytes_one X) (ms mz)) = ws_len K"
			(mm1-proof
				(let* ((pi '(Lsyl anllr anl)) (stk '(Lsyl an3l anl)))
					(refine
						`(exp
							(exp
								(exp (Lmpd anlr (!! opsElim d (exp (Lsyl ws_lenOf (Lmpd (mEqTrd (Taddeqd (Dadd12 ,pi) (La1i mEqId)) (Lsyl anr anr)) (Lmpd (Lsyl indNatCv (Lsyl anl anr)) (Lmpd ,pi (sylc seq_writeSeq (mpbird (Lsyl seq_lenCong (Lsyl fg_stkLen ,stk)) (Lsyl fg_stkSeq ,stk)) (Lsyl fgt_oneSeq (Lsyl anr anl)))))))))))))))))
		# Peaks: orders on naturals
		(theorem F fgt_ltI ((A B D class)) #"pNat D -> pAdd (ms A) D = B -> paLT A B"
			'(exp @ !! opsUseNat d anl @ Lsyl (!! iex d) @ iand anrl
				(mEqTrd (Taddeq2d anrr) (Lsyl anr anl))))
		(theorem F fgt_finish ((P E X class)) #"P = E -> pNat E -> ws_le X E -> pNat P /\ ws_le X P"
			'(exp @ exp @ iand (mpbird (Lsyl bNatCong anll) anlr)
				(mpbird (Lsyl ordLtCongR (Lsyl Tsuceq anll)) anr)))
		(theorem F fgt_maxNat ((A B class)) #"pNat A -> pNat B -> pNat (ws_max A B)"
			'(exp @ casesd (exp @ mpbird (Lsyl bNatCong (Lsyl ws_ifT anr)) (Lsyl anr anl))
				(exp @ mpbird (Lsyl bNatCong (Lsyl ws_ifF anr)) (Lsyl anl anl))))
		(theorem F fgt_leMaxL ((A B class)) #"pNat A -> pNat B -> ws_le A (ws_max A B)"
			'(exp @ casesd
				(exp @ mpbird (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl ws_ifT anr)))
					(Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll))
				(exp @ mpbird (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl ws_ifF anr))) (Lsyl ordLtSuccSelf anll))))
		(theorem F fgt_leMaxR ((A B class)) #"pNat A -> pNat B -> ws_le B (ws_max A B)"
			'(exp @ casesd
				(exp @ mpbird (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl ws_ifT anr))) (Lsyl ordLtSuccSelf anlr))
				(exp @ mpbird (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl ws_ifF anr))) @ Lmpd
					(sylc word_compare anll anlr) @ eord
					(!! opsElim k @ exp @ sylc fgt_ltI (Lsyl indNatCv anrl)
						(mEqTrd (DaddS1 (Lsyl anlr anl) (Lsyl indNatCv anrl)) (Lsyl Tsuceq anrr)))
					(exp @ sylc absurd (Lsyl anr anl) anr))))
		(theorem F fgt_leAdd ((A H class)) #"pNat A -> pNat H -> ws_le A (pAdd A H)"
			'(exp @ sylc fgt_ltI anr (DaddS1 anl anr)))
		(theorem F fgt_leTr ((A B C class)) #"pNat A -> pNat B -> ws_le A B -> ws_le B C -> ws_le A C"
			'(exp @ exp @ exp @ Lmpd (sylc ordSuccBound an3l anlr) @ eord
				(exp @ mpbird (Lsyl word_ltCongL (mpbid (sylc pPeano2 (Lsyl an3l anl) (Lsyl anllr anl)) anr))
					(Lsyl anr anl))
				(exp @ Lmpd (Lsyl anr anl) @ Lmpd (mpbid (sylc ordSucc (Lsyl an3l anl) (Lsyl anllr anl)) anr)
					@ Lsyl ordTrans (Lsyl an3l anl))))
		# Peaks of certificate rows, by strong induction on the row index
		(theorem F fgt_hallSpec ((T I class) (p q set) (bound j s set))
			#"A. j A. s (word_below I j -> bytes_at T j s -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst s)))))) -> word_below I p -> bytes_at T p q -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst q)))))"
			'(Lsyl
				(! get s q _ _
					(bi1d @ imeq2d @ imeqd edgeR @ Lsyl bNatCong @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl
						ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_fstEq (bi2i mSetEq)))
				(! get j p _ _ (bi1d @ !! aleqd s @ imeqd seq_belowCong @ imeq1d edgeL))))
		(theorem F fgt_hallRen ((T I class) (bound j s p q set))
			#"A. j A. s (word_below I j -> bytes_at T j s -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst s)))))) -> A. p A. q (word_below I p -> bytes_at T p q -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst q))))))"
			'(!! iald p @ !! iald q fgt_hallSpec))
		(theorem F fgt_beforeNat ((T I G C A Z Q N W class) (bound j s set))
			#"seq_of T N W -> A. j A. s (word_below I j -> bytes_at T j s -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst s)))))) -> ws_before T I (ws_jdg G C A Z Q) -> pNat Q"
			(mm1-proof
				(let* ((at '(Lsyl anlr anr)))
					(refine
						`(exp
							(exp
								(Lmpd anr (!! opsElim p (!! opsElim q (exp (mpbid (Lsyl bNatCong (mEqTrd (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl anr anr))))) (La1i ws_snd4))) (Lmpd ,at (Lmpd (iand (Lsyl anl (Lsyl anl (sylc seq_bound (Lsyl anll anl) ,at))) (Lsyl anll anr)) (Lsyl fgt_hallSpec (Lsyl anlr anl)))))))))))))))
		(define fgt-seq '(Lsyl anll anl))
		(define fgt-hall '(Lsyl anlr anl))
		(define fgt-na '(Lsyl seq_nat (Lsyl fgt_tysT (Lsyl an3l (Lsyl anr anl)))))
		(define (fgt-bef p) `(Lmpd ,p (Lmpd ,fgt-hall (Lsyl fgt_beforeNat ,fgt-seq))))
		(define (fgt-fin peq en le) `(Lmpd ,le (Lmpd ,en (Lsyl fgt_finish ,peq))))
		(define fgt-pk0 (fgt-fin '(Lsyl anr anr) fgt-na `(Lsyl ordLtSuccSelf ,fgt-na)))
		(define fgt-pk4
			(let* ((qn (fgt-bef '(Lsyl anlr anr))))
				(fgt-fin '(Lsyl anr anr) `(sylc fgt_maxNat ,fgt-na ,qn) `(sylc fgt_leMaxL ,fgt-na ,qn))))
		(define fgt-pk5
			(let* ((hn (fgt-bef '(Lsyl anr (Lsyl anll anr)))) (qn (fgt-bef '(Lsyl anlr anr))))
				(let* ((s `(sylc pAddNat ,fgt-na ,hn)))
					(fgt-fin '(Lsyl anr anr) `(sylc fgt_maxNat ,s ,qn)
						`(Lmpd (sylc fgt_leMaxL ,s ,qn)
							(Lmpd (sylc fgt_leAdd ,fgt-na ,hn) (Lmpd ,s (Lsyl fgt_leTr ,fgt-na))))))))
		(theorem F fgt_rulePeak ((F L R T I G C A Z P O V Bc K U Q H Fl N W class) (bound j s set))
			#"seq_of T N W -> A. j A. s (word_below I j -> bytes_at T j s -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst s)))))) -> ws_rule F L R T I G C A Z P O V Bc K U Q H Fl -> pNat P /\ ws_le (ws_len A) P"
			`(exp @ exp @ Lmpd (Lsyl anr anr) @ eord
				(eord (eord (eord (eord (exp ,fgt-pk0) (exp ,fgt-pk0)) (exp ,fgt-pk0)) (exp ,fgt-pk4))
					(exp ,fgt-pk5)) (exp ,fgt-pk5)))
		(theorem F fgt_certRow ((F L R class) (bound t i r set))
			#"ws_cert F L R t -> bytes_at t i r -> ws_rowOk F L R t i r"
			(with-dummies (aux1) '(Lsyl eal (Lsyl eal anr))))
		(theorem F fgt_natFin ((n set)) #"pNat n -> finiteNat n"
			'(!! eex aux1 @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F fgt_peakStep ((F L R class) (bound t a b j s p q set))
			#"ws_cert F L R t -> finiteNat a -> zSucc a b -> A. p A. q (word_below a p -> bytes_at t p q -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst q)))))) -> A. j A. s (word_below b j -> bytes_at t j s -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst s))))))"
			(mm1-proof
				(let*
					((cert '(Lsyl an3l anll)) (hall '(Lsyl anr anll)) (at 'anr)
						(na '(Lsyl indNatCv (Lsyl anllr anll))) (succ '(Lsyl anlr anll)))
					(with-dummies (aux1 aux2)
						`(exp
							(exp
								(exp (!! iald j (!! iald s (exp (exp (Lmpd (Lmpd (mpbid (aneq2d (Lsyl ordLtCongR (Lsyl mSuccBridge ,succ))) anlr) (Lmpd ,na (La1i ws_belowSucc))) (eord (exp (!! opsUse n (Lsyl anl (Lsyl ,cert anl)) (Lsyl anl (Lmpd (mpbid (Lsyl ws_rowOkCongI (Lsyl anr anl)) (sylc fgt_certRow (Lsyl ,cert anll) (Lsyl ,at anll))) (Lmpd (Lsyl ,hall anll) (Lsyl fgt_rulePeak anr)))))) (exp (Lmpd (Lsyl ,at anl) (Lmpd anr (Lsyl fgt_hallSpec (Lsyl ,hall anl))))))))))))))))))
		(theorem F fgt_phiAt ((t m set) (bound x p q set))
			#"m ec. {x | finiteNat x /\ A. p A. q (word_below x p -> bytes_at t p q -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst q))))))} <-> finiteNat m /\ A. p A. q (word_below m p -> bytes_at t p q -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst q))))))"
			'(mBeta @ aneqd bFin (!! aleqd p @ !! aleqd q @ imeq1d @ aneq2d @ Lsyl ordLtCongR (bi2i mSetEq))))
		(theorem F fgt_certPeak ((F L R class) (bound t i r set))
			#"ws_cert F L R t -> bytes_at t i r -> pNat (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst r)))))"
			(mm1-proof
				(let* ((pa '(Lsyl (bi1i fgt_phiAt) anlr)) (at 'anlr))
					(let*
						((base
								'(!! iald z (exp (Lsyl (bi2i fgt_phiAt) (iand (Lsyl finiteZero anr) (!! iald p (!! iald q (exp (Lsyl (absurd bytes_noZeroIndex) (iand (Lsyl anl anr) (mpbid (Lsyl ordLtCongR (Lsyl mZeroBridge anlr)) (Lsyl anr anr))))))))))))
							(step
								`(!! iald a (!! iald b (exp (exp (Lsyl (bi2i fgt_phiAt) (iand (sylc finiteStep (Lsyl anl ,pa) anr) (Lsyl fgt_hallRen (Lmpd (Lsyl anr ,pa) (Lmpd anr (Lmpd (Lsyl anl ,pa) (Lsyl fgt_peakStep (Lsyl anll anll))))))))))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5)
							`(exp
								(!! opsUse n (Lsyl anl anl) (Lmpd ,at (Lmpd (Lsyl anl (sylc seq_bound anr ,at)) (Lmpd (Lsyl anr (Lsyl (bi1i fgt_phiAt) (Lmpd (Lsyl fgt_natFin (Lsyl seq_nat anr)) (Lsyl finiteInduction (iand ,base ,step))))) (La1i fgt_hallSpec)))))))))))
		(theorem F fgt_lenNat ((S class)) #"pNat (ws_len S)"
			'(ax_mp tru @ casesd (La1i @ !! eex n @ mpbird (Lsyl bNatCong ws_lenOf) seq_nat)
				(La1i @ mpbird
					(Lsyl bNatCong @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
						(exp @ sylc absurd anl (Lsyl (!! eximi n anl) (Lsyl (bi1i ws_lenAt) anr)))
						(exp @ Lsyl (absurd mNoBits) anr)) (La1i pZeroNat))))
		# Certificate rows
		(define (fgt-cat xs ys) (if (mm1-null? xs) ys (cons (car xs) (fgt-cat (cdr xs) ys))))
		(define (fgt-fstName k)
			(if (= k 0) 'ws_fstPr (string->symbol (string-append "ws_fst" (mm1-string k)))))
		(define (fgt-sndn k) (if (= k 0) 'Lid (list 'Lsyl 'ws_sndEq (fgt-sndn (- k 1)))))
		(define (fgt-field k)
			(if (= k 4) (list 'mEqTrd (fgt-sndn 4) '(La1i ws_snd4))
				(list 'mEqTrd (list 'Lsyl 'ws_fstEq (fgt-sndn k)) (list 'La1i (fgt-fstName k)))))
		(define fgt-conj
			(foldl (fgt-cat (map fgt-field '(1 2 3 4)) (map (lambda (k) '(La1i mEqId)) '(1 2 3 4 5 6 7 8)))
				(fgt-field 0) (lambda (acc x) (list 'iand acc x))))
		(define (fgt-der body) `(!! eex dt (imp (Lcom12 (!! eex di (!! eex dr (Lcom12 (exp ,body))))))))
		(define fgt-rule '(Lmpd anrr (Lmpd anrl (Lsyl fgt_rowRule anll))))
		(define (fgt-bder b) `(Lmpd ,b (Lmpd anlr (Lsyl fgt_beforeDer anll))))
		(define fgt-dna `(Lsyl seq_nat (Lsyl fgt_tysT (Lsyl an3l ,fgt-rule))))
		(theorem F fgt_rowRule ((F L R G C A Z P class) (bound t i r set))
			#"ws_cert F L R t -> bytes_at t i r -> ws_fst r = ws_jdg G C A Z P -> ws_rule F L R t i G C A Z P (ws_fst (ws_snd r)) (ws_fst (ws_snd (ws_snd r))) (ws_fst (ws_snd (ws_snd (ws_snd r)))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd r))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd r)))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd r))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd r)))))))) (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd r))))))))"
			`(exp @ exp @ mpbid (Lsyl ws_ruleEq (Lsyl ,fgt-conj anr)) (sylc fgt_certRow anll anlr)))
		(theorem F fgt_beforeDer ((F L R D I J class) (bound t set))
			#"ws_cert F L R t -> fg_capped D t -> ws_before t I J -> fg_der F L R D J"
			'(exp @ exp @ Lsyl (!! iex t) @ iand (iand anll anlr)
				(Lsyl (!! eximi j @ !! eximi r @ iand anlr anr) anr)))
		# Derived judgments
		(theorem F pub fg_derDepth ((F L R D G C A Z P class))
			#"fg_der F L R D (ws_jdg G C A Z P) -> ws_le (ws_len G) (ms D)"
			(fgt-der
				'(mpbid (Lsyl word_ltCongL (Lsyl ws_lenEq (mEqTrd (Lsyl ws_fstEq anrr) (La1i ws_fstPr))))
					(Lmpd anrl (Lsyl eal (Lsyl eal anlr))))))
		(theorem F pub fg_derPeak ((F L R D G C A Z P class))
			#"fg_der F L R D (ws_jdg G C A Z P) -> ws_tys A /\ ws_tys Z /\ pNat P /\ ws_le (ws_len A) P"
			(mm1-proof
				(let*
					((pl
							`(Lmpd (Lsyl ,fgt-rule anl)
								(Lmpd (!! iald p (!! iald q (a1d (Lsyl fgt_certPeak (Lsyl anll anl))))) (Lsyl fgt_rulePeak anr)))))
					(with-dummies (aux1 aux2)
						(fgt-der
							`(!! opsUse n (Lsyl anl anll)
								(iand (iand (iand (Lsyl an3l (Lsyl ,fgt-rule anl)) (Lsyl anllr (Lsyl ,fgt-rule anl))) (Lsyl anl ,pl)) (Lsyl anr ,pl))))))))
		(theorem F fgt_derNat ((F L R D G C A Z P class)) #"fg_der F L R D (ws_jdg G C A Z P) -> pNat P"
			'(Lsyl anlr fg_derPeak))
		(theorem F pub fg_ctDer ((F L R D G C A Z P class))
			#"fg_der F L R D (ws_jdg G C A Z P) -> fg_ct F L R D G C A Z P"
			(with-dummies (aux1 aux2 aux3 aux4) '(Lsyl orl orl)))
		(theorem F pub fg_ctBrCode ((F L R D G Dd X Fl K Z class))
			#"ws_isSet X -> ws_nth G Dd Fl -> ws_tys K -> fg_ct F L R D G (fe_brCode Dd X) (ws_app Fl K) Z (ws_len (ws_app Fl K))"
			(mm1-proof
				(let* ((deq '(Lsyl anr an3l)) (xeq 'anllr) (feq 'anlr) (keq 'anr) (c0 'an4l))
					(refine
						`(exp
							(exp
								(!! opsUse d (Lsyl anl (Lsyl fgt_nthSet anlr)) (!! opsUse x (Lsyl anll anl) (!! opsUse f (Lsyl anr (Lsyl fgt_nthSet (Lsyl anlr anll))) (!! opsUse k (Lsyl fg_tysSet (Lsyl anr an3l)) (Lsyl orl (Lsyl orr (iand (Lsyl (!! iex d) (Lsyl (!! iex x) (Lsyl (!! iex f) (Lsyl (!! iex k) (iand (iand (iand (sylc ws_prEq (sylc ws_prEq (La1i mEqId) (Lsyl Teqcom ,deq)) (Lsyl Teqcom ,xeq)) (mpbird (Lmpd ,feq (Lmpd ,deq (Lmpd (La1i mEqId) (La1i fgt_nthCong)))) (Lsyl anlr ,c0))) (sylc ws_appEq (Lsyl Teqcom ,feq) (Lsyl Teqcom ,keq))) (mpbird (Lsyl fgt_tysCong ,keq) (Lsyl anr ,c0))))))) (La1i mEqId))))))))))))))
		(theorem F pub fg_ctRetCode ((F L R D G K Z class))
			#"ws_tys R -> ws_tys K -> fg_ct F L R D G fe_cRet (ws_app R K) Z (ws_len (ws_app R K))"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ !! opsUse k (Lsyl fg_tysSet anr) @ Lsyl orr @ iand
					(iand (La1i mEqId)
						(Lsyl (!! iex k) @ iand (sylc ws_appEq (La1i mEqId) (Lsyl Teqcom anr))
							(mpbird (Lsyl fgt_tysCong anr) (Lsyl anr anl)))) (La1i mEqId))))
		# Corrected `fg_ctPeak`: a `br` / `return` left behind types its operands only through its label or result types
		(theorem F fgt_ctPeak ((F L R D G C A Z P class))
			#"fg_ct F L R D G C A Z P -> pNat P /\ ws_le (ws_len A) P"
			(mm1-proof
				(let*
					((tl
							'(Lmpd (La1i (ordLtSuccSelf fgt_lenNat))
								(Lmpd (La1i fgt_lenNat) (Lsyl fgt_finish anr)))))
					(with-dummies (aux1 aux2 aux3 aux4) `(eori (eori (Lsyl (iand anlr anr) fg_derPeak) ,tl) ,tl)))))
		(theorem F fgt_ruleEnd ((F L R T I G A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R T I G mz A Z P O V Bc K U Q H Fl -> A = Z /\ P = ws_len A"
			(let* ((no (lambda (c) (list 'Lsyl '(absurd ws_prNe) (list 'Lsyl 'Teqcom c)))))
				`(Lsyl
					(eori
						(eori (eori (eori (eori (iand anlr anr) ,(no 'an5l)) ,(no 'an5l)) ,(no 'an3l))
							,(no 'an5l)) ,(no 'an5l)) anr)))
		(theorem F pub fg_ctEnd ((F L R D G A Z P class)) #"fg_ct F L R D G mz A Z P -> A = Z /\ P = ws_len A"
			`(eori
				(eori ,(fgt-der `(Lsyl fgt_ruleEnd ,fgt-rule))
					(Lsyl
						(!! eex d @ !! eex x @ !! eex f @ !! eex k @ Lsyl (absurd ws_prNe)
							(Lsyl Teqcom an3l)) anl)) (Lsyl (absurd ws_prNe) (Lsyl Teqcom anll))))
		# Naturals below a natural
		(theorem F fgt_hcAt ((t set) (bound n i set))
			#"t ec. {n | finiteNat n /\ A. i (i es. n -> finiteNat i)} <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			'(mBeta @ aneqd bFin (!! aleqd i @ imeq1d elemEq2)))
		(theorem F fgt_alphaEs ((b set) (bound i j set))
			#"A. j (j es. b -> finiteNat j) -> A. i (i es. b -> finiteNat i)"
			'(!! iald i @ ! get j i _ _ (bi1d @ imeqd elemEq bFin)))
		(theorem F fgt_hcInd ((bound n i set)) #"zIndC {n | finiteNat n /\ A. i (i es. n -> finiteNat i)}"
			'(iani
				(!! ax_gen c @ Lsyl (bi2i fgt_hcAt) @ iand finiteZero (!! iald i @ Lsyl absurd (!! eal i)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i fgt_hcAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i fgt_hcAt) anl)) anr)
					(Lsyl fgt_alphaEs @ !! iald j @ exp @ Lmpd
						(mpbid (Lsyl (!! eal j) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (! get i j _ _ (bi1d @ imeqd elemEq bFin)) (Lsyl anr (Lsyl (bi1i fgt_hcAt) (Lsyl anl anll)))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i fgt_hcAt) (Lsyl anl anll))))))))
		(theorem F fgt_finEl ((i set) (bound n set)) #"finiteNat n -> i es. n -> finiteNat i"
			'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin)
				(Lsyl anr (Lsyl (bi1i (!! fgt_hcAt aux1)) (finiteInduction fgt_hcInd)))))
		(theorem F fgt_leAt ((a t set) (bound d c set))
			#"t ec. {d | A. c (zPlus a d c -> a es. c \/ a =s c)} <-> A. c (zPlus a t c -> a es. c \/ a =s c)"
			'(mBeta @ !! aleqd c @ imeq1d foldL))
		(theorem F fgt_alphaLe ((a t set) (bound c e set))
			#"A. e (zPlus a t e -> a es. e \/ a =s e) -> A. c (zPlus a t c -> a es. c \/ a =s c)"
			'(!! iald c @ ! get e c _ _ (bi1d @ imeqd foldR @ oreqd elemEq2 eqeq2)))
		(theorem F fgt_leInd ((a set) (bound d c set)) #"zIndC {d | A. c (zPlus a d c -> a es. c \/ a =s c)}"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i fgt_leAt) @ !! iald c @ exp @ Lsyl orr @ Lsyl eqcom @ mpbid
					(Lsyl plusZero anl) anr)
				(!! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi2i fgt_leAt) @ Lsyl fgt_alphaLe @ !! iald e @
					exp @ !! opsUse w (mpbid (Lsyl plusSucc anlr) anr) @ Lsyl orl @ mpbird
					(Lsyl succMember (Lsyl anr anr)) @ Lmpd (Lsyl anl anr) @ Lsyl
					(! get c w _ _ (bi1d @ imeqd foldR @ oreqd elemEq2 eqeq2)) @ Lsyl (bi1i fgt_leAt)
					(Lsyl anll anl))))
		(theorem F fgt_plusLe ((bound a b c set)) #"finiteNat b -> zPlus a b c -> a es. c \/ a =s c"
			'(Lsyl (!! eal c) (Lsyl (bi1i (!! fgt_leAt aux1)) (finiteInduction fgt_leInd))))
		(theorem F fgt_plusFin ((bound a b c set)) #"finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(exp @ exp @ Lmpd (sylc fgt_plusLe anll anlr) @ eord (exp @ sylc fgt_finEl (Lsyl anr anl) anr)
				(exp @ mpbird (Lsyl bFin anr) (Lsyl anr anl))))
		(theorem F fgt_msBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A"
			'(!! mBeta y @ oreqd ws_elCong bEqSet1))
		(theorem F fgt_msSet ((A class) (a set)) #"a = ms A -> ws_isSet A"
			'(Lsyl contra @ exp @ sylc fgt_setEq
				(mEqTrd anl @ !! iald x @ ibid
					(exp @ Lmpd (Lsyl (bi1i fgt_msBit) anr) @ eord idd
						(exp @ sylc absurd (Lsyl anr anll) (sylc fgt_setEq anr (La1i ws_setSet))))
					(La1i @ Lsyl (bi2i fgt_msBit) orl)) (La1i ws_setSet)))
		(theorem F fgt_msNat ((A class) (bound a set)) #"a = ms A -> finiteNat a -> pNat A"
			'(exp @ Lmpd (Lsyl fgt_msSet anl) @ !! eximd k @ exp @ iand
				(sylc fgt_finEl anlr @ Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anll)
					(Lsyl (bi2i fgt_msBit) (Lsyl orr anr))) anr))
		(theorem F fgt_leNat ((A B class)) #"ws_le A B -> pNat B -> pNat A"
			'(exp @ !! opsUseNat n anr @ !! opsUse d (Lsyl anl anl) @ Lmpd
				(Lsyl (bi1i opsBit) @ mpbird (Lsyl bCEval anrr)
					(Lsyl (bi2i fgt_msBit) (Lsyl orr (Lsyl anr anlr)))) @ !! opsElim a @ !! opsElim b @ !!
				opsElim c @ exp @ sylc fgt_msNat (Lsyl anll (Lsyl anl anr)) @ Lmpd
				(!! opsUseNat m (Lsyl pSuccNat (Lsyl anr an3l)) @ mpbird
					(Lsyl bFin
						(sylc labelUnique
							(anwl @ mEqTrd (opsAddPick (Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl)) (Lsyl anr (Lsyl anl anr))) (Lsyl anrr anl))
							(Lsyl anr anr))) (Lsyl anl anr)) @ sylc fgt_plusFin
				(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl))
				(Lsyl anr (Lsyl anl anr))))
		(theorem F fgt_w32Pages ((P class)) #"pNat P -> ws_le P u10000 -> ws_w32 P"
			'(exp @ iand anl @ Lmpd (La1i (ordSuccBound tu10000 ws_pageLt32)) @ eord
				(exp @ mpbid (Lsyl word_paLtRight anr) anlr) (exp @ Lmpd anr @ Lmpd anlr @ Lsyl ordTrans anll)))
		# Functions of a valid module
		(theorem F fgt_typedPeak ((F Ps Rs Vs Body P class)) #"ws_typed F Ps Rs Vs Body P -> pNat P"
			'(Lsyl
				(!! eex d @ imp @ Lcom12 @ !! eex i @ !! eex r @ Lcom12 @ exp @ mpbid
					(Lsyl bNatCong
						(mEqTrd (Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq anrr)
							(La1i ws_snd4))) (sylc fgt_certPeak anl anrl)) anr))
		(theorem F pub fg_validFn ((M F class))
			#"ws_valid M -> fg_fnOf M F -> ~ F = mz /\ ws_sig (ws_params F) /\ ws_sig (ws_results F) /\ ws_tys (ws_locals F) /\ pNat (ws_peak F)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(Lcom12 @ !! eex i @ !! eex f @ Lcom12 @ exp @ Lsyl
					(iand (iand (iand (iand anl (Lsyl an3l anr)) (Lsyl anllr anr)) (Lsyl anlr anr))
						(Lsyl fgt_typedPeak anr)) @ mpbid (Lsyl ws_funcOkEq (iand (La1i mEqId) anrr))
					(Lmpd anrl @ Lsyl eal @ Lsyl eal (Lsyl anr anl)))))
		(theorem F pub fg_validF0 ((M class)) #"ws_valid M -> fg_fnOf M (fe_fn M mz)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(!! opsUse n anlr @ !! opsUseZero e @ !! opsUse b
					(sylc seq_total (Lsyl anr anl) @ lit_belowRep (La1i pZeroNat)
						(sylc ordNonzero (Lsyl seq_nat (Lsyl anr anl)) @ mtd (Lsyl an4l (Lsyl anl anl)) @ exp
							@ mEqTrd
							(opsSym @ Lsyl ws_takeAll @ mpbid (Lsyl seq_lenCong anr) (Lsyl anr (Lsyl anl anl)))
							(La1i ws_takeZero)) (Lsyl mZeroBridge anr)) @ Lsyl (!! iex e) @ Lsyl (!! iex b) @
					iand anr
					(Lsyl Teqcom @ Lmpd (Lsyl mZeroBridge (Lsyl anr anl)) @ sylc ws_atVal (Lsyl anr anll) anr))))
		# Corrected `fg_nthFn` (needs `ws_valid M`: `ws_at` of a non-functional table is not its entry)
		(theorem F fgt_nthFn ((M I F class))
			#"ws_valid M -> ws_nth (ws_funcs M) I F -> fg_fnOf M F /\ fe_fn M I = F"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ iand (Lsyl (!! eximi i @ !! eximi b @ iand anlr anr) anr)
					(sylc fgt_nthAt (Lsyl anlr anl) anr))))
		(theorem F pub fg_validPages ((M class)) #"ws_valid M -> ws_w32 (ws_pages M)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(sylc fgt_w32Pages (sylc fgt_leNat (Lsyl anr an3l) (La1i tu10000)) (Lsyl anr an3l))))
		# Rules by instruction tag
		(define (fgt-ne k m) (if (< m k) (ws-ne k m) (list 'ax_mp (ws-ne m k) '(con3 Teqcom))))
		(define (fgt-inj k n) (if (= n 1) 'Lid (if (= k n) 'orr (list 'Lsyl 'orl (fgt-inj k (- n 1))))))
		(define (fgt-eoris ps) (foldl (cdr ps) (car ps) (lambda (acc x) (list 'eori acc x))))
		(define fgt-sdis
			'((0 an3l) (1 an3l) (2 an3l) (3 an3l) (4 an3l) (5 an3l) (6 an3l) (7 an3l) (8 an3l) (9 an3l)
				(10 an3l) (11 an3l) (15 an3l) (16 an3l) (18 an4l) (19 an4l) (20 an3l)))
		(define (fgt-simp-inv x)
			(fgt-eoris
				(map
					(lambda (d)
						(let ((%m8 d))
							(cond
								((and (mm1-pair? %m8) (mm1-pair? (cdr %m8)) (mm1-null? (cdr (cdr %m8)))) (let* ((k (car %m8)) (f (car (cdr %m8)))) (if (= k x) 'Lid (list 'Lsyl (list 'absurd (fgt-ne x k)) f))))
								(else (error "match: no arm matches" %m8))))) fgt-sdis)))
		(define (fgt-lhs n)
			(mm1-lazy
				(tac-bind (mm1-get-decl n)
					(lambda (%m10)
						(cond
							((and (mm1-pair? %m10) (mm1-equal? (car %m10) 'theorem) (mm1-pair? (cdr %m10)) (mm1-pair? (cdr (cdr %m10))) (mm1-pair? (cdr (cdr (cdr %m10)))) (mm1-pair? (cdr (cdr (cdr (cdr %m10))))) (mm1-pair? (car (cdr (cdr (cdr (cdr %m10)))))) (mm1-equal? (car (car (cdr (cdr (cdr (cdr %m10)))))) 'wi) (mm1-pair? (cdr (car (cdr (cdr (cdr (cdr %m10))))))) (mm1-pair? (cdr (cdr (car (cdr (cdr (cdr (cdr %m10)))))))) (mm1-null? (cdr (cdr (cdr (car (cdr (cdr (cdr (cdr %m10))))))))) (mm1-pair? (cdr (cdr (cdr (cdr (cdr %m10)))))) (mm1-pair? (cdr (cdr (cdr (cdr (cdr (cdr %m10))))))) (mm1-null? (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m10)))))))))
								(let* ((x (car (cdr (car (cdr (cdr (cdr (cdr %m10))))))))) (tac-return x)))
							(else (mm1-error "match: no arm matches" %m10)))))))
		(theorem F fgt_ceqO ((X Iv Rc O V Bc class))
			#"ws_cons (ws_inst X Iv) Rc = ws_cons (ws_inst O V) Bc -> O = X /\ V = Iv /\ Bc = Rc"
			'(iand
				(iand (Lsyl Teqcom (Lsyl anl (Lsyl ws_prInj (Lsyl anl ws_prInj))))
					(Lsyl Teqcom (Lsyl anr (Lsyl ws_prInj (Lsyl anl ws_prInj)))))
				(Lsyl Teqcom (Lsyl anr ws_prInj))))
		(theorem F fgt_neqTr ((O A B class)) #"~ A = B -> O = A -> ~ O = B"
			'(Lcom12 (con3d Teqtr3)))
		(theorem F fgt_simpleCong ((F L G O V K A U Fl O2 V2 class))
			#"O = O2 -> V = V2 -> (ws_simple F L G O V K A U Fl <-> ws_simple F L G O2 V2 K A U Fl)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16) (fgt-ccw '(ws_simple F L G O V K A U Fl) '(O V) '(O2 V2) 2))))
		(theorem F fgt_beforeCongJ ((T I J J2 class)) #"J = J2 -> (ws_before T I J <-> ws_before T I J2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_before T I J) 'J))))
		(theorem F fgt_jdgCongC ((G C A Z P C2 class)) #"C = C2 -> ws_jdg G C A Z P = ws_jdg G C2 A Z P"
			(mm1-proof (ws-cc '(ws_jdg G C A Z P) 'C)))
		(theorem F fgt_sigCong ((X X2 class)) #"X = X2 -> (ws_sig X <-> ws_sig X2)"
			(mm1-proof (ws-cw '(ws_sig X) 'X)))
		(theorem F fgt_befBlkCong ((T I G V H V2 class))
			#"V = V2 -> (ws_before T I (ws_jdg (seq_cons (ws_fst V) G) (ws_snd V) bytes_empty (ws_fst V) H) <-> ws_before T I (ws_jdg (seq_cons (ws_fst V2) G) (ws_snd V2) bytes_empty (ws_fst V2) H))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(ws-cw
						'(ws_before T I (ws_jdg (seq_cons (ws_fst V) G) (ws_snd V) bytes_empty (ws_fst V) H))
						'V))))
		(theorem F fgt_befLoopCong ((T I G V H V2 class))
			#"V = V2 -> (ws_before T I (ws_jdg (seq_cons bytes_empty G) (ws_snd V) bytes_empty (ws_fst V) H) <-> ws_before T I (ws_jdg (seq_cons bytes_empty G) (ws_snd V2) bytes_empty (ws_fst V2) H))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(ws-cw
						'(ws_before T I (ws_jdg (seq_cons bytes_empty G) (ws_snd V) bytes_empty (ws_fst V) H))
						'V))))
		(theorem F fgt_befAfterCong ((T I G Bc V A Z Q Bc2 V2 class))
			#"Bc = Bc2 -> V = V2 -> (ws_before T I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q) <-> ws_before T I (ws_jdg G Bc2 (ws_app (ws_fst V2) A) Z Q))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2)
					(fgt-ccw '(ws_before T I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q)) '(Bc V) '(Bc2 V2) 2))))
		(theorem F fgt_simpleNot ((F L G O V K A U Fl class))
			#"ws_simple F L G O V K A U Fl -> ~ O = ws_tRet /\ ~ O = ws_tBr /\ ~ O = ws_tBlock /\ ~ O = ws_tLoop"
			(fgt-eoris
				(map
					(lambda (d)
						(let ((%m18 d))
							(cond
								((and (mm1-pair? %m18) (mm1-pair? (cdr %m18)) (mm1-null? (cdr (cdr %m18)))) (let* ((k (car %m18)) (f (car (cdr %m18)))) (list 'Lsyl (list 'iand (list 'iand (list 'iand (list 'fgt_neqTr (fgt-ne k 17)) (list 'fgt_neqTr (fgt-ne k 14))) (list 'fgt_neqTr (fgt-ne k 12))) (list 'fgt_neqTr (fgt-ne k 13))) f)))
								(else (error "match: no arm matches" %m18))))) fgt-sdis)))
		(theorem F fgt_simpleTag ((F L G O V K A U Fl class))
			#"ws_simple F L G O V K A U Fl -> O = ws_tC32 \/ O = ws_tC64 \/ O = ws_tA32 \/ O = ws_tA64 \/ O = ws_tS32 \/ O = ws_tS64 \/ O = ws_tE32 \/ O = ws_tE64 \/ O = ws_tZ32 \/ O = ws_tZ64 \/ O = ws_tGet \/ O = ws_tSet \/ O = ws_tBlock \/ O = ws_tLoop \/ O = ws_tBr \/ O = ws_tBrIf \/ O = ws_tCall \/ O = ws_tRet \/ O = ws_tLoad \/ O = ws_tStore \/ O = ws_tSize"
			(fgt-eoris
				(map
					(lambda (d)
						(let ((%m19 d))
							(cond
								((and (mm1-pair? %m19) (mm1-pair? (cdr %m19)) (mm1-null? (cdr (cdr %m19)))) (let* ((k (car %m19)) (f (car (cdr %m19)))) (list 'Lsyl (fgt-inj (+ k 1) 21) f)))
								(else (error "match: no arm matches" %m19))))) fgt-sdis)))
		(define (fgt-ox c) `(Lsyl anl (Lsyl anl (Lsyl fgt_ceqO ,c))))
		(define (fgt-vi c) `(Lsyl anr (Lsyl anl (Lsyl fgt_ceqO ,c))))
		(define (fgt-br c) `(Lsyl anr (Lsyl fgt_ceqO ,c)))
		(define (fgt-bad h c o) `(exp (sylc absurd (La1i ,h) (sylc Teqtr3 ,(fgt-ox c) ,o))))
		(define fgt-c1 '(exp (Lsyl (absurd ws_prNe) (Lsyl anll anr))))
		(define (fgt-c2 h) (fgt-bad h '(Lsyl an5l anr) '(Lsyl anr (Lsyl an3l anr))))
		(define (fgt-c5 h) (fgt-bad h '(Lsyl an5l anr) '(Lsyl anr (Lsyl an4l anr))))
		(define (fgt-c4 acc)
			`(exp (sylc absurd (Lsyl ,acc (Lsyl fgt_simpleNot (Lsyl anllr anr))) ,(fgt-ox '(Lsyl an3l anr)))))
		(define (fgt-rcases c2 c3 c4 c5 c6)
			`(Lmpd anr (eord (eord (eord (eord (eord ,fgt-c1 ,c2) ,c3) ,c4) ,c5) ,c6)))
		(theorem F fgt_ruleSimp
			((F L R T I G X Iv Rc A Z P O V Bc K U Q H Fl class) (h1 #"~ X = ws_tRet") (h2 #"~ X = ws_tBr")
				(h3 #"~ X = ws_tBlock") (h4 #"~ X = ws_tLoop"))
			#"ws_rule F L R T I G (ws_cons (ws_inst X Iv) Rc) A Z P O V Bc K U Q H Fl -> ws_tys K /\ ws_simple F L G X Iv K A U Fl /\ ws_before T I (ws_jdg G Rc U Z Q) /\ P = ws_max (ws_len A) Q"
			(let* ((c '(Lsyl an3l anr)))
				(fgt-rcases (fgt-c2 'h1) (fgt-c2 'h2)
					`(exp
						(iand
							(iand
								(iand (Lsyl anlr anl) (mpbid (sylc fgt_simpleCong ,(fgt-ox c) ,(fgt-vi c)) (Lsyl anllr anr)))
								(mpbid (Lsyl fgt_beforeCongJ (Lsyl fgt_jdgCongC ,(fgt-br c))) (Lsyl anlr anr)))
							(Lsyl anr anr))) (fgt-c5 'h3) (fgt-c5 'h4))))
		(define (fgt-blk-case cong)
			(let* ((c '(Lsyl an5l anr)))
				`(exp
					(iand
						(iand
							(iand
								(mpbid (Lsyl fgt_sigCong (Lsyl ws_fstEq ,(fgt-vi c))) (Lsyl anr (Lsyl an3l anr)))
								(mpbid (Lsyl ,cong ,(fgt-vi c)) (Lsyl anr (Lsyl anll anr))))
							(mpbid (sylc fgt_befAfterCong ,(fgt-br c) ,(fgt-vi c)) (Lsyl anlr anr)))
						(Lsyl anr anr)))))
		(theorem F fgt_ruleBlock ((F L R T I G Iv Rc A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tBlock Iv) Rc) A Z P O V Bc K U Q H Fl -> ws_sig (ws_fst Iv) /\ ws_before T I (ws_jdg (seq_cons (ws_fst Iv) G) (ws_snd Iv) bytes_empty (ws_fst Iv) H) /\ ws_before T I (ws_jdg G Rc (ws_app (ws_fst Iv) A) Z Q) /\ P = ws_max (pAdd (ws_len A) H) Q"
			(fgt-rcases (fgt-c2 (fgt-ne 12 17)) (fgt-c2 (fgt-ne 12 14)) (fgt-c4 'anlr)
				(fgt-blk-case 'fgt_befBlkCong) (fgt-c5 (fgt-ne 12 13))))
		(theorem F fgt_ruleLoop ((F L R T I G Iv Rc A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tLoop Iv) Rc) A Z P O V Bc K U Q H Fl -> ws_sig (ws_fst Iv) /\ ws_before T I (ws_jdg (seq_cons bytes_empty G) (ws_snd Iv) bytes_empty (ws_fst Iv) H) /\ ws_before T I (ws_jdg G Rc (ws_app (ws_fst Iv) A) Z Q) /\ P = ws_max (pAdd (ws_len A) H) Q"
			(fgt-rcases (fgt-c2 (fgt-ne 13 17)) (fgt-c2 (fgt-ne 13 14)) (fgt-c4 'anr) (fgt-c5 (fgt-ne 13 12))
				(fgt-blk-case 'fgt_befLoopCong)))
		(theorem F fgt_ruleBr ((F L R T I G Iv Rc A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tBr Iv) Rc) A Z P O V Bc K U Q H Fl -> ws_tys K /\ ws_nth G Iv Fl /\ A = ws_app Fl K"
			(let* ((c '(Lsyl an5l anr)))
				(fgt-rcases (fgt-c2 (fgt-ne 14 17))
					`(exp
						(iand
							(iand (Lsyl anlr anl)
								(mpbid (Lmpd (La1i mEqId) (Lmpd ,(fgt-vi c) (Lmpd (La1i mEqId) (La1i fgt_nthCong)))) (Lsyl anr (Lsyl anll anr))))
							(Lsyl anlr anr))) (fgt-c4 'anllr) (fgt-c5 (fgt-ne 14 12)) (fgt-c5 (fgt-ne 14 13)))))
		(theorem F fgt_ruleRet ((F L R T I G Iv Rc A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tRet Iv) Rc) A Z P O V Bc K U Q H Fl -> ws_tys K /\ Iv = mz /\ Rc = mz /\ A = ws_app R K"
			(let* ((c '(Lsyl an5l anr)))
				(fgt-rcases
					`(exp
						(iand
							(iand
								(iand (Lsyl anlr anl) (mEqTrd (opsSym ,(fgt-vi c)) (Lsyl anr (Lsyl anll anr))))
								(mEqTrd (opsSym ,(fgt-br c)) (Lsyl anr (Lsyl an4l anr)))) (Lsyl anlr anr)))
					(fgt-c2 (fgt-ne 17 14)) (fgt-c4 'an3l) (fgt-c5 (fgt-ne 17 12)) (fgt-c5 (fgt-ne 17 13)))))
		(theorem F fgt_tagId ((O class))
			#"(O = ws_tC32 \/ O = ws_tC64 \/ O = ws_tA32 \/ O = ws_tA64 \/ O = ws_tS32 \/ O = ws_tS64 \/ O = ws_tE32 \/ O = ws_tE64 \/ O = ws_tZ32 \/ O = ws_tZ64 \/ O = ws_tGet \/ O = ws_tSet \/ O = ws_tBlock \/ O = ws_tLoop \/ O = ws_tBr \/ O = ws_tBrIf \/ O = ws_tCall \/ O = ws_tRet \/ O = ws_tLoad \/ O = ws_tStore \/ O = ws_tSize) -> (O = ws_tC32 \/ O = ws_tC64 \/ O = ws_tA32 \/ O = ws_tA64 \/ O = ws_tS32 \/ O = ws_tS64 \/ O = ws_tE32 \/ O = ws_tE64 \/ O = ws_tZ32 \/ O = ws_tZ64 \/ O = ws_tGet \/ O = ws_tSet \/ O = ws_tBlock \/ O = ws_tLoop \/ O = ws_tBr \/ O = ws_tBrIf \/ O = ws_tCall \/ O = ws_tRet \/ O = ws_tLoad \/ O = ws_tStore \/ O = ws_tSize)"
			'Lid)
		(theorem F fgt_tagCong ((O O2 class))
			#"O = O2 -> ((O = ws_tC32 \/ O = ws_tC64 \/ O = ws_tA32 \/ O = ws_tA64 \/ O = ws_tS32 \/ O = ws_tS64 \/ O = ws_tE32 \/ O = ws_tE64 \/ O = ws_tZ32 \/ O = ws_tZ64 \/ O = ws_tGet \/ O = ws_tSet \/ O = ws_tBlock \/ O = ws_tLoop \/ O = ws_tBr \/ O = ws_tBrIf \/ O = ws_tCall \/ O = ws_tRet \/ O = ws_tLoad \/ O = ws_tStore \/ O = ws_tSize) <-> (O2 = ws_tC32 \/ O2 = ws_tC64 \/ O2 = ws_tA32 \/ O2 = ws_tA64 \/ O2 = ws_tS32 \/ O2 = ws_tS64 \/ O2 = ws_tE32 \/ O2 = ws_tE64 \/ O2 = ws_tZ32 \/ O2 = ws_tZ64 \/ O2 = ws_tGet \/ O2 = ws_tSet \/ O2 = ws_tBlock \/ O2 = ws_tLoop \/ O2 = ws_tBr \/ O2 = ws_tBrIf \/ O2 = ws_tCall \/ O2 = ws_tRet \/ O2 = ws_tLoad \/ O2 = ws_tStore \/ O2 = ws_tSize))"
			(mm1-proof
				(tac-bind (fgt-lhs 'fgt_tagId) (lambda (%v21) (ws-cw %v21 'O)))))
		(theorem F fgt_shapeI ((C O V Bc class) (bound o i r set))
			#"ws_isSet C -> C = ws_cons (ws_inst O V) Bc /\ (O = ws_tC32 \/ O = ws_tC64 \/ O = ws_tA32 \/ O = ws_tA64 \/ O = ws_tS32 \/ O = ws_tS64 \/ O = ws_tE32 \/ O = ws_tE64 \/ O = ws_tZ32 \/ O = ws_tZ64 \/ O = ws_tGet \/ O = ws_tSet \/ O = ws_tBlock \/ O = ws_tLoop \/ O = ws_tBr \/ O = ws_tBrIf \/ O = ws_tCall \/ O = ws_tRet \/ O = ws_tLoad \/ O = ws_tStore \/ O = ws_tSize) -> E. o E. i E. r (C = ws_cons (ws_inst o i) r /\ (o = ws_tC32 \/ o = ws_tC64 \/ o = ws_tA32 \/ o = ws_tA64 \/ o = ws_tS32 \/ o = ws_tS64 \/ o = ws_tE32 \/ o = ws_tE64 \/ o = ws_tZ32 \/ o = ws_tZ64 \/ o = ws_tGet \/ o = ws_tSet \/ o = ws_tBlock \/ o = ws_tLoop \/ o = ws_tBr \/ o = ws_tBrIf \/ o = ws_tCall \/ o = ws_tRet \/ o = ws_tLoad \/ o = ws_tStore \/ o = ws_tSize))"
			(mm1-proof
				(let*
					((s1 '(sylc fgt_setEq (Lsyl anl anr) anl)) (oeq '(Lsyl anr anll)) (ieq '(Lsyl anr anl))
						(req 'anr))
					(refine
						`(exp
							(Lmpd (Lsyl fgt_prSetL (Lsyl fgt_prSetL ,s1))
								(!! eximd o (exp (Lmpd (Lsyl fgt_prSetR (Lsyl fgt_prSetL (Lsyl ,s1 anl))) (!! eximd i (exp (Lmpd (Lsyl fgt_prSetR (Lsyl ,s1 anll)) (!! eximd r (exp (iand (mEqTrd (Lsyl anl (Lsyl anr an3l)) (sylc ws_prEq (sylc ws_prEq (Lsyl Teqcom ,oeq) (Lsyl Teqcom ,ieq)) (Lsyl Teqcom ,req))) (mpbird (Lsyl fgt_tagCong ,oeq) (Lsyl anr (Lsyl anr an3l))))))))))))))))))
		(theorem F fgt_ruleShape ((F L R T I G C A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R T I G C A Z P O V Bc K U Q H Fl -> C = mz \/ (C = ws_cons (ws_inst O V) Bc /\ (O = ws_tC32 \/ O = ws_tC64 \/ O = ws_tA32 \/ O = ws_tA64 \/ O = ws_tS32 \/ O = ws_tS64 \/ O = ws_tE32 \/ O = ws_tE64 \/ O = ws_tZ32 \/ O = ws_tZ64 \/ O = ws_tGet \/ O = ws_tSet \/ O = ws_tBlock \/ O = ws_tLoop \/ O = ws_tBr \/ O = ws_tBrIf \/ O = ws_tCall \/ O = ws_tRet \/ O = ws_tLoad \/ O = ws_tStore \/ O = ws_tSize))"
			`(Lsyl
				(eori
					(eori
						(eori
							(eori
								(eori (Lsyl orl anll) (Lsyl orr (iand an5l (Lsyl ,(fgt-inj 18 21) (Lsyl anr an3l)))))
								(Lsyl orr (iand an5l (Lsyl ,(fgt-inj 15 21) (Lsyl anr an3l)))))
							(Lsyl orr (iand an3l (Lsyl fgt_simpleTag anllr))))
						(Lsyl orr (iand an5l (Lsyl ,(fgt-inj 13 21) (Lsyl anr an4l)))))
					(Lsyl orr (iand an5l (Lsyl ,(fgt-inj 14 21) (Lsyl anr an4l))))) anr))
		# Inversion of the running code by its first instruction
		(theorem F pub fg_ctShape ((F L R D G C A Z P class) (bound o i r set))
			#"fg_ct F L R D G C A Z P -> C = mz \/ E. o E. i E. r ( C = ws_cons (ws_inst o i) r /\ (o = ws_tC32 \/ o = ws_tC64 \/ o = ws_tA32 \/ o = ws_tA64 \/ o = ws_tS32 \/ o = ws_tS64 \/ o = ws_tE32 \/ o = ws_tE64 \/ o = ws_tZ32 \/ o = ws_tZ64 \/ o = ws_tGet \/ o = ws_tSet \/ o = ws_tBlock \/ o = ws_tLoop \/ o = ws_tBr \/ o = ws_tBrIf \/ o = ws_tCall \/ o = ws_tRet \/ o = ws_tLoad \/ o = ws_tStore \/ o = ws_tSize))"
			(mm1-proof
				(let*
					((cset
							'(Lsyl fgt_prSetL
								(Lsyl fgt_prSetR (sylc fgt_setEq anrr (La1i (fgt_fstSet ws_setSet)))))))
					(refine
						`(eori
							(eori
								,(fgt-der `(Lmpd (Lsyl fgt_ruleShape ,fgt-rule) (eord (exp (orld anr)) (exp (orrd (sylc fgt_shapeI (Lsyl ,cset anl) anr))))))
								(Lsyl orr (Lsyl (!! eex d (!! eex x (!! eex f (!! eex k (sylc fgt_shapeI (sylc fgt_setEq (Lsyl Teqcom an3l) (sylc ws_prSet (sylc ws_prSet (La1i (ws_natSet ,(ws-nat 14))) (La1i ws_setSet)) (La1i ws_setSet))) (iand an3l (La1i (ax_mp mEqId ,(fgt-inj 15 21))))))))) anl)))
							(Lsyl orr
								(sylc fgt_shapeI (sylc fgt_setEq (Lsyl Teqcom anll) (sylc ws_prSet (sylc ws_prSet (La1i (ws_natSet ,(ws-nat 17))) (La1i (ws_natSet pZeroNat))) (La1i (ws_natSet pZeroNat)))) (iand anll (La1i (ax_mp mEqId ,(fgt-inj 18 21)))))))))))
		# Closing a premise: its peak `q` is a set below the peak `P`
		(theorem F fgt_derCongA ((F L R D G C A Z P A2 class))
			#"A = A2 -> (fg_der F L R D (ws_jdg G C A Z P) <-> fg_der F L R D (ws_jdg G C A2 Z P))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fg_der F L R D (ws_jdg G C A Z P)) 'A))))
		(theorem F fgt_derCongP ((F L R D G C A Z P P2 class))
			#"P = P2 -> (fg_der F L R D (ws_jdg G C A Z P) <-> fg_der F L R D (ws_jdg G C A Z P2))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(fg_der F L R D (ws_jdg G C A Z P)) 'P))))
		(theorem F fgt_exQ ((F L R D G C A Z P Q E class) (bound q set))
			#"fg_der F L R D (ws_jdg G C A Z Q) -> P = ws_max E Q -> pNat E -> E. q (fg_der F L R D (ws_jdg G C A Z q) /\ ws_le q P)"
			'(exp @ exp @ Lmpd (Lsyl ws_natSet (Lsyl fgt_derNat anll)) @ !! eximd q @ exp @ iand
				(mpbird (Lsyl fgt_derCongP anr) an3l)
				(mpbird (bitrd (Lsyl word_ltCongL anr) (Lsyl ordLtCongR (Lsyl Tsuceq anllr)))
					(sylc fgt_leMaxR anlr (Lsyl fgt_derNat an3l)))))
		(theorem F fgt_exH ((F L R D G C A Z H P E Q class) (bound h set))
			#"fg_der F L R D (ws_jdg G C A Z H) -> P = ws_max (pAdd E H) Q -> pNat E -> pNat Q -> E. h (fg_der F L R D (ws_jdg G C A Z h) /\ ws_le (pAdd E h) P)"
			'(exp @ exp @ exp @ Lmpd (Lsyl ws_natSet (Lsyl fgt_derNat an3l)) @ !! eximd h @ exp @ iand
				(mpbird (Lsyl fgt_derCongP anr) an4l)
				(mpbird
					(bitrd (Lsyl word_ltCongL (Lsyl Taddeq2 anr))
						(Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl anr an3l))))
					(sylc fgt_leMaxL (sylc pAddNat (Lsyl anr anll) (Lsyl fgt_derNat an4l)) anlr))))
		(theorem F fgt_ctNotBr ((G X Iv Rc A P class) (ph wff) (bound d x f k set) (h #"~ X = ws_tBr"))
			#"E. d E. x E. f E. k (ws_cons (ws_inst X Iv) Rc = fe_brCode d x /\ ws_nth G d f /\ A = ws_app f k /\ ws_tys k) /\ P = ws_len A -> ph"
			'(Lsyl
				(!! eex d @ !! eex x @ !! eex f @ !! eex k @ Lsyl (absurd h) @ Lsyl Teqcom @ Lsyl anl @ Lsyl
					anl @ Lsyl fgt_ceqO an3l) anl))
		(theorem F fgt_ctNotRet ((R X Iv Rc A P class) (ph wff) (bound k set) (h #"~ X = ws_tRet"))
			#"(ws_cons (ws_inst X Iv) Rc = fe_cRet /\ E. k (A = ws_app R k /\ ws_tys k)) /\ P = ws_len A -> ph"
			'(Lsyl (absurd h) (Lsyl Teqcom (Lsyl anl (Lsyl anl (Lsyl fgt_ceqO anll))))))
		(theorem F fgt_ctCongO ((F L R D G O I Rc A Z P O2 class))
			#"O = O2 -> (fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P <-> fg_ct F L R D G (ws_cons (ws_inst O2 I) Rc) A Z P)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P) 'O))))
		# `ws_simple` at a fixed tag
		(theorem F fgt_simpC32 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tC32 V K A U Fl -> ws_tC32 = ws_tC32 /\ ws_w32 V /\ A = K /\ U = seq_cons mz K"
			(fgt-simp-inv 0))
		(theorem F fgt_simpC64 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tC64 V K A U Fl -> ws_tC64 = ws_tC64 /\ ws_w64 V /\ A = K /\ U = seq_cons (ms mz) K"
			(fgt-simp-inv 1))
		(theorem F fgt_simpA32 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tA32 V K A U Fl -> ws_tA32 = ws_tA32 /\ V = mz /\ A = seq_cons mz (seq_cons mz K) /\ U = seq_cons mz K"
			(fgt-simp-inv 2))
		(theorem F fgt_simpA64 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tA64 V K A U Fl -> ws_tA64 = ws_tA64 /\ V = mz /\ A = seq_cons (ms mz) (seq_cons (ms mz) K) /\ U = seq_cons (ms mz) K"
			(fgt-simp-inv 3))
		(theorem F fgt_simpS32 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tS32 V K A U Fl -> ws_tS32 = ws_tS32 /\ V = mz /\ A = seq_cons mz (seq_cons mz K) /\ U = seq_cons mz K"
			(fgt-simp-inv 4))
		(theorem F fgt_simpS64 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tS64 V K A U Fl -> ws_tS64 = ws_tS64 /\ V = mz /\ A = seq_cons (ms mz) (seq_cons (ms mz) K) /\ U = seq_cons (ms mz) K"
			(fgt-simp-inv 5))
		(theorem F fgt_simpE32 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tE32 V K A U Fl -> ws_tE32 = ws_tE32 /\ V = mz /\ A = seq_cons mz (seq_cons mz K) /\ U = seq_cons mz K"
			(fgt-simp-inv 6))
		(theorem F fgt_simpE64 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tE64 V K A U Fl -> ws_tE64 = ws_tE64 /\ V = mz /\ A = seq_cons (ms mz) (seq_cons (ms mz) K) /\ U = seq_cons mz K"
			(fgt-simp-inv 7))
		(theorem F fgt_simpZ32 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tZ32 V K A U Fl -> ws_tZ32 = ws_tZ32 /\ V = mz /\ A = seq_cons mz K /\ U = seq_cons mz K"
			(fgt-simp-inv 8))
		(theorem F fgt_simpZ64 ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tZ64 V K A U Fl -> ws_tZ64 = ws_tZ64 /\ V = mz /\ A = seq_cons (ms mz) K /\ U = seq_cons mz K"
			(fgt-simp-inv 9))
		(theorem F fgt_simpGet ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tGet V K A U Fl -> ws_tGet = ws_tGet /\ ws_nth L V Fl /\ A = K /\ U = seq_cons Fl K"
			(fgt-simp-inv 10))
		(theorem F fgt_simpSet ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tSet V K A U Fl -> ws_tSet = ws_tSet /\ ws_nth L V Fl /\ A = seq_cons Fl K /\ U = K"
			(fgt-simp-inv 11))
		(theorem F fgt_simpBrIf ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tBrIf V K A U Fl -> ws_tBrIf = ws_tBrIf /\ ws_nth G V Fl /\ A = seq_cons mz (ws_app Fl K) /\ U = ws_app Fl K"
			(fgt-simp-inv 15))
		(theorem F fgt_simpCall ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tCall V K A U Fl -> ws_tCall = ws_tCall /\ ws_nth F V Fl /\ A = ws_app (ws_params Fl) K /\ U = ws_app (ws_results Fl) K"
			(fgt-simp-inv 16))
		(theorem F fgt_simpSize ((F L G V K A U Fl class))
			#"ws_simple F L G ws_tSize V K A U Fl -> ws_tSize = ws_tSize /\ V = mz /\ A = K /\ U = seq_cons mz K"
			(fgt-simp-inv 20))
		(define (fgt-up n e) (if (= n 0) e (list 'Lsyl (fgt-up (- n 1) e) 'anl)))
		(define (fgt-core x body)
			`(eori (eori ,(fgt-der body) (fgt_ctNotBr ,(fgt-ne x 14))) (fgt_ctNotRet ,(fgt-ne x 17))))
		(define (fgt-S x)
			`(Lsyl (fgt_ruleSimp ,(fgt-ne x 17) ,(fgt-ne x 14) ,(fgt-ne x 12) ,(fgt-ne x 13)) ,fgt-rule))
		(define (fgt-si x inv) `(Lsyl ,inv (Lsyl anllr ,(fgt-S x))))
		(define (fgt-tk x) `(Lsyl an3l ,(fgt-S x)))
		(define (fgt-closeQ n x ueq)
			`(Lmpd ,(fgt-up n fgt-dna)
				(Lmpd ,(fgt-up n `(Lsyl anr ,(fgt-S x)))
					(Lsyl fgt_exQ
						(mpbid (Lsyl fgt_derCongA ,ueq) ,(fgt-up n (fgt-bder `(Lsyl anlr ,(fgt-S x)))))))))
		(define (fgt-c32 x inv)
			(let* ((si (fgt-si x inv)))
				(fgt-core x
					`(iand (Lsyl anllr ,si)
						,(fgt-closeQ 0 x
							`(mEqTrd (Lsyl anr ,si) (Lsyl seq_consCong (Lsyl Teqcom (Lsyl anlr ,si)))))))))
		(define (fgt-k1 x inv aeq ueq)
			(let* ((si (fgt-si x inv)))
				(fgt-core x
					`(Lmpd (Lsyl fg_tysSet ,(fgt-tk x))
						(!! eximd k
							(exp
								(iand (iand (mEqTrd ,(fgt-up 1 `(Lsyl anlr ,si)) ,aeq) (mpbird (Lsyl fgt_tysCong anr) ,(fgt-up 1 (fgt-tk x)))) ,(fgt-closeQ 1 x `(mEqTrd ,(fgt-up 1 `(Lsyl anr ,si)) ,ueq)))))))))
		(define (fgt-k2 x inv v aeq ueq)
			(let* ((si (fgt-si x inv)))
				(fgt-core x
					`(Lmpd (Lsyl anr (Lsyl fgt_nthSet (Lsyl anllr ,si)))
						(!! eximd ,v
							(exp
								(Lmpd (Lsyl fg_tysSet ,(fgt-up 1 (fgt-tk x))) (!! eximd k (exp (iand (iand (iand (mpbird (Lmpd (Lsyl anr anl) (Lmpd (La1i mEqId) (Lmpd (La1i mEqId) (La1i fgt_nthCong)))) ,(fgt-up 2 `(Lsyl anllr ,si))) (mEqTrd ,(fgt-up 2 `(Lsyl anlr ,si)) ,aeq)) (mpbird (Lsyl fgt_tysCong anr) ,(fgt-up 2 (fgt-tk x)))) ,(fgt-closeQ 2 x `(mEqTrd ,(fgt-up 2 `(Lsyl anr ,si)) ,ueq))))))))))))
		(define fgt-kk '(Lsyl Teqcom anr))
		(define fgt-tt '(Lsyl Teqcom (Lsyl anr anl)))
		(define (fgt-blk-core x rl)
			(let* ((b `(Lsyl ,rl ,fgt-rule)))
				(let* ((hd (fgt-bder `(Lsyl anllr ,b))) (qd (fgt-bder `(Lsyl anlr ,b))) (peq `(Lsyl anr ,b)))
					(fgt-core x
						`(iand
							(iand (Lsyl an3l ,b)
								(Lmpd (Lsyl fgt_derNat ,qd) (Lmpd ,fgt-dna (Lmpd ,peq (Lsyl fgt_exH ,hd)))))
							(Lmpd (sylc pAddNat ,fgt-dna (Lsyl fgt_derNat ,hd)) (Lmpd ,peq (Lsyl fgt_exQ ,qd))))))))
		(theorem F pub fg_ctC32 ((F L R D G I Rc A Z P class) (bound q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tC32 I) Rc) A Z P -> ws_w32 I /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz A) Z q) /\ ws_le q P)"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-c32 0 'fgt_simpC32)))
		(theorem F pub fg_ctC64 ((F L R D G I Rc A Z P class) (bound q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tC64 I) Rc) A Z P -> ws_w64 I /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons (ms mz) A) Z q) /\ ws_le q P)"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-c32 1 'fgt_simpC64)))
		(theorem F pub fg_ctSize ((F L R D G I Rc A Z P class) (bound q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tSize I) Rc) A Z P -> E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz A) Z q) /\ ws_le q P)"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let* ((si (fgt-si 20 'fgt_simpSize)))
					(fgt-core 20
						(fgt-closeQ 0 20
							`(mEqTrd (Lsyl anr ,si) (Lsyl seq_consCong (Lsyl Teqcom (Lsyl anlr ,si)))))))))
		(define fgt-bin-aeq `(sylc ws_consEq2 (La1i mEqId) (sylc ws_consEq2 (La1i mEqId) ,fgt-kk)))
		(define fgt-one-eq `(sylc ws_consEq2 (La1i mEqId) ,fgt-kk))
		(theorem F fgt_binCoreA32 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tA32 I) Rc) A Z P -> E. k (A = seq_cons mz (seq_cons mz k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 2 'fgt_simpA32 fgt-bin-aeq fgt-one-eq)))
		(theorem F fgt_binCoreA64 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tA64 I) Rc) A Z P -> E. k (A = seq_cons (ms mz) (seq_cons (ms mz) k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons (ms mz) k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 3 'fgt_simpA64 fgt-bin-aeq fgt-one-eq)))
		(theorem F fgt_binCoreS32 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tS32 I) Rc) A Z P -> E. k (A = seq_cons mz (seq_cons mz k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 4 'fgt_simpS32 fgt-bin-aeq fgt-one-eq)))
		(theorem F fgt_binCoreS64 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tS64 I) Rc) A Z P -> E. k (A = seq_cons (ms mz) (seq_cons (ms mz) k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons (ms mz) k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 5 'fgt_simpS64 fgt-bin-aeq fgt-one-eq)))
		(theorem F fgt_binCoreE32 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tE32 I) Rc) A Z P -> E. k (A = seq_cons mz (seq_cons mz k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 6 'fgt_simpE32 fgt-bin-aeq fgt-one-eq)))
		(theorem F fgt_binCoreE64 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tE64 I) Rc) A Z P -> E. k (A = seq_cons (ms mz) (seq_cons (ms mz) k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 7 'fgt_simpE64 fgt-bin-aeq fgt-one-eq)))
		(theorem F fgt_eqzCoreZ32 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tZ32 I) Rc) A Z P -> E. k (A = seq_cons mz k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 8 'fgt_simpZ32 fgt-one-eq fgt-one-eq)))
		(theorem F fgt_eqzCoreZ64 ((F L R D G I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tZ64 I) Rc) A Z P -> E. k (A = seq_cons (ms mz) k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k1 9 'fgt_simpZ64 fgt-one-eq fgt-one-eq)))
		(theorem F fgt_binId ((F L R D G T U Rc A Z P class) (bound k q set))
			#"E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P)) -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			'Lid)
		(theorem F fgt_binCong ((F L R D G T U Rc A Z P T2 U2 class) (bound k q set))
			#"T = T2 -> U = U2 -> (E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P)) <-> E. k (A = seq_cons T2 (seq_cons T2 k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U2 k) Z q) /\ ws_le q P)))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3) (tac-bind (fgt-lhs 'fgt_binId) (lambda (%v26) (fgt-ccw %v26 '(T U) '(T2 U2) 2))))))
		(theorem F fgt_eqzId ((F L R D G T Rc A Z P class) (bound k q set))
			#"E. k (A = seq_cons T k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P)) -> E. k (A = seq_cons T k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			'Lid)
		(theorem F fgt_eqzCong ((F L R D G T Rc A Z P T2 class) (bound k q set))
			#"T = T2 -> (E. k (A = seq_cons T k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P)) <-> E. k (A = seq_cons T2 k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P)))"
			(mm1-proof
				(tac-bind (fgt-lhs 'fgt_eqzId) (lambda (%v28) (ws-cw %v28 'T)))))
		(define (fgt-bin-x core)
			`(exp
				(exp
					(exp
						(mpbird (sylc fgt_binCong anllr anlr) (Lsyl ,core (mpbid (Lsyl fgt_ctCongO an3l) anr)))))))
		(define (fgt-one-x cong core)
			`(exp (exp (mpbird (Lsyl ,cong anlr) (Lsyl ,core (mpbid (Lsyl fgt_ctCongO anll) anr))))))
		(theorem F fgt_binA32 ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"O = ws_tA32 -> T = mz -> U = mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			(fgt-bin-x 'fgt_binCoreA32))
		(theorem F fgt_binS32 ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"O = ws_tS32 -> T = mz -> U = mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			(fgt-bin-x 'fgt_binCoreS32))
		(theorem F fgt_binE32 ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"O = ws_tE32 -> T = mz -> U = mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			(fgt-bin-x 'fgt_binCoreE32))
		(theorem F fgt_binA64 ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"O = ws_tA64 -> T = ms mz -> U = ms mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			(fgt-bin-x 'fgt_binCoreA64))
		(theorem F fgt_binS64 ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"O = ws_tS64 -> T = ms mz -> U = ms mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			(fgt-bin-x 'fgt_binCoreS64))
		(theorem F fgt_binE64 ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"O = ws_tE64 -> T = ms mz -> U = mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			(fgt-bin-x 'fgt_binCoreE64))
		# Binary operators of type `T` with result type `U`: `A32 S32 E32` (`mz mz`), `A64 S64` (`ms mz ms mz`), `E64` (`ms mz mz`)
		(theorem F pub fg_ctBin ((F L R D G O T U I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> ((O = ws_tA32 \/ O = ws_tS32 \/ O = ws_tE32) /\ T = mz /\ U = mz \/ (O = ws_tA64 \/ O = ws_tS64) /\ T = ms mz /\ U = ms mz \/ O = ws_tE64 /\ T = ms mz /\ U = mz) -> E. k (A = seq_cons T (seq_cons T k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons U k) Z q) /\ ws_le q P))"
			'(Lcom12 @ eori
				(eori (imp @ imp @ eori (eori fgt_binA32 fgt_binS32) fgt_binE32)
					(imp @ imp @ eori fgt_binA64 fgt_binS64)) (imp @ imp @ fgt_binE64)))
		(theorem F fgt_eqzZ32 ((F L R D G O T I Rc A Z P class) (bound k q set))
			#"O = ws_tZ32 -> T = mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(fgt-one-x 'fgt_eqzCong 'fgt_eqzCoreZ32))
		(theorem F fgt_eqzZ64 ((F L R D G O T I Rc A Z P class) (bound k q set))
			#"O = ws_tZ64 -> T = ms mz -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> E. k (A = seq_cons T k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			(fgt-one-x 'fgt_eqzCong 'fgt_eqzCoreZ64))
		(theorem F pub fg_ctEqz ((F L R D G O T I Rc A Z P class) (bound k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> (O = ws_tZ32 /\ T = mz \/ O = ws_tZ64 /\ T = ms mz) -> E. k (A = seq_cons T k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons mz k) Z q) /\ ws_le q P))"
			'(Lcom12 @ eori (imp fgt_eqzZ32) (imp fgt_eqzZ64)))
		(theorem F pub fg_ctGet ((F L R D G I Rc A Z P class) (bound t q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tGet I) Rc) A Z P -> E. t (ws_nth L I t /\ E. q (fg_der F L R D (ws_jdg G Rc (seq_cons t A) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let* ((si (fgt-si 10 'fgt_simpGet)))
					(fgt-core 10
						`(Lmpd (Lsyl anr (Lsyl fgt_nthSet (Lsyl anllr ,si)))
							(!! eximd t
								(exp (iand (mpbird (Lmpd anr (Lmpd (La1i mEqId) (Lmpd (La1i mEqId) (La1i fgt_nthCong)))) ,(fgt-up 1 `(Lsyl anllr ,si))) ,(fgt-closeQ 1 10 `(mEqTrd ,(fgt-up 1 `(Lsyl anr ,si)) (sylc ws_consEq2 (Lsyl Teqcom anr) (Lsyl Teqcom ,(fgt-up 1 `(Lsyl anlr ,si))))))))))))))
		(theorem F pub fg_ctSet ((F L R D G I Rc A Z P class) (bound t k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tSet I) Rc) A Z P -> E. t E. k (ws_nth L I t /\ A = seq_cons t k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc k Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-k2 11 'fgt_simpSet 't `(sylc ws_consEq2 ,fgt-tt ,fgt-kk) fgt-kk)))
		(theorem F pub fg_ctBrIf ((F L R D G I Rc A Z P class) (bound f k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tBrIf I) Rc) A Z P -> E. f E. k (ws_nth G I f /\ A = seq_cons mz (ws_app f k) /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app f k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4)
				(fgt-k2 15 'fgt_simpBrIf 'f `(sylc ws_consEq2 (La1i mEqId) (sylc ws_appEq ,fgt-tt ,fgt-kk))
					`(sylc ws_appEq ,fgt-tt ,fgt-kk))))
		(theorem F pub fg_ctCall ((F L R D G I Rc A Z P class) (bound f k q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tCall I) Rc) A Z P -> E. f E. k (ws_nth F I f /\ A = ws_app (ws_params f) k /\ ws_tys k /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_results f) k) Z q) /\ ws_le q P))"
			(with-dummies (aux1 aux2 aux3 aux4)
				(fgt-k2 16 'fgt_simpCall 'f `(sylc ws_appEq (Lsyl ws_fstEq ,fgt-tt) ,fgt-kk)
					`(sylc ws_appEq (Lsyl ws_fstEq (Lsyl ws_sndEq ,fgt-tt)) ,fgt-kk))))
		(theorem F fgt_blkCoreBlock ((F L R D G I Rc A Z P class) (bound h q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tBlock I) Rc) A Z P -> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons (ws_fst I) G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P)"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-blk-core 12 'fgt_ruleBlock)))
		(theorem F fgt_blkCoreLoop ((F L R D G I Rc A Z P class) (bound h q set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tLoop I) Rc) A Z P -> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons bytes_empty G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P)"
			(with-dummies (aux1 aux2 aux3 aux4) (fgt-blk-core 13 'fgt_ruleLoop)))
		(theorem F fgt_blkId ((F L R D G T I Rc A Z P class) (bound h q set))
			#"ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P) -> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P)"
			'Lid)
		(theorem F fgt_blkCong ((F L R D G T I Rc A Z P T2 class) (bound h q set))
			#"T = T2 -> (ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P) <-> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T2 G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3) (tac-bind (fgt-lhs 'fgt_blkId) (lambda (%v30) (ws-cw %v30 'T))))))
		(theorem F fgt_blkBlock ((F L R D G O T I Rc A Z P class) (bound h q set))
			#"O = ws_tBlock -> T = ws_fst I -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P)"
			(fgt-one-x 'fgt_blkCong 'fgt_blkCoreBlock))
		(theorem F fgt_blkLoop ((F L R D G O T I Rc A Z P class) (bound h q set))
			#"O = ws_tLoop -> T = bytes_empty -> fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P)"
			(fgt-one-x 'fgt_blkCong 'fgt_blkCoreLoop))
		# `block` (label type `ws_fst I`) and `loop` (label type empty): body from no operands to `ws_fst I` with peak `h`
		(theorem F pub fg_ctBlock ((F L R D G O T I Rc A Z P class) (bound h q set))
			#"fg_ct F L R D G (ws_cons (ws_inst O I) Rc) A Z P -> (O = ws_tBlock /\ T = ws_fst I \/ O = ws_tLoop /\ T = bytes_empty) -> ws_sig (ws_fst I) /\ E. h (fg_der F L R D (ws_jdg (seq_cons T G) (ws_snd I) bytes_empty (ws_fst I) h) /\ ws_le (pAdd (ws_len A) h) P) /\ E. q (fg_der F L R D (ws_jdg G Rc (ws_app (ws_fst I) A) Z q) /\ ws_le q P)"
			'(Lcom12 @ eori (imp fgt_blkBlock) (imp fgt_blkLoop)))
		(theorem F pub fg_ctBr ((F L R D G I Rc A Z P class) (bound f k set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tBr I) Rc) A Z P -> E. f E. k (ws_nth G I f /\ A = ws_app f k /\ ws_tys k)"
			(mm1-proof
				(let* ((b `(Lsyl fgt_ruleBr ,fgt-rule)))
					(refine
						`(eori
							(eori
								,(fgt-der `(Lmpd (Lsyl anr (Lsyl fgt_nthSet (Lsyl anlr ,b))) (!! eximd f (exp (Lmpd (Lsyl fg_tysSet ,(fgt-up 1 `(Lsyl anll ,b))) (!! eximd k (exp (iand (iand (mpbird (Lmpd (Lsyl anr anl) (Lmpd (La1i mEqId) (Lmpd (La1i mEqId) (La1i fgt_nthCong)))) ,(fgt-up 2 `(Lsyl anlr ,b))) (mEqTrd ,(fgt-up 2 `(Lsyl anr ,b)) (sylc ws_appEq ,fgt-tt ,fgt-kk))) (mpbird (Lsyl fgt_tysCong anr) ,(fgt-up 2 `(Lsyl anll ,b)))))))))))
								(Lsyl (!! eex d (!! eex x (!! eximi f (!! eximi k (iand (iand (mpbid (Lmpd (La1i mEqId) (Lmpd (Lsyl anr (Lsyl anl (Lsyl fgt_ceqO an3l))) (Lmpd (La1i mEqId) (La1i fgt_nthCong)))) anllr) anlr) anr))))) anl))
							(Lsyl (absurd ,(fgt-ne 14 17))
								(Lsyl Teqcom (Lsyl anl (Lsyl anl (Lsyl fgt_ceqO anll))))))))))
		(theorem F pub fg_ctRet ((F L R D G I Rc A Z P class) (bound k set))
			#"fg_ct F L R D G (ws_cons (ws_inst ws_tRet I) Rc) A Z P -> I = mz /\ Rc = mz /\ E. k (A = ws_app R k /\ ws_tys k)"
			(mm1-proof
				(let* ((b `(Lsyl fgt_ruleRet ,fgt-rule)))
					(refine
						`(eori
							(eori
								,(fgt-der `(iand (iand (Lsyl anllr ,b) (Lsyl anlr ,b)) (Lmpd (Lsyl fg_tysSet (Lsyl an3l ,b)) (!! eximd k (exp (iand (mEqTrd ,(fgt-up 1 `(Lsyl anr ,b)) (sylc ws_appEq (La1i mEqId) ,fgt-kk)) (mpbird (Lsyl fgt_tysCong anr) ,(fgt-up 1 `(Lsyl an3l ,b)))))))))
								(Lsyl (absurd ,(fgt-ne 17 14)) (Lsyl (!! eex d (!! eex x (!! eex f (!! eex k (Lsyl Teqcom (Lsyl anl (Lsyl anl (Lsyl fgt_ceqO an3l)))))))) anl)))
							(iand
								(iand (Lsyl Teqcom (Lsyl anr (Lsyl anl (Lsyl fgt_ceqO anll)))) (Lsyl Teqcom (Lsyl anr (Lsyl fgt_ceqO anll))))
								(Lsyl anr anl)))))))
		# Corrected frozen statements (sequence, validity and natural index hypotheses added)
		(theorem F pub fg_nthNat ((G D F class))
			#"fg_isSeq G -> ws_nth G D F -> pNat D /\ paLT D (ws_len G) /\ ws_isSet F"
			'fgt_nthNat)
		(theorem F pub fg_nthAt ((G D F class)) #"fg_isSeq G -> ws_nth G D F -> ws_at G D = F"
			'fgt_nthAt)
		(theorem F pub fg_lenWrite ((A K I X class))
			#"fg_stk A K -> pNat I -> paLT I (ws_len K) -> ws_isSet X -> ws_len (seq_write K I (bytes_one X) (ms mz)) = ws_len K"
			'fgt_lenWrite)
		(theorem F pub fg_nthFn ((M I F class))
			#"ws_valid M -> ws_nth (ws_funcs M) I F -> fg_fnOf M F /\ fe_fn M I = F"
			'fgt_nthFn)
		(theorem F pub fg_ctPeak ((F L R D G C A Z P class))
			#"fg_ct F L R D G C A Z P -> pNat P /\ ws_le (ws_len A) P"
			'fgt_ctPeak)))
