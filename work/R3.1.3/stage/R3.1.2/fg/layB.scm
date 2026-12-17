# Transpiled once from R3.1.3/stage/R3.1.2/fg/layB.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg layB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg layN) F) R3.1.3/fg/layN:)
		(prefix (only (R3.1.3 stage R3.1.2 fg layF) F) R3.1.3/stage/R3.1.2/fg/layF:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b validation validation) ws-mcw ws-proj)
		(only (R3.1.3 stage R2.3.2b yair sumDen) nth))
	(export F fgl-cl fgl-l fgl-k fgl-nG fgl-nO fgl-sT fgl-exps fgl-conj fgl-range fgl-h fgl-o fgl-a fgl-q fgl-aO fgl-u fgl-g fgl-cpbt fgl-lcong fgl-iexs fgl-eexs fgl-f fgl-ap fgl-r fgl-n fgl-le0 fgl-nr fgl-fcong)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/layB"))
		(import-unit F R3.1.3/fg/layN:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/layF:F)
		# Order on naturals
		(theorem F fgl_leId ((G wff) (A class) (na #"G -> pNat A")) #"G -> ws_le A A"
			'(Lsyl ordLtSuccSelf na))
		(theorem F fgl_leTr
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (h1 #"G -> ws_le A B")
				(h2 #"G -> ws_le B C"))
			#"G -> ws_le A C"
			'(Lmpd (sylc ordSuccBound nb h2) @ eord (exp @ mpbid (Lsyl ordLtCongR anr) (anwl h1))
				(exp @ Lmpd anr @ sylc ordTrans (anwl na) (anwl h1))))
		(theorem F fgl_ltLe
			((G wff) (A B C class) (na #"G -> pNat A") (nc #"G -> pNat C") (h1 #"G -> paLT A B")
				(h2 #"G -> ws_le B C"))
			#"G -> paLT A C"
			'(mpbid (sylc ordSucc na nc) @ Lmpd (sylc ordSuccBound na h1) @ eord
				(exp @ mpbird (Lsyl word_ltCongL anr) (anwl h2))
				(exp @ Lmpd (anwl h2) @ sylc ordTrans (Lsyl pSuccNat (anwl na)) anr)))
		(theorem F fgl_leAdd ((G wff) (A K class) (na #"G -> pNat A") (nk #"G -> pNat K"))
			#"G -> ws_le A (pAdd A K)"
			'(word_ltI nk (DaddS1 na nk)))
		(theorem F fgl_leSuc ((G wff) (A class) (na #"G -> pNat A")) #"G -> ws_le A (ms A)"
			'(Lmpd (Lsyl ordLtSuccSelf (Lsyl pSuccNat na)) @ sylc ordTrans na (Lsyl ordLtSuccSelf na)))
		(theorem F fgl_ltAdd
			((G wff) (A X Y class) (na #"G -> pNat A") (nx #"G -> pNat X") (lt #"G -> paLT X Y"))
			#"G -> paLT (pAdd A X) (pAdd A Y)"
			'(!! opsUse d lt @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
				(DaddSass (sylc pAddNat (anwl na) (anwl nx)) (Lsyl indNatCv anrl)) @ mEqTrd
				(Daddass (anwl na) (anwl nx) (Lsyl pSuccNat (Lsyl indNatCv anrl))) @ Taddeq2d @ mEqTrd
				(opsSym (DaddSass (anwl nx) (Lsyl indNatCv anrl))) anrr))
		# `i + 1 + j = N` puts `j` below `N`
		(theorem F fgl_ltOfSum
			((G wff) (I J N class) (ni #"G -> pNat I") (nj #"G -> pNat J") (e #"G -> pAdd (ms I) J = N"))
			#"G -> paLT J N"
			'(word_ltI ni @ mEqTrd (DaddS1 nj ni) @ mEqTrd (Tsuceqd (Daddcom nj ni)) @ mEqTrd
				(opsSym (DaddS1 ni nj)) e))
		(theorem F fgl_stkLenNat ((A K class)) #"fg_stk A K -> pNat (ws_len K)"
			'(mpbird (Lsyl bNatCong fg_stkLen) (Lsyl seq_nat fg_stkSeq)))
		# Parts of the layout survive worlds agreeing on a range around them
		(theorem F fgl_segIn ((w e set) (A K Bs Lo Hi Clo Chi class))
			#"fg_seg w A K Bs -> fg_agr w e Lo Hi Clo Chi -> pNat Bs -> pNat Lo -> pNat Hi -> ws_le Lo Bs -> ws_le (pAdd Bs (ws_len K)) Hi -> fg_seg e A K Bs"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ exp @ exp @ exp @ exp @ iand (Lsyl anl an6l) @ !! iald i @ !! iald j @ exp @ exp
					@ exp @ Lmpd
					(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl (!! eal j) @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl
						an6l an3l) @ Lmpd
					(fgl_ltLe (sylc pAddNat (Lsyl an4lr an3l) (Lsyl indNatCv anlr)) (Lsyl anllr an3l)
						(fgl_ltAdd (Lsyl an4lr an3l) (Lsyl indNatCv anlr)
							(fgl_ltOfSum (Lsyl indNatCv anllr) (Lsyl indNatCv anlr) anr)) (Lsyl anr an3l)) @
					Lmpd
					(fgl_leTr (Lsyl an3lr an3l) (Lsyl an4lr an3l) (Lsyl anlr an3l)
						(fgl_leAdd (Lsyl an4lr an3l) (Lsyl indNatCv anlr))) @ Lsyl fgl_nClAgrS
					(Lsyl an5lr an3l))))
		(theorem F fgl_locsIn ((w e set) (L V Fp Lo Hi Clo Chi class))
			#"fg_locs w L V Fp -> fg_agr w e Lo Hi Clo Chi -> pNat Fp -> pNat Lo -> pNat Hi -> ws_le Lo Fp -> ws_le (pAdd Fp (ws_len V)) Hi -> fg_locs e L V Fp"
			(with-dummies (aux1)
				'(exp @ exp @ exp @ exp @ exp @ exp @ iand (Lsyl anl an6l) @ !! iald i @ exp @ Lmpd
					(Lmpd anr @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl an6l anl) @ Lmpd
					(fgl_ltLe (sylc pAddNat (Lsyl an4lr anl) (Lsyl indNatCv anrl)) (Lsyl anllr anl)
						(fgl_ltAdd (Lsyl an4lr anl) (Lsyl indNatCv anrl) anrr) (Lsyl anr anl)) @ Lmpd
					(fgl_leTr (Lsyl an3lr anl) (Lsyl an4lr anl) (Lsyl anlr anl)
						(fgl_leAdd (Lsyl an4lr anl) (Lsyl indNatCv anrl))) @ Lsyl fgl_nClAgrS (Lsyl an5lr anl))))
		(theorem F fgl_ctlK () #"fg_ctl fe_hK"
			'(ax_mp mEqId @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl orl orl))
		(theorem F fgl_ctlN () #"fg_ctl fe_hN"
			'(ax_mp mEqId @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl orl orr))
		(theorem F fgl_ctlB () #"fg_ctl fe_hB"
			'(ax_mp mEqId @ Lsyl orl @ Lsyl orl @ Lsyl orl @ Lsyl orl orr))
		(theorem F fgl_ctlF () #"fg_ctl fe_hF"
			'(ax_mp mEqId @ Lsyl orl @ Lsyl orl @ Lsyl orl orr))
		(theorem F fgl_ctlU () #"fg_ctl fe_hU"
			'(ax_mp mEqId @ Lsyl orl @ Lsyl orl orr))
		(theorem F fgl_ctlC1 () #"fg_ctl fe_hC1"
			'(ax_mp mEqId @ Lsyl orl orr))
		(theorem F fgl_ctlC2 () #"fg_ctl fe_hC2"
			'(ax_mp mEqId orr))
		(define (fgl-cl pr ctl)
			(list 'Lmpd (list 'Lsyl pr 'an3l)
				(list 'Lmpd 'anr (list 'Lmpd 'anlr (list 'sylc 'fgl_nClAgrC 'anllr (list 'La1i ctl))))))
		(theorem F fgl_lrecIn ((w e set) (J Kd N Bs C1 C2 Lo Hi Clo Chi class))
			#"fg_lrec w J Kd N Bs C1 C2 -> fg_agr w e Lo Hi Clo Chi -> ws_le Clo J -> paLT J Chi -> fg_lrec e J Kd N Bs C1 C2"
			(list 'exp
				(list 'exp
					(list 'exp
						(list 'iand
							(list 'iand
								(list 'iand (list 'iand (fgl-cl 'an4l 'fgl_ctlK) (fgl-cl 'an3lr 'fgl_ctlN)) (fgl-cl 'anllr 'fgl_ctlB))
								(fgl-cl 'anlr 'fgl_ctlC1)) (fgl-cl 'anr 'fgl_ctlC2))))))
		(theorem F fgl_frecIn ((w e set) (J N Bs Fp U C1 Lo Hi Clo Chi class))
			#"fg_frec w J N Bs Fp U C1 -> fg_agr w e Lo Hi Clo Chi -> ws_le Clo J -> paLT J Chi -> fg_frec e J N Bs Fp U C1"
			(list 'exp
				(list 'exp
					(list 'exp
						(list 'iand
							(list 'iand
								(list 'iand (list 'iand (list 'iand (fgl-cl 'an5l 'fgl_ctlK) (fgl-cl 'an4lr 'fgl_ctlN)) (fgl-cl 'an3lr 'fgl_ctlB)) (fgl-cl 'anllr 'fgl_ctlF))
								(fgl-cl 'anlr 'fgl_ctlU)) (fgl-cl 'anr 'fgl_ctlC1))))))
		# Sequences
		(theorem F fgl_isSeqNil () #"fg_isSeq bytes_empty"
			'(!! ws_seqEx aux1 (! seq_emptySeq seq_univ)))
		(theorem F fgl_isSeqCons ((X S class)) #"ws_isSet X -> fg_isSeq S -> fg_isSeq (seq_cons X S)"
			'(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ Lsyl (!! ws_seqEx aux2) @ sylc ws_consSeq (Lsyl ws_univ anl) anr))
		(theorem F fgl_isSeqLen ((S class)) #"fg_isSeq S -> pNat (ws_len S)"
			'(!! eex aux1 @ mpbird (Lsyl bNatCong ws_lenOf) seq_nat))
		# Fields of a label context value
		(theorem F fgl_lcProj ((V Ls G Z Cp Bt class))
			#"V = fg_lc Ls G Z Cp Bt -> ws_fst V = Ls /\ ws_fst (ws_snd V) = G /\ ws_fst (ws_snd (ws_snd V)) = Z /\ ws_fst (ws_snd (ws_snd (ws_snd V))) = Cp /\ ws_snd (ws_snd (ws_snd (ws_snd V))) = Bt"
			(let* ((s1 'ws_sndPr) (s2 '(mEqTr (ws_sndEq ws_sndPr) ws_sndPr)))
				(let* ((s3 `(mEqTr (ws_sndEq ,s2) ws_sndPr)))
					(let* ((s4 `(mEqTr (ws_sndEq ,s3) ws_sndPr)))
						`(iand
							(iand
								(iand (iand (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr)) (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq Lid)) (La1i (mEqTr (ws_fstEq ,s1) ws_fstPr)))) (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq Lid))) (La1i (mEqTr (ws_fstEq ,s2) ws_fstPr))))
								(mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq Lid)))) (La1i (mEqTr (ws_fstEq ,s3) ws_fstPr))))
							(mEqTrd (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq Lid))))
								(La1i ,s4)))))))
		(theorem F fgl_lcEqs ((V W class))
			#"V = W -> ws_fst V = ws_fst W /\ ws_fst (ws_snd V) = ws_fst (ws_snd W) /\ ws_fst (ws_snd (ws_snd V)) = ws_fst (ws_snd (ws_snd W)) /\ ws_fst (ws_snd (ws_snd (ws_snd V))) = ws_fst (ws_snd (ws_snd (ws_snd W))) /\ ws_snd (ws_snd (ws_snd (ws_snd V))) = ws_snd (ws_snd (ws_snd (ws_snd W)))"
			'(iand
				(iand (iand (iand ws_fstEq (Lsyl ws_fstEq ws_sndEq)) (Lsyl ws_fstEq @ Lsyl ws_sndEq ws_sndEq))
					(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq))
				(Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq)))
		# Numeric invariant of a label context value (the conclusion of `fg_lctxNum`)
		(def F fgl_lnum ((Cpb B0 Cm Ls G Z Cp Bt class)) wff
			#"pNat Cp /\ pNat Bt /\ ws_le Cpb Cp /\ ws_le B0 Bt /\ fg_isSeq G /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cpb (ws_len G) /\ (~ Ls = mz -> ws_le Cp Cm)")
		(def F fgl_lnumR ((Cpb B0 Cm class) (dummy a b set)) class
			#"relationClass a b (fgl_lnum Cpb B0 Cm (ws_fst b) (ws_fst (ws_snd b)) (ws_fst (ws_snd (ws_snd b))) (ws_fst (ws_snd (ws_snd (ws_snd b)))) (ws_snd (ws_snd (ws_snd (ws_snd b)))))")
		(theorem F fgl_lnumCong ((Cpb B0 Cm Ls G Z Cp Bt Ls2 G2 Z2 Cp2 Bt2 class))
			#"Ls = Ls2 /\ G = G2 /\ Z = Z2 /\ Cp = Cp2 /\ Bt = Bt2 -> (fgl_lnum Cpb B0 Cm Ls G Z Cp Bt <-> fgl_lnum Cpb B0 Cm Ls2 G2 Z2 Cp2 Bt2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-mcw '(fgl_lnum Cpb B0 Cm Ls G Z Cp Bt) '(Ls G Z Cp Bt) '(Ls2 G2 Z2 Cp2 Bt2) 5))))
		(theorem F fgl_lnumAt ((Cpb B0 Cm class) (n v set))
			#"iterEdge n v (fgl_lnumR Cpb B0 Cm) <-> fgl_lnum Cpb B0 Cm (ws_fst v) (ws_fst (ws_snd v)) (ws_fst (ws_snd (ws_snd v))) (ws_fst (ws_snd (ws_snd (ws_snd v)))) (ws_snd (ws_snd (ws_snd (ws_snd v))))"
			'(!! relationAt aux1 aux2 @ La1i @ Lsyl fgl_lnumCong @ Lsyl fgl_lcEqs (bi2i mSetEq)))
		(theorem F fgl_lnumOf ((Cpb B0 Cm V Ls G Z Cp Bt class))
			#"V = fg_lc Ls G Z Cp Bt -> (fgl_lnum Cpb B0 Cm (ws_fst V) (ws_fst (ws_snd V)) (ws_fst (ws_snd (ws_snd V))) (ws_fst (ws_snd (ws_snd (ws_snd V)))) (ws_snd (ws_snd (ws_snd (ws_snd V)))) <-> fgl_lnum Cpb B0 Cm Ls G Z Cp Bt)"
			'(Lsyl fgl_lnumCong fgl_lcProj))
		(theorem F fgl_lnumBase ((Cpb B0 Cm R class))
			#"pNat Cpb -> pNat B0 -> ws_tys R -> fgl_lnum Cpb B0 Cm mz (seq_cons R bytes_empty) R Cpb B0"
			'(exp @ exp @ iand
				(iand
					(iand
						(iand (iand (iand (iand anll anlr) (fgl_leId anll)) (fgl_leId anlr))
							(sylc fgl_isSeqCons (Lsyl fg_tysSet anr) (La1i fgl_isSeqNil))) anr)
					(Taddeq2d @ Lsyl Teqcom @ mEqTrd
						(sylc fg_lenCons (Lsyl fg_tysSet anr) (La1i fgl_isSeqNil)) (La1i (Tsuceq ws_lenEmpty))))
				(La1i (ax_mp mEqId absurdr))))
		(define (fgl-l k) (list 'Lsyl (ws-proj k 8) 'anlr))
		(define (fgl-k k) (list 'Lsyl (ws-proj k 12) 'anr))
		(define fgl-nG `(Lsyl fgl_isSeqLen ,(fgl-l 5)))
		(define fgl-nO (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (fgl-k 7))))
		(define fgl-sT (list 'Lsyl 'fg_tysSet (fgl-k 2)))
		(theorem F fgl_lnumPush ((M D Fn Tb Cm Cpb B0 class) (w set) (Ls G Z Cp Bt X T Zi O H Q class))
			#"pNat Cpb -> pNat B0 -> fgl_lnum Cpb B0 Cm Ls G Z Cp Bt -> fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q -> fgl_lnum Cpb B0 Cm (ws_cons X Ls) (seq_cons T G) Zi (ms Cp) (pAdd Bt (ws_len (ws_lOuter X)))"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(exp @ exp @ exp @ iand
					(iand
						(iand
							(iand
								(iand (iand (iand (Lsyl pSuccNat ,(fgl-l 1)) (sylc pAddNat ,(fgl-l 2) ,fgl-nO)) (fgl_leTr an3l ,(fgl-l 1) ,(fgl-l 3) (fgl_leSuc ,(fgl-l 1)))) (fgl_leTr anllr ,(fgl-l 2) ,(fgl-l 4) (fgl_leAdd ,(fgl-l 2) ,fgl-nO)))
								(sylc fgl_isSeqCons ,fgl-sT ,(fgl-l 5))) ,(fgl-k 3))
						(mEqTrd (Dadd12 (Lsyl pSuccNat ,(fgl-l 1))) @ mEqTrd
							(Tsuceqd @ mEqTrd (opsSym (Dadd12 ,(fgl-l 1))) ,(fgl-l 7)) @ mEqTrd
							(opsSym (DaddS2 an3l ,fgl-nG))
							(Taddeq2d @ opsSym @ sylc fg_lenCons ,fgl-sT ,(fgl-l 5)))) (Lsyl ax_1 ,(fgl-k 12)))))
		(theorem F fgl_lnumStep ((M D Fn Tb Cm Cpb B0 class) (w v u set))
			#"pNat Cpb -> pNat B0 -> fgl_lnum Cpb B0 Cm (ws_fst v) (ws_fst (ws_snd v)) (ws_fst (ws_snd (ws_snd v))) (ws_fst (ws_snd (ws_snd (ws_snd v)))) (ws_snd (ws_snd (ws_snd (ws_snd v)))) -> fg_lstep M D Fn Tb Cm w v u -> fgl_lnum Cpb B0 Cm (ws_fst u) (ws_fst (ws_snd u)) (ws_fst (ws_snd (ws_snd u))) (ws_fst (ws_snd (ws_snd (ws_snd u)))) (ws_snd (ws_snd (ws_snd (ws_snd u))))"
			'(exp @ exp @ Lcom12 @ !! eex aux1 @ !! eex aux2 @ !! eex aux3 @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 @ !! eex aux7 @ !! eex aux8 @ !! eex aux9 @ !! eex aux10 @ !! eex aux11 @
				Lcom12 @ exp @ mpbird (Lsyl fgl_lnumOf (Lsyl anlr anr)) @ Lmpd (Lsyl anr anr) @ Lmpd
				(mpbid (Lsyl fgl_lnumOf (Lsyl anll anr)) (Lsyl anr anl)) @ sylc fgl_lnumPush
				(Lsyl anll anl) (Lsyl anlr anl)))
		(theorem F fgl_lnumStable ((M D Fn Tb Cm Cpb B0 class) (w s set))
			#"s = fg_lc mz (seq_cons (ws_results Fn) bytes_empty) (ws_results Fn) Cpb B0 -> pNat Cpb -> pNat B0 -> ws_tys (ws_results Fn) -> foldStable s (fg_lrel M D Fn Tb Cm w) (fgl_lnumR Cpb B0 Cm)"
			'(exp @ exp @ exp @ iand
				(!! iald e @ Lsyl ax_1 @ mpbird (La1i fgl_lnumAt) @ mpbird (Lsyl fgl_lnumOf an3l) @ Lmpd
					anr @ sylc fgl_lnumBase anllr anlr)
				(!! iald n @ !! iald m @ !! iald v @ !! iald u @ exp @ exp @ exp @ mpbird
					(La1i fgl_lnumAt) @ Lmpd (Lsyl (bi1i fgl_fLrelAt) anr) @ Lmpd
					(Lsyl (bi1i fgl_lnumAt) anllr) @ sylc fgl_lnumStep (Lsyl anllr an3l) (Lsyl anlr an3l))))
		# `fg_lctxNum` with the typed results its base case needs
		(theorem F fgl_lctxNumT ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> pNat Cpb -> pNat B0 -> ws_tys (ws_results Fn) -> pNat Cp /\ pNat Bt /\ ws_le Cpb Cp /\ ws_le B0 Bt /\ fg_isSeq G /\ ws_tys Z /\ pAdd Cp (ms mz) = pAdd Cpb (ws_len G) /\ (~ Ls = mz -> ws_le Cp Cm)"
			'(!! eex aux1 @ !! eex aux3 @ !! eex aux2 @ exp @ exp @ exp @ mpbid (Lsyl fgl_lnumOf (Lsyl anlr an3l)) @ Lsyl
				(bi1i fgl_lnumAt) @ sylc foldInduction
				(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl fgl_lnumStable (Lsyl anll an3l)) (Lsyl anr an3l)))
		# A label only reads its outer operands and its record
		(define (fgl-exps n p) (if (= n 0) p (list 'exp (fgl-exps (- n 1) p))))
		(define (fgl-conj l) (foldl (cdr l) (car l) (lambda (acc x) (list 'iand acc x))))
		(define (fgl-range a b) (if (> a b) '() (cons a (fgl-range (+ a 1) b))))
		(define (fgl-h k) (ws-proj k 9))
		(define (fgl-o k) (list 'Lsyl (ws-proj k 12) (fgl-h 1)))
		(theorem F fgl_lokIn ((M D Fn Tb Cm class) (w e set) (G Z Cp Bt X T Zi O H Q Lo Hi Clo Chi class))
			#"fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q -> fg_agr w e Lo Hi Clo Chi -> pNat Bt -> pNat Lo -> pNat Hi -> ws_le Lo Bt -> ws_le (pAdd Bt (ws_len (ws_lOuter X))) Hi -> ws_le Clo Cp -> paLT Cp Chi -> fg_lok M D Fn Tb Cm e G Z Cp Bt X T Zi O H Q"
			(fgl-exps 8
				(fgl-conj
					(map
						(lambda (k)
							(if (= k 7)
								(list 'Lmpd (fgl-h 7) (list 'Lmpd (fgl-h 6) (list 'Lmpd (fgl-h 5) (list 'Lmpd (fgl-h 4) (list 'Lmpd (fgl-h 3) (list 'sylc 'fgl_segIn (fgl-o 7) (fgl-h 2)))))))
								(if (= k 11) (list 'Lmpd (fgl-h 9) (list 'Lmpd (fgl-h 8) (list 'sylc 'fgl_lrecIn (fgl-o 11) (fgl-h 2)))) (fgl-o k))))
						(fgl-range 1 12)))))
		# Transfer invariant of a label context value: bounds, and the fold in `e` while its thresholds are agreed
		(def F fgl_lagr ((Cpb B0 CpM BtM Cp1 Bt1 Re class) (s n v set)) wff
			#"pNat Cp1 /\ pNat Bt1 /\ ws_le Cpb Cp1 /\ ws_le B0 Bt1 /\ (pNat CpM -> pNat BtM -> ws_le Cp1 CpM -> ws_le Bt1 BtM -> foldVal s Re n v)")
		(def F fgl_lagrR ((Cpb B0 CpM BtM Re class) (s set) (dummy a b set)) class
			#"relationClass a b (fgl_lagr Cpb B0 CpM BtM (ws_fst (ws_snd (ws_snd (ws_snd b)))) (ws_snd (ws_snd (ws_snd (ws_snd b)))) Re s a b)")
		(theorem F fgl_lagrCong ((Cpb B0 CpM BtM Cp1 Bt1 Cp2 Bt2 Re class) (s a b n v set))
			#"Cp1 = Cp2 -> Bt1 = Bt2 -> a =s n -> b =s v -> (fgl_lagr Cpb B0 CpM BtM Cp1 Bt1 Re s a b <-> fgl_lagr Cpb B0 CpM BtM Cp2 Bt2 Re s n v)"
			'(exp @ exp @ exp @ aneqd
				(aneqd
					(aneqd (aneqd (Lsyl bNatCong an3l) (Lsyl bNatCong anllr))
						(sylc ws_leCong (La1i mEqId) an3l)) (sylc ws_leCong (La1i mEqId) anllr))
				(imeqd biidd @ imeqd biidd @ imeqd (sylc ws_leCong an3l (La1i mEqId)) @ imeqd
					(sylc ws_leCong anllr (La1i mEqId)) @ bitrd (Lsyl foldL anlr) (Lsyl foldR anr))))
		(theorem F fgl_lagrAt ((Cpb B0 CpM BtM Re class) (s n v set))
			#"iterEdge n v (fgl_lagrR Cpb B0 CpM BtM Re s) <-> fgl_lagr Cpb B0 CpM BtM (ws_fst (ws_snd (ws_snd (ws_snd v)))) (ws_snd (ws_snd (ws_snd (ws_snd v)))) Re s n v"
			'(!! relationAt aux1 aux2 @ exp @ Lmpd anr @ Lmpd anl @ sylc fgl_lagrCong
				(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl (bi2i mSetEq) anr)
				(Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl (bi2i mSetEq) anr)))
		(define (fgl-a k) (ws-proj k 7))
		(define (fgl-q k) (list 'Lsyl (ws-proj k 5) (fgl-a 4)))
		(define fgl-aO (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (list 'Lsyl (ws-proj 7 12) (fgl-a 6)))))
		(define (fgl-u x) (list 'Lsyl x 'an4l))
		(theorem F fgl_lagrPush
			((M D Fn Tb Cm Cpb B0 CpM BtM class) (w e s set) (bound n m v u set)
				(G Z Cp Bt X T Zi O H Q class))
			#"fg_agr w e B0 BtM Cpb CpM -> pNat Cpb -> pNat B0 -> fgl_lagr Cpb B0 CpM BtM Cp Bt (fg_lrel M D Fn Tb Cm e) s n v -> zSucc n m -> fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q -> (fg_lok M D Fn Tb Cm e G Z Cp Bt X T Zi O H Q -> iterEdge v u (fg_lrel M D Fn Tb Cm e)) -> fgl_lagr Cpb B0 CpM BtM (ms Cp) (pAdd Bt (ws_len (ws_lOuter X))) (fg_lrel M D Fn Tb Cm e) s m u"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				`(exp @ exp @ exp @ exp @ exp @ exp @ iand
					(iand
						(iand (iand (Lsyl pSuccNat ,(fgl-q 1)) (sylc pAddNat ,(fgl-q 2) ,fgl-aO))
							(fgl_leTr ,(fgl-a 2) ,(fgl-q 1) ,(fgl-q 3) (fgl_leSuc ,(fgl-q 1))))
						(fgl_leTr ,(fgl-a 3) ,(fgl-q 2) ,(fgl-q 4) (fgl_leAdd ,(fgl-q 2) ,fgl-aO)))
					(exp @ exp @ exp @ exp @ Lmpd
						(Lmpd
							(Lmpd
								(fgl_ltLe ,(fgl-u (fgl-q 1)) an3lr (Lsyl ordLtSuccSelf ,(fgl-u (fgl-q 1))) anlr)
								@ Lmpd ,(fgl-u (fgl-q 3)) @ Lmpd anr @ Lmpd ,(fgl-u (fgl-q 4)) @ Lmpd anllr @
								Lmpd ,(fgl-u (fgl-a 3)) @ Lmpd ,(fgl-u (fgl-q 2)) @ sylc fgl_lokIn
								,(fgl-u (fgl-a 6)) ,(fgl-u (fgl-a 1))) ,(fgl-u (fgl-a 7))) @ Lmpd
						,(fgl-u (fgl-a 5)) @ Lsyl foldSucc @ Lmpd
						(fgl_leTr ,(fgl-u (fgl-q 2)) (sylc pAddNat ,(fgl-u (fgl-q 2)) ,(fgl-u fgl-aO))
							(fgl_leAdd ,(fgl-u (fgl-q 2)) ,(fgl-u fgl-aO)) anr) @ Lmpd
						(fgl_leTr ,(fgl-u (fgl-q 1)) (Lsyl pSuccNat ,(fgl-u (fgl-q 1)))
							(fgl_leSuc ,(fgl-u (fgl-q 1))) anlr) @ Lmpd anllr @ Lmpd an3lr @ Lsyl ,(fgl-q 5)
						an4l))))
		(define (fgl-g k) (list 'Lsyl (ws-proj k 5) 'anl))
		(define (fgl-cpbt eq)
			(list (list 'Lsyl 'anlr (list 'Lsyl 'fgl_lcProj eq)) (list 'Lsyl 'anr (list 'Lsyl 'fgl_lcProj eq))))
		(define (fgl-lcong eq)
			(list 'Lmpd 'eqidd (list 'Lmpd 'eqidd (cons 'sylc (cons 'fgl_lagrCong (fgl-cpbt eq))))))
		(define (fgl-iexs n p) (if (= n 0) p (list 'Lsyl 'iex (fgl-iexs (- n 1) p))))
		(define (fgl-eexs n p) (if (= n 0) p (list 'eex (fgl-eexs (- n 1) p))))
		(theorem F fgl_lagrStep ((M D Fn Tb Cm Cpb B0 CpM BtM class) (w e s set) (bound n m v u set))
			#"fg_agr w e B0 BtM Cpb CpM -> pNat Cpb -> pNat B0 -> fgl_lagr Cpb B0 CpM BtM (ws_fst (ws_snd (ws_snd (ws_snd v)))) (ws_snd (ws_snd (ws_snd (ws_snd v)))) (fg_lrel M D Fn Tb Cm e) s n v -> zSucc n m -> fg_lstep M D Fn Tb Cm w v u -> fgl_lagr Cpb B0 CpM BtM (ws_fst (ws_snd (ws_snd (ws_snd u)))) (ws_snd (ws_snd (ws_snd (ws_snd u)))) (fg_lrel M D Fn Tb Cm e) s m u"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
				(list 'exp
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'Lcom12 (fgl-eexs 11 (list 'Lcom12 (list 'exp (list 'mpbird (fgl-lcong '(Lsyl anlr anr)) (list 'Lmpd (list 'exp (list 'Lsyl '(bi2i fgl_fLrelAt) (fgl-iexs 11 '(iand (iand (Lsyl (Lsyl anll anr) anl) (Lsyl (Lsyl anlr anr) anl)) anr)))) (list 'Lmpd '(Lsyl anr anr) (list 'Lmpd (fgl-g 5) (list 'Lmpd (list 'mpbid (fgl-lcong '(Lsyl anll anr)) (fgl-g 4)) (list 'Lmpd (fgl-g 3) (list 'Lmpd (fgl-g 2) (list 'Lsyl 'fgl_lagrPush (fgl-g 1)))))))))))))))))))
		(theorem F fgl_lagrStable ((M D Fn Tb Cm Cpb B0 CpM BtM class) (w e s set))
			#"s = fg_lc mz (seq_cons (ws_results Fn) bytes_empty) (ws_results Fn) Cpb B0 -> fg_agr w e B0 BtM Cpb CpM -> pNat Cpb -> pNat B0 -> foldStable s (fg_lrel M D Fn Tb Cm w) (fgl_lagrR Cpb B0 CpM BtM (fg_lrel M D Fn Tb Cm e) s)"
			`(exp @ exp @ exp @ iand
				(!! iald z0 @ exp @ mpbird (La1i fgl_lagrAt) @ mpbird ,(fgl-lcong '(Lsyl an3l anl)) @ iand
					(iand (iand (iand (Lsyl anlr anl) (Lsyl anr anl)) (fgl_leId (Lsyl anlr anl)))
						(fgl_leId (Lsyl anr anl))) (a1d @ a1d @ a1d @ a1d @ Lsyl foldZero anr))
				(!! iald n @ !! iald m @ !! iald v @ !! iald u @ exp @ exp @ exp @ mpbird
					(La1i fgl_lagrAt) @ Lmpd (Lsyl (bi1i fgl_fLrelAt) anr) @ Lmpd anlr @ Lmpd
					(Lsyl (bi1i fgl_lagrAt) anllr) @ Lmpd (Lsyl anr an3l) @ Lmpd (Lsyl anlr an3l) @ Lsyl
					fgl_lagrStep (Lsyl anllr an3l))))
		# `fg_lctxAgr` for natural bases
		(theorem F fgl_lctxIn ((M D Fn Tb Cm class) (w e set) (Cpb B0 Ls G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> fg_agr w e B0 Bt Cpb Cp -> pNat Cpb -> pNat B0 -> fg_lctx M D Fn Tb Cm e Cpb B0 Ls G Z Cp Bt"
			(mm1-proof
				(let*
					((lg
							(list 'mpbid (fgl-lcong '(Lsyl anlr an3l))
								'(Lsyl (bi1i fgl_lagrAt) (sylc foldInduction (Lmpd anr (Lmpd anlr (Lmpd anllr (Lsyl fgl_lagrStable (Lsyl anll an3l))))) (Lsyl anr an3l))))))
					(let* ((q (lambda (k) (list 'Lsyl (ws-proj k 5) lg))))
						(refine
							`(!! eex aux3
								(!! eex aux2 (!! eex aux1 (exp (exp (exp (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (Lsyl anll an3l) (Lsyl anlr an3l)) (Lmpd (fgl_leId ,(q 2)) (Lmpd (fgl_leId ,(q 1)) (Lmpd ,(q 2) (Lmpd ,(q 1) ,(q 5))))))))))))))))))))
		# Elements of naturals are naturals (as zf.3 `nat.mm1`)
		(def F local fgl_ntHc ((dummy i n set)) class #"{n | finiteNat n /\ A. i (i es. n -> finiteNat i)}")
		(theorem F fgl_ntHcAt ((t set) (bound i set))
			#"t ec. fgl_ntHc <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			'(!! mBeta x @ aneqd bFin (!! aleqd i @ imeq1d elemEq2)))
		(theorem F fgl_ntHcInd () #"zIndC fgl_ntHc"
			'(iani
				(!! ax_gen c @ Lsyl (bi2i fgl_ntHcAt) @ iand finiteZero
					(!! iald i @ Lsyl absurd (!! eal i)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i fgl_ntHcAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! fgl_ntHcAt aux1)) anl)) anr)
					(!! iald i @ exp @ Lmpd (mpbid (Lsyl (!! eal i) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (!! eal i) (Lsyl anr (Lsyl (bi1i fgl_ntHcAt) (Lsyl anl anll)))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! fgl_ntHcAt aux2)) (Lsyl anl anll))))))))
		(theorem F fgl_ntFinEl ((i set) (bound n set)) #"finiteNat n -> i es. n -> finiteNat i"
			'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin)
				(Lsyl anr (Lsyl (bi1i fgl_ntHcAt) (finiteInduction fgl_ntHcInd)))))
		# A sum with a finite addend contains or equals the augend
		(def F local fgl_ntLe ((a set) (dummy c d set)) class
			#"{d | A. c (zPlus a d c -> a es. c \/ a =s c)}")
		(theorem F fgl_ntLeAt ((a t set) (bound c set))
			#"t ec. fgl_ntLe a <-> A. c (zPlus a t c -> a es. c \/ a =s c)"
			'(!! mBeta x @ !! aleqd c @ imeq1d foldL))
		(theorem F fgl_ntLeInd ((a set)) #"zIndC (fgl_ntLe a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i fgl_ntLeAt) @ !! iald c @ exp @ Lsyl orr @ Lsyl eqcom @ mpbid
					(Lsyl plusZero anl) anr)
				(!! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi2i fgl_ntLeAt) @ !! iald c @ exp @ !! opsUse w
					(mpbid (Lsyl plusSucc anlr) anr) @ Lsyl orl @ mpbird (Lsyl succMember (Lsyl anr anr))
					@ Lmpd (Lsyl anl anr) @ Lsyl (!! eal w) @ Lsyl (bi1i fgl_ntLeAt) (Lsyl anll anl))))
		(theorem F fgl_ntPlusLe ((bound a b c set)) #"finiteNat b -> zPlus a b c -> a es. c \/ a =s c"
			'(Lsyl (!! eal c) (Lsyl (bi1i fgl_ntLeAt) (finiteInduction fgl_ntLeInd))))
		(theorem F fgl_ntPlusFin ((bound a b c set))
			#"finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(exp @ exp @ Lmpd (sylc fgl_ntPlusLe anll anlr) @ eord
				(exp @ sylc fgl_ntFinEl (Lsyl anr anl) anr) (exp @ mpbird (Lsyl bFin anr) (Lsyl anr anl))))
		(theorem F fgl_ntMsBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A"
			'(!! mBeta y @ oreqd ws_elCong bEqSet1))
		(theorem F fgl_ntSetEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			'(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F fgl_ntMsSet ((A class) (a set)) #"a = ms A -> ws_isSet A"
			'(Lsyl contra @ exp @ sylc fgl_ntSetEq
				(mEqTrd anl @ !! iald x @ ibid
					(exp @ Lmpd (Lsyl (bi1i fgl_ntMsBit) anr) @ eord idd
						(exp @ sylc absurd (Lsyl anr anll) (sylc fgl_ntSetEq anr (La1i ws_setSet))))
					(La1i @ Lsyl (bi2i fgl_ntMsBit) orl)) (La1i ws_setSet)))
		(theorem F fgl_ntMsNat ((A class) (bound a set)) #"a = ms A -> finiteNat a -> pNat A"
			'(exp @ Lmpd (Lsyl fgl_ntMsSet anl) @ !! eximd k @ exp @ iand
				(sylc fgl_ntFinEl anlr @ Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anll)
					(Lsyl (bi2i fgl_ntMsBit) (Lsyl orr anr))) anr))
		(theorem F fgl_leNat ((A B class)) #"ws_le A B -> pNat B -> pNat A"
			'(exp @ !! opsUseNat n anr @ !! opsUse d (Lsyl anl anl) @ Lmpd
				(Lsyl (bi1i opsBit) @ mpbird (Lsyl bCEval anrr)
					(Lsyl (bi2i fgl_ntMsBit) (Lsyl orr (Lsyl anr anlr)))) @ !! opsElim a @ !! opsElim b @
				!! opsElim c @ exp @ sylc fgl_ntMsNat (Lsyl anll (Lsyl anl anr)) @ Lmpd
				(!! opsUseNat m (Lsyl pSuccNat (Lsyl anr an3l)) @ mpbird
					(Lsyl bFin
						(sylc labelUnique
							(anwl @ mEqTrd (opsAddPick (Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl)) (Lsyl anr (Lsyl anl anr))) (Lsyl anrr anl))
							(Lsyl anr anr))) (Lsyl anl anr)) @ sylc fgl_ntPlusFin
				(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl))
				(Lsyl anr (Lsyl anl anr))))
		(theorem F fgl_leNatR ((A B class)) #"pNat A -> ws_le A B -> pNat B"
			'(exp @ !! opsUse d anr @ !! opsUseNat a
				(mpbid (Lsyl bNatCong anrr) (sylc pAddNat (Lsyl pSuccNat anll) (Lsyl indNatCv anrl))) @
				sylc fgl_ntMsNat anrr anrl))
		(theorem F fgl_agrId ((w set) (Lo Hi Clo Chi class)) #"fg_agr w w Lo Hi Clo Chi"
			'(!! ax_gen h @ !! ax_gen i @ !! ax_gen x @ La1i Lbiid))
		# Bounds of a label context
		(theorem F fgl_lctxBd ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> pNat Cpb -> pNat B0 -> pNat Cp /\ pNat Bt /\ ws_le Cpb Cp /\ ws_le B0 Bt"
			`(eex @ !! eex aux3 @ !! eex aux2 @ exp @ exp @ Lsyl anl @ mpbid ,(fgl-lcong '(Lsyl anlr anll)) @ Lsyl
				(bi1i fgl_lagrAt) @ sylc foldInduction
				(Lmpd anr @ Lmpd anlr @ Lmpd (La1i fgl_agrId) @ Lsyl
					(! fgl_lagrStable M D Fn Tb Cm Cpb B0 Cp Bt w w aux1) (Lsyl anll anll)) (Lsyl anr anll)))
		# Frame context values
		(theorem F fgl_frProj ((V Fs Fn Fp Cpb U class))
			#"V = fg_fr Fs Fn Fp Cpb U -> ws_fst V = Fs /\ ws_fst (ws_snd V) = Fn /\ ws_fst (ws_snd (ws_snd V)) = Fp /\ ws_fst (ws_snd (ws_snd (ws_snd V))) = Cpb /\ ws_snd (ws_snd (ws_snd (ws_snd V))) = U"
			'fgl_lcProj)
		(def F fgl_fnum ((B Fp Cpb U class)) wff #"pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B")
		(def F fgl_fnumR ((B class) (dummy a b set)) class
			#"relationClass a b (fgl_fnum B (ws_fst (ws_snd (ws_snd b))) (ws_fst (ws_snd (ws_snd (ws_snd b)))) (ws_snd (ws_snd (ws_snd (ws_snd b)))))")
		(theorem F fgl_fnumCong ((B Fp Cpb U Fp2 Cpb2 U2 class))
			#"Fp = Fp2 /\ Cpb = Cpb2 /\ U = U2 -> (fgl_fnum B Fp Cpb U <-> fgl_fnum B Fp2 Cpb2 U2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3) (ws-mcw '(fgl_fnum B Fp Cpb U) '(Fp Cpb U) '(Fp2 Cpb2 U2) 3))))
		(theorem F fgl_fnumAt ((B class) (n v set))
			#"iterEdge n v (fgl_fnumR B) <-> fgl_fnum B (ws_fst (ws_snd (ws_snd v))) (ws_fst (ws_snd (ws_snd (ws_snd v)))) (ws_snd (ws_snd (ws_snd (ws_snd v))))"
			'(!! relationAt aux1 aux2 @ La1i @ Lsyl fgl_fnumCong @ Lsyl (iand (iand anllr anlr) anr) @ Lsyl fgl_lcEqs
				(bi2i mSetEq)))
		(theorem F fgl_fnumOf ((B V Fs Fn Fp Cpb U class))
			#"V = fg_fr Fs Fn Fp Cpb U -> (fgl_fnum B (ws_fst (ws_snd (ws_snd V))) (ws_fst (ws_snd (ws_snd (ws_snd V)))) (ws_snd (ws_snd (ws_snd (ws_snd V)))) <-> fgl_fnum B Fp Cpb U)"
			'(Lsyl fgl_fnumCong @ Lsyl (iand (iand anllr anlr) anr) fgl_frProj))
		(define (fgl-f k) (list 'Lsyl (ws-proj k 8) 'anr))
		(theorem F fgl_fnumPush ((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class))
			#"pNat B -> fgl_fnum B Fp Cpb U -> fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu -> fgl_fnum B Gp Gc Gu"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
				`(exp @ exp @ iand
					(iand
						(Lmpd ,(fgl-f 8) @ eord
							(exp @ iand (mpbird (Lsyl bNatCong (Lsyl ,(ws-proj 7 10) anr)) (La1i pZeroNat))
								(mpbird (Lsyl bNatCong (Lsyl ,(ws-proj 8 10) anr)) (La1i (pSuccNat pZeroNat))))
							(syl5 anr @ Lcom12 @ eex @ eex @ eex @ eex @ eex @ eex @ Lcom12 @ exp @ Lmpd
								(Lmpd (sylc pAddNat (Lsyl an3l @ Lsyl anlr anl) (Lsyl seq_nat @ Lsyl fg_stkSeq @ Lsyl anl @ Lsyl ,(ws-proj 1 9) anr)) (sylc fgl_lctxBd (Lsyl ,(ws-proj 2 9) anr) (Lsyl anllr @ Lsyl anlr anl)))
								@ exp @ iand
								(mpbird (Lsyl bNatCong (Lsyl ,(ws-proj 7 9) (Lsyl anr anl))) (sylc pAddNat (Lsyl anllr anr) (Lsyl fgl_stkLenNat @ Lsyl anl @ Lsyl ,(ws-proj 3 9) (Lsyl anr anl))))
								(mpbird (Lsyl bNatCong (Lsyl ,(ws-proj 8 9) (Lsyl anr anl))) (Lsyl pSuccNat (Lsyl an3l anr)))))
						(sylc fgl_leNat ,(fgl-f 5) anll)) ,(fgl-f 5))))
		(theorem F fgl_fnumStep ((M B D class) (w v u set))
			#"pNat B -> fgl_fnum B (ws_fst (ws_snd (ws_snd v))) (ws_fst (ws_snd (ws_snd (ws_snd v)))) (ws_snd (ws_snd (ws_snd (ws_snd v)))) -> fg_fstep M B D w v u -> fgl_fnum B (ws_fst (ws_snd (ws_snd u))) (ws_fst (ws_snd (ws_snd (ws_snd u)))) (ws_snd (ws_snd (ws_snd (ws_snd u))))"
			'(exp @ Lcom12 @ !! eex aux1 @ !! eex aux2 @ !! eex aux3 @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 @ !! eex aux7 @ !! eex aux8 @ !! eex aux9 @ !! eex aux10 @ Lcom12 @ exp @
				mpbird (Lsyl fgl_fnumOf (Lsyl anlr anr)) @ Lmpd (Lsyl anr anr) @ Lmpd
				(mpbid (Lsyl fgl_fnumOf (Lsyl anll anr)) (Lsyl anr anl)) @ Lsyl fgl_fnumPush
				(Lsyl anl anl)))
		(theorem F fgl_fnumStable ((M B D class) (w s set))
			#"s = fg_fr mz mz mz mz mz -> pNat B -> foldStable s (fg_frel M B D w) (fgl_fnumR B)"
			'(exp @ iand
				(!! iald z0 @ Lsyl ax_1 @ mpbird (La1i fgl_fnumAt) @ mpbird (Lsyl fgl_fnumOf anl) @ iand
					(iand (iand (La1i pZeroNat) (La1i pZeroNat)) (La1i pZeroNat))
					(word_ltI anr (Dadd11 anr)))
				(!! iald n @ !! iald m @ !! iald v @ !! iald u @ exp @ exp @ exp @ mpbird
					(La1i fgl_fnumAt) @ Lmpd (Lsyl (bi1i fgl_fFrelAt) anr) @ Lmpd
					(Lsyl (bi1i fgl_fnumAt) anllr) @ Lsyl fgl_fnumStep (Lsyl anr an3l))))
		(theorem F fg_fctxNum ((M B D class) (w set) (Fs Fn Fp Cpb U class))
			#"fg_fctx M B D w Fs Fn Fp Cpb U -> pNat B -> pNat Fp /\ pNat Cpb /\ pNat U /\ ws_le U B"
			'(!! eex aux1 @ !! eex aux3 @ !! eex aux2 @ exp @ mpbid (Lsyl fgl_fnumOf (Lsyl anlr anl)) @ Lsyl (bi1i fgl_fnumAt) @
				sylc foldInduction (Lmpd anr @ Lsyl fgl_fnumStable (Lsyl anll anl)) (Lsyl anr anl)))
		# A frame step raises both thresholds
		(define (fgl-ap f as)
			(foldl (cdr (cdr as)) (list 'sylc f (car as) (car (cdr as))) (lambda (acc x) (list 'Lmpd x acc))))
		(define (fgl-r k) (list 'Lsyl (ws-proj k 10) 'anr))
		(define (fgl-n k) (list 'Lsyl (ws-proj k 9) 'anr))
		(define (fgl-le0 x) (list 'word_ltI x (list 'Dadd11 x)))
		(define (fgl-nr nFp nCb)
			(define nLt (list 'Lsyl 'seq_nat (list 'Lsyl 'fg_stkSeq (list 'Lsyl 'anl (fgl-n 1)))))
			(define nB0 (list 'sylc 'pAddNat nFp nLt))
			(define bd (list 'Lmpd nB0 (list 'sylc 'fgl_lctxBd (fgl-n 2) nCb)))
			(define pcp (list 'Lsyl 'an3l bd)) (define pbt (list 'Lsyl 'anllr bd))
			(define nO (list 'Lsyl 'fgl_stkLenNat (list 'Lsyl 'anl (fgl-n 3))))
			(list nLt nB0 pcp pbt (list 'Lsyl 'anlr bd) (list 'Lsyl 'anr bd) nO (list 'sylc 'pAddNat pbt nO)))
		(theorem F fgl_fokNat ((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class))
			#"pNat Fp -> pNat Cpb -> (Fs = mz -> Fp = mz /\ Cpb = mz) -> fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu -> pNat Gp /\ pNat Gc /\ ws_le Fp Gp /\ ws_le Cpb Gc"
			(mm1-proof
				((lambda ()
						(mm1-lazy
							(let ((fc (list 'Lmpd (fgl-r 1) '(Lsyl anlr anl))))
								(let ((nr (fgl-nr '(Lsyl an3l anl) '(Lsyl anllr anl)))) (let ((nLt (nth 0 nr))) (let ((nB0 (nth 1 nr))) (let ((pcp (nth 2 nr))) (let ((pbt (nth 3 nr))) (let ((leCb (nth 4 nr))) (let ((leB0 (nth 5 nr))) (let ((nO (nth 6 nr))) (let ((nBtO (nth 7 nr))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) `(exp (exp (exp (Lmpd (Lsyl ,(ws-proj 8 8) anr) (eord (exp (iand (iand (iand (mpbird (Lsyl bNatCong ,(fgl-r 7)) (La1i pZeroNat)) (mpbird (Lsyl bNatCong ,(fgl-r 8)) (La1i (pSuccNat pZeroNat)))) (mpbird (sylc ws_leCong (Lsyl anl ,fc) ,(fgl-r 7)) (La1i (ordLtSuccSelf pZeroNat)))) (mpbird (sylc ws_leCong (Lsyl anr ,fc) ,(fgl-r 8)) (fgl_leSuc (La1i pZeroNat))))) (syl5 anr (Lcom12 (eex (eex (eex (eex (eex (eex (Lcom12 (exp (iand (iand (iand (mpbird (Lsyl bNatCong ,(fgl-n 7)) ,nBtO) (mpbird (Lsyl bNatCong ,(fgl-n 8)) (Lsyl pSuccNat ,pcp))) (mpbird (sylc ws_leCong (La1i mEqId) ,(fgl-n 7)) (fgl_leTr (Lsyl an3l anl) ,pbt (fgl_leTr (Lsyl an3l anl) ,nB0 (fgl_leAdd (Lsyl an3l anl) ,nLt) ,leB0) (fgl_leAdd ,pbt ,nO)))) (mpbird (sylc ws_leCong (La1i mEqId) ,(fgl-n 8)) (fgl_leTr (Lsyl anllr anl) ,pcp ,leCb (fgl_leSuc ,pcp)))))))))))))))))))))))))))))))))))
		# A frame only reads its caller's locals, labels, outer operands and record
		(theorem F fgl_fokBodyIn ((M D class) (w e set) (Fn Fp Cpb U X Gn Gp Gc G Z CP BT O Q Hi Chi class))
			#"fg_agr w e mz Hi mz Chi -> pNat Fp -> pNat Cpb -> pNat Hi -> pNat Chi -> ws_le Gp Hi -> ws_le Gc Chi -> fg_locs w (fg_lt Fn) (ws_fVars X) Fp /\ fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cpb D) w Cpb (pAdd Fp (ws_len (fg_lt Fn))) (ws_fLabels X) G Z CP BT /\ fg_seg w O (ws_fOuter X) BT /\ fg_der (ws_funcs M) (fg_lt Fn) (ws_results Fn) D (ws_jdg G (ws_fResume X) (ws_app (ws_results Gn) O) Z Q) /\ ws_le (pAdd BT Q) (fg_tb Fn Fp) /\ ws_fResume X e. fe_sub M /\ Gp = pAdd BT (ws_len (ws_fOuter X)) /\ Gc = ms CP /\ fg_frec w CP (ws_fN X) Gp Fp U (ws_fResume X) -> fg_locs e (fg_lt Fn) (ws_fVars X) Fp /\ fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cpb D) e Cpb (pAdd Fp (ws_len (fg_lt Fn))) (ws_fLabels X) G Z CP BT /\ fg_seg e O (ws_fOuter X) BT /\ fg_der (ws_funcs M) (fg_lt Fn) (ws_results Fn) D (ws_jdg G (ws_fResume X) (ws_app (ws_results Gn) O) Z Q) /\ ws_le (pAdd BT Q) (fg_tb Fn Fp) /\ ws_fResume X e. fe_sub M /\ Gp = pAdd BT (ws_len (ws_fOuter X)) /\ Gc = ms CP /\ fg_frec e CP (ws_fN X) Gp Fp U (ws_fResume X)"
			(mm1-proof
				((lambda ()
						(mm1-lazy
							(letrec ((H (lambda (k) (ws-proj (- k 1) 8))))
								(let ((nr (fgl-nr (H 3) (H 4)))) (let ((nB0 (nth 1 nr))) (let ((pcp (nth 2 nr))) (let ((pbt (nth 3 nr))) (let ((leB0 (nth 5 nr))) (let ((nO (nth 6 nr))) (let ((nBtO (nth 7 nr))) (let ((leGpHi (list 'mpbid (list 'sylc 'ws_leCong (fgl-n 7) '(La1i mEqId)) (H 7)))) (let ((leBtHi (list 'fgl_leTr pbt nBtO (list 'fgl_leAdd pbt nO) leGpHi))) (let ((leGcChi (list 'mpbid (list 'sylc 'ws_leCong (fgl-n 8) '(La1i mEqId)) (H 8)))) (let ((leCpChi (list 'fgl_leTr pcp (list 'Lsyl 'pSuccNat pcp) (list 'fgl_leSuc pcp) leGcChi))) (let ((z '(La1i pZeroNat))) (let ((n1 (fgl-ap 'fgl_locsIn (list (fgl-n 1) (H 2) (H 3) z (H 5) (fgl-le0 (H 3)) (list 'mpbird (list 'sylc 'ws_leCong (list 'Taddeq2d (list 'Lsyl 'fg_stkLen (list 'Lsyl 'anl (fgl-n 1)))) '(La1i mEqId)) (list 'fgl_leTr nB0 pbt leB0 leBtHi)))))) (let ((agr (fgl-ap 'fg_agrSub (list (H 2) z (H 5) z (H 6) nB0 pbt (H 4) pcp (fgl-le0 nB0) leBtHi (fgl-le0 (H 4)) leCpChi)))) (let ((n2 (fgl-ap 'fgl_lctxIn (list (fgl-n 2) agr (H 4) nB0)))) (let ((n3 (fgl-ap 'fgl_segIn (list (fgl-n 3) (H 2) pbt z (H 5) (fgl-le0 pbt) leGpHi)))) (let ((n9 (fgl-ap 'fgl_frecIn (list (fgl-n 9) (H 2) (fgl-le0 pcp) (list 'fgl_ltLe pcp (H 6) (list 'Lsyl 'ordLtSuccSelf pcp) leGcChi))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34) (fgl-exps 7 (fgl-conj (list n1 n2 n3 (fgl-n 4) (fgl-n 5) (fgl-n 6) (fgl-n 7) (fgl-n 8) n9)))))))))))))))))))))))))))
		(theorem F fgl_fokIn ((M B D class) (w e set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu Hi Chi class))
			#"fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu -> fg_agr w e mz Hi mz Chi -> pNat Fp -> pNat Cpb -> pNat Hi -> pNat Chi -> ws_le Gp Hi -> ws_le Gc Chi -> fg_fok M B D e Fs Fn Fp Cpb U X Gn Gp Gc Gu"
			(mm1-proof
				((lambda ()
						(mm1-lazy
							(letrec ((H (lambda (k) (list 'Lsyl (ws-proj k 8) 'anl))))
								(letrec ((a (lambda (k) (list 'Lsyl (ws-proj k 8) (ws-proj 1 8))))) (let ((z '(La1i pZeroNat))) (let ((body (fgl-ap 'fgl_fokBodyIn (list (H 2) (H 3) (H 4) (H 5) (H 6) (H 7) (H 8) 'anr)))) (let ((root (list 'iand '(Lsyl anl anr) (fgl-ap 'fgl_frecIn (list (fgl-r 10) (H 2) '(La1i (ordLtSuccSelf pZeroNat)) (list 'fgl_ltLe z (H 6) '(La1i (ordLtSuccSelf pZeroNat)) (list 'mpbid (list 'sylc 'ws_leCong (fgl-r 8) '(La1i mEqId)) (H 8)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47 aux48) (fgl-exps 7 (fgl-conj (list (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (list 'Lmpd (a 8) (list 'eord (list 'syl6 'orl (list 'exp root)) (list 'syl6 'orr (list 'anim2d (list 'eximd (list 'eximd (list 'eximd (list 'eximd (list 'eximd (list 'eximd (list 'exp body)))))))))))))))))))))))))
		# Transfer invariant of a frame context value
		(def F fgl_fagr ((FpM CbM Fs1 Fp1 Cb1 Re class) (s n v set)) wff
			#"pNat Fp1 /\ pNat Cb1 /\ (Fs1 = mz -> Fp1 = mz /\ Cb1 = mz) /\ (ws_le Fp1 FpM -> ws_le Cb1 CbM -> foldVal s Re n v)")
		(def F fgl_fagrR ((FpM CbM Re class) (s set) (dummy a b set)) class
			#"relationClass a b (fgl_fagr FpM CbM (ws_fst b) (ws_fst (ws_snd (ws_snd b))) (ws_fst (ws_snd (ws_snd (ws_snd b)))) Re s a b)")
		(theorem F fgl_fagrCong ((FpM CbM Fs1 Fp1 Cb1 Fs2 Fp2 Cb2 Re class) (s a b n v set))
			#"Fs1 = Fs2 -> Fp1 = Fp2 -> Cb1 = Cb2 -> a =s n -> b =s v -> (fgl_fagr FpM CbM Fs1 Fp1 Cb1 Re s a b <-> fgl_fagr FpM CbM Fs2 Fp2 Cb2 Re s n v)"
			'(exp @ exp @ exp @ exp @ aneqd
				(aneqd (aneqd (Lsyl bNatCong an3lr) (Lsyl bNatCong anllr))
					(imeqd (Lsyl Teqeq1 an4l) (aneqd (Lsyl Teqeq1 an3lr) (Lsyl Teqeq1 anllr))))
				(imeqd (sylc ws_leCong an3lr (La1i mEqId)) @ imeqd (sylc ws_leCong anllr (La1i mEqId)) @ bitrd
					(Lsyl foldL anlr) (Lsyl foldR anr))))
		(theorem F fgl_fagrAt ((FpM CbM Re class) (s n v set))
			#"iterEdge n v (fgl_fagrR FpM CbM Re s) <-> fgl_fagr FpM CbM (ws_fst v) (ws_fst (ws_snd (ws_snd v))) (ws_fst (ws_snd (ws_snd (ws_snd v)))) Re s n v"
			(mm1-proof
				(let* ((q '(Lsyl (bi2i mSetEq) anr)))
					(refine
						`(!! relationAt aux1 aux2
							(exp
								(Lmpd anr (Lmpd anl (Lmpd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq ,q)))) (sylc fgl_fagrCong (Lsyl ws_fstEq ,q) (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq ,q)))))))))))))
		(define (fgl-fcong eq)
			(let* ((p (list 'Lsyl 'fgl_frProj eq)))
				(list 'Lmpd 'eqidd
					(list 'Lmpd 'eqidd
						(list 'Lmpd (list 'Lsyl 'anlr p)
							(list 'sylc 'fgl_fagrCong (list 'Lsyl 'an4l p) (list 'Lsyl 'anllr p)))))))
		(theorem F fgl_fagrPush
			((M B D FpM CbM class) (w e s set) (bound n m v u set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class))
			#"fg_agr w e mz FpM mz CbM -> fgl_fagr FpM CbM Fs Fp Cpb (fg_frel M B D e) s n v -> zSucc n m -> fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu -> (fg_fok M B D e Fs Fn Fp Cpb U X Gn Gp Gc Gu -> iterEdge v u (fg_frel M B D e)) -> fgl_fagr FpM CbM (ws_cons X Fs) Gp Gc (fg_frel M B D e) s m u"
			(mm1-proof
				((lambda ()
						(mm1-lazy
							(letrec ((a (lambda (k) (ws-proj k 5))))
								(letrec ((q (lambda (k) (list 'Lsyl (ws-proj k 4) (a 2))))) (let ((kn (fgl-ap 'fgl_fokNat (list (q 1) (q 2) (q 3) (a 4))))) (letrec ((u (lambda (x) (list 'Lsyl x 'anll)))) (let ((nGp (list 'Lsyl 'an3l kn))) (let ((nGc (list 'Lsyl 'anllr kn))) (refine `(exp (exp (exp (exp (iand (iand (iand ,nGp ,nGc) (La1i (ax_mp ws_prNe absurd))) (exp (exp (Lmpd (Lmpd ,(fgl-ap 'fgl_fokIn (list (u (a 4)) (u (a 1)) (u (q 1)) (u (q 2)) (list 'sylc 'fgl_leNatR (u nGp) 'anlr) (list 'sylc 'fgl_leNatR (u nGc) 'anr) 'anlr 'anr)) ,(u (a 5))) (Lmpd ,(u (a 3)) (Lsyl foldSucc (Lmpd (fgl_leTr ,(u (q 2)) ,(u nGc) ,(u (list 'Lsyl 'anr kn)) anr) (Lmpd (fgl_leTr ,(u (q 1)) ,(u nGp) ,(u (list 'Lsyl 'anlr kn)) anlr) ,(u (q 4))))))))))))))))))))))))))
		(theorem F fgl_fagrStep ((M B D FpM CbM class) (w e s set) (bound n m v u set))
			#"fg_agr w e mz FpM mz CbM -> fgl_fagr FpM CbM (ws_fst v) (ws_fst (ws_snd (ws_snd v))) (ws_fst (ws_snd (ws_snd (ws_snd v)))) (fg_frel M B D e) s n v -> zSucc n m -> fg_fstep M B D w v u -> fgl_fagr FpM CbM (ws_fst u) (ws_fst (ws_snd (ws_snd u))) (ws_fst (ws_snd (ws_snd (ws_snd u)))) (fg_frel M B D e) s m u"
			(mm1-proof
				(let* ((g (lambda (k) (list 'Lsyl (ws-proj k 3) 'anl))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(list 'exp
							(list 'exp
								(list 'Lcom12 (fgl-eexs 10 (list 'Lcom12 (list 'exp (list 'mpbird (fgl-fcong '(Lsyl anlr anr)) (list 'Lmpd (list 'exp (list 'Lsyl '(bi2i fgl_fFrelAt) (fgl-iexs 10 '(iand (iand (Lsyl (Lsyl anll anr) anl) (Lsyl (Lsyl anlr anr) anl)) anr)))) (list 'Lmpd '(Lsyl anr anr) (list 'Lmpd (g 3) (list 'Lmpd (list 'mpbid (fgl-fcong '(Lsyl anll anr)) (g 2)) (list 'Lsyl 'fgl_fagrPush (g 1)))))))))))))))))
		(theorem F fgl_fagrStable ((M B D FpM CbM class) (w e s set))
			#"s = fg_fr mz mz mz mz mz -> fg_agr w e mz FpM mz CbM -> foldStable s (fg_frel M B D w) (fgl_fagrR FpM CbM (fg_frel M B D e) s)"
			`(exp @ iand
				(!! iald z0 @ exp @ mpbird (La1i fgl_fagrAt) @ mpbird ,(fgl-fcong '(Lsyl anl anl)) @ iand
					(iand (iand (La1i pZeroNat) (La1i pZeroNat)) (La1i (ax_mp (iani mEqId mEqId) ax_1)))
					(a1d @ a1d @ Lsyl foldZero anr))
				(!! iald n @ !! iald m @ !! iald v @ !! iald u @ exp @ exp @ exp @ mpbird
					(La1i fgl_fagrAt) @ Lmpd (Lsyl (bi1i fgl_fFrelAt) anr) @ Lmpd anlr @ Lmpd
					(Lsyl (bi1i fgl_fagrAt) anllr) @ Lsyl fgl_fagrStep (Lsyl anr an3l))))
		(theorem F fg_fctxAgr ((M B D class) (w e set) (Fs Fn Fp Cpb U class))
			#"fg_fctx M B D w Fs Fn Fp Cpb U -> fg_agr w e mz Fp mz Cpb -> fg_fctx M B D e Fs Fn Fp Cpb U"
			(mm1-proof
				(let*
					((lg
							(list 'mpbid (fgl-fcong '(Lsyl anlr anl))
								'(Lsyl (bi1i fgl_fagrAt) (sylc foldInduction (Lmpd anr (Lsyl fgl_fagrStable (Lsyl anll anl))) (Lsyl anr anl))))))
					(let* ((q (lambda (k) (list 'Lsyl (ws-proj k 4) lg))))
						(refine
							`(!! eex aux3
								(!! eex aux2 (!! eex aux1 (exp (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (Lsyl anll anl) (Lsyl anlr anl)) (Lmpd (fgl_leId ,(q 2)) (Lmpd (fgl_leId ,(q 1)) ,(q 4))))))))))))))))))
