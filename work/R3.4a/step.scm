# Transpiled once from R3.4a/step.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a step)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a defs) F) R3.4a/defs:)
		(prefix (only (R3.2.3 bk dcell) F) R3.2.3/bk/dcell:)
		(prefix (only (R3.1.2 fe valid) F) R3.1.2/fe/valid:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.1.2 fe valid) fev-by)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(prefix (only (R3.2.3 bk bkScong) bkSc-tab) bkScong:)
		(only (R3.2.3 bk bkScong) bkSc-c bkSc-cong bkSc-lemma bkSc-w))
	(export F bkSc-tab r34t-mkpool r34t-pfresh r34t-cong)
	(begin
		(define F (unit "R3.4a/step"))
		# bkScong's table
		(define bkSc-tab bkScong:bkSc-tab)
		(import-unit F R3.4a/defs:F)
		(import-unit F R3.2.3/bk/dcell:F)
		(import-unit F R3.1.2/fe/valid:F)
		# Setness: projections, successor, states, blocks
		(theorem F r34t_fstIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_fst X = a"
			(fresh
				'(!! iald z @ syl6bbr mMember @ ibid
					(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
						Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
						(Lsyl memREq @ anld @ sylc opInject
							(mpbid
								(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
								(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
					(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
						Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr))))
		(theorem F r34t_fstNone ((X class) (bound x a b set))
			#"~ E. x E. a E. b (x = X /\ zOp a b x) -> bk_fst X = mz"
			(fresh
				'(!! iald z @ binthd
					(ax_mp
						(Lsyl (!! eximi x @ !! eximi a @ !! eximi b anl)
							(bi1i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq)) con3)
					(La1i mNoBits))))
		(theorem F r34t_fstS ((X class)) #"ir_isSet (bk_fst X)"
			(fresh
				'(cases
					(!! eex x @ !! eex a @ !! eex b @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl)
						(opsSym @ Lsyl r34t_fstIs anr))
					(!! opsUseZero e @ !! put y @ exp @ mEqTrd (Lsyl (bi2i mSetEq) anl) @ mEqTrd
						(Lsyl mZeroBridge anrr) (opsSym @ Lsyl r34t_fstNone anrl)))))
		(theorem F r34t_sndS ((X class)) #"ir_isSet (bk_snd X)"
			(fresh 'bkS_TsndSet))
		(theorem F r34t_msS ((A class)) #"ir_isSet A -> ir_isSet (ms A)"
			(fresh
				'(!! eex a @ !! opsUse b (La1i successorExists) @ Lsyl (!! iex b) @ mEqTrd
					(Lsyl mSuccBridge anr) (mSuccEqd anl))))
		(theorem F r34t_stS ((B W I class))
			#"ir_isSet B -> ir_isSet W -> ir_isSet I -> ir_isSet (r34_st B W I)"
			'(exp @ exp @ sylc ir_pairIsSet anll (sylc ir_pairIsSet anlr anr)))
		(theorem F r34t_S0S () #"ir_isSet fe_S0"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34t_tmplS ((M C class)) #"ir_isSet (fe_tmpl M C)"
			(mm1-proof (fev-by '(fev_ifS _ _))))
		(theorem F r34t_blkS ((M C class)) #"ir_isSet C -> ir_isSet (r34_blk M C)"
			'(Lcom12 ir_pairIsSet (ir_pairIsSet r34t_S0S r34t_tmplS)))
		(theorem F r34t_s1S ((C class)) #"ir_isSet (r34_s1 C)"
			'fev_setS)
		(theorem F r34t_s2S ((C class)) #"ir_isSet (r34_s2 C)"
			'(fev_ifS fev_setS r34t_s1S))
		(theorem F r34t_s3S ((C class)) #"ir_isSet (r34_s3 C)"
			'(fev_ifS fev_setS r34t_s1S))
		(theorem F r34t_s4S ((C class)) #"ir_isSet (r34_s4 C)"
			'(fev_ifS fev_setS r34t_s1S))
		(theorem F r34t_pushS ((C W class)) #"ir_isSet W -> ir_isSet (r34_push C W)"
			'(Lsyl (ir_pairIsSet r34t_s1S) @ Lsyl (ir_pairIsSet r34t_s2S) @ Lsyl (ir_pairIsSet r34t_s3S)
				(ir_pairIsSet r34t_s4S)))
		(theorem F r34t_ffst ((A B class)) #"ir_isSet A -> ir_isSet B -> bk_fst (ir_pair A B) = A"
			(fresh
				'(exp @ !! ir_use a anl @ !! ir_use b (Lsyl anr anl) @ mEqTrd
					(Lsyl bkS_ffstCong (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anl)) (Lsyl ir_eqcom anr)))
					(mEqTrd (La1i (bkS_ffst ir_setIsSet ir_setIsSet)) (Lsyl anr anl)))))
		(theorem F r34t_fsnd ((A B class)) #"ir_isSet A -> ir_isSet B -> bk_snd (ir_pair A B) = B"
			(fresh
				'(exp @ !! ir_use a anl @ !! ir_use b (Lsyl anr anl) @ mEqTrd
					(Lsyl bkS_fsndCong (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anl)) (Lsyl ir_eqcom anr)))
					(mEqTrd (La1i (bkS_fsnd ir_setIsSet ir_setIsSet)) anr))))
		# Projections of a state
		(theorem F pub r34_stB ((B W I class))
			#"ir_isSet B -> ir_isSet W -> ir_isSet I -> r34_B (r34_st B W I) = B"
			'(exp @ exp @ sylc r34t_ffst anll (sylc ir_pairIsSet anlr anr)))
		(theorem F pub r34_stW ((B W I class))
			#"ir_isSet B -> ir_isSet W -> ir_isSet I -> r34_W (r34_st B W I) = W"
			'(exp @ exp @ mEqTrd (Lsyl bkS_ffstCong (sylc r34t_fsnd anll (sylc ir_pairIsSet anlr anr)))
				(sylc r34t_ffst anlr anr)))
		(theorem F pub r34_stI ((B W I class))
			#"ir_isSet B -> ir_isSet W -> ir_isSet I -> r34_I (r34_st B W I) = I"
			'(exp @ exp @ mEqTrd (Lsyl bkS_fsndCong (sylc r34t_fsnd anll (sylc ir_pairIsSet anlr anr)))
				(sylc r34t_fsnd anlr anr)))
		(theorem F r34t_nextS ((M U class)) #"ir_isSet U -> ir_isSet (r34_next M U)"
			'(fev_ifSd
				(a1d @ fev_ifSd
					(La1i @ La1i @ r34t_stS r34t_fstS (ir_pairIsSet fev_setS ir_czIsSet) (r34t_msS r34t_sndS))
					(a1d Lid))
				(La1i @ La1i @ fev_ifS (r34t_stS r34t_fstS r34t_sndS r34t_sndS)
					(r34t_stS (ir_pairIsSet (r34t_blkS r34t_fstS) r34t_fstS) (r34t_pushS r34t_sndS) r34t_sndS))))
		# Congruences
		(theorem F r34t_addEq0 ((A B C class)) #"A = C -> pAdd A B = pAdd C B"
			'(Lcom12 pAddEq mEqId))
		(theorem F r34t_addEq1 ((A B D class)) #"B = D -> pAdd A B = pAdd A D"
			'(pAddEq mEqId))
		(theorem F r34t_mulEq0 ((A B C class)) #"A = C -> pMul A B = pMul C B"
			'(Lcom12 pMulEq mEqId))
		(theorem F r34t_mulEq1 ((A B D class)) #"B = D -> pMul A B = pMul A D"
			'(pMulEq mEqId))
		(theorem F r34t_prEq0 ((A B C class)) #"A = C -> ws_pr A B = ws_pr C B"
			'(Lcom12 ws_prEq mEqId))
		(theorem F r34t_prEq1 ((A B D class)) #"B = D -> ws_pr A B = ws_pr A D"
			'(ws_prEq mEqId))
		(theorem F r34t_atEq1 ((S I J class)) #"I = J -> ws_at S I = ws_at S J"
			'(ws_atEq mEqId))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'pAdd 'r34t_addEq0 'r34t_addEq1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'pMul 'r34t_mulEq0 'r34t_mulEq1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_pr 'r34t_prEq0 'r34t_prEq1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_at mm1-undef 'r34t_atEq1))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_fst 'ws_fstEq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_snd 'ws_sndEq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_pred 'ws_predEq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_len 'ws_lenEq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ws_cost 'ws_costEq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ms 'Tsuceq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'paLT 'word_ltCongL 'ordLtCongR))
		(theorem F r34t_fnEq ((M Xc Yc class)) #"Xc = Yc -> fe_fn M Xc = fe_fn M Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'fe_fn 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'fe_fn mm1-undef 'r34t_fnEq))
		# `fresh` with set dummies cycling through a pool: MMB allows 55 bound variables
		(define (r34t-mkpool k)
			(if (= k 0) '()
				(cons (mm1-dummy (string->symbol (string-append "auy" (mm1-string k))) 'set)
					(r34t-mkpool (- k 1)))))
		(define (r34t-pfresh pf)
			(mm1-lazy
				(tac-bind (mm1-refine pf)
					(lambda (%_)
						(let ((pool (r34t-mkpool 30)))
							(tac-bind (mm1-ref! 0)
								(lambda (n) (tac-bind (mm1-get-mvars) (lambda (%v22) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v12) (tac-return (+ %v12 1)))) (lambda (%v13) (mm1-set! n %v13))) (lambda (%_) (tac-bind (let ((%m13 v)) (cond ((mm1-mvar? %m13) (let* ((s (mm1-mvar-sort %m13))) (if (mm1-equal? s 'set) (tac-bind (tac-bind (mm1-get! n) (lambda (%v15) (tac-return (modulo %v15 30)))) (lambda (%v16) (tac-return (nth %v16 pool)))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v17) (tac-return (mm1-string %v17)))) (lambda (%v18) (tac-return (string-append "auz" %v18)))) (lambda (%v19) (tac-return (string->symbol %v19)))) (lambda (%v20) (tac-return (mm1-dummy %v20 s))))))) (else (mm1-error "match: no arm matches" %m13)))) (lambda (%v21) (mm1-set! v %v21)))))))) %v22))))))))))
		(define (r34t-cong bkSc-tab f i)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (mm1-get-decl f)
							(lambda (%m26)
								(cond ((and (mm1-pair? %m26) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26)))) (let* ((bis (car (cdr (cdr %m26))))) (tac-return bis))) (else (mm1-error "match: no arm matches" %m26)))))
						(lambda (%v28) (tac-return (map (lambda (bi) (car bi)) %v28))))
					(lambda (args)
						(tac-bind (sem-unfold f args)
							(lambda (body)
								(let ((vs (list (list (nth i args) 'Lid)))) (tac-bind (tac-bind (mm1-get-decl f) (lambda (%m28) (cond ((and (mm1-pair? %m28) (mm1-pair? (cdr %m28)) (mm1-pair? (cdr (cdr %m28))) (mm1-pair? (cdr (cdr (cdr %m28)))) (mm1-pair? (car (cdr (cdr (cdr %m28))))) (mm1-equal? (car (car (cdr (cdr (cdr %m28))))) 'wff)) (bkSc-w bkSc-tab body vs)) (#true (bkSc-c bkSc-tab body vs)) (else (mm1-error "match: no arm matches" %m28))))) (lambda (%v30) (r34t-pfresh %v30))))))))))
		(theorem F r34t_tmplEq ((M A B class)) #"A = B -> fe_tmpl M A = fe_tmpl M B"
			(mm1-proof (tac-bind (ws-cc '(fe_tmpl M A) 'A) (lambda (%v31) (r34t-pfresh %v31)))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'fe_tmpl mm1-undef 'r34t_tmplEq))
		(theorem F r34t_blkEq ((M Xc Yc class)) #"Xc = Yc -> r34_blk M Xc = r34_blk M Yc"
			(mm1-proof (r34t-cong bkSc-tab 'r34_blk 1)))
		(theorem F r34t_pushEq ((W Xc Yc class)) #"Xc = Yc -> r34_push Xc W = r34_push Yc W"
			(mm1-proof (r34t-cong bkSc-tab 'r34_push 0)))
		(theorem F r34t_pushEqW ((C Xc Yc class)) #"Xc = Yc -> r34_push C Xc = r34_push C Yc"
			(mm1-proof (r34t-cong bkSc-tab 'r34_push 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'r34_blk mm1-undef 'r34t_blkEq))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'r34_push 'r34t_pushEq 'r34t_pushEqW))
		(theorem F r34t_nextEq ((M Xc Yc class)) #"Xc = Yc -> r34_next M Xc = r34_next M Yc"
			(mm1-proof (r34t-cong bkSc-tab 'r34_next 1)))
		# The step relation
		(theorem F pub r34_RAt ((M class) (u v set)) #"iterEdge u v (r34_R M) <-> v = r34_next M u"
			(fresh
				'(!! relationAt a b @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
					(Lsyl r34t_nextEq (Lsyl (bi2i mSetEq) anl)))))
		(theorem F pub r34_Rfun ((M class)) #"rightUnique (r34_R M)"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4
					(Lsyl (bi1i r34_RAt) anl) (Lsyl (bi1i r34_RAt) anr))))
		(theorem F pub r34_Rtot ((M class)) #"totalEdge (r34_R M)"
			(fresh '(!! ax_gen v @ mpbir (!! exeqi w r34_RAt) (r34t_nextS ir_setIsSet))))
		(theorem F pub r34_nextP ((M U class))
			#"r34_W U = cz -> paLT (r34_I U) (ws_len (ws_funcs M)) -> r34_next M U = r34_st (r34_B U) (ir_pair (fe_set (ws_body (fe_fn M (r34_I U)))) cz) (ms (r34_I U))"
			'(exp @ mEqTrd (Lsyl ws_ifT anl) (Lsyl ws_ifT anr)))
		(theorem F pub r34_nextS ((M U class)) #"r34_done M U -> r34_next M U = U"
			'(mEqTrd (Lsyl ws_ifT anl) (Lsyl ws_ifF anr)))
		(theorem F pub r34_nextD ((M U class))
			#"~ r34_W U = cz -> r34_seen (r34_B U) (bk_fst (r34_W U)) -> r34_next M U = r34_st (r34_B U) (bk_snd (r34_W U)) (r34_I U)"
			'(exp @ mEqTrd (Lsyl ws_ifF anl) (Lsyl ws_ifT anr)))
		(theorem F pub r34_nextA ((M U class))
			#"~ r34_W U = cz -> ~ r34_seen (r34_B U) (bk_fst (r34_W U)) -> r34_next M U = r34_st (ir_pair (r34_blk M (bk_fst (r34_W U))) (r34_B U)) (r34_push (bk_fst (r34_W U)) (bk_snd (r34_W U))) (r34_I U)"
			'(exp @ mEqTrd (Lsyl ws_ifF anl) (Lsyl ws_ifF anr)))
		# Lists: the head and the shifted tail of a pair
		(theorem F r34t_nthHead ((X B class)) #"ir_isSet X -> ir_isSet B -> bk_nth (ir_pair X B) mz X"
			(fresh
				'(exp @ !! ir_use l (sylc ir_pairIsSet anl anr) @ Lmpd
					(Lmpd anr @ sylc ir_pairOpC (Lsyl anl anl) (Lsyl anr anl)) @ Lcom12 @ !! eex a @ !! eex c
					@ Lcom12 @ exp @ mpbid (Lsyl bkS_LnthCongL (Lsyl anr anl)) @ mpbid
					(Lsyl bkS_LnthCongX (Lsyl anll anr)) @ Lsyl bkS_nthZero (Lsyl anr anr))))
		(theorem F r34t_nthCons ((X B J Y class))
			#"ir_isSet X -> ir_isSet B -> bk_nth B J Y -> bk_nth (ir_pair X B) (ms J) Y"
			(fresh
				'(exp @ exp @ !! ir_use l (sylc ir_pairIsSet anll anlr) @ Lmpd
					(Lmpd anr @ sylc ir_pairOpC (Lsyl anll anl) (Lsyl anlr anl)) @ Lcom12 @ !! eex a @ !! eex
					c @ Lcom12 @ exp @ mpbid (Lsyl bkS_LnthCongL (Lsyl anr anl)) @ mpbird
					(sylc bkS_nthSucc (Lsyl bkS_snthNat (Lsyl anr (Lsyl anl anl))) (Lsyl anr anr)) @ mpbird
					(Lsyl bkS_LnthCongL (Lsyl anlr anr)) (Lsyl anr (Lsyl anl anl)))))
		(theorem F pub r34_seenMono ((X B C class))
			#"ir_isSet X -> ir_isSet B -> r34_seen B C -> r34_seen (ir_pair X B) C"
			(fresh
				'(exp @ exp @ Lmpd anr @ !! opsElim j @ !! opsElim s @ !! opsElim t @ exp @ !! ir_use m
					(La1i (r34t_msS ir_setIsSet)) @ Lsyl (!! iex m) @ Lsyl (!! iex s) @ Lsyl (!! iex t) @
					mpbird (Lsyl bkS_LnthCongJ anr) (Lmpd anlr @ sylc r34t_nthCons an4l an3lr))))
		(theorem F pub r34_seenNew ((M B C class))
			#"ir_isSet C -> ir_isSet B -> r34_seen (ir_pair (r34_blk M C) B) C"
			(fresh
				'(exp @ !! opsUseZero e @ !! ir_use s (La1i r34t_S0S) @ !! ir_use t (La1i r34t_tmplS) @ Lsyl
					(!! iex e) @ Lsyl (!! iex s) @ Lsyl (!! iex t) @ mpbird
					(Lsyl bkS_LnthCongJ (Lsyl mZeroBridge anllr)) @ mpbird
					(Lsyl bkS_LnthCongX (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anlr anr))) @ sylc
					r34t_nthHead (Lsyl r34t_blkS (Lsyl anl an3l)) (Lsyl anr an3l))))
		# Successors
		(theorem F r34t_ifI ((p wff) (A B class) (d set)) #"p /\ d = A -> d = ws_if p A B"
			'(mEqTrd anr (Lsyl ir_eqcom (Lsyl ws_ifT anl))))
		(theorem F r34t_ifE ((p wff) (A B class) (d set)) #"d = ws_if p A B -> (p /\ d = A) \/ d = B"
			'(casesd (exp @ Lsyl orl @ iand anr (mEqTrd anl (Lsyl ws_ifT anr)))
				(exp @ Lsyl orr @ mEqTrd anl (Lsyl ws_ifF anr))))
		(theorem F pub r34_succIff ((c d set))
			#"fe_succ c d <-> d = r34_s1 c \/ d = r34_s2 c \/ d = r34_s3 c \/ d = r34_s4 c"
			(fresh
				(begin (define A1 '(Lsyl orl (Lsyl orl orl))) (define A2 '(Lsyl orl (Lsyl orl orr)))
					(define A3 '(Lsyl orl orr))
					`(ibii
						(eori (eori (eori ,A1 (Lsyl ,A2 r34t_ifI)) (Lsyl ,A3 r34t_ifI)) (Lsyl orr r34t_ifI))
						(eori (eori (eori ,A1 (Lsyl (eori ,A2 ,A1) r34t_ifE)) (Lsyl (eori ,A3 ,A1) r34t_ifE))
							(Lsyl (eori orr ,A1) r34t_ifE))))))
		# Runs: a run reaching a stopped state stays there, so two runs reaching stopped states end in the same state
		(def F local r34t_Q ((M class) (z m w set) (dummy n s set)) wff
			#"foldVal z (r34_R M) m w /\ A. n A. s ((paLT n m \/ n = m) -> foldVal z (r34_R M) n s -> r34_done M s -> w = s)")
		(def F local r34t_P ((M class) (z set) (dummy a b set)) class #"relationClass a b (r34t_Q M z a b)")
		(theorem F r34t_QCong ((M class) (z a b c d set))
			#"a =s c -> b =s d -> (r34t_Q M z a b <-> r34t_Q M z c d)"
			(fresh
				'(exp @ aneqd (bitrd (Lsyl foldL anl) (Lsyl foldR anr)) @ !! aleqd n @ !! aleqd s @ imeqd
					(oreqd (Lsyl ordLtCongR (Lsyl (bi2i mSetEq) anl)) (Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)))
					(imeq2d @ imeq2d @ Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))
		(theorem F r34t_PAt ((M class) (z m w set)) #"iterEdge m w (r34t_P M z) <-> r34t_Q M z m w"
			(fresh '(!! relationAt a b r34t_QCong)))
		(theorem F r34t_stable ((M class) (z set)) #"foldStable z (r34_R M) (r34t_P M z)"
			(fresh
				(begin (define FUN '(ax_mp r34_Rfun bkS_LfunR))
					(define PN2 '(Lsyl indNatCv (Lsyl bkS_LfoldFin (Lsyl anlr anl))))
					(define ZE '(Lsyl an3l anl))
					(define C0LT
						`(exp
							(sylc absurd (Lsyl ordZeroLeast ,PN2)
								(mpbid (Lsyl ordLtCongR (Lsyl mZeroBridge ,ZE)) anr))))
					(define C0EQ
						`(exp
							(Lsyl (bi2i mSetEq)
								(Lmpd (mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl anlr anl)) (Lsyl ,FUN (Lsyl foldZero ,ZE))))))
					(define BASE
						`(!! ax_gen e
							(Lsyl (bi2i r34t_PAt)
								(iand foldZero (!! iald n2 (!! iald s (exp (exp (exp (Lmpd anllr (eord ,C0LT ,C0EQ)))))))))))
					(define (G1 x) `(Lsyl ,x (Lsyl an3l anl))) (define QNV '(Lsyl (bi1i r34t_PAt) anll))
					(define FOLDMW `(Lmpd anr (sylc foldSucc (Lsyl anl ,QNV) anlr)))
					(define PN (G1 `(Lsyl indNatCv (Lsyl bkS_LfoldFin (Lsyl anl ,QNV)))))
					(define LT2 `(mpbid (Lsyl ordLtCongR ,(G1 '(Lsyl mSuccBridge anlr))) anr))
					(define LTEQ `(mpbid (sylc bkS_TltSucc ,PN2 ,PN) ,LT2))
					(define QI (G1 `(Lsyl (!! eal s) (Lsyl (!! eal n2) (Lsyl anr ,QNV)))))
					(define VS `(Lmpd (Lsyl anr anl) (Lmpd (Lsyl anlr anl) (Lmpd ,LTEQ ,QI))))
					(define CLT
						`(exp
							(mEqTrd ,(G1 '(Lsyl (bi1i r34_RAt) anr))
								(mEqTrd (Lsyl r34t_nextEq ,VS) (Lsyl r34_nextS (Lsyl anr anl))))))
					(define FMW (G1 FOLDMW))
					(define CEQ
						`(exp
							(Lsyl (bi2i mSetEq)
								(Lmpd (mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl anlr anl)) (Lsyl ,FUN ,FMW)))))
					(define STEP
						`(!! ax_gen n
							(!! ax_gen m
								(!! ax_gen v (!! ax_gen w (exp (exp (Lsyl (bi2i r34t_PAt) (iand ,FOLDMW (!! iald n2 (!! iald s (exp (exp (exp (Lmpd anllr (eord ,CLT ,CEQ))))))))))))))))
					`(iani ,BASE ,STEP))))
		(theorem F r34t_runQ ((M class) (z n v set)) #"foldVal z (r34_R M) n v -> r34t_Q M z n v"
			'(Lsyl (bi1i r34t_PAt) (foldInduction r34t_stable)))
		(theorem F r34t_uniq ((M class) (bound z n s m t set))
			#"foldVal z (r34_R M) n s -> r34_done M s -> foldVal z (r34_R M) m t -> r34_done M t -> s = t"
			(fresh
				(begin (define PN '(Lsyl indNatCv (Lsyl bkS_LfoldFin an3l)))
					(define PM '(Lsyl indNatCv (Lsyl bkS_LfoldFin anlr)))
					(define QMI
						'(Lsyl (!! eal s) (Lsyl (!! eal n) (Lsyl anr (Lsyl r34t_runQ (Lsyl anlr anl))))))
					(define QNI
						'(Lsyl (!! eal t) (Lsyl (!! eal m) (Lsyl anr (Lsyl r34t_runQ (Lsyl an3l anl))))))
					(define CA
						`(exp
							(Lsyl ir_eqcom
								(Lmpd (Lsyl anllr anl) (Lmpd (Lsyl an3l anl) (Lmpd (Lsyl orcom anr) ,QMI))))))
					(define CB `(exp (Lmpd (Lsyl anr anl) (Lmpd (Lsyl anlr anl) (Lmpd (Lsyl orl anr) ,QNI)))))
					`(exp (exp (exp (Lmpd (sylc bkS_Ltri ,PM ,PN) (eord ,CA ,CB))))))))
		(theorem F r34t_fin ((M class) (bound z n s set))
			#"z = r34_z0 -> foldVal z (r34_R M) n s -> r34_done M s -> r34_fin M = s"
			(fresh
				'(exp @ exp @ !! iald x @ ibid
					(syl5
						(bi1i @ !! mBeta y @ !! exeqd z2 @ !! exeqd n2 @ !! exeqd s2 @ aneq2d @ aneq2d elemEq)
						@ Lcom12 @ !! eex z2 @ !! eex n2 @ !! eex s2 @ Lcom12 @ exp @ Lsyl (bi2i mMember) @
						mpbid
						(Lsyl elemEq2 @ Lsyl (bi1i mSetEq) @ Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lmpd
							(Lsyl anrl anr) @ Lsyl r34t_uniq @ mpbid
							(Lsyl bkS_LfoldBase @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4 (Lsyl anll anr)
								(Lsyl anll anl)) (Lsyl anlr anr)) (Lsyl anrr anr))
					(syl6 (bi2i @ !! mBeta y @ !! exeqd z @ !! exeqd n @ !! exeqd s @ aneq2d @ aneq2d elemEq)
						@ exp @ Lsyl (!! iex z) @ Lsyl (!! iex n) @ Lsyl (!! iex s) @ iand
						(iand (Lsyl anll anl) (Lsyl anlr anl)) (iand (Lsyl anr anl) (Lsyl (bi1i mMember) anr))))))
		# Lists: cons, tail, bounds
		(theorem F r34t_listCongL ((N Xc Yc class)) #"Xc = Yc -> (bk_list Xc N <-> bk_list Yc N)"
			(mm1-proof (r34t-cong bkSc-tab 'bk_list 0)))
		(theorem F r34t_listCongN ((L Xc Yc class)) #"Xc = Yc -> (bk_list L Xc <-> bk_list L Yc)"
			(mm1-proof (r34t-cong bkSc-tab 'bk_list 1)))
		(theorem F r34t_listSelf ((L N class)) #"bk_list L N -> bk_list L (bk_len L)"
			'(mpbird (Lsyl r34t_listCongN bkS_listLen) Lid))
		(theorem F r34t_dropCons ((X L N class) (a set))
			#"ir_isSet X -> ir_isSet L -> pNat N -> (bk_drop (ir_pair X L) (ms N) a <-> bk_drop L N a)"
			(fresh
				'(exp @ exp @ !! ir_use l (sylc ir_pairIsSet anll anlr) @ Lmpd
					(Lmpd anr @ sylc ir_pairOpC (Lsyl anll anl) (Lsyl anlr anl)) @ Lcom12 @ !! eex x @ !! eex
					r @ Lcom12 @ exp @ bitr3d (Lsyl bkS_LdropCongL (Lsyl anr anl))
					(bitrd (Lsyl bkS_LshGet (sylc bkS_LshInd (Lsyl anr anr) (Lsyl anr (Lsyl anl anl))))
						(Lsyl bkS_LdropCongL (Lsyl anlr anr))))))
		(theorem F r34t_nthSuccP ((X L K D class))
			#"ir_isSet X -> ir_isSet L -> pNat K -> (bk_nth (ir_pair X L) (ms K) D <-> bk_nth L K D)"
			(fresh
				'(exp @ exp @ !! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d @ Lmpd anr
					(sylc r34t_dropCons anll anlr))))
		(theorem F r34t_listCons ((X L N class))
			#"ir_isSet X -> ir_isSet L -> bk_list L N -> bk_list (ir_pair X L) (ms N)"
			(fresh
				'(exp @ exp @ iand (Lsyl pSuccNat (Lsyl anl anr)) @ Lmpd (Lsyl anr anr) @ !! eximd l @ anim1d
					@ bi2d @ Lmpd (Lsyl anl anr) (sylc r34t_dropCons anll anlr))))
		(theorem F r34t_nthLt ((L N J X class)) #"bk_list L N -> bk_nth L J X -> paLT J N"
			(fresh
				(begin (define (C2 x) `(Lsyl ,x (Lsyl anl anl))) (define PN (C2 '(Lsyl anl (Lsyl anl anl))))
					(define PJ (C2 '(Lsyl bkS_snthNat (Lsyl anr anl)))) (define DROPl '(Lsyl anll anr))
					(define NZl '(Lsyl opNonEmpty (Lsyl anr anr)))
					(define (OPEN body)
						`(exp
							(Lmpd (Lsyl anr (Lsyl anl anl))
								(!! opsElim l0 (exp (Lmpd (Lsyl anr (Lsyl anl anl)) (!! opsElim l1 (!! opsElim r1 (!! opsElim x1 (exp ,body))))))))))
					(define EQ
						(OPEN
							`(sylc absurd ,NZl
								(mpbird (Lsyl emptyCong (Lsyl (bi1i mSetEq) (sylc bkS_dropFun (mpbid (Lsyl bkS_LdropCongJ (Lsyl anr anll)) ,DROPl) (Lsyl anl anlr)))) (Lsyl anr anlr)))))
					(define GT
						(OPEN
							`(sylc absurd
								(Lmpd (Lsyl anl anlr) (Lmpd (Lsyl anr anll) (Lmpd ,DROPl (sylc bkS_LpreNo ,PN ,PJ))))
								(Lsyl anr anlr))))
					`(exp
						(Lmpd (sylc bkS_Ltri (Lsyl anl anl) (Lsyl bkS_snthNat anr)) (eord (eord ,EQ idd) ,GT))))))
		(theorem F r34t_listCz () #"bk_list cz mz"
			(fresh
				'(ax_mp emptySet @ !! eex e @ iand (La1i pZeroNat) @ Lsyl (!! iex e) @ iand
					(Lsyl (bi2i bkS_dropZero) (bi1i ir_emptyCz)) Lid)))
		(theorem F r34t_nthCz ((J D class)) #"~ bk_nth cz J D"
			'(inot @ sylc absurd (Lsyl ordZeroLeast bkS_snthNat) (r34t_nthLt r34t_listCz)))
		(theorem F r34t_natCase ((N class) (bound k set))
			#"pNat N -> N = mz \/ E. k (finiteNat k /\ N = ms k)"
			(fresh
				'(!! interpInd x y (oreqd Teqeq1 (!! exeqd k @ aneq2d Teqeq1))
					(oreqd Teqeq1 (!! exeqd k @ aneq2d Teqeq1)) (oreqd Teqeq1 (!! exeqd k @ aneq2d Teqeq1))
					(oreqd Teqeq1 (!! exeqd k @ aneq2d Teqeq1)) (orl mEqId)
					(a1d @ Lsyl orr @ !! put k @ exp @ iand
						(mpbird (Lsyl opsFiniteEq anl) (Lsyl bkS_Tfin anr))
						(mSuccEqd (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)))))))
		(theorem F r34t_nthPair ((X L J D class) (bound k set))
			#"ir_isSet X -> ir_isSet L -> bk_nth (ir_pair X L) J D -> (J = mz /\ D = X) \/ E. k (finiteNat k /\ (J = ms k /\ bk_nth L k D))"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl r34t_natCase (Lsyl bkS_snthNat anr)) @ eord
					(exp @ Lsyl orl @ iand anr @ sylc bkS_nthFun (Lsyl anr anl)
						(mpbird (Lsyl bkS_LnthCongJ anr) (sylc r34t_nthHead (Lsyl anll anl) (Lsyl anlr anl))))
					(syl6 orr @ !! eximd k @ exp @ iand (Lsyl anl anr) @ iand (Lsyl anr anr) @ mpbid
						(Lmpd (Lsyl indNatCv (Lsyl anl anr))
							(sylc r34t_nthSuccP (Lsyl anll anl) (Lsyl anlr anl)))
						(mpbid (Lsyl bkS_LnthCongJ (Lsyl anr anr)) (Lsyl anr anl))))))))
