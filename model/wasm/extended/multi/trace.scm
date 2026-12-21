# Transpiled once from R2.2-zf.2a/multi/trace.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended multi trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended multi program) F) model/wasm/extended/multi/program:)
		(only (model wasm core cong) ws-cw ws-unfold))
	(export F ws-mvnat ws-mvseq ws-mvset ws-mvpath ws-mvadd ws-mvnum ws-mvarm)
	(begin
		(define F (unit "model/wasm/extended/multi/trace"))
		(import-unit F model/wasm/extended/multi/program:F)
		(define (ws-mvnat e)
			(mm1-lazy
				(let ((%m3 e))
					(cond ((and (pair? %m3) (equal? (car %m3) 'mz) (null? (cdr %m3))) (tac-return 'pZeroNat))
						((and (pair? %m3) (equal? (car %m3) 'ms) (pair? (cdr %m3)) (null? (cdr (cdr %m3))))
							(let* ((a (car (cdr %m3))))
								(tac-bind (ws-mvnat a) (lambda (%v5) (tac-return (list 'pSuccNat %v5))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v6) (ws-mvnat %v6))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(define-values (ws-mvseq ws-mvset)
			(letrec
				((ws-mvseq
						(lambda (e)
							(mm1-lazy
								(let ((%m11 e)) (cond ((and (pair? %m11) (equal? (car %m11) 'bytes_empty) (null? (cdr %m11))) (tac-return '(seq_emptySeq))) ((and (pair? %m11) (equal? (car %m11) 'seq_cons) (pair? (cdr %m11)) (pair? (cdr (cdr %m11))) (null? (cdr (cdr (cdr %m11))))) (let* ((x (car (cdr %m11))) (s (car (cdr (cdr %m11))))) (tac-bind (tac-bind (ws-mvset x) (lambda (%v13) (tac-return (list 'ws_univ %v13)))) (lambda (%v14) (tac-bind (ws-mvseq s) (lambda (%v15) (tac-return (list 'ws_consSeq %v14 %v15)))))))) (#true (tac-bind (ws-unfold e) (lambda (%v16) (ws-mvseq %v16)))) (else (mm1-error "match: no arm matches" %m11)))))))
					(ws-mvset
						(lambda (e)
							(mm1-lazy
								(if (mm1-atom? e) (tac-return (if (equal? e 'X) 'hx 'hy)) (let ((%m22 e)) (cond ((and (pair? %m22) (equal? (car %m22) 'mz) (null? (cdr %m22))) (tac-return '(ws_natSet pZeroNat))) ((and (pair? %m22) (equal? (car %m22) 'bytes_empty) (null? (cdr %m22))) (tac-return '(ws_natSet pZeroNat))) ((and (pair? %m22) (equal? (car %m22) 'ms) (pair? (cdr %m22)) (null? (cdr (cdr %m22)))) (tac-bind (ws-mvnat e) (lambda (%v24) (tac-return (list 'ws_natSet %v24))))) ((and (pair? %m22) (equal? (car %m22) 'ws_pr) (pair? (cdr %m22)) (pair? (cdr (cdr %m22))) (null? (cdr (cdr (cdr %m22))))) (let* ((a (car (cdr %m22))) (b (car (cdr (cdr %m22))))) (tac-bind (ws-mvset a) (lambda (%v25) (tac-bind (ws-mvset b) (lambda (%v26) (tac-return (list 'ws_prSet %v25 %v26)))))))) ((and (pair? %m22) (equal? (car %m22) 'seq_cons) (pair? (cdr %m22)) (pair? (cdr (cdr %m22))) (null? (cdr (cdr (cdr %m22))))) (tac-bind (ws-mvseq e) (lambda (%v27) (tac-return (list 'ws_seqSet %v27))))) ((and (pair? %m22) (equal? (car %m22) 'ws_mvMem) (null? (cdr %m22))) (tac-return 'ws_mvMemSet)) (#true (tac-bind (ws-unfold e) (lambda (%v28) (ws-mvset %v28)))) (else (mm1-error "match: no arm matches" %m22)))))))))
				(values ws-mvseq ws-mvset)))
		(define (ws-mvpath acc es ts)
			(mm1-lazy
				(if (null? es) (tac-return acc)
					(tac-bind
						(tac-bind (ws-mvset (car ts))
							(lambda (%v31)
								(tac-return (list 'ws_stepsNext acc (list 'ws_runEdge (car es)) %v31))))
						(lambda (%v32) (ws-mvpath %v32 (cdr es) (cdr ts)))))))
		(define-values (ws-mvadd ws-mvnum)
			(letrec
				((ws-mvadd
						(lambda (a k)
							(mm1-lazy
								(if (= k 0) (tac-bind (ws-mvnat a) (lambda (%v39) (tac-return (list 'pAdd0 %v39)))) (tac-bind (tac-bind (ws-mvnat a) (lambda (%v40) (tac-bind (ws-mvnat (ws-mvnum (- k 1))) (lambda (%v41) (tac-return (list 'pAddS %v40 %v41)))))) (lambda (%v43) (tac-bind (tac-bind (ws-mvadd a (- k 1)) (lambda (%v42) (tac-return (list 'Tsuceq %v42)))) (lambda (%v44) (tac-return (list 'mEqTr %v43 %v44))))))))))
					(ws-mvnum (lambda (k) (if (= k 0) '(mz) (list 'ms (ws-mvnum (- k 1)))))))
				(values ws-mvadd ws-mvnum)))
		(theorem F ws_mvSizeNat () #"pNat (ws_memSize ws_mvMod)"
			'(pMulNat (mpbir (bNatCong ws_getPages) (pSuccNat pZeroNat)) tu10000))
		# The boot memory is one zero page
		(theorem F pub ws_mvMemZero () #"ws_mvMem = ws_memory (ms mz) (seq_rep mz (ws_memSize ws_mvMod))"
			'(ws_memoryEq ws_getPages @ mEqTr
				(ws_appEq ws_getData
					(ws_repEq
						(mEqTr (ws_minusEqN (mEqTr (ws_lenEq ws_getData) ws_lenEmpty))
							(ws_minusOf pZeroNat ws_mvSizeNat (Tadd01 ws_mvSizeNat)))))
				(ws_appEmptyL (ws_repSeqZ ws_mvSizeNat))))
		(theorem F ws_mvMemSet () #"ws_isSet ws_mvMem"
			'(mpbir (ws_isSetCong ws_mvMemZero)
				(ws_prSet (ws_natSet (pSuccNat pZeroNat)) (ws_seqSet (ws_repSeqZ ws_mvSizeNat)))))
		(theorem F pub ws_mvFits () #"ws_fits ws_mvMod"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) mEqId)
				(ordNonzero (pSuccNat ws_mvSizeNat) (pPeano1 ws_mvSizeNat))))
		(theorem F pub ws_mvBoot ((X Y class)) #"ws_boot ws_mvMod (ws_mvArgs X Y) = ws_mv0 X Y"
			'(ws_bootAccept ws_mvFits))
		(theorem F ws_mvSixNat () #"pNat ws_mvSix"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-mvnat '(ws_mvSix)) (lambda (%v45) (mm1-refine %v45)))
						mm1-refine-value))))
		(theorem F ws_mvTwelveNat () #"pNat ws_mvTwelve"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-mvnat '(ws_mvTwelve)) (lambda (%v46) (mm1-refine %v46)))
						mm1-refine-value))))
		(theorem F ws_mvSixSix () #"pAdd ws_mvSix ws_mvSix = ws_mvTwelve"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-mvadd '(ws_mvSix) 6) (lambda (%v47) (mm1-refine %v47)))
						mm1-refine-value))))
		# WF6 costs `2 + 0 + 2 + 2`
		(theorem F pub ws_mvCostF () #"ws_cost ws_mvF = ws_mvSix"
			'(mEqTr ws_costFunc @ mEqTr (pAddEq (pAddEq (pAddEq ws_mPairLen ws_lenEmpty) mEqId) mEqId) @ mEqTr
				(pAddEq (pAddEq (pAdd0 (pSuccNat (pSuccNat pZeroNat))) mEqId) mEqId) @ mEqTr
				(pAddEq (Tadd22 (pSuccNat (pSuccNat pZeroNat))) mEqId)
				(Tadd22 (pSuccNat (pSuccNat (pSuccNat (pSuccNat pZeroNat)))))))
		(theorem F pub ws_mvCostG () #"ws_cost ws_mvG = ws_mvSix"
			'(mEqTr ws_costFunc @ mEqTr (pAddEq (pAddEq (pAddEq ws_mPairLen ws_lenEmpty) mEqId) mEqId) @ mEqTr
				(pAddEq (pAddEq (pAdd0 (pSuccNat (pSuccNat pZeroNat))) mEqId) mEqId) @ mEqTr
				(pAddEq (Tadd22 (pSuccNat (pSuccNat pZeroNat))) mEqId)
				(Tadd22 (pSuccNat (pSuccNat (pSuccNat (pSuccNat pZeroNat)))))))
		(theorem F pub ws_mvBudgetCost () #"ws_mvBudget = pAdd (ws_cost ws_mvF) (ws_cost ws_mvG)"
			'(Teqcom (mEqTr (pAddEq ws_mvCostF ws_mvCostG) ws_mvSixSix)))
		(theorem F ws_mvFSet () #"ws_isSet ws_mvF"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-mvset '(ws_mvF)) (lambda (%v48) (mm1-refine %v48)))
						mm1-refine-value))))
		(theorem F ws_mvGSet () #"ws_isSet ws_mvG"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-mvset '(ws_mvG)) (lambda (%v49) (mm1-refine %v49)))
						mm1-refine-value))))
		(theorem F ws_mvGSeq () #"seq_of (seq_cons ws_mvG bytes_empty) (ms mz) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (ws-mvseq '(seq_cons (ws_mvG) (bytes_empty)))
							(lambda (%v50) (mm1-refine %v50))) mm1-refine-value))))
		(theorem F pub ws_mvModF () #"ws_at (ws_funcs ws_mvMod) mz = ws_mvF"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 ws_mvFSet ws_mvGSeq)))
		(theorem F pub ws_mvModG () #"ws_at (ws_funcs ws_mvMod) (ms mz) = ws_mvG"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) @ mEqTr (ws_atConsS pZeroNat ws_mvGSeq)
				(ws_atCons0 ws_mvGSet (! seq_emptySeq seq_univ))))
		(theorem F ws_mvSixLe12 () #"ws_le ws_mvSix ws_mvTwelve"
			(mm1-proof
				(tac-bind (ws-mvadd '(ms (ws_mvSix)) 6)
					(lambda (%u51) (tac-return `(word_ltI (La1i ws_mvSixNat) (La1i ,%u51) tru))))))
		(theorem F ws_mvSixLe11 () #"ws_le ws_mvSix ws_mvEleven"
			(mm1-proof
				(tac-bind (ws-mvnat '(ms (ms (ms (ms (ms (mz)))))))
					(lambda (%u52)
						(tac-bind (ws-mvadd '(ms (ws_mvSix)) 5)
							(lambda (%u53) (tac-return `(word_ltI (La1i ,%u52) (La1i ,%u53) tru))))))))
		# Locals and caller operands of a call of `(param i32 i64)` on `[Y, X]`
		(theorem F ws_mvLocalsOf ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_app (ws_rev (seq_take (ws_mvArgs X Y) (ws_len ws_mPair))) (seq_rep mz (ws_len bytes_empty)) = ws_mvLocals X Y"
			'(mEqTr
				(ws_appEq
					(mEqTr
						(ws_revEq
							(mEqTr (ws_takeEq mEqId ws_mPairLen) (ws_takeTwo hy hx (! seq_emptySeq seq_univ))))
						(ws_revTwo hy hx)) (mEqTr (ws_repEq ws_lenEmpty) ws_repZero))
				(ws_appEmptyR (ws_mPair2 hx hy))))
		(theorem F ws_mvDropOf ((X Y class) (hx #"ws_isSet X"))
			#"seq_drop (ws_mvArgs X Y) (ws_len ws_mPair) = bytes_empty"
			'(mEqTr (ws_dropEq mEqId ws_mPairLen) (ws_dropTwo hx (! seq_emptySeq seq_univ))))
		# The live edges of f(X, Y): entry of f, two gets, entry of g (budget dependent), get, `if`
		(theorem F ws_mvE1 ((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hb #"ws_le ws_mvSix B"))
			#"ws_next ws_mvMod B (ws_mv0 X Y) = ws_mv1 X Y"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_mvModF
					(mpbir (ws_leCong ws_mPairLen mEqId) (ws_mLen2 hy hx (! seq_emptySeq seq_univ)))
					(mpbir (ws_leCong (mEqTr (pAddEq mEqId ws_mvCostF) (Tadd01 ws_mvSixNat)) mEqId) hb)) @
				ws_runEq mEqId mEqId (ws_mvLocalsOf hx hy) mEqId
				(ws_prEq (ws_frameEq ws_mPairLen mEqId (ws_mvDropOf hx) mEqId mEqId mEqId) mEqId)
				(mEqTr (pAddEq mEqId ws_mvCostF) (Tadd01 ws_mvSixNat)) mEqId))
		(theorem F ws_mvE2 ((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_next ws_mvMod B (ws_mv1 X Y) = ws_mv2 X Y"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX (ws_atCons0 hx (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ)))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE3 ((X Y B class) (hy #"ws_isSet Y")) #"ws_next ws_mvMod B (ws_mv2 X Y) = ws_mv3 X Y"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX
					(mEqTr (ws_atConsS pZeroNat (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ)))
						(ws_atCons0 hy (! seq_emptySeq seq_univ)))) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE4 ((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hb #"ws_le ws_mvTwelve B"))
			#"ws_next ws_mvMod B (ws_mv3 X Y) = ws_mv4 X Y"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_mvModG
					(mpbir (ws_leCong ws_mPairLen mEqId) (ws_mLen2 hy hx (! seq_emptySeq seq_univ)))
					(mpbir (ws_leCong (mEqTr (pAddEq mEqId ws_mvCostG) ws_mvSixSix) mEqId) hb)) @ ws_runEq
				mEqId mEqId (ws_mvLocalsOf hx hy) mEqId
				(ws_prEq (ws_frameEq ws_mPairLen mEqId (ws_mvDropOf hx) mEqId mEqId mEqId) mEqId)
				(mEqTr (pAddEq mEqId ws_mvCostG) ws_mvSixSix) mEqId))
		(theorem F ws_mvE4Trap
			((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hb #"~ ws_le ws_mvTwelve B"))
			#"ws_next ws_mvMod B (ws_mv3 X Y) = ws_budget ws_mvMem"
			'(mEqTr (ws_doCall ws_runLive ws_getCode)
				(ws_ruleCallBudget ws_mvModG
					(mpbir (ws_leCong ws_mPairLen mEqId) (ws_mLen2 hy hx (! seq_emptySeq seq_univ)))
					(mtbir (ws_leCong (mEqTr (pAddEq mEqId ws_mvCostG) ws_mvSixSix) mEqId) hb))))
		(theorem F ws_mvE5 ((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_next ws_mvMod B (ws_mv4 X Y) = ws_mv5 X Y"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX (ws_atCons0 hx (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ)))) mEqId
				mEqId mEqId mEqId mEqId))
		(define ws-mvarm
			'(ws_runEq mEqId (mEqTr (ws_takeEq mEqId ws_lenEmpty) ws_takeZero) mEqId
				(ws_prEq
					(ws_labelEq mEqId ws_mPairLen mEqId
						(mEqTr (ws_dropEq mEqId ws_lenEmpty) (ws_dropZero (! seq_emptySeq seq_univ))) mEqId)
					mEqId) mEqId mEqId mEqId))
		(theorem F ws_mvE6Then ((X Y B class) (hx #"ws_isSet X") (hn #"~ X = mz"))
			#"ws_next ws_mvMod B (ws_mv5 X Y) = ws_mvArm X Y ws_mvYes bytes_empty ws_mvYes"
			`(mEqTr (ws_doIf ws_runLive ws_getCode) @ mEqTr
				(ws_ruleIfThen hx hn (! seq_emptySeq seq_univ) (ws_leZero (! seq_emptySeq seq_univ)))
				,ws-mvarm))
		(theorem F ws_mvE6Else ((Y B class))
			#"ws_next ws_mvMod B (ws_mv5 mz Y) = ws_mvArm mz Y ws_mvNo bytes_empty ws_mvNo"
			`(mEqTr (ws_doIf ws_runLive ws_getCode) @ mEqTr
				(ws_ruleIfElse (! seq_emptySeq seq_univ) (ws_leZero (! seq_emptySeq seq_univ))) ,ws-mvarm))
		# The arms: both locals, or the constants `0`, `0`
		(theorem F ws_mvE7Then ((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_next ws_mvMod B (ws_mvArm X Y ws_mvYes bytes_empty ws_mvYes) = ws_mvArm X Y (ws_cons ws_mvGet1 mz) (seq_cons X bytes_empty) ws_mvYes"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX (ws_atCons0 hx (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ)))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE8Then ((X Y B class) (hy #"ws_isSet Y"))
			#"ws_next ws_mvMod B (ws_mvArm X Y (ws_cons ws_mvGet1 mz) (seq_cons X bytes_empty) ws_mvYes) = ws_mvArm X Y mz (ws_mvArgs X Y) ws_mvYes"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX
					(mEqTr (ws_atConsS pZeroNat (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ)))
						(ws_atCons0 hy (! seq_emptySeq seq_univ)))) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE7Else ((Y B class))
			#"ws_next ws_mvMod B (ws_mvArm mz Y ws_mvNo bytes_empty ws_mvNo) = ws_mvArm mz Y (ws_cons (ws_inst ws_tC64 mz) mz) (seq_cons mz bytes_empty) ws_mvNo"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F ws_mvE8Else ((Y B class))
			#"ws_next ws_mvMod B (ws_mvArm mz Y (ws_cons (ws_inst ws_tC64 mz) mz) (seq_cons mz bytes_empty) ws_mvNo) = ws_mvArm mz Y mz (seq_cons mz (seq_cons mz bytes_empty)) ws_mvNo"
			'(mEqTr (ws_doC64 ws_runLive ws_getCode) ws_ruleConst))
		# The exits with results `[P, Q]`: the arm's label, g's frame, f's frame, the root
		(theorem F ws_mvE9 ((X Y P Q A B class) (hp #"ws_isSet P") (hq #"ws_isSet Q"))
			#"ws_next ws_mvMod B (ws_mvArm X Y mz (seq_cons P (seq_cons Q bytes_empty)) A) = ws_mv9 X Y (seq_cons P (seq_cons Q bytes_empty))"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndBlock (ws_lenOf (ws_mPair2 hp hq))) @
				ws_runEq mEqId (ws_appEmptyR (ws_mPair2 hp hq)) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE10 ((X Y P Q B class) (hp #"ws_isSet P") (hq #"ws_isSet Q"))
			#"ws_next ws_mvMod B (ws_mv9 X Y (seq_cons P (seq_cons Q bytes_empty))) = ws_mv10 X Y (seq_cons P (seq_cons Q bytes_empty))"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndFrame (ws_lenOf (ws_mPair2 hp hq))) @
				mEqTr (ws_ruleReturnFrame (ws_mLen2 hp hq (! seq_emptySeq seq_univ))) @ ws_runEq mEqId
				(mEqTr (ws_appEq (ws_takeAll (ws_mPair2 hp hq)) mEqId) (ws_appEmptyR (ws_mPair2 hp hq))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE11 ((X Y P Q B class) (hp #"ws_isSet P") (hq #"ws_isSet Q"))
			#"ws_next ws_mvMod B (ws_mv10 X Y (seq_cons P (seq_cons Q bytes_empty))) = ws_mv11 (seq_cons P (seq_cons Q bytes_empty))"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndFrame (ws_lenOf (ws_mPair2 hp hq))) @
				mEqTr (ws_ruleReturnFrame (ws_mLen2 hp hq (! seq_emptySeq seq_univ))) @ ws_runEq mEqId
				(mEqTr (ws_appEq (ws_takeAll (ws_mPair2 hp hq)) mEqId) (ws_appEmptyR (ws_mPair2 hp hq))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_mvE12 ((K B class)) #"ws_next ws_mvMod B (ws_mv11 K) = ws_ok K ws_mvMem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
		(theorem F ws_mvPrefix ((X Y B class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hb #"ws_le ws_mvSix B"))
			#"ws_steps ws_mvMod B (ms (ms (ms mz))) (ws_mv0 X Y) (ws_mv3 X Y)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (ws-mvset '(ws_mv0 X Y)) (lambda (%v54) (tac-return (list 'ws_stepsRefl %v54))))
								(lambda (%v55) (ws-mvpath %v55 '((ws_mvE1 hx hy hb) (ws_mvE2 hx hy) (ws_mvE3 hy)) '((ws_mv1 X Y) (ws_mv2 X Y) (ws_mv3 X Y)))))
							(lambda (%v56) (mm1-refine %v56))) mm1-refine-value))))
		(theorem F ws_mvThenSteps ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hn #"~ X = mz"))
			#"ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_mv0 X Y) (ws_ok (ws_mvArgs X Y) ws_mvMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(ws-mvpath '(ws_mvPrefix hx hy ws_mvSixLe12)
								'((ws_mvE4 hx hy (ordLtSuccSelf ws_mvTwelveNat)) (ws_mvE5 hx hy) (ws_mvE6Then hx hn) (ws_mvE7Then hx hy) (ws_mvE8Then hy) (ws_mvE9 hy hx) (ws_mvE10 hy hx) (ws_mvE11 hy hx) ws_mvE12)
								'((ws_mv4 X Y) (ws_mv5 X Y) (ws_mvArm X Y (ws_mvYes) (bytes_empty) (ws_mvYes)) (ws_mvArm X Y (ws_cons (ws_mvGet1) (mz)) (seq_cons X (bytes_empty)) (ws_mvYes)) (ws_mvArm X Y (mz) (ws_mvArgs X Y) (ws_mvYes)) (ws_mv9 X Y (ws_mvArgs X Y)) (ws_mv10 X Y (ws_mvArgs X Y)) (ws_mv11 (ws_mvArgs X Y)) (ws_ok (ws_mvArgs X Y) (ws_mvMem))))
							(lambda (%v57) (mm1-refine %v57))) mm1-refine-value))))
		(theorem F ws_mvElseSteps ((Y class) (hy #"ws_isSet Y"))
			#"ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_mv0 mz Y) (ws_ok (seq_cons mz (seq_cons mz bytes_empty)) ws_mvMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(ws-mvpath '(ws_mvPrefix (ws_natSet pZeroNat) hy ws_mvSixLe12)
								'((ws_mvE4 (ws_natSet pZeroNat) hy (ordLtSuccSelf ws_mvTwelveNat)) (ws_mvE5 (ws_natSet pZeroNat) hy) ws_mvE6Else ws_mvE7Else ws_mvE8Else (ws_mvE9 (ws_natSet pZeroNat) (ws_natSet pZeroNat)) (ws_mvE10 (ws_natSet pZeroNat) (ws_natSet pZeroNat)) (ws_mvE11 (ws_natSet pZeroNat) (ws_natSet pZeroNat)) ws_mvE12)
								'((ws_mv4 (mz) Y) (ws_mv5 (mz) Y) (ws_mvArm (mz) Y (ws_mvNo) (bytes_empty) (ws_mvNo)) (ws_mvArm (mz) Y (ws_cons (ws_inst (ws_tC64) (mz)) (mz)) (seq_cons (mz) (bytes_empty)) (ws_mvNo)) (ws_mvArm (mz) Y (mz) (seq_cons (mz) (seq_cons (mz) (bytes_empty))) (ws_mvNo)) (ws_mv9 (mz) Y (seq_cons (mz) (seq_cons (mz) (bytes_empty)))) (ws_mv10 (mz) Y (seq_cons (mz) (seq_cons (mz) (bytes_empty)))) (ws_mv11 (seq_cons (mz) (seq_cons (mz) (bytes_empty)))) (ws_ok (seq_cons (mz) (seq_cons (mz) (bytes_empty))) (ws_mvMem))))
							(lambda (%v58) (mm1-refine %v58))) mm1-refine-value))))
		(theorem F ws_mvLowSteps ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_steps ws_mvMod ws_mvEleven (ms (ms (ms (ms mz)))) (ws_mv0 X Y) (ws_budget ws_mvMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(ws-mvpath '(ws_mvPrefix hx hy ws_mvSixLe11)
								'((ws_mvE4Trap hx hy (ordIrrefl ws_mvTwelveNat))) '((ws_budget (ws_mvMem))))
							(lambda (%v59) (mm1-refine %v59))) mm1-refine-value))))
		(theorem F ws_mvStepsS ((M B K S S2 T class))
			#"S = S2 -> (ws_steps M B K S T <-> ws_steps M B K S2 T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'S))))
		# f(X, Y) from `ws_boot` on host stack `[Y, X]`: 12 edges to results `(X, Y)` (top-first stack `[Y, X]`) / `(0, 0)`
		(theorem F pub ws_mvThen ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hn #"~ X = mz"))
			#"ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_boot ws_mvMod (seq_cons Y (seq_cons X bytes_empty))) (ws_ok (seq_cons Y (seq_cons X bytes_empty)) ws_mvMem)"
			'(mpbir (ws_mvStepsS ws_mvBoot) (ws_mvThenSteps hx hy hn)))
		(theorem F pub ws_mvElse ((Y class) (hy #"ws_isSet Y"))
			#"ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_boot ws_mvMod (seq_cons Y (seq_cons mz bytes_empty))) (ws_ok (seq_cons mz (seq_cons mz bytes_empty)) ws_mvMem)"
			'(mpbir (ws_mvStepsS ws_mvBoot) (ws_mvElseSteps hy)))
		# One slot below, the entry of g traps after 4 edges
		(theorem F pub ws_mvLow ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_steps ws_mvMod ws_mvEleven (ms (ms (ms (ms mz)))) (ws_boot ws_mvMod (seq_cons Y (seq_cons X bytes_empty))) (ws_budget ws_mvMem)"
			'(mpbir (ws_mvStepsS ws_mvBoot) (ws_mvLowSteps hx hy)))
		# `mvTrueExample` / `mvFalseExample`: `f(5, 9) = (5, 9)`, `f(0, 9) = (0, 0)` (Peano: 13 edges at budget 13, the extra edge and slot being the table index)
		(theorem F pub ws_mvTrueExample ()
			#"ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_boot ws_mvMod (seq_cons ws_mvNine (seq_cons ws_mvFive bytes_empty))) (ws_ok (seq_cons ws_mvNine (seq_cons ws_mvFive bytes_empty)) ws_mvMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (ws-mvset '(ws_mvFive))
								(lambda (%v62) (tac-bind (ws-mvset '(ws_mvNine)) (lambda (%v63) (tac-bind (tac-bind (ws-mvnat '(ms (ms (ms (ms (mz)))))) (lambda (%v61) (tac-return (list 'pPeano1 %v61)))) (lambda (%v64) (tac-return (list 'ws_mvThen %v62 %v63 %v64))))))))
							(lambda (%v65) (mm1-refine %v65))) mm1-refine-value))))
		(theorem F pub ws_mvFalseExample ()
			#"ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_boot ws_mvMod (seq_cons ws_mvNine (seq_cons mz bytes_empty))) (ws_ok (seq_cons mz (seq_cons mz bytes_empty)) ws_mvMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (ws-mvset '(ws_mvNine))
								(lambda (%v66) (tac-return (list 'ws_mvElse %v66))))
							(lambda (%v67) (mm1-refine %v67))) mm1-refine-value))))
		(theorem F pub ws_mvLowExample ()
			#"ws_steps ws_mvMod ws_mvEleven (ms (ms (ms (ms mz)))) (ws_boot ws_mvMod (seq_cons ws_mvNine (seq_cons ws_mvFive bytes_empty))) (ws_budget ws_mvMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (ws-mvset '(ws_mvFive))
								(lambda (%v68) (tac-bind (ws-mvset '(ws_mvNine)) (lambda (%v69) (tac-return (list 'ws_mvLow %v68 %v69))))))
							(lambda (%v70) (mm1-refine %v70))) mm1-refine-value))))))
