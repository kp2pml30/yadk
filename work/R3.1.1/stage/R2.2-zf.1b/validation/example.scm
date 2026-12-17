# Transpiled once from R3.1.1/stage/R2.2-zf.1b/validation/example.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b validation example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b example program) F) R3.1.1/stage/R2.2-zf.1b/example/program:)
		(prefix (only (R3.1.1 stage R2.2-zf.1b validation validation) F) R3.1.1/stage/R2.2-zf.1b/validation/validation:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-unfold))
	(export F ws-xun ws-xnat ws-xset ws-xseq ws-xnth ws-xnk ws-xlt ws-xname ws-xdbl ws-xcases)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/validation/example"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/example/program:F)
		(import-unit F R3.1.1/stage/R2.2-zf.1b/validation/validation:F)
		(define (ws-xun e) (if (mm1-atom? e) (list e) e))
		(define (ws-xnat e)
			(mm1-lazy
				(let ((%m3 (ws-xun e)))
					(cond
						((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'mz) (mm1-null? (cdr %m3)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'bytes_empty) (mm1-null? (cdr %m3)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'ms) (mm1-pair? (cdr %m3))
								(mm1-null? (cdr (cdr %m3))))
							(let* ((x (car (cdr %m3))))
								(tac-bind (ws-xnat x) (lambda (%v5) (tac-return (list 'pSuccNat %v5))))))
						(#true (let* ((e2 %m3)) (tac-bind (ws-unfold e2) (lambda (%v6) (ws-xnat %v6)))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(define-values (ws-xset ws-xseq)
			(letrec
				((ws-xset
						(lambda (e)
							(mm1-lazy
								(let ((%m14 (ws-xun e))) (cond ((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'ws_pr) (mm1-pair? (cdr %m14)) (mm1-pair? (cdr (cdr %m14))) (mm1-null? (cdr (cdr (cdr %m14))))) (let* ((a (car (cdr %m14))) (b (car (cdr (cdr %m14))))) (tac-bind (ws-xset a) (lambda (%v16) (tac-bind (ws-xset b) (lambda (%v17) (tac-return (list 'ws_prSet %v16 %v17)))))))) ((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'seq_cons) (mm1-pair? (cdr %m14)) (mm1-pair? (cdr (cdr %m14))) (mm1-null? (cdr (cdr (cdr %m14))))) (tac-bind (ws-xseq e) (lambda (%v18) (tac-return (list 'ws_seqSet %v18))))) ((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'mz) (mm1-null? (cdr %m14))) (tac-bind (ws-xnat e) (lambda (%v19) (tac-return (list 'ws_natSet %v19))))) ((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'bytes_empty) (mm1-null? (cdr %m14))) (tac-bind (ws-xnat e) (lambda (%v20) (tac-return (list 'ws_natSet %v20))))) ((and (mm1-pair? %m14) (mm1-equal? (car %m14) 'ms) (mm1-pair? (cdr %m14)) (mm1-null? (cdr (cdr %m14)))) (tac-bind (ws-xnat e) (lambda (%v21) (tac-return (list 'ws_natSet %v21))))) (#true (let* ((e2 %m14)) (tac-bind (ws-unfold e2) (lambda (%v22) (ws-xset %v22))))) (else (mm1-error "match: no arm matches" %m14)))))))
					(ws-xseq
						(lambda (e)
							(mm1-lazy
								(let ((%m27 (ws-xun e))) (cond ((and (mm1-pair? %m27) (mm1-equal? (car %m27) 'bytes_empty) (mm1-null? (cdr %m27))) (tac-return '(! seq_emptySeq seq_univ))) ((and (mm1-pair? %m27) (mm1-equal? (car %m27) 'seq_cons) (mm1-pair? (cdr %m27)) (mm1-pair? (cdr (cdr %m27))) (mm1-null? (cdr (cdr (cdr %m27))))) (let* ((x (car (cdr %m27))) (s (car (cdr (cdr %m27))))) (tac-bind (tac-bind (ws-xset x) (lambda (%v29) (tac-return (list 'ws_univ %v29)))) (lambda (%v30) (tac-bind (ws-xseq s) (lambda (%v31) (tac-return (list 'ws_consSeq %v30 %v31)))))))) (#true (let* ((e2 %m27)) (tac-bind (ws-unfold e2) (lambda (%v32) (ws-xseq %v32))))) (else (mm1-error "match: no arm matches" %m27))))))))
				(values ws-xset ws-xseq)))
		(define (ws-xnth e k)
			(mm1-lazy
				(let ((%m38 (ws-xun e)))
					(cond
						((and (mm1-pair? %m38) (mm1-equal? (car %m38) 'seq_cons) (mm1-pair? (cdr %m38))
								(mm1-pair? (cdr (cdr %m38))) (mm1-null? (cdr (cdr (cdr %m38)))))
							(let* ((x (car (cdr %m38))) (s (car (cdr (cdr %m38)))))
								(if (= k 0) (tac-bind (ws-xset x) (lambda (%v40) (tac-bind (ws-xseq s) (lambda (%v41) (tac-return (list 'ws_nthCons0 %v40 %v41)))))) (tac-bind (ws-xseq s) (lambda (%v42) (tac-bind (ws-xnth s (- k 1)) (lambda (%v43) (tac-return (list 'ws_nthConsS %v42 %v43)))))))))
						(#true (let* ((e2 %m38)) (tac-bind (ws-unfold e2) (lambda (%v44) (ws-xnth %v44 k)))))
						(else (mm1-error "match: no arm matches" %m38))))))
		(define (ws-xnk k) (if (= k 0) 'pZeroNat (list 'pSuccNat (ws-xnk (- k 1)))))
		(define (ws-xlt a b)
			(if (= b (+ a 1)) (list 'ordLtSuccSelf (ws-xnk a))
				(list 'ordTrans (ws-xnk a) (ws-xlt a (- b 1)) (list 'ordLtSuccSelf (ws-xnk (- b 1))))))
		(define (ws-xname s k) (string->symbol (string-append s (mm1-string k))))
		(define (ws-xdbl n p ts) (if (mm1-null? ts) p (ws-xdbl n (list 'ws_ltDbl n (car ts) p) (cdr ts))))
		(define (ws-xcases k)
			(if (< k 0) '(La1i (absurd bytes_noZeroIndex))
				(list 'ws_caseStep (ws-xnk k)
					(list 'ws_rowOkAt 'ws_xSeqD (ws-xname "ws_xNth" k) (ws-xname "ws_xOk" k))
					(ws-xcases (- k 1)))))
		# Typing certificate of `ws_xFunc`: function table, locals, label contexts, rows in premise order
		(def F ws_xFs () class #"seq_cons ws_xFunc bytes_empty")
		(def F ws_xL () class #"ws_app ws_xI32 bytes_empty")
		(def F ws_xG0 () class #"seq_cons ws_xI32 bytes_empty")
		(def F ws_xG1 () class #"seq_cons bytes_empty ws_xG0")
		(def F ws_xR0 () class
			#"ws_pr (ws_jdg ws_xG0 ws_xRet ws_xI32 ws_xI32 (ms mz)) (ws_aux ws_tRet mz mz bytes_empty mz mz mz mz)")
		(def F ws_xR1 () class
			#"ws_pr (ws_jdg ws_xG0 ws_xCall ws_xI32 ws_xI32 (ms mz)) (ws_aux ws_tCall mz ws_xRet bytes_empty ws_xI32 (ms mz) mz ws_xFunc)")
		(def F ws_xR2 () class
			#"ws_pr (ws_jdg ws_xG0 ws_xTail bytes_empty ws_xI32 (ms mz)) (ws_aux ws_tC32 mz ws_xCall bytes_empty ws_xI32 (ms mz) mz mz)")
		(def F ws_xR3 () class
			#"ws_pr (ws_jdg ws_xG1 ws_xRet ws_xI32 bytes_empty (ms mz)) (ws_aux ws_tRet mz mz bytes_empty mz mz mz mz)")
		(def F ws_xR4 () class
			#"ws_pr (ws_jdg ws_xG1 ws_xSeven bytes_empty bytes_empty (ms mz)) (ws_aux ws_tC32 ws_n7 ws_xRet bytes_empty ws_xI32 (ms mz) mz mz)")
		(def F ws_xR5 () class
			#"ws_pr (ws_jdg ws_xG1 ws_xCond ws_xI32 bytes_empty (ms mz)) (ws_aux ws_tBrIf mz ws_xSeven bytes_empty bytes_empty (ms mz) mz bytes_empty)")
		(def F ws_xR6 () class
			#"ws_pr (ws_jdg ws_xG1 ws_xArm bytes_empty bytes_empty (ms mz)) (ws_aux ws_tGet mz ws_xCond bytes_empty ws_xI32 (ms mz) mz mz)")
		(def F ws_xR7 () class
			#"ws_pr (ws_jdg ws_xG0 ws_xBody bytes_empty ws_xI32 (ms mz)) (ws_aux ws_tBlock (ws_pr bytes_empty ws_xArm) ws_xTail bytes_empty mz (ms mz) (ms mz) mz)")
		(def F ws_xD () class
			#"seq_cons ws_xR0 (seq_cons ws_xR1 (seq_cons ws_xR2 (seq_cons ws_xR3 (seq_cons ws_xR4 (seq_cons ws_xR5 (seq_cons ws_xR6 (seq_cons ws_xR7 bytes_empty)))))))")
		(theorem F ws_xSetF () #"ws_isSet ws_xFunc"
			(mm1-proof (ws-xset 'ws_xFunc)))
		(theorem F ws_xSeqI () #"seq_of ws_xI32 (ms mz) ws_types"
			'(ws_consSeq ws_tyI32 (! seq_emptySeq ws_types)))
		(theorem F ws_xTys1 () #"ws_tys ws_xI32"
			'(!! ws_seqEx aux1 ws_xSeqI))
		(theorem F ws_xTys0 () #"ws_tys bytes_empty"
			'(!! ws_seqEx aux1 (! seq_emptySeq ws_types)))
		(theorem F ws_xSig1 () #"ws_sig ws_xI32"
			'(orl (orr mEqId)))
		(theorem F ws_xAppE () #"ws_app bytes_empty bytes_empty = bytes_empty"
			'(ws_appEmptyL (! seq_emptySeq seq_univ)))
		(theorem F ws_xAppI () #"ws_app ws_xI32 bytes_empty = ws_xI32"
			'(ws_appEmptyR ws_xSeqI))
		(theorem F ws_xLenI () #"ws_len ws_xI32 = ms mz"
			'(ws_lenOf ws_xSeqI))
		(theorem F ws_xMax11 () #"ws_max (ms mz) (ms mz) = ms mz"
			'(ws_ifF (ordIrrefl (pSuccNat pZeroNat))))
		(theorem F ws_xPkI () #"ms mz = ws_max (ws_len ws_xI32) (ms mz)"
			'(Teqcom (mEqTr (ws_maxEq ws_xLenI mEqId) ws_xMax11)))
		(theorem F ws_xPkE () #"ms mz = ws_max (ws_len bytes_empty) (ms mz)"
			'(Teqcom (mEqTr (ws_maxEq ws_lenEmpty mEqId) (ws_ifT (ordLtSuccSelf pZeroNat)))))
		(theorem F ws_xLt7 () #"paLT ws_n7 wasm_mod32"
			(ws-xdbl (ws-xnk 7)
				(list 'mpbi
					'(ordLtCongR
						(Teqtr
							(Tsuceq
								(Teqtr (Tsuceq (Teqtr (Tsuceq (Teqtr (Tsuceq (Teqtr (Tsuceq (Teqtr (Tsuceq (Teqtr (Tsuceq wasm_succ0) wasm_succ1)) wasm_succ2)) wasm_succ3)) wasm_succ4)) wasm_succ5)) wasm_succ6))
							wasm_succ7)) (list 'ordLtSuccSelf (ws-xnk 7)))
				'(tu8 tu10 tu20 tu40 tu80 tu100 tu200 tu400 tu800 tu1000 tu2000 tu4000 tu8000 tu10000 tu20000
					tu40000 tu80000 tu100000 tu200000 tu400000 tu800000 tu1000000 tu2000000 tu4000000
					tu8000000 tu10000000 tu20000000 tu40000000 tu80000000)))
		(theorem F ws_xLe () #"ws_le (ms mz) u10000"
			(list 'ordTrans (ws-xnk 1)
				(ws-xdbl (ws-xnk 1) 'word_bound1w1
					'(tu2 tu4 tu8 tu10 tu20 tu40 tu80 tu100 tu200 tu400 tu800 tu1000 tu2000 tu4000 tu8000))
				'(ordLtSuccSelf tu10000)))
		(theorem F ws_xSeqD () #"seq_of ws_xD (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) seq_univ"
			(mm1-proof (ws-xseq 'ws_xD)))
		(theorem F ws_xNth0 () #"ws_nth ws_xD mz ws_xR0"
			(mm1-proof (ws-xnth 'ws_xD 0)))
		(theorem F ws_xNth1 () #"ws_nth ws_xD (ms mz) ws_xR1"
			(mm1-proof (ws-xnth 'ws_xD 1)))
		(theorem F ws_xNth2 () #"ws_nth ws_xD (ms (ms mz)) ws_xR2"
			(mm1-proof (ws-xnth 'ws_xD 2)))
		(theorem F ws_xNth3 () #"ws_nth ws_xD (ms (ms (ms mz))) ws_xR3"
			(mm1-proof (ws-xnth 'ws_xD 3)))
		(theorem F ws_xNth4 () #"ws_nth ws_xD (ms (ms (ms (ms mz)))) ws_xR4"
			(mm1-proof (ws-xnth 'ws_xD 4)))
		(theorem F ws_xNth5 () #"ws_nth ws_xD (ms (ms (ms (ms (ms mz))))) ws_xR5"
			(mm1-proof (ws-xnth 'ws_xD 5)))
		(theorem F ws_xNth6 () #"ws_nth ws_xD (ms (ms (ms (ms (ms (ms mz)))))) ws_xR6"
			(mm1-proof (ws-xnth 'ws_xD 6)))
		(theorem F ws_xNth7 () #"ws_nth ws_xD (ms (ms (ms (ms (ms (ms (ms mz))))))) ws_xR7"
			(mm1-proof (ws-xnth 'ws_xD 7)))
		# T3: `return` under the function label
		(theorem F ws_xOk0 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD mz ws_xR0"
			'(ws_rowOkI @ ws_ruleRetI ws_xTys1 ws_xTys1 ws_xTys0 (Teqcom ws_xAppI) (Teqcom ws_xLenI)))
		# T2: `call 0`
		(theorem F ws_xOk1 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms mz) ws_xR1"
			`(ws_rowOkI @ ws_ruleSimpleI ws_xTys1 ws_xTys1 ws_xTys0
				(orl @ orl @ orl @ orr @ ian
					(ian (ian mEqId (ws_nthCons0 ws_xSetF (! seq_emptySeq seq_univ)))
						(mEqTr (Teqcom ws_xAppI) (ws_appEq (Teqcom ws_getParams) mEqId)))
					(mEqTr (Teqcom ws_xAppI) (ws_appEq (Teqcom ws_getResults) mEqId)))
				(ws_beforeI ws_xNth0 ,(ws-xlt 0 1) ws_fstPr) ws_xPkI))
		# T1: `i32.const 0`
		(theorem F ws_xOk2 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms (ms mz)) ws_xR2"
			`(ws_rowOkI @ ws_ruleSimpleI ws_xTys0 ws_xTys1 ws_xTys0
				(orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl
					@ ian (ian (ian mEqId (ian pZeroNat wasm_zeroLt32)) mEqId) mEqId)
				(ws_beforeI ws_xNth1 ,(ws-xlt 1 2) ws_fstPr) ws_xPkE))
		# A4: `return` inside the block
		(theorem F ws_xOk3 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms (ms (ms mz))) ws_xR3"
			'(ws_rowOkI @ ws_ruleRetI ws_xTys1 ws_xTys0 ws_xTys0 (Teqcom ws_xAppI) (Teqcom ws_xLenI)))
		# A3: `i32.const 7`
		(theorem F ws_xOk4 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms (ms (ms (ms mz)))) ws_xR4"
			`(ws_rowOkI @ ws_ruleSimpleI ws_xTys0 ws_xTys0 ws_xTys0
				(orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl @ orl
					@ ian (ian (ian mEqId (ian ,(ws-xnk 7) ws_xLt7)) mEqId) mEqId)
				(ws_beforeI ws_xNth3 ,(ws-xlt 3 4) ws_fstPr) ws_xPkE))
		# A2: `br_if 0` to the block label, which has no results
		(theorem F ws_xOk5 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms (ms (ms (ms (ms mz))))) ws_xR5"
			(mm1-proof
				(tac-bind (ws-xseq 'ws_xG0)
					(lambda (%u45)
						(tac-return
							`(ws_rowOkI @ ws_ruleSimpleI ws_xTys1 ws_xTys0 ws_xTys0
								(orl @ orl @ orl @ orl @ orr @ ian (ian (ian mEqId (ws_nthCons0 (ws_natSet pZeroNat) ,%u45)) (seq_consCong (Teqcom ws_xAppE))) (Teqcom ws_xAppE))
								(ws_beforeI ws_xNth4 ,(ws-xlt 4 5) ws_fstPr) ws_xPkI))))))
		# A1: `local.get 0`
		(theorem F ws_xOk6 () #"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms (ms (ms (ms (ms (ms mz)))))) ws_xR6"
			`(ws_rowOkI @ ws_ruleSimpleI ws_xTys0 ws_xTys0 ws_xTys0
				(orl @ orl @ orl @ orl @ orl @ orl @ orr @ ian
					(ian
						(ian mEqId
							(mpbir (ws_nthCongL ws_xAppI)
								(ws_nthCons0 (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)))) mEqId) mEqId)
				(ws_beforeI ws_xNth5 ,(ws-xlt 5 6) ws_fstPr) ws_xPkE))
		# B0: the block, its body at row 6 and the rest of the function at row 2
		(theorem F ws_xOk7 ()
			#"ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD (ms (ms (ms (ms (ms (ms (ms mz))))))) ws_xR7"
			`(ws_rowOkI @ ws_ruleBlockI ws_xTys0 ws_xTys1 ws_xTys0 (orl (orl ws_fstPr))
				(ws_beforeI ws_xNth6 ,(ws-xlt 6 7)
					(mEqTr ws_fstPr
						(ws_jdgEq (seq_consCongX (Teqcom ws_fstPr)) (Teqcom ws_sndPr) mEqId (Teqcom ws_fstPr)
							mEqId)))
				(ws_beforeI ws_xNth2 ,(ws-xlt 2 7)
					(mEqTr ws_fstPr
						(ws_jdgEq mEqId mEqId (Teqcom (mEqTr (ws_appEq ws_fstPr mEqId) ws_xAppE)) mEqId mEqId)))
				(Teqcom @ mEqTr
					(ws_maxEq (mEqTr (pAddEq ws_lenEmpty mEqId) (Tadd01 (pSuccNat pZeroNat))) mEqId) ws_xMax11)))
		(theorem F ws_xRows ((i r set)) #"bytes_at ws_xD i r -> ws_rowOk ws_xFs ws_xL ws_xI32 ws_xD i r"
			`(Lmpd (Lsyl anl (seq_bound ws_xSeqD)) ,(ws-xcases 7)))
		(theorem F ws_xCert () #"ws_cert ws_xFs ws_xL ws_xI32 ws_xD"
			'(ian (!! ws_seqEx aux1 ws_xSeqD) (!! ax_gen i @ !! ax_gen r ws_xRows)))
		(theorem F ws_xTyped () #"ws_typed ws_xFs ws_xI32 ws_xI32 bytes_empty ws_xBody (ms mz)"
			'(ws_typedI ws_xSig1 ws_xSig1 ws_xTys0 ws_xSeqD ws_xCert ws_xNth7 ws_fstPr))
		(theorem F pub ws_xValid () #"ws_valid ws_xMod"
			'(ws_validOne ws_xSetF ws_xLe bytes_emptySeq (ws_funcOkI ws_xTyped)))))
