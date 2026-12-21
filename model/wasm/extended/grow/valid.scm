# Transpiled once from R2.2-zf.2a/grow/valid.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended grow valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended grow trace) F) model/wasm/extended/grow/trace:)
		(prefix (only (model wasm extended validation validation) F) model/wasm/extended/validation/validation:)
		(only (model wasm core cong) ws-unfold))
	(export F ws-gvun ws-gvnat ws-gvset ws-gvseq ws-gvnth ws-gvnk ws-gvlt ws-gvname ws-gvdbl ws-gvnum ws-gvbf ws-gvoks ws-gvcases)
	(begin
		(define F (unit "model/wasm/extended/grow/valid"))
		(import-unit F model/wasm/extended/grow/trace:F)
		(import-unit F model/wasm/extended/validation/validation:F)
		(define (ws-gvun e) (if (mm1-atom? e) (list e) e))
		(define (ws-gvnat e)
			(mm1-lazy
				(let ((%m3 (ws-gvun e)))
					(cond ((and (pair? %m3) (equal? (car %m3) 'mz) (null? (cdr %m3))) (tac-return 'pZeroNat))
						((and (pair? %m3) (equal? (car %m3) 'bytes_empty) (null? (cdr %m3)))
							(tac-return 'pZeroNat))
						((and (pair? %m3) (equal? (car %m3) 'ms) (pair? (cdr %m3)) (null? (cdr (cdr %m3))))
							(let* ((x (car (cdr %m3))))
								(tac-bind (ws-gvnat x) (lambda (%v5) (tac-return (list 'pSuccNat %v5))))))
						(#true (let* ((e2 %m3)) (tac-bind (ws-unfold e2) (lambda (%v6) (ws-gvnat %v6)))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(define-values (ws-gvset ws-gvseq)
			(letrec
				((ws-gvset
						(lambda (e)
							(mm1-lazy
								(let ((%m14 (ws-gvun e))) (cond ((and (pair? %m14) (equal? (car %m14) 'ws_pr) (pair? (cdr %m14)) (pair? (cdr (cdr %m14))) (null? (cdr (cdr (cdr %m14))))) (let* ((a (car (cdr %m14))) (b (car (cdr (cdr %m14))))) (tac-bind (ws-gvset a) (lambda (%v16) (tac-bind (ws-gvset b) (lambda (%v17) (tac-return (list 'ws_prSet %v16 %v17)))))))) ((and (pair? %m14) (equal? (car %m14) 'seq_cons) (pair? (cdr %m14)) (pair? (cdr (cdr %m14))) (null? (cdr (cdr (cdr %m14))))) (tac-bind (ws-gvseq e) (lambda (%v18) (tac-return (list 'ws_seqSet %v18))))) ((and (pair? %m14) (equal? (car %m14) 'u10000) (null? (cdr %m14))) (tac-return '(ws_natSet tu10000))) ((and (pair? %m14) (equal? (car %m14) 'mz) (null? (cdr %m14))) (tac-bind (ws-gvnat e) (lambda (%v19) (tac-return (list 'ws_natSet %v19))))) ((and (pair? %m14) (equal? (car %m14) 'bytes_empty) (null? (cdr %m14))) (tac-bind (ws-gvnat e) (lambda (%v20) (tac-return (list 'ws_natSet %v20))))) ((and (pair? %m14) (equal? (car %m14) 'ms) (pair? (cdr %m14)) (null? (cdr (cdr %m14)))) (tac-bind (ws-gvnat e) (lambda (%v21) (tac-return (list 'ws_natSet %v21))))) (#true (let* ((e2 %m14)) (tac-bind (ws-unfold e2) (lambda (%v22) (ws-gvset %v22))))) (else (mm1-error "match: no arm matches" %m14)))))))
					(ws-gvseq
						(lambda (e)
							(mm1-lazy
								(let ((%m27 (ws-gvun e))) (cond ((and (pair? %m27) (equal? (car %m27) 'bytes_empty) (null? (cdr %m27))) (tac-return '(! seq_emptySeq seq_univ))) ((and (pair? %m27) (equal? (car %m27) 'seq_cons) (pair? (cdr %m27)) (pair? (cdr (cdr %m27))) (null? (cdr (cdr (cdr %m27))))) (let* ((x (car (cdr %m27))) (s (car (cdr (cdr %m27))))) (tac-bind (tac-bind (ws-gvset x) (lambda (%v29) (tac-return (list 'ws_univ %v29)))) (lambda (%v30) (tac-bind (ws-gvseq s) (lambda (%v31) (tac-return (list 'ws_consSeq %v30 %v31)))))))) (#true (let* ((e2 %m27)) (tac-bind (ws-unfold e2) (lambda (%v32) (ws-gvseq %v32))))) (else (mm1-error "match: no arm matches" %m27))))))))
				(values ws-gvset ws-gvseq)))
		(define (ws-gvnth e k)
			(mm1-lazy
				(let ((%m38 (ws-gvun e)))
					(cond
						((and (pair? %m38) (equal? (car %m38) 'seq_cons) (pair? (cdr %m38))
								(pair? (cdr (cdr %m38))) (null? (cdr (cdr (cdr %m38)))))
							(let* ((x (car (cdr %m38))) (s (car (cdr (cdr %m38)))))
								(if (= k 0) (tac-bind (ws-gvset x) (lambda (%v40) (tac-bind (ws-gvseq s) (lambda (%v41) (tac-return (list 'ws_nthCons0 %v40 %v41)))))) (tac-bind (ws-gvseq s) (lambda (%v42) (tac-bind (ws-gvnth s (- k 1)) (lambda (%v43) (tac-return (list 'ws_nthConsS %v42 %v43)))))))))
						(#true (let* ((e2 %m38)) (tac-bind (ws-unfold e2) (lambda (%v44) (ws-gvnth %v44 k)))))
						(else (mm1-error "match: no arm matches" %m38))))))
		(define (ws-gvnk k) (if (= k 0) 'pZeroNat (list 'pSuccNat (ws-gvnk (- k 1)))))
		(define (ws-gvlt a b)
			(if (= b (+ a 1)) (list 'ordLtSuccSelf (ws-gvnk a))
				(list 'ordTrans (ws-gvnk a) (ws-gvlt a (- b 1)) (list 'ordLtSuccSelf (ws-gvnk (- b 1))))))
		(define (ws-gvname s k) (string->symbol (string-append s (mm1-string k))))
		(define (ws-gvdbl n p ts) (if (null? ts) p (ws-gvdbl n (list 'ws_ltDbl n (car ts) p) (cdr ts))))
		(define (ws-gvnum k) (if (= k 0) 'mz (list 'ms (ws-gvnum (- k 1)))))
		# The class `{mz}`: a list over it is its own reversal
		(def F ws_gvZ ((dummy x set)) class #"{x | x = mz}")
		(theorem F ws_gvZAt ((x set)) #"x ec. ws_gvZ <-> x = mz"
			'(!! mBeta aux1 bEqSet1))
		(theorem F ws_gvZero () #"mz e. ws_gvZ"
			'(!! eximi a (iand Lid (bi2i ws_gvZAt)) (ws_natSet pZeroNat)))
		(theorem F ws_gvRevAt ((S N class) (i b set))
			#"seq_of S N ws_gvZ -> (bytes_at (seq_rev S N) i b <-> bytes_at S i b)"
			'(seq_guardIff (exp @ Lsyl anl @ seq_revBound anl anr)
				(exp @ Lsyl anl @ sylc seq_bound anl anr) @ exp @ !! opsUse c (sylc seq_total anl anr) @
				!! opsUse d (seq_revTotal (Lsyl anl anl) (Lsyl anr anl)) @ bitr4d
				(bitrd (seq_atIff (Lsyl seq_revSeq @ Lsyl anl @ Lsyl anl anl) anr) @ Lsyl Teqeq2 @ mEqTrd
					(Lsyl (bi1i ws_gvZAt) @ Lsyl anr @ seq_revBound (Lsyl anl @ Lsyl anl anl) anr)
					(opsSym @ Lsyl (bi1i ws_gvZAt) @ Lsyl anr @ sylc seq_bound (Lsyl anl @ Lsyl anl anl)
						(Lsyl anr anl))) (seq_atIff (Lsyl anl @ Lsyl anl anl) (Lsyl anr anl))))
		(theorem F ws_gvRevC ((S N class) (h #"seq_of S N ws_gvZ")) #"ws_rev S = S"
			'(mEqTr (ws_revEqN mEqId (ws_lenOf h))
				(seq_ext (seq_revSeq h) h (!! ax_gen i @ !! ax_gen b @ ax_mp h ws_gvRevAt))))
		# Typing certificate of `ws_gcFunc`: type lists `[i32]`, `[i32, i32]`, the function label, the `if` label, the
		# `else` arm suffixes, rows in premise order
		(def F ws_gvI1 () class #"seq_cons mz bytes_empty")
		(def F ws_gvI2 () class #"seq_cons mz ws_gvI1")
		(def F ws_gvFs () class #"seq_cons ws_gcFunc bytes_empty")
		(def F ws_gvG0 () class #"seq_cons ws_gcRs bytes_empty")
		(def F ws_gvG1 () class #"seq_cons ws_gcRs ws_gvG0")
		(def F ws_gvE2 () class #"ws_cons (ws_inst ws_tC32 mz) mz")
		(def F ws_gvE1 () class #"ws_cons (ws_inst ws_tC32 mz) ws_gvE2")
		(def F ws_gvRE0 () class
			#"ws_pr (ws_jdg ws_gvG0 mz mz ws_gcRs ws_gcRs (ms (ms (ms mz)))) (ws_aux mz mz mz bytes_empty mz mz mz mz mz mz)")
		(def F ws_gvRE1 () class
			#"ws_pr (ws_jdg ws_gvG1 mz mz ws_gcRs ws_gcRs (ms (ms (ms mz)))) (ws_aux mz mz mz bytes_empty mz mz mz mz mz mz)")
		(def F ws_gvR2 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcLoad mz ws_gcRs ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tLoad (ws_pr mz mz) mz ws_gvI2 ws_gvI1 ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR3 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcRead mz ws_gvI2 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 u10000 ws_gcLoad ws_gvI2 bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR4 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcSecond mz ws_gvI2 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tGrow mz ws_gcRead ws_gvI1 ws_gvI1 ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR5 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcMore mz ws_gvI1 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 (ms mz) ws_gcSecond ws_gvI1 bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR6 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcFirst mz ws_gvI1 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tGrow mz ws_gcMore bytes_empty ws_gvI1 ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR7 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcThen mz bytes_empty ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 (ms mz) ws_gcFirst bytes_empty bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR8 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gvE2 mz ws_gvI2 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 mz mz ws_gvI2 bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR9 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gvE1 mz ws_gvI1 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 mz ws_gvE2 ws_gvI1 bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR10 () class
			#"ws_pr (ws_jdg ws_gvG1 ws_gcElse mz bytes_empty ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 mz ws_gvE1 bytes_empty bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvR11 () class
			#"ws_pr (ws_jdg ws_gvG0 ws_gcCond mz ws_gvI1 ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tIf (ws_pr (ws_pr bytes_empty ws_gcRs) (ws_pr ws_gcThen ws_gcElse)) mz bytes_empty bytes_empty ws_gcRs (ms (ms (ms mz))) (ms (ms (ms mz))) (ms (ms (ms mz))) (ws_pr ws_gcThen ws_gcElse))")
		(def F ws_gvR12 () class
			#"ws_pr (ws_jdg ws_gvG0 ws_gcBody mz bytes_empty ws_gcRs (ms (ms (ms mz)))) (ws_aux ws_tC32 (ms mz) ws_gcCond bytes_empty bytes_empty ws_gvI1 (ms (ms (ms mz))) mz mz mz)")
		(def F ws_gvD () class
			#"seq_cons ws_gvRE0 (seq_cons ws_gvRE1 (seq_cons ws_gvR2 (seq_cons ws_gvR3 (seq_cons ws_gvR4 (seq_cons ws_gvR5 (seq_cons ws_gvR6 (seq_cons ws_gvR7 (seq_cons ws_gvR8 (seq_cons ws_gvR9 (seq_cons ws_gvR10 (seq_cons ws_gvR11 (seq_cons ws_gvR12 bytes_empty))))))))))))")
		(theorem F ws_gvSetF () #"ws_isSet ws_gcFunc"
			(mm1-proof (ws-gvset 'ws_gcFunc)))
		(theorem F ws_gvSeqE () #"seq_of bytes_empty mz seq_univ"
			'(! seq_emptySeq seq_univ))
		(theorem F ws_gvSeq1 () #"seq_of ws_gvI1 (ms mz) seq_univ"
			(mm1-proof (ws-gvseq 'ws_gvI1)))
		(theorem F ws_gvSeq2 () #"seq_of ws_gvI2 (ms (ms mz)) seq_univ"
			(mm1-proof (ws-gvseq 'ws_gvI2)))
		(theorem F ws_gvSeq3 () #"seq_of ws_gcRs (ms (ms (ms mz))) seq_univ"
			(mm1-proof (ws-gvseq 'ws_gcRs)))
		(theorem F ws_gvSeqZ () #"seq_of ws_gcRs (ms (ms (ms mz))) ws_gvZ"
			'(ws_consSeq ws_gvZero @ ws_consSeq ws_gvZero @ ws_consSeq ws_gvZero (! seq_emptySeq ws_gvZ)))
		(theorem F ws_gvTy0 () #"ws_tys bytes_empty"
			'(!! ws_seqEx aux1 (! seq_emptySeq ws_types)))
		(theorem F ws_gvTy1 () #"ws_tys ws_gvI1"
			'(!! ws_seqEx aux1 @ ws_consSeq ws_tyI32 (! seq_emptySeq ws_types)))
		(theorem F ws_gvTy3 () #"ws_tys ws_gcRs"
			'(!! ws_seqEx aux1 @ ws_consSeq ws_tyI32 @ ws_consSeq ws_tyI32 @ ws_consSeq ws_tyI32
				(! seq_emptySeq ws_types)))
		(theorem F ws_gvTy2 () #"ws_tys ws_gvI2"
			'(!! ws_seqEx aux1 @ ws_consSeq ws_tyI32 @ ws_consSeq ws_tyI32 (! seq_emptySeq ws_types)))
		# The `(result i32 i32 i32)` list is its own reversal
		(theorem F ws_gvRev3 () #"ws_rev ws_gcRs = ws_gcRs"
			'(ws_gvRevC ws_gvSeqZ))
		(theorem F ws_gvApp0 () #"ws_app bytes_empty bytes_empty = bytes_empty"
			'(ws_appEmptyL ws_gvSeqE))
		(theorem F ws_gvApp1 () #"ws_app ws_gvI1 bytes_empty = ws_gvI1"
			'(ws_appEmptyR ws_gvSeq1))
		(theorem F ws_gvApp2 () #"ws_app ws_gvI1 ws_gvI1 = ws_gvI2"
			'(ws_appSingle (ws_natSet pZeroNat)))
		(theorem F ws_gvApp3 () #"ws_app ws_gvI1 ws_gvI2 = ws_gcRs"
			'(ws_appSingle (ws_natSet pZeroNat)))
		# Peaks `max k 3 = 3` for the live heights `k = 0, 1, 2, 3`
		(theorem F ws_gvPk0 ()
			#"ms (ms (ms mz)) = ws_max (ws_height mz (ws_len bytes_empty)) (ms (ms (ms mz)))"
			(list 'Teqcom
				(list 'mEqTr '(ws_maxEq (mEqTr ws_heightLive ws_lenEmpty) mEqId) (list 'ws_maxR (ws-gvlt 0 3)))))
		(theorem F ws_gvPk1 () #"ms (ms (ms mz)) = ws_max (ws_height mz (ws_len ws_gvI1)) (ms (ms (ms mz)))"
			(list 'Teqcom
				(list 'mEqTr '(ws_maxEq (mEqTr ws_heightLive (ws_lenOf ws_gvSeq1)) mEqId)
					(list 'ws_maxR (ws-gvlt 1 3)))))
		(theorem F ws_gvPk2 () #"ms (ms (ms mz)) = ws_max (ws_height mz (ws_len ws_gvI2)) (ms (ms (ms mz)))"
			(list 'Teqcom
				(list 'mEqTr '(ws_maxEq (mEqTr ws_heightLive (ws_lenOf ws_gvSeq2)) mEqId)
					(list 'ws_maxR (ws-gvlt 2 3)))))
		(theorem F ws_gvPk3 () #"ms (ms (ms mz)) = ws_height mz (ws_len ws_gcRs)"
			'(Teqcom @ mEqTr ws_heightLive (ws_lenOf ws_gvSeq3)))
		(theorem F ws_gvPk3m () #"ms (ms (ms mz)) = ws_max (ws_height mz (ws_len ws_gcRs)) (ms (ms (ms mz)))"
			(list 'Teqcom
				(list 'mEqTr '(ws_maxEq (mEqTr ws_heightLive (ws_lenOf ws_gvSeq3)) mEqId)
					(list 'ws_maxSame (ws-gvnk 3)))))
		# The `if` peak: `max 3 (max 1 (0 + max 3 3)) = 3`
		(theorem F ws_gvPkIf ()
			#"ms (ms (ms mz)) = ws_max (ws_height mz (ws_max (ws_len ws_gvI1) (pAdd (ws_len bytes_empty) (ws_max (ms (ms (ms mz))) (ms (ms (ms mz))))))) (ms (ms (ms mz)))"
			(list 'Teqcom
				(list 'mEqTr
					(list 'ws_maxEq
						(list 'mEqTr 'ws_heightLive
							(list 'mEqTr
								(list 'ws_maxEq '(ws_lenOf ws_gvSeq1) (list 'mEqTr (list 'pAddEq 'ws_lenEmpty (list 'ws_maxSame (ws-gvnk 3))) (list 'Tadd01 (ws-gvnk 3))))
								(list 'ws_maxR (ws-gvlt 1 3)))) 'mEqId) (list 'ws_maxSame (ws-gvnk 3)))))
		# `2^16 < 2^32`, the pages `1 <= 2 <= 65536`
		(theorem F ws_gvLt1 () #"paLT (ms mz) u10000"
			(ws-gvdbl (ws-gvnk 1) 'word_bound1w1
				'(tu2 tu4 tu8 tu10 tu20 tu40 tu80 tu100 tu200 tu400 tu800 tu1000 tu2000 tu4000 tu8000)))
		(theorem F ws_gvLtPage () #"paLT u10000 wasm_mod32"
			(ws-gvdbl 'tu10000 '(ws_ltSelfDbl tu10000 (ordTrans pZeroNat (ordLtSuccSelf pZeroNat) ws_gvLt1))
				'(tu20000 tu40000 tu80000 tu100000 tu200000 tu400000 tu800000 tu1000000 tu2000000 tu4000000
					tu8000000 tu10000000 tu20000000 tu40000000 tu80000000)))
		(theorem F ws_gvLe12 () #"ws_le (ms mz) (ms (ms mz))"
			(ws-gvlt 1 3))
		(theorem F ws_gvLe2M () #"ws_le (ms (ms mz)) u10000"
			'(mpbir (ordSucc (pSuccNat pZeroNat) tu10000) ws_gvLt1))
		(theorem F ws_gvSeqD ()
			#"(seq_of ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))) seq_univ)"
			(mm1-proof (ws-gvseq 'ws_gvD)))
		(theorem F ws_gvNth0 () #"ws_nth ws_gvD mz ws_gvRE0"
			(mm1-proof (ws-gvnth 'ws_gvD 0)))
		(theorem F ws_gvNth1 () #"(ws_nth ws_gvD (ms mz) ws_gvRE1)"
			(mm1-proof (ws-gvnth 'ws_gvD 1)))
		(theorem F ws_gvNth2 () #"(ws_nth ws_gvD (ms (ms mz)) ws_gvR2)"
			(mm1-proof (ws-gvnth 'ws_gvD 2)))
		(theorem F ws_gvNth3 () #"(ws_nth ws_gvD (ms (ms (ms mz))) ws_gvR3)"
			(mm1-proof (ws-gvnth 'ws_gvD 3)))
		(theorem F ws_gvNth4 () #"(ws_nth ws_gvD (ms (ms (ms (ms mz)))) ws_gvR4)"
			(mm1-proof (ws-gvnth 'ws_gvD 4)))
		(theorem F ws_gvNth5 () #"(ws_nth ws_gvD (ms (ms (ms (ms (ms mz))))) ws_gvR5)"
			(mm1-proof (ws-gvnth 'ws_gvD 5)))
		(theorem F ws_gvNth6 () #"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms mz)))))) ws_gvR6)"
			(mm1-proof (ws-gvnth 'ws_gvD 6)))
		(theorem F ws_gvNth7 () #"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms (ms mz))))))) ws_gvR7)"
			(mm1-proof (ws-gvnth 'ws_gvD 7)))
		(theorem F ws_gvNth8 () #"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) ws_gvR8)"
			(mm1-proof (ws-gvnth 'ws_gvD 8)))
		(theorem F ws_gvNth9 () #"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))) ws_gvR9)"
			(mm1-proof (ws-gvnth 'ws_gvD 9)))
		(theorem F ws_gvNth10 ()
			#"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))) ws_gvR10)"
			(mm1-proof (ws-gvnth 'ws_gvD 10)))
		(theorem F ws_gvNth11 ()
			#"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))) ws_gvR11)"
			(mm1-proof (ws-gvnth 'ws_gvD 11)))
		(theorem F ws_gvNth12 ()
			#"(ws_nth ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))) ws_gvR12)"
			(mm1-proof (ws-gvnth 'ws_gvD 12)))
		(define (ws-gvbf k n e)
			(list 'ws_beforeI (ws-gvname "ws_gvNth" k) (ws-gvlt k n)
				(list 'mEqTr 'ws_fstPr (list 'ws_jdgEq 'mEqId 'mEqId 'mEqId e 'mEqId 'mEqId))))
		(define ws-gvoks
			'(ws_gvOk0 ws_gvOk1 ws_gvOk2 ws_gvOk3 ws_gvOk4 ws_gvOk5 ws_gvOk6 ws_gvOk7 ws_gvOk8 ws_gvOk9
				ws_gvOk10 ws_gvOk11 ws_gvOk12))
		(define (ws-gvcases k)
			(if (< k 0) '(La1i (absurd bytes_noZeroIndex))
				(list 'ws_caseStep (ws-gvnk k)
					(list 'ws_rowOkAt 'ws_gvSeqD (ws-gvname "ws_gvNth" k) (mm1-nth k ws-gvoks))
					(ws-gvcases (- k 1)))))
		# Live end of the function body with its three results
		(theorem F ws_gvOk0 () #"ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD mz ws_gvRE0"
			'(ws_rowOkI @ ws_ruleEndI ws_gvTy3 ws_gvTy3 ws_gvTy0 (ws_popdAll ws_gvSeq3) ws_gvPk3))
		# Live end of either `if` arm
		(theorem F ws_gvOk1 () #"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms mz) ws_gvRE1)"
			'(ws_rowOkI @ ws_ruleEndI ws_gvTy3 ws_gvTy3 ws_gvTy0 (ws_popdAll ws_gvSeq3) ws_gvPk3))
		# `i32.load8_u` at offset 0
		(theorem F ws_gvOk2 () #"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms mz)) ws_gvR2)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy3 'ws_gvTy3 'ws_gvTy2
					'(ws_effLoadI ws_fstPr (mpbir (ws_w32Cong ws_sndPr) (iani pZeroNat wasm_zeroLt32)))
					'(ws_popdI (Teqcom ws_gvApp3)) (ws-gvbf 1 2 '(Teqcom ws_gvApp3)) 'ws_gvPk3m)))
		# `i32.const 65536`
		(theorem F ws_gvOk3 () #"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms mz))) ws_gvR3)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy2 'ws_gvTy3 'ws_gvTy2 '(ws_effC32I (iani tu10000 ws_gvLtPage))
					'(ws_popdNone ws_gvSeq2) (ws-gvbf 2 3 '(Teqcom ws_gvApp3)) 'ws_gvPk2)))
		# Second `memory.grow`
		(theorem F ws_gvOk4 () #"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms mz)))) ws_gvR4)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy2 'ws_gvTy3 'ws_gvTy1 'ws_effGrowI
					'(ws_popdI (Teqcom ws_gvApp2)) (ws-gvbf 3 4 '(Teqcom ws_gvApp2)) 'ws_gvPk2)))
		# `i32.const 1` before the second grow
		(theorem F ws_gvOk5 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms mz))))) ws_gvR5)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy1 'ws_gvTy3 'ws_gvTy1
					'(ws_effC32I (iani (pSuccNat pZeroNat) wasm_oneLt32)) '(ws_popdNone ws_gvSeq1)
					(ws-gvbf 4 5 '(Teqcom ws_gvApp2)) 'ws_gvPk1)))
		# First `memory.grow`
		(theorem F ws_gvOk6 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms mz)))))) ws_gvR6)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy1 'ws_gvTy3 'ws_gvTy0 'ws_effGrowI '(ws_popdAll ws_gvSeq1)
					(ws-gvbf 5 6 '(Teqcom ws_gvApp1)) 'ws_gvPk1)))
		# `then` arm start: `i32.const 1`
		(theorem F ws_gvOk7 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms (ms mz))))))) ws_gvR7)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy0 'ws_gvTy3 'ws_gvTy0
					'(ws_effC32I (iani (pSuccNat pZeroNat) wasm_oneLt32)) '(ws_popdAll ws_gvSeqE)
					(ws-gvbf 6 7 '(Teqcom ws_gvApp1)) 'ws_gvPk0)))
		# `else` arm: three `i32.const 0`, last to first
		(theorem F ws_gvOk8 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) ws_gvR8)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy2 'ws_gvTy3 'ws_gvTy2
					'(ws_effC32I (iani pZeroNat wasm_zeroLt32)) '(ws_popdNone ws_gvSeq2)
					(ws-gvbf 1 8 '(Teqcom ws_gvApp3)) 'ws_gvPk2)))
		(theorem F ws_gvOk9 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))) ws_gvR9)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy1 'ws_gvTy3 'ws_gvTy1
					'(ws_effC32I (iani pZeroNat wasm_zeroLt32)) '(ws_popdNone ws_gvSeq1)
					(ws-gvbf 8 9 '(Teqcom ws_gvApp2)) 'ws_gvPk1)))
		(theorem F ws_gvOk10 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))) ws_gvR10)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy0 'ws_gvTy3 'ws_gvTy0
					'(ws_effC32I (iani pZeroNat wasm_zeroLt32)) '(ws_popdAll ws_gvSeqE)
					(ws-gvbf 9 10 '(Teqcom ws_gvApp1)) 'ws_gvPk0)))
		# The `if`: arms at rows 7 and 10 under the label `[i32, i32, i32]`, the rest of the body at row 0
		(theorem F ws_gvOk11 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))) ws_gvR11)"
			(list 'ws_rowOkI
				(list 'ws_ruleIfI 'ws_gvTy1 'ws_gvTy3 'ws_gvTy0 'ws_gvTy0 'ws_gvTy3
					'(ws_popdI (Teqcom (mEqTr (ws_appEq (seq_consCong ws_revEmpty) mEqId) ws_gvApp1)))
					(list 'ws_beforeI 'ws_gvNth7 (ws-gvlt 7 11)
						'(mEqTr ws_fstPr
							(ws_jdgEq (seq_consCongX (Teqcom ws_gvRev3)) mEqId mEqId (Teqcom ws_revEmpty)
								(Teqcom ws_gvRev3) mEqId)))
					(list 'ws_beforeI 'ws_gvNth10 (ws-gvlt 10 11)
						'(mEqTr ws_fstPr
							(ws_jdgEq (seq_consCongX (Teqcom ws_gvRev3)) mEqId mEqId (Teqcom ws_revEmpty)
								(Teqcom ws_gvRev3) mEqId)))
					(ws-gvbf 0 11 '(Teqcom (mEqTr (ws_appEq ws_gvRev3 mEqId) (ws_appEmptyR ws_gvSeq3))))
					'ws_gvPkIf)))
		# Body start: `i32.const 1`, the condition
		(theorem F ws_gvOk12 ()
			#"(ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))) ws_gvR12)"
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI 'ws_gvTy0 'ws_gvTy3 'ws_gvTy0
					'(ws_effC32I (iani (pSuccNat pZeroNat) wasm_oneLt32)) '(ws_popdAll ws_gvSeqE)
					(ws-gvbf 11 12 '(Teqcom ws_gvApp1)) 'ws_gvPk0)))
		(theorem F ws_gvRows ((i r set))
			#"bytes_at ws_gvD i r -> ws_rowOk ws_gvFs bytes_empty ws_gcRs ws_gvD i r"
			(list 'Lmpd '(Lsyl anl (seq_bound ws_gvSeqD)) (ws-gvcases 12)))
		(theorem F ws_gvCert () #"ws_cert ws_gvFs bytes_empty ws_gcRs ws_gvD"
			'(ian (!! ws_seqEx aux1 ws_gvSeqD) (!! ax_gen i @ !! ax_gen r ws_gvRows)))
		# The body derives `[] -> [i32, i32, i32]` with exactly the annotated peak 3
		(theorem F ws_gvTyped ()
			#"ws_typed ws_gvFs bytes_empty ws_gcRs bytes_empty ws_gcBody (ms (ms (ms mz)))"
			'(ws_typedI ws_gvTy0 ws_gvTy3 ws_gvTy0 ws_gvApp0 ws_gvRev3 ws_gvSeqD ws_gvCert ws_gvNth12 ws_fstPr))
		# The growcase module validates: its one function types with peak 3, pages `1 <= 2 <= 65536`, no data
		(theorem F pub ws_gcValid () #"ws_valid ws_gcMod"
			'(ws_validOne ws_gvSetF ws_gvLe12 ws_gvLe2M bytes_emptySeq (ws_funcOkI ws_gvTyped)))
		# Closed milestone: valid, and budget 5 runs 12 live edges from boot to the results `[0, 2^32 - 1, 1]` in two pages
		(theorem F pub ws_gcMilestone ()
			#"ws_valid ws_gcMod /\ ws_steps ws_gcMod ws_gcN5 ws_gcN12 (ws_boot ws_gcMod bytes_empty) (ws_ok ws_gcWords ws_gcGrown)"
			'(iani ws_gcValid ws_gcRun))))
