(define-library (model wasm wasm32 example echo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-transport)
		(only (model wasm wasm32 example hi_program) hi-bits hi-code)
		(only (model wasm wasm32 example hi_boot) hi-labels hi-return hi-store hi-frame hi-init)
		(only (model wasm wasm32 example hi_calls) hi-status hi-exitCode)
		(only (model wasm wasm32 example hi_host) hi-exit)
		(only (model wasm wasm32 example echo_program) echo-code echo-else)
		(only (model wasm wasm32 example echo_boot) echo-before echo-alloc echo-copy echo-ready)
		(only (model wasm wasm32 example echo_calls) echo-labels echo-frame echo-test echo-in echo-out echo-end echo-full echo-empty echo-after)
		(only (model wasm wasm32 example echo_control) echo-decision)
		(only (model wasm wasm32 example echo_host) echo-readEvent echo-eofEvent echo-writeEvent)
		(prefix (only (model wasm wasm32 example echo_control) F) echo_control:)
		(prefix (only (model wasm wasm32 example echo_host) F) echo_host:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo"))
		(import-unit F echo_control:F)
		(import-unit F echo_host:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define t (w32ex-nset 32))
		# Keep the accumulated history through every silent edge.
		(def F local echo_reach ((A H class) (dummy s x y n set)) wff
			#"E. s E. x E. y E. n ((s ec. wasip1_starts echo_module /\ (x = pr s mz /\ y = pr A H)) /\ foldVal x (run_step (w32_steps echo_module wp1_host)) n y)")
		(theorem F echo_stepEq ((S E T A B C class))
			#"S = A /\ (E = B /\ T = C) -> (w32_step echo_module wp1_host S E T <-> w32_step echo_module wp1_host A B C)"
			(proof (by congr)))
		(theorem F echo_edge ((S E T class) (ss #"xSet S") (se #"xSet E") (st #"xSet T")
				(step #"w32_step echo_module wp1_host S E T")) #"pr S (pr E T) e. w32_steps echo_module wp1_host"
			`(ax_mp tru @ Lsyl (!! xRelI s p ss (xSetP se st)) @ !! xPut s ss @ !! xPut p (xSetP se st) @ iand
				(iand anlr anr) @ !! xPut e se @ !! xPut t st @ iand
				(mEqTrd ,(w32ex-at 4 2) (opsSym (sylc xPairEq anlr anr)))
				,(w32ex-transport 'echo_stepEq 'step (w32ex-at 4 1) 'anlr 'anr)))
		(theorem F echo_fold ((A H B K class) (b #"xSet B") (k #"xSet K"))
			#"echo_reach A H -> pr (pr A H) (pr B K) e. run_step (w32_steps echo_module wp1_host) -> echo_reach B K"
			`(Lcom12 @ !! eximd s @ !! eximd x @ Lcom12 @ !! eex y @ !! eex n @ exp
				,(w32ex-puts '((v (xSetP b k)))
					`(Lmpd (La1i successorExists) @ !! eximd m @ exp @ iand
						(iand (Lsyl anl (Lsyl anll ,(w32ex-up 2)))
							(iand (Lsyl anl (Lsyl anllr ,(w32ex-up 2))) ,(w32ex-at 2 1)))
						(Lmpd
							(Lsyl (bi2i xEdge) @ sylc xElL
								(opsSym ,(w32ex-pairEq `(Lsyl anr (Lsyl anllr ,(w32ex-up 2))) (w32ex-at 2 1)))
								(Lsyl anr ,(w32ex-up 2)))
							(sylc foldSucc (Lsyl anlr ,(w32ex-up 2)) anr))))))
		(theorem F echo_silent ((A H B class) (a #"xSet A") (h #"xSet H") (b #"xSet B")
				(run #"echo_reach A H") (step #"w32_step echo_module wp1_host A mz B")) #"echo_reach B H"
			`(echo_fold b h run (xRunI a h ,z b h (iani (echo_edge a ,z b step) (orl (iani mEqId mEqId))))))
		(theorem F echo_event ((A H B E class) (a #"xSet A") (h #"xSet H") (b #"xSet B") (e #"xSet E") (ne #"~ E = mz")
				(run #"echo_reach A H") (step #"w32_step echo_module wp1_host A E B")) #"echo_reach B (pr E H)"
			'(echo_fold b (xSetP e h) run (xRunI a h e b (xSetP e h) (iani (echo_edge a e b step) (orr (iani ne mEqId))))))
		(theorem F echo_finish ((H class) (h #"xSet H") (run #"echo_reach mz H")) #"H e. wasip1_traces echo_module"
			`(ax_mp tru @ Lsyl (bi2i (!! df_clel h)) @ !! xPut h h @ iand anr @ !! opsUse t (La1i ,z) @ Lmpd
				(opsSym (sylc xPairEq anr anlr)) (La1i (!! w32ex_traceOfFold s t x y n run))))
		(define (vs xs) `(ws_seqSet ,(w32ex-vecSeq xs)))
		(define boot
			`(echo_silent ,echo-ready ,z ,(hi-frame echo-before (vs echo-code) z)
				(echo_silent ,echo-copy ,z ,echo-ready
					(echo_silent ,echo-alloc ,z ,echo-copy
						(echo_silent ,hi-init ,z ,echo-alloc (w32ex_reachZero ,hi-init echo_initial) echo_allocate)
						echo_advance)
					echo_install)
				echo_enter))
		(define (pushes frame page labels code args history run target call)
			(let loop ((xs code) (vs0 '()) (ns args) (proof run))
				(let ((state (frame page (vs xs) (vs vs0))))
					(if (null? ns) `(echo_silent ,state ,history ,target ,proof ,call)
						(let* ((next (cons (w32ex-pairs t (w32ex-nset (car ns))) vs0))
								(tail (w32ex-vecSeq (cdr xs))))
							(loop (cdr xs) next (cdr ns)
								`(echo_silent ,state ,history ,(frame page `(ws_seqSet ,tail) (vs next)) ,proof
									(hi_const ,(hi-store page) ,tail ,(w32ex-vecSeq vs0) ,z ,labels ,hi-return ,(hi-bits (car ns))))))))))
		(theorem F echo_pending () #"echo_reach echo_input mz"
			(pushes hi-frame echo-before hi-labels echo-code '(0 0 1 16) z boot echo-in 'echo_receive))
		(define read-history `(xSetP ,echo-readEvent ,z))
		(define eof-history `(xSetP ,echo-eofEvent ,z))
		(define write-history `(xSetP ,echo-writeEvent ,read-history))
		(define (select page x code event history read load branch)
			(let ((resume (hi-frame page echo-test hi-status)) (decide (echo-decision page x)))
				`(echo_silent ,decide ,history ,(echo-frame page (vs code) z)
					(echo_silent ,resume ,history ,decide
						(echo_event ,echo-in ,z ,resume ,event (xPairNe ,z) echo_pending ,read) ,load) ,branch)))
		(theorem F echo_writing () #"echo_reach echo_output (pr (linux_amd64_readEvent mz u1 u1 echo_byte) mz)"
			(pushes echo-frame echo-full echo-labels hi-code '(1 0 1 16) read-history
				(select echo-full one hi-code echo-readEvent read-history 'echo_gotByte 'echo_loadFull 'echo_yes) echo-out 'echo_send))
		(define (finish page seq history proof)
			`(echo_finish (xSetP ,hi-exit ,history)
				(echo_event ,(echo-end page) ,history ,z ,hi-exit (xPairNe ,(w32ex-nset 60)) ,proof (echo_halt ,seq))))
		(theorem F pub echo_trace ()
			#"pr (linux_amd64_exitEvent mz) (pr (linux_amd64_writeEvent u1 echo_byte u1) (pr (linux_amd64_readEvent mz u1 u1 echo_byte) mz)) e. wasip1_traces echo_module"
			(let ((resume (echo-frame echo-after hi-exitCode hi-status)))
				(finish echo-after 'echo_afterSeq write-history
					`(echo_silent ,resume ,write-history ,(echo-end echo-after)
						(echo_event ,echo-out ,read-history ,resume ,echo-writeEvent (xPairNe ,one) echo_writing echo_wrote)
						(echo_stop ,echo-after)))))
		# The else literal supplies the zero status rather than a write errno.
		(theorem F echo_stopEOF ()
			#"w32_step echo_module wp1_host (echo_arm echo_empty hi_exitCode (seq_cons (w32_val u20 mz) mz)) mz (echo_end echo_empty)"
			`(mpbir (echo_stepEq (iani (congr_w32_run (iani mEqId (iani mEqId (iani (w32ex_consOne (xSetP ,t ,z))
				(iani mEqId (iani mEqId mEqId)))))) (iani mEqId mEqId))) (echo_stop ,echo-empty)))
		(theorem F pub echo_eofTrace ()
			#"pr (linux_amd64_exitEvent mz) (pr (linux_amd64_readEvent mz u1 mz mz) mz) e. wasip1_traces echo_module"
			(finish echo-empty 'echo_emptySeq eof-history
				(pushes echo-frame echo-empty echo-labels echo-else '(0) eof-history
					(select echo-empty z echo-else echo-eofEvent eof-history 'echo_gotEOF 'echo_loadEmpty 'echo_no)
					(echo-end echo-empty) 'echo_stopEOF)))))
