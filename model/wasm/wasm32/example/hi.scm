(define-library (model wasm wasm32 example hi)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example hi_host) hi-write hi-exit)
		(only (model wasm wasm32 example hi_calls) hi-status hi-out hi-end hi-exitCode)
		(only (model wasm wasm32 example edge) w32ex-step)
		(only (model wasm wasm32 example execute) w32ex-fetchWits w32ex-fetchEq)
		(only (model wasm wasm32 example hi_boot) hi-before hi-after hi-labels hi-return hi-store hi-frame hi-init hi-alloc hi-copy hi-ready)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example hi_program) hi-bits hi-code)
		(prefix (only (model wasm wasm32 example hi_host) F) hi_host:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi"))
		(import-unit F hi_host:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define zero (w32ex-refl 'mz))
		# Retain the accumulated history across the silent second call.
		(def F local hi_reach ((A H class) (dummy s x y n set)) wff
			#"E. s E. x E. y E. n ((s ec. wasip1_starts hi_module /\ (x = pr s mz /\ y = pr A H)) /\ foldVal x (run_step (w32_steps hi_module wp1_host)) n y)")
		(theorem F hi_stepEq ((S E T A B C class))
			#"S = A /\ (E = B /\ T = C) -> (w32_step hi_module wp1_host S E T <-> w32_step hi_module wp1_host A B C)"
			(proof (by congr)))
		(theorem F hi_edge ((S E T class) (ss #"xSet S") (se #"xSet E") (st #"xSet T")
				(step #"w32_step hi_module wp1_host S E T")) #"pr S (pr E T) e. w32_steps hi_module wp1_host"
			`(ax_mp tru @ Lsyl (!! xRelI s p ss (xSetP se st)) @ !! xPut s ss @ !! xPut p (xSetP se st) @ iand
				(iand anlr anr) @ !! xPut e se @ !! xPut t st @ iand
				(mEqTrd ,(w32ex-at 4 2) (opsSym (sylc xPairEq anlr anr)))
				,(w32ex-transport 'hi_stepEq 'step (w32ex-at 4 1) 'anlr 'anr)))
		(theorem F hi_fold ((A H B K class) (b #"xSet B") (k #"xSet K"))
			#"hi_reach A H -> pr (pr A H) (pr B K) e. run_step (w32_steps hi_module wp1_host) -> hi_reach B K"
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
		(theorem F hi_silent ((A H B class) (a #"xSet A") (h #"xSet H") (b #"xSet B")
				(run #"hi_reach A H") (step #"w32_step hi_module wp1_host A mz B")) #"hi_reach B H"
			`(hi_fold b h run (xRunI a h ,z b h (iani (hi_edge a ,z b step) (orl (iani mEqId mEqId))))))
		(theorem F hi_event ((A H B E class) (a #"xSet A") (h #"xSet H") (b #"xSet B") (e #"xSet E") (ne #"~ E = mz")
				(run #"hi_reach A H") (step #"w32_step hi_module wp1_host A E B")) #"hi_reach B (pr E H)"
			'(hi_fold b (xSetP e h) run (xRunI a h e b (xSetP e h) (iani (hi_edge a e b step) (orr (iani ne mEqId))))))
		(theorem F hi_finish ((H class) (h #"xSet H") (run #"hi_reach mz H")) #"H e. wasip1_traces hi_module"
			`(ax_mp tru @ Lsyl (bi2i (!! df_clel h)) @ !! xPut h h @ iand anr @ !! opsUse t (La1i ,z) @ Lmpd
				(opsSym (sylc xPairEq anr anlr)) (La1i (!! w32ex_traceOfFold s t x y n run))))
		(theorem F hi_const ((M G K V L B R N U X class)
				(sg #"xSet G") (sk #"seq_of K N seq_univ") (sv #"seq_of V U seq_univ")
				(sl #"xSet L") (sb #"xSet B") (sr #"xSet R") (bits #"yb_bits u20 X"))
			#"w32_step M wp1_host (w32_run G (seq_cons (w32_const u20 X) K) V L B R) mz (w32_run G K (seq_cons (w32_val u20 X) V) L B R)"
			(let* ((t (w32ex-nset 32)) (x '(xSetN (ax_mp bits (Lsyl anl anr)))) (ins (w32ex-pairs z z t x))
					(ws (w32ex-fetchWits ins 'sg '(ws_seqSet sk) '(ws_seqSet sv) 'sl 'sb 'sr))
					(idx (lambda (j) (w32ex-at 10 j))))
				(with-dummies (o x1 y)
					(w32ex-step 1 `(xPairNe ,z)
						`(ax_mp tru ,(w32ex-puts ws
							`(iand ,(w32ex-fetchEq 7 '(w32_run G (seq_cons (w32_const u20 X) K) V L B R) ins 'sk)
								(orld @ !! xPut c ,z @ !! xPut n ,t @ !! xPut x ,x
									,(w32ex-ands
										(w32ex-transport 'congr_w32_numResult '(w32ex_literal bits) (idx 1) (idx 4) (idx 8) 'anlr 'anr)
										zero `(opsSym ,(w32ex-equal 'congr_w32_run (idx 2) (idx 3)
											(w32ex-equal 'congr_seq_cons (w32ex-pairEq 'anlr 'anr)
												`(mEqTrd ,(w32ex-equal 'congr_seq_drop (idx 4) (idx 8)) (La1i (w32ex_dropZero sv))))
											(idx 5) (idx 6) (idx 7))))))))))))

		# Four boot edges, four constants and the first ordinary call are silent.
		(define (frame i values)
			(hi-frame hi-before `(ws_seqSet ,(w32ex-vecSeq (drop hi-code i))) `(ws_seqSet ,(w32ex-vecSeq values))))
		(define boot
			`(hi_silent ,hi-ready ,z ,(frame 0 '())
				(hi_silent ,hi-copy ,z ,hi-ready
					(hi_silent ,hi-alloc ,z ,hi-copy
						(hi_silent ,hi-init ,z ,hi-alloc (w32ex_reachZero ,hi-init hi_initial) hi_allocate)
						hi_advance)
					hi_install)
				hi_enter))
		(define (pushes i values args run)
			(if (null? args) `(hi_silent ,(frame i values) ,z ,hi-out ,run hi_send)
				(let ((next (cons (w32ex-pairs (w32ex-nset 32) (w32ex-nset (car args))) values)))
					(pushes (+ i 1) next (cdr args)
						`(hi_silent ,(frame i values) ,z ,(frame (+ i 1) next) ,run
							(hi_const ,(hi-store hi-before) ,(w32ex-vecSeq (drop hi-code (+ i 1))) ,(w32ex-vecSeq values)
								,z ,hi-labels ,hi-return ,(hi-bits (car args))))))))
		(theorem F hi_pending () #"hi_reach hi_output mz" (pushes 0 '() '(1 0 1 16) boot))
		(define resumed (hi-frame hi-after hi-exitCode hi-status))
		(define history `(xSetP ,hi-write ,z))
		(theorem F hi_written () #"hi_reach hi_terminate (pr hi_write mz)"
			`(hi_silent ,resumed ,history ,hi-end
				(hi_event ,hi-out ,z ,resumed ,hi-write (xPairNe ,one) hi_pending hi_resume) hi_stop))
		(theorem F pub hi_trace ()
			#"pr (linux_amd64_exitEvent mz) (pr (linux_amd64_writeEvent u1 hi_text (Tb1 u1)) mz) e. wasip1_traces hi_module"
			`(hi_finish (xSetP ,hi-exit ,history)
				(hi_event ,hi-end ,history ,z ,hi-exit (xPairNe ,(w32ex-nset 60)) hi_written hi_halt)))))
