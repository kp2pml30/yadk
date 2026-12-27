# What a history without an exit with 0 has read and written, call by call
(define-library (frontend lisp compiler top logs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (frontend lisp compiler top calls) F) frontend/lisp/compiler/top/calls:)
		(prefix (only (frontend sx baseline proof write) F) frontend/sx/baseline/proof/write:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/top/logs"))
		(import-unit F frontend/lisp/compiler/top/calls:F)
		(import-unit F frontend/sx/baseline/proof/write:F)
		(define str string-append)
		(define Z (num 0))
		(define (raw p) `(Lsyl (bi1i mSetEq) ,p))
		(define (neg p) `(Lsyl inot (exp ,p)))

		(def F lct_log ((W class) (h set) (A class) (dummy a set)) wff #"E. a (a = A /\ io_log W h a)")
		(def F lct_open ((h set) (A O class)) wff #"((lct_log mz h A /\ lct_log u1 h O) /\ (x_seq A /\ x_seq O)) /\ ~ io_exits h mz")
		(def F lct_quiet ((K class) (dummy h set)) wff "A. h (~ io_exits h mz -> h ec. K)")
		(def F lct_ends ((K A O class) (dummy h set)) wff #"A. h (lct_log mz h A /\ lct_log u1 h O -> h ec. K)")

		# --1 file and 1 event
		(theorem F lct_seqSet ((A class) (bound s set)) "x_seq A -> xSet A" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F lct_logC ((W A B class) (h set)) "A = B -> (lct_log W h A <-> lct_log W h B)" (proof (by congr)))
		(theorem F lct_logH ((W A class) (h g set) (bound a set)) "h = g -> (lct_log W h A <-> lct_log W g A)" '(!! exeqd a (aneq2d ioLogH)))
		(theorem F lct_logNil ((W class) (h set) (bound a set)) "h = mz -> lct_log W h mz"
			`(!! xPut a ,Z (iand anr (Lsyl ioLogNil (iand anl anr)))))
		(theorem F lct_logNext ((W A D class) (h e k set) (bound a c s set))
			#"((lct_log W h A /\ k = pr e h) /\ io_octets W e = D) /\ x_seq (io_cat A D) -> lct_log W k (io_cat A D)"
			(uses '(a) (pth 'anl 'anl 'anl)
				`(!! opsUse c (Lsyl (!! lct_seqSet s) ,(snd (up 1)))
					,(ex '(c) `(iand anr (Lsyl ioLogCons (iand (iand ,(snd (at 2 1)) ,(pth (up 2) 'anl 'anl 'anr))
						,(to 'anr `(Lsyl ioCatC (iand ,(fst (at 2 1)) ,(pth (up 2) 'anl 'anr)))))))))))
		(theorem F lct_logSame ((W A class) (h e k set)) #"((lct_log W h A /\ k = pr e h) /\ io_octets W e = mz) /\ x_seq A -> lct_log W k A"
			(let ((cat `(Lsyl ioCatNil (iand anr ,same))))
				(named `(mpbid (Lsyl lct_logC ,cat) (Lsyl lct_logNext (iand anl (mpbird (Lsyl ioSeqC ,cat) anr)))))))
		(theorem F lct_exitsNext ((h e k set)) #"(~ io_exits h mz /\ k = pr e h) /\ ~ e = linux_amd64_exitEvent mz -> ~ io_exits k mz"
			(neg (split `(Lsyl ioExitCons (iand anr ,(snd (fst (up 1)))))
				`(sylc absurd ,(snd (up 2)) anr) `(sylc absurd ,(fst (fst (up 2))) anr))))

		# --What the event E moves: the octets D from stdin, S to stdout
		(def F lct_moves ((e set) (D S class)) wff #"(io_octets mz e = D /\ io_octets u1 e = S) /\ ~ e = linux_amd64_exitEvent mz")
		(define after #"((lct_open h A O /\ k = pr e h) /\ ")
		(define (was . path) (apply pth (cons 'anl (append '(anl anl) path))))
		(define next-is (pth 'anl 'anl 'anr))
		(define (moved . path) (apply pth (cons 'anl (cons 'anr path))))
		(define (log-by rule log move seq) `(Lsyl ,rule (iand (iand (iand ,log ,next-is) ,move) ,seq)))
		(define ends `(Lsyl lct_exitsNext (iand (iand ,(was 'anr) ,next-is) ,(moved 'anr))))
		(theorem F lct_openIn ((A O D class) (h e k set)) (str after #"lct_moves e D mz) /\ x_seq (io_cat A D) -> lct_open k (io_cat A D) O")
			(named `(iand (iand (iand ,(log-by 'lct_logNext (was 'anl 'anl 'anl) (moved 'anl 'anl) 'anr) ,(log-by 'lct_logSame (was 'anl 'anl 'anr) (moved 'anl 'anr) (was 'anl 'anr 'anr)))
				(iand anr ,(was 'anl 'anr 'anr))) ,ends)))
		(theorem F lct_openOut ((A O S class) (h e k set)) (str after #"lct_moves e mz S) /\ x_seq (io_cat O S) -> lct_open k A (io_cat O S)")
			(named `(iand (iand (iand ,(log-by 'lct_logSame (was 'anl 'anl 'anl) (moved 'anl 'anl) (was 'anl 'anr 'anl)) ,(log-by 'lct_logNext (was 'anl 'anl 'anr) (moved 'anl 'anr) 'anr))
				(iand ,(was 'anl 'anr 'anl) anr)) ,ends)))
		(theorem F lct_openC ((A B O class) (h set)) "A = B -> (lct_open h A O <-> lct_open h B O)" (proof (by congr)))
		(theorem F lct_openSame ((A O class) (h e k set)) (str "(lct_open h A O /\\ k = pr e h) /\\ lct_moves e mz mz -> lct_open k A O")
			(let* ((seq (pth 'anl 'anl 'anl 'anr 'anl)) (cat `(Lsyl ioCatNil (iand ,seq ,same))))
				`(mpbid (Lsyl lct_openC ,cat) (Lsyl lct_openIn (iand Lid (mpbird (Lsyl ioSeqC ,cat) ,seq))))))
		(theorem F pub lct_openNil ((h set)) "h = mz -> lct_open h mz mz"
			(named `(iand (iand (iand lct_logNil lct_logNil) (La1i (iani ioSeqNil ioSeqNil))) ,(neg '(Lsyl ioExitsNil Lid)))))

		# --The calls
		(theorem F lct_readMoves ((N R D class) (e set) (bound n r d set)) #"((xSet N /\ xSet R) /\ xSet D) /\ e = linux_amd64_readEvent mz N R D -> lct_moves e D mz"
			`(!! opsUse n ,(pth 'anl 'anl 'anl) (!! opsUse r ,(pth (up 1) 'anl 'anl 'anr) (!! opsUse d ,(pth (up 2) 'anl 'anr)
				,(note (to (snd (up 3)) `(Lsyl xEq2 (Lsyl xEq2 ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3))))))
					`(iand (iand (mEqTrd (Lsyl ioReadIn anr) ,(at 4 3)) (Lsyl ioReadOut anr)) ,(fst '(Lsyl ioReadGoes anr))))))))
		(define (with-write body)
			`(!! opsUse b ,(pth 'anl 'anl 'anl) (!! opsUse r ,(pth (up 1) 'anl 'anl 'anr)
				,(note (to (snd (up 2)) (congr 'congr_linux_amd64_writeEvent same (at 2 1) (at 2 2))) body))))
		(theorem F lct_writeMoves ((B R class) (e set) (bound b r set)) #"((xSet B /\ xSet R) /\ ~ linux_amd64_error R) /\ e = linux_amd64_writeEvent u1 B R -> lct_moves e mz (seq_take B R)"
			(with-write `(iand (iand (Lsyl ioWriteIn anr)
				(mEqTrd (Lsyl ioWriteOut (iand anr (mpbird (noteqd (Lsyl ioErrC ,(at 3 2))) ,(pth (up 3) 'anl 'anr)))) (Lsyl ioTakeC (iand ,(at 3 1) ,(at 3 2))))) ,(fst '(Lsyl ioWriteGoes anr)))))
		(theorem F lct_writeFails ((B R class) (e set) (bound b r set)) #"((xSet B /\ xSet R) /\ linux_amd64_error R) /\ e = linux_amd64_writeEvent u1 B R -> lct_moves e mz mz"
			(with-write `(iand (iand (Lsyl ioWriteIn anr)
				(Lsyl ioWriteErr (iand anr (orrd (mpbird (Lsyl ioErrC ,(at 3 2)) ,(pth (up 3) 'anl 'anr)))))) ,(fst '(Lsyl ioWriteGoes anr)))))
		# another file than W
		(theorem F lct_writeNone ((W X class) (e b r set) (bound x set) (hW "xSet W") (hX "xSet X") (ne "~ X = W")) "e = linux_amd64_writeEvent X b r -> io_octets W e = mz"
			`(!! iald x (ibid (exp (sylc absurd (La1i ne) ,(fst (fst '(mpbid (Lsyl (ioOctWrite hW hX) anl) anr))))) (exp (sylc absurd (La1i mNoBits) anr)))))
		(theorem F lct_writeOther ((B R class) (e set) (bound b r set)) #"((xSet B /\ xSet R) /\ T.) /\ e = linux_amd64_writeEvent u2 B R -> lct_moves e mz mz"
			(named (with-write `(iand (iand (Lsyl (lct_writeNone ,Z ,(num 2) ,(ne 2 0)) anr) (Lsyl (lct_writeNone ,(num 1) ,(num 2) ,(ne 2 1)) anr))
				,(neg `(xTag ,(num 1) ,(num 60) ,(ne 1 60) ,(snd 'anl) anr))))))
		(theorem F lct_exitMoves ((C class) (e set) (hC "xSet C")) #"e = linux_amd64_exitEvent C /\ ~ C = mz -> lct_moves e mz mz"
			(named `(iand (iand (Lsyl ioExitNo anl) (Lsyl ioExitNo anl))
				,(neg `(sylc absurd ,(snd (up 1)) ,(snd `(xInjD ,(num 60) hC ,(num 60) ,Z ,(tr2 (fst (up 1)) 'anr))))))))

		# --What may have happened after a call
		(def F lct_took ((M U C A O class) (r m k set) (dummy w set)) wff
			#"E. w ((bytes_seq w C /\ m = seq_write M U w C) /\ ((pNat r /\ ~ paLT C r) /\ lct_open k (io_cat A (bytes_slice w mz r)) O))")
		(define (called . path) (apply pth (cons 'anl (cons 'anr path))))
		(theorem F lct_catC ((A D E class)) "D = E -> io_cat A D = io_cat A E" (proof (by congr)))
		(theorem F pub lct_readSays ((M U C A O class) (r m e h k set) (hC "xSet C"))
			#"(lct_open h A O /\ linux_amd64_readRel M mz U C r m e) /\ k = pr e h -> linux_amd64_error r /\ lct_open k A O \/ lct_took M U C A O r m k"
			(named (uses '(w d) (called 'anr)
				(let* ((k-is (snd (up 2))) (open (pth (up 2) 'anl 'anl)) (seq-in (pth open 'anl 'anr 'anl)) (seq-w (pth (at 2 1) 'anl 'anl))
						(moves `(Lsyl lct_readMoves (iand (La1i (iani (iani hC ,V) ,V)) ,(pth (at 2 1) 'anr 'anl))))
						(goes (λ (seq) `(Lsyl lct_openIn (iand (iand (iand ,open ,k-is) ,moves) ,seq)))))
					(split (pth 'anr 'anr 'anr)
						`(orrd ,(ex '(w) `(iand ,(fst (at 2 1)) (iand ,(fst 'anr)
							(mpbid (Lsyl lct_openC (Lsyl lct_catC ,(snd 'anr)))
								,(goes `(Lsyl ioCatSeq (iand ,seq-in (mpbird (Lsyl xSeqC ,(snd 'anr)) (Lsyl skmTakeSeq (iand ,seq-w ,(fst 'anr))))))))))))
						(let ((cat `(Lsyl ioCatNil (iand ,seq-in ,(snd 'anr)))))
							`(orld (iand ,(fst 'anr) (mpbid (Lsyl lct_openC ,cat) ,(goes `(mpbird (Lsyl ioSeqC ,cat) ,seq-in)))))))))))
		(theorem F pub lct_writeSays ((M U C A O class) (r e h k set))
			#"(lct_open h A O /\ linux_amd64_writeRel M u1 U C r e) /\ k = pr e h -> linux_amd64_error r /\ lct_open k A O \/ (~ linux_amd64_error r /\ (pNat r /\ ~ paLT C r)) /\ lct_open k A (io_cat O (seq_take (bytes_slice M U C) r))"
			(let ((g (λ (p) `(Lsyl ,p anl))) (rel (λ path (apply pth (append '(anl anr) path)))))
				(let* ((opened `(iand ,(pth 'anl 'anl) anr)) (sets `(iand (Lsyl abp_scSliceSet ,(rel 'anl)) (La1i ,V))) (event (rel 'anr 'anl)))
					(named `(casesd
						(exp (orld (iand anr (Lsyl lct_openSame (iand ,(g opened) (Lsyl lct_writeFails (iand (iand ,(g sets) anr) ,(g event))))))))
						(exp (orrd ,(note `(Lmpd ,(g (rel 'anr 'anr)) (eord (exp anr) (exp (sylc absurd ,(at 2 1) anr))))
							(let ((h (λ (p) `(Lsyl ,p ,(up 2)))))
								`(iand (iand ,(at 2 1) anr) (Lsyl lct_openOut (iand (iand ,(h opened) (Lsyl lct_writeMoves (iand (iand ,(h sets) ,(at 2 1)) ,(h event))))
									(Lsyl ioCatSeq (iand ,(h (pth 'anl 'anl 'anl 'anr 'anr)) (Lsyl skmTakeSeq (iand ,(h (rel 'anl)) anr))))))))))))))))
		(theorem F pub lct_errorSays ((M U C A O class) (r e h k set)) #"(lct_open h A O /\ linux_amd64_writeRel M u2 U C r e) /\ k = pr e h -> lct_open k A O"
			(let ((rel (λ path (apply pth (append '(anl anr) path)))))
				(named `(Lsyl lct_openSame (iand (iand ,(pth 'anl 'anl) anr) (Lsyl lct_writeOther (iand (iand (iand (Lsyl abp_scSliceSet ,(rel 'anl)) (La1i ,V)) (La1i tru)) ,(rel 'anr 'anl))))))))

		# --The claim K of the histories
		(theorem F lct_quietAt ((K class) (b set) (bound h set)) #"lct_quiet K /\ ~ io_exits b mz -> b ec. K"
			(wits `((h ,V)) `(mpbid (Lsyl xClel ,(raw 'anr)) (Lmpd (mpbird (noteqd (Lsyl ioExitsH anr)) ,(snd (up 1))) (Lsyl (!! eal h) ,(fst (up 1)))))))
		(theorem F lct_endsAt ((K A O class) (b set) (bound h set)) #"lct_ends K A O /\ (lct_log mz b A /\ lct_log u1 b O) -> b ec. K"
			(named (wits `((h ,V)) `(mpbid (Lsyl xClel ,(raw 'anr)) (Lmpd (mpbird (aneqd (Lsyl lct_logH anr) (Lsyl lct_logH anr)) ,(snd (up 1))) (Lsyl (!! eal h) ,(fst (up 1))))))))
		(theorem F pub lct_openKeeps ((K A O class) (b set)) #"lct_quiet K /\ lct_open b A O -> b ec. K" (named '(Lsyl lct_quietAt (iand anl (Lsyl anr anr)))))
		(theorem F lct_exitFails1 ((K A O C class) (e h k set) (hC "xSet C")) #"(lct_quiet K /\ lct_open h A O) /\ ((k = pr e h /\ e = linux_amd64_exitEvent C) /\ ~ C = mz) -> k ec. K"
			`(Lsyl lct_openKeeps (iand ,(fst 'anl) (Lsyl lct_openSame (iand (iand ,(snd 'anl) ,(pth 'anr 'anl 'anl)) (Lsyl (lct_exitMoves hC) (iand ,(pth 'anr 'anl 'anr) ,(snd 'anr))))))))
		(define (event-set hC) (pS (num 60) hC))
		(define k-is (to (snd (up 1)) '(Lsyl xEq1 anr)))
		(theorem F pub lct_exitFails ((K A O C class) (h k set) (hC "xSet C")) #"((lct_quiet K /\ lct_open h A O) /\ ~ C = mz) /\ k = pr (linux_amd64_exitEvent C) h -> k ec. K"
			(named (wits `((e ,(event-set 'hC))) `(Lsyl (lct_exitFails1 hC) (iand ,(pth (up 1) 'anl 'anl) (iand (iand ,k-is anr) ,(pth (up 1) 'anl 'anr)))))))
		(theorem F pub lct_exitEnds ((K A O class) (h k set)) #"(lct_ends K A O /\ lct_open h A O) /\ k = pr (linux_amd64_exitEvent mz) h -> k ec. K"
			(named (wits `((e ,(event-set Z)))
				(let* ((open (λ path (apply pth (cons (up 1) (append '(anl anr) path)))))
						(log (λ (side) `(Lsyl lct_logSame (iand (iand (iand ,(open 'anl 'anl side) ,k-is) (Lsyl ioExitNo anr)) ,(open 'anl 'anr side))))))
					`(Lsyl lct_endsAt (iand ,(pth (up 1) 'anl 'anl) (iand ,(log 'anl) ,(log 'anr))))))))
	))
