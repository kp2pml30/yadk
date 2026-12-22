# The forgets of the bottom's memory seen in the ELF's memory
(define-library (backend amd64-bootstrap proof valforget)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof rel) F) backend/amd64-bootstrap/proof/rel:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/valforget"))
		(import-unit F backend/amd64-bootstrap/proof/rel:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(theorem F abp_fgAtC ((A B class) (i o set)) #"A = B -> (bytes_at A i o <-> bytes_at B i o)" (proof (by congr)))
		(theorem F abp_fgSeqC ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)" (proof (by congr)))
		(theorem F abp_fgWrC ((S A W W2 K class)) #"W = W2 -> seq_write S A W K = seq_write S A W2 K" (proof (by congr)))
		(theorem F abp_fgMemC ((N K M M2 class)) #"M = M2 -> (abp_mem N K M <-> abp_mem N K M2)" (proof (by congr)))
		# an octet of the write of the memory's own octets is the memory's
		(theorem F abp_fgIxC ((B class) (i j o set)) #"i =s j -> (bytes_at B i o <-> bytes_at B j o)" '(!! exeqd p @ aneq1d fOpL))
		(theorem F abp_fgSub ((M A X class) (i o set) (bound j m set))
			#"bytes_at (seq_write M A (bytes_slice M A X) X) i o -> bytes_at M i o"
			(let* ((h '(Lsyl anr anl)) (eqi '(Lsyl anlr anl)) (e1 '(Lsyl anl anr)) (at '(Lsyl anr anr))
					(k `(mpbid (Lsyl abp_fgIxC (Lsyl (bi1i mSetEq) (mEqTrd (opsSym ,e1) ,eqi))) ,at))
					(s1 `(Lsyl (bi1i (!! bytes_sliceAt m)) anr)))
				`(Lmpd (bi1i (!! seq_writeAt j)) (eord
					(La1i (!! eex j (Lmpd (Lsyl anr ,s1) (Lcom12 (!! eex m (Lcom12 (exp ,k)))))))
					(La1i anr)))))
		(theorem F abp_fgMem ((N K M A X class) (bound i o set))
			#"abp_mem N K M -> abp_mem N K (seq_write M A (bytes_slice M A X) X)"
			(with-dummies (p j1 m1 q1) '(iand anl (!! iald i (!! iald o (exp (Lmpd (Lsyl abp_fgSub anr)
				(Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl anr anl))))))))))
		# the octets of a window are finite
		(theorem F abp_fgFin ((W X class) (bound j b n set))
			#"bytes_seq W X -> A. j A. b (bytes_at W j b -> finiteNat b)"
			(let* ((bb `(Lmpd ,(at 1 1) (Lsyl bytes_bound ,(up 1))))
					(pn `(word_belowNat ,(snd bb))))
				`(!! iald j (!! iald b (exp (Lmpd ,pn (Lcom12 (!! eex n (Lcom12 (exp
					(mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anrr)) anrl)))))))))))
		(theorem F pub abp_forgetNew ((N K M A X class) (bound n w j b set) (hm #"xSet M"))
			#"pNat A -> abp_mem N K M -> mem_raw_writable M A X -> E. n (mem_raw_forgetRel M A X n /\ abp_mem N K n)"
			(let* ((wr (at 2 2)) (wr1 `(Lsyl ,wr anl)) (mem1 `(Lsyl ,(at 2 1) anl))
					(hsn `(sylc (!! abp_writeSet j b hm) ,(up 2) (Lsyl (!! abp_fgFin j b w) ,wr)))
					(bw `(iand (mpbird (Lsyl abp_fgSeqC anr) (Lsyl ,wr ,(up 2)))
						(mEqTrd anlr (opsSym (Lsyl abp_fgWrC anr)))))
					(exw `(Lmpd (Lsyl bytes_materialize ,wr1) (!! eximd w (exp ,bw))))
					(memn `(mpbird (Lsyl abp_fgMemC anr) (Lsyl (!! abp_fgMem j b) ,mem1))))
				`(exp @ exp @ Lmpd ,hsn (!! eximd n (exp (iand (iand ,wr1 ,exw) ,memn))))))
		))
