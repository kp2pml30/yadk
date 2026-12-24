# The octets that the grammar's reader has of a text, with the end of a line behind it
(define-library (frontend lisp push octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp push letters) mp*)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:)
		(prefix (only (frontend lisp push takes) F) frontend/lisp/push/takes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/octets"))
		(import-unit F frontend/lisp/push/takes:F)
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)

		# -- 1 octet more
		(theorem F lhoConsC ((X S Y T class)) #"X = Y /\ S = T -> seq_cons X S = seq_cons Y T" (proof (by congr)))
		(theorem F lhoListC ((X L Y M class)) #"X = Y /\ L = M -> lp_c X L = lp_c Y M" (proof (by congr)))
		(theorem F lhoOctetsC ((R L S T class)) #"R = L /\ S = T -> (lp_octets R S <-> lp_octets L T)" (proof (by congr)))
		(theorem F lhoFin ((y set) (bound n set)) #"pNat y -> finiteNat y" '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F lhoOctetC ((B C class)) #"B = C -> (pNat B /\ paLT B word_mod8 <-> pNat C /\ paLT C word_mod8)" (proof (by congr)))
		(define (code c l) `(xSetP ,(num-set 2) (xSetP (xSetP ,(num-set 8) ,c) ,l)))
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(theorem F lhoRule ((b l s z set)) #"(lp_octets l s /\ (pNat b /\ paLT b word_mod8)) /\ z = seq_cons b s -> lp_octets (lp_c b l) z"
			`(Lmpd (La1i (xSetP ,(code 'xSetS 'xSetS) xSetS))
				(Lmpd ,(fst 'anl) (!! sx_indI1c x1 y1 @ exp @ exp @ !! iald i1 @ exp
					,(wits '((w0 (! xSetS i1)) (w1 (! xSetS y1)) (b1 (! xSetS b)) (l1 (! xSetS l)) (s1 (! xSetS s)))
						`(Lsyl (bi2i xEdge) (Lsyl (!! xRelI w0 w1 xSetS xSetS) ,(ex '(w0 w1)
							`(iand (iand ,(at 8 4) ,(at 8 5)) (orrd ,(ex '(b1 l1 s1)
								`(iand
									(iand
										(sylc xElL ,(pair (sym (at 8 7)) (sym (at 8 8))) (sylc xElR ,(sym (at 8 4)) (Lsyl sxrMem (iand ,(at 8 1) ,(at 8 3)))))
										,(let ((octet `(mpbird (Lsyl lhoOctetC ,(at 8 6)) ,(snd (fst (up 8)))))) `(iand (Lsyl (!! lhoFin n1) ,(fst octet)) ,(snd octet))))
									,(tr (at 8 5) (tr (at 8 2)
										(pair `(Lsyl lhoListC (iand ,(sym (at 8 6)) ,(sym (at 8 7))))
											(tr (snd (up 8)) `(Lsyl lhoConsC (iand ,(sym (at 8 6)) ,(sym (at 8 8))))))))))))))))))))
		(theorem F lhoRuleC ((B L S C M T class) (z set))
			#"B = C /\ (L = M /\ S = T) -> ((lp_octets L S /\ (pNat B /\ paLT B word_mod8)) /\ z = seq_cons B S <-> (lp_octets M T /\ (pNat C /\ paLT C word_mod8)) /\ z = seq_cons C T)" (proof (by congr)))
		# the classes B, L and S, of which S and Z are sets where the premise holds
		(theorem F lhoAdd ((B L S Z class) (hb #"xSet B") (hl #"xSet L"))
			#"(lp_octets L S /\ (pNat B /\ paLT B word_mod8)) /\ (Z = seq_cons B S /\ (xSet S /\ xSet Z)) -> lp_octets (lp_c B L) Z"
			`(!! opsUse b1 (La1i hb) (!! opsUse l1 (La1i hl) (!! opsUse s1 ,(fst (snd (snd (up 2)))) (!! opsUse z1 ,(snd (snd (snd (up 3))))
				(mpbid (Lsyl lhoOctetsC (iand (Lsyl lhoListC (iand ,(at 4 1) ,(at 4 2))) ,(at 4 4)))
					(Lsyl lhoRule (mpbird (Lsyl lhoRuleC (iand ,(at 4 1) (iand ,(at 4 2) ,(at 4 3))))
						(iand ,(fst (up 4)) ,(tr (at 4 4) (fst (snd (up 4)))))))))))))

		# -- The text with its last line ended
		(def F local lhoIs ((R I class)) wff #"x_seq I /\ lp_octets R (io_cat I (bytes_one sxt_lf))")
		(theorem F lhoIoC ((A B C class)) #"A = B -> io_cat A C = io_cat B C" (proof (by congr)))
		(theorem F lhoLenC ((A B class)) #"A = B -> x_len A = x_len B" (proof (by congr)))
		(theorem F lhoCatC ((A B N M C class)) #"A = B /\ N = M -> bytes_cat A N C = bytes_cat B M C" (proof (by congr)))
		(theorem F lhoLess ((N class)) #"pNat N -> pAdd (ms mz) N = ms N" (proof (by lia)))
		(theorem F lhoSet ((B M class)) #"bytes_seq B M -> xSet B" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F lhoEmpty () #"lp_octets lm_nil mz" (proof (by ground)))
		(define line `(ax_mp ,(lt 10 256) (ax_mp ,(nat 10) bytes_oneSeqC)))
		(theorem F lhoLine () #"lp_octets (lp_c sxt_lf lm_nil) (bytes_one sxt_lf)"
			`(ax_mp (iani (iani lhoEmpty (iani ,(nat 10) ,(lt 10 256))) (iani (!! sxb_oneCons i b j) (iani ,(num-set 0) (ax_mp ,line lhoSet))))
				(lhoAdd ,(num-set 10) ,(tset '(0 . 0)))))
		(theorem F lhoNil () #"lhoIs (lp_c sxt_lf lm_nil) (sxd_bytes sx_Nil)"
			`(iani
				(ax_mp (ax_mp sx_isList_Nil abs_octSeq) (Lsyl x_seqView anr))
				(ax_mp lhoLine (bi2i (ax_mp (iani mEqId (mEqTr (ax_mp sxd_bytesNil lhoIoC) (ax_mp ,line ioCatNilL))) lhoOctetsC)))))
		(theorem F lhoCons ((r set) (C T class))
			#"(C e. abs_byte /\ sx_isList abs_byte T) /\ lhoIs r (sxd_bytes T) -> lhoIs (lp_c (natv C) r) (sxd_bytes (sx_Cons C T))"
			(let*
				((octet (snd `(Lsyl abs_byteE ,(fst 'anl))))
					(typed (fst `(Lsyl abs_byteE ,(fst 'anl))))
					(below `(iand (Lsyl natvNat ,typed) ,octet))
					(rest (snd 'anl))
					(seq (fst 'anr))
					(one (mp* 'bytes_oneSeqC (fst below) (snd below)))
					(is-cons (mp* 'sxd_bytesCons typed (fst `(Lsyl abs_octSeq ,rest))))
					(both (snd `(Lsyl abs_octSeq ,(mp* 'sx_isList_Cons (fst 'anl) rest))))
					(nat-len `(Lsyl xSqNat ,seq))
					(longer (tr `(Lsyl lhoLenC ,is-cons) (tr `(Lsyl x_seqLength ,(mp* 'bytes_catSeq one seq)) `(Lsyl lhoLess ,nat-len))))
					(moved (tr `(Lsyl lhoCatC (iand ,is-cons ,longer)) (mp* '(!! sxb_catCons i b j k m w) nat-len `(La1i (ax_mp ,line (bi1i seq_bytes)))))))
				`(iand (Lsyl x_seqView ,both)
					(Lsyl (lhoAdd sxd_natvSet xSetS)
						(iand (iand ,(snd 'anr) ,below)
							(iand ,moved
								(iand (Lsyl lhoSet ,(mp* 'bytes_catSeq seq `(La1i ,line)))
									(Lsyl lhoSet ,(mp* 'bytes_catSeq `(Lsyl x_seqView ,both) `(La1i ,line))))))))))))
