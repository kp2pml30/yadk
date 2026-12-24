# The lists of octets
(define-library (frontend lisp lower proof octet-list)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof rests) F) frontend/lisp/lower/proof/rests:)
		(prefix (only (frontend lisp source one-octets) F) frontend/lisp/source/one-octets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/octet-list"))
		(import-unit F frontend/lisp/lower/proof/rests:F)
		(import-unit F frontend/lisp/source/one-octets:F)
		(define V 'xSetS)
		(define nil (pS (num 0) (num 0)))
		(theorem F lzListedNil ((bound i y set)) #"lp_octets lm_nil bytes_empty"
			(with-dummies (d1 d2 d3) `(ax_mp tru (Lmpd (La1i ,(pS nil (num 0))) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i loOctAt) (orld anr)))))))))
		(theorem F pub lz_octetsNil () #"lp_octets lm_nil bytes_empty" (named 'lzListedNil))
		(define pair-set `(La1i ,(pS (num 2) (pS (pS (num 8) V) V))))
		(define cons-set `(Lsyl sxrSeqSet (sylc sxrSeqCons (La1i ,V) (Lsyl (!! loOctSeq l s) anr))))
		(theorem F lzBothSet ((A B class) (bound a b p set)) #"xSet A /\ xSet B -> xSet (pr A B)"
			`(!! opsUse a anl (!! opsUse b ,(snd 'anl) (Lmpd (La1i ,(pS V V)) (!! eximd p (exp (mEqTrd anr ,(cong2 (at 3 1) (at 3 2)))))))))
		(define octets "lp_octets (lm_pair (lp_nat b) l) (seq_cons b s)")
		(theorem F lzListedCons ((bound b l s i x y p q r set)) (str "word_below word_mod8 b /\\ lp_octets l s -> " octets)
			`(Lmpd (Lsyl (!! lzBothSet p q r) (iand ,pair-set ,cons-set))
				(Lmpd anr (!! sx_indI1c x y (exp (exp (!! iald i (exp (Lsyl (bi2i loOctAt) (orrd ,(ex '(b l s)
					`(iand (iand (Lsyl smMem (iand ,(at 3 1) ,(at 3 3))) ,(fst (up 3))) ,(at 3 2)))))))))))))
		(theorem F pub lz_octetsCons ((bound b l s set)) (str "word_below word_mod8 b /\\ lp_octets l s -> " octets) (named '(!! lzListedCons b l s)))
		(theorem F lzListedNo ((t r x set)) #"x = pr t r /\ x = pr lm_nil bytes_empty -> t = lm_nil /\ r = bytes_empty" '(:steps (by decide)))
		(theorem F lzPrParts ((t r a c set)) #"pr t r = pr a c -> t = a /\ r = c" '(:steps (by decide)))
		(theorem F lzListedIs ((t r x b set) (bound l s a c set))
			#"(x = pr t r /\ x = pr (lm_pair (lp_nat b) l) (seq_cons b s)) /\ lp_octets l s -> t = lm_pair (lp_nat b) l /\ r = seq_cons b s"
			`(!! opsUse a ,pair-set (!! opsUse c (Lsyl ,cons-set anl)
				,(note `(Lsyl lzPrParts (mEqTrd (opsSym ,(pth (up 2) 'anl 'anl)) ,(to (pth (up 2) 'anl 'anr) (cong2 (at 2 1) (at 2 2)))))
					`(iand (mEqTrd ,(fst 'anr) ,(at 3 1)) (mEqTrd ,(snd 'anr) ,(at 3 2)))))))
		(define by-first
			#"lp_octets t r -> t = lm_nil /\ r = bytes_empty \/ E. b E. l E. s ((lp_octets l s /\ word_below word_mod8 b) /\ (t = lm_pair (lp_nat b) l /\ r = seq_cons b s))")
		(theorem F lzListedCase ((t r set) (bound b l s x j z a c set)) by-first
			`(!! sxuInv x j z loOctMono (Lmpd (Lsyl (bi1i loOctAt) ,(snd 'anl)) (eord
				(exp (orld (Lsyl lzListedNo (iand anlr anr))))
				(syl6 orr ,(im-ex '(b l s) (note `(Lsyl sxuOfAt (sylc (!! sxuSub z) ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl)))
					`(iand (iand anr ,(pth (up 1) 'anr 'anl 'anr)) (Lsyl (!! lzListedIs l s a c) (iand (iand ,(snd (up 2)) ,(pth (up 1) 'anr 'anr)) anr))))))))))
		(theorem F pub lz_octetsCase ((t r set) (bound b l s set)) by-first (named '(!! lzListedCase b l s)))

		# -- They are sequences
		(def F local lzSeqs ((dummy p l s set)) class #"{p | E. l E. s (p = pr l s /\ x_seq s)}")
		(theorem F lzSeqsC ((A B class) (bound l s set)) #"A = B -> (E. l E. s (A = pr l s /\ x_seq s) <-> E. l E. s (B = pr l s /\ x_seq s))" (proof (by congr)))
		(theorem F lzSameSecond ((t r l s set)) #"pr t r = pr l s -> s = r" '(:steps (by decide)))
		(theorem F lzSeqsOf ((t r set) (bound p v l s set)) #"pr t r e. lzSeqs -> x_seq r"
			'(Lsyl (!! eex l (!! eex s (mpbid (Lsyl ioSeqC (Lsyl lzSameSecond anl)) anr))) (!! sx_abE p v (!! lzSeqsC l s))))
		(theorem F lzSeqsAt ((A T S class) (bound p l s set) (hT #"xSet T")) #"(A = pr T S /\ xSet S) /\ x_seq S -> E. l E. s (A = pr l s /\ x_seq s)"
			`(!! opsUse p ,(snd 'anl) (!! xPut l hT ,(put-as 's V `(iand (mEqTrd ,(pth (up 3) 'anl 'anl) (opsSym ,(cong2 (at 3 2) `(mEqTrd anr ,(at 3 1)))))
				(mpbird (Lsyl ioSeqC (mEqTrd anr ,(at 3 1))) ,(snd (up 3))))))))
		(theorem F lzSeqIsSet ((S N class) (bound s set)) #"bytes_seq S N -> xSet S" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F lzSeqOneMore ((b s set)) #"word_below word_mod8 b /\ x_seq s -> x_seq (seq_cons b s) /\ xSet (seq_cons b s)"
			(named `(Lmpd (sylc bytes_catSeq (sylc bytes_oneSeq anl ,refl) anr) (exp (iand (Lsyl x_seqView anr) (Lsyl (!! lzSeqIsSet q1) anr))))))
		(theorem F lzListedSeq ((t r set) (bound i y z p v l s b k m set)) #"lp_octets t r -> x_seq r"
			`(Lsyl (!! lzSeqsOf p v l s) (!! sx_indInd2 i y z (exp (Lsyl (bi2i (!! mBeta p (Lsyl (!! lzSeqsC k m) (bi2i mSetEq))))
				(Lmpd (Lsyl (bi1i loOctAt) anr) (eord
					(exp (Lsyl (!! lzSeqsAt p k m ,nil) (iand (iand anr (La1i ,(num 0))) (La1i (ax_mp bytes_emptySeq x_seqView)))))
					,(case-ex '(b l s) `(Lmpd (Lsyl lzSeqOneMore (iand ,(pth 'anr 'anl 'anr) (Lsyl (!! lzSeqsOf p v k m) (sylc (!! sxuSub z) ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl)))))
						(exp (Lsyl (!! lzSeqsAt p k m ,(pS (num 2) (pS (pS (num 8) V) V))) (iand (iand ,(pth (up 1) 'anr 'anr) ,(snd 'anr)) ,(fst 'anr)))))))))))))
		(theorem F pub lz_listedSeq ((t r set)) #"lp_octets t r -> x_seq r" (named 'lzListedSeq))
))
