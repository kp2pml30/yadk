# A word that gets its octets 1 by 1, the next one on top
(define-library (frontend lisp lower proof layers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof makers) F) frontend/lisp/lower/proof/makers:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/layers"))
		(import-unit F frontend/lisp/lower/proof/makers:F)
		(def F lz_top ((M P class) (dummy w c set)) wff
			#"A. w A. c ((pNat w /\ paLT w P) /\ (pNat c /\ paLT c u100) -> mem_raw_le (ms M) (pAdd w (pMul c P)) = io_cat (mem_raw_le M w) (seq_cons c mz))")
		(def F local lzxTop ((M P w c class)) wff
			#"(pNat w /\ paLT w P) /\ (pNat c /\ paLT c u100) -> mem_raw_le (ms M) (pAdd w (pMul c P)) = io_cat (mem_raw_le M w) (seq_cons c mz)")
		(theorem F lzxTopE ((M P class) (bound w c set)) #"lz_top M P -> lzxTop M P w c" (all-of '(w c) 'Lid))
		(theorem F lzxTopC ((M P W C class) (w c set)) #"w = W /\ c = C -> (lzxTop M P w c <-> lzxTop M P W C)" (proof (by congr)))
		(theorem F lzxTopAt ((M P W C class) (bound w c set)) #"lz_top M P /\ ((pNat W /\ paLT W P) /\ (pNat C /\ paLT C u100)) -> mem_raw_le (ms M) (pAdd W (pMul C P)) = io_cat (mem_raw_le M W) (seq_cons C mz)"
			`(!! opsUseNat w ,(pth 'anr 'anl 'anl) (!! opsUseNat c ,(pth (up 1) 'anr 'anr 'anl)
				(Lmpd ,(snd (up 2)) (mpbid (Lsyl lzxTopC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) (Lsyl (!! lzxTopE w c) ,(fst (up 2))))))))
		(theorem F pub lz_topAt ((M P W C class)) #"lz_top M P /\ ((pNat W /\ paLT W P) /\ (pNat C /\ paLT C u100)) -> mem_raw_le (ms M) (pAdd W (pMul C P)) = io_cat (mem_raw_le M W) (seq_cons C mz)"
			(named '(!! lzxTopAt w c)))

		# -- The octets of a word

		(theorem F lzxLeSeqAt ((K X class) (bound y set)) #"pNat K /\ pNat X -> bytes_seq (mem_raw_le K X) K"
			`(!! opsUseNat y anr (Lsyl xLeSeq (iand (iand ,(fst 'anl) ,(fst 'anr)) ,(snd 'anr)))))
		(theorem F lzxLeSeq ((K X class)) #"pNat K /\ pNat X -> bytes_seq (mem_raw_le K X) K" (named '(!! lzxLeSeqAt y)))
		(theorem F lzxNone ((B class)) #"bytes_seq B mz -> B = mz" (named '(!! skmNil i b)))
		(theorem F lzxLeNone ((X class)) #"pNat X -> mem_raw_le mz X = mz" `(Lsyl lzxNone (Lsyl lzxLeSeq (iand (La1i ,(bkM-nat 0)) Lid))))
		(theorem F lzxOneSeq ((C class)) #"pNat C /\ paLT C u100 -> bytes_seq (seq_cons C mz) (ms mz)"
			'(Lsyl (bi2i seq_bytes) (Lsyl lzConsN (iand Lid (La1i (ax_mp bytes_emptySeq (bi1i seq_bytes)))))))
		(theorem F lzxConsC ((X S T class)) #"S = T -> seq_cons X S = seq_cons X T" (proof (by congr)))

		(theorem F lzxOneOnly ((W class)) #"pNat W /\ ms W = u1 -> W = mz" (proof (by lia :cert ((0 1)))))
		(theorem F lzxOneOver ((W class)) #"pNat W -> ~ paLT (ms W) u1" (proof (by lia)))
		(theorem F lzxBelowOne ((W class)) #"pNat W /\ paLT W u1 -> W = mz"
			'(Lmpd (sylc ordSuccBound anl anr) (eord (exp (Lsyl lzxOneOnly (iand (Lsyl anl anl) anr)))(Lsyl absurd (Lsyl lzxOneOver anl)))))
		(theorem F lzxNoneSumIs ((W C class)) #"pNat C /\ W = mz -> pAdd W (pMul C u1) = pAdd (pMul u100 mz) C" (proof (by lia :cert ((0 1)))))
		(theorem F lzxNoneSum ((W C class)) #"(pNat W /\ paLT W u1) /\ pNat C -> pAdd W (pMul C u1) = pAdd (pMul u100 mz) C"
			'(Lsyl lzxNoneSumIs (iand anr (Lsyl lzxBelowOne anl))))
		(theorem F lzxTopNone ((w c set)) #"lzxTop mz u1 w c"
			`(mEqTrd (Lsyl lz_leWord (iand (La1i (iani ,(bkM-nat 0) ,(bkM-nat 0))) (iand anr (Lsyl lzxNoneSum (iand anl ,(fst 'anr))))))
				(mEqTrd (La1i (ax_mp (ax_mp ,(bkM-nat 0) lzxLeNone) lzxConsC))
					(opsSym (mEqTrd (Lsyl ioCatC (iand (Lsyl lzxLeNone ,(fst 'anl)) ,refl)) (Lsyl ioCatNilL (Lsyl lzxOneSeq anr)))))))
		(theorem F lzxAllTop ((M P class) (bound w c set) (h #"lzxTop M P w c")) #"lz_top M P" '(!! ax_gen w (!! ax_gen c h)))
		(theorem F pub lz_topNone () #"lz_top mz u1" (named '(!! lzxAllTop w c lzxTopNone)))

		(theorem F lzxMulSwap ((C P class)) #"pNat C /\ pNat P -> pMul C (pMul u100 P) = pMul u100 (pMul C P)" `(Dmullass anl (La1i ,(bkM-nat 256)) anr))
		(theorem F lzxQuoOver ((P Q R W class)) #"((pNat P /\ (pNat Q /\ pNat R)) /\ pAdd (pMul Q u100) R = W) /\ ~ paLT Q P -> ~ paLT W (pMul u100 P)" (proof (by lia :cert ((1 256) (0 1)))))
		(theorem F lzxQuoLess ((P Q R W class)) #"(pNat P /\ (pNat Q /\ pNat R)) /\ (paLT W (pMul u100 P) /\ pAdd (pMul Q u100) R = W) -> paLT Q P"
			`(Lmpd ,(fst 'anr) (con4d (Lsyl (exp lzxQuoOver) (iand anl ,(snd 'anr))))))
		(theorem F lzxQuoSum ((Q R W Z V class)) #"((pNat Q /\ pNat R) /\ pNat Z) /\ (pAdd (pMul Q u100) R = W /\ V = pMul u100 Z) -> pAdd W V = pAdd (pMul u100 (pAdd Q Z)) R" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lzxQuoOne ((Q R W class)) #"(pNat Q /\ pNat R) /\ pAdd (pMul Q u100) R = W -> W = pAdd (pMul u100 Q) R" (proof (by lia :cert ((0 -1)))))
		(theorem F lzxMoreAt ((M P W C Q R class))
			(str #"((pNat M /\ pNat P) /\ lz_top M P) /\ (((pNat W /\ paLT W (pMul u100 P)) /\ (pNat C /\ paLT C u100)) /\ ((pNat Q /\ (pNat R /\ paLT R u100)) /\ pAdd (pMul Q u100) R = W))"
				#" -> mem_raw_le (ms (ms M)) (pAdd W (pMul C (pMul u100 P))) = io_cat (mem_raw_le (ms M) W) (seq_cons C mz)")
			(let*
				((nm (pth 'anl 'anl 'anl)) (np (pth 'anl 'anl 'anr)) (nc (pth 'anr 'anl 'anr 'anl)) (oct (pth 'anr 'anl 'anr)) (less (pth 'anr 'anl 'anl 'anr))
					(nq (pth 'anr 'anr 'anl 'anl)) (r (pth 'anr 'anr 'anl 'anr)) (nr (fst r)) (is (pth 'anr 'anr 'anr)) (nz `(sylc pMulNat ,nc ,np)))
				`(mEqTrd (Lsyl lz_leWord (iand (iand (Lsyl pSuccNat ,nm) (sylc pAddNat ,nq ,nz))
						(iand ,r (Lsyl lzxQuoSum (iand (iand (iand ,nq ,nr) ,nz) (iand ,is (Lsyl lzxMulSwap (iand ,nc ,np))))))))
					(mEqTrd (Lsyl lzxConsC (Lsyl lz_topAt (iand ,(pth 'anl 'anr) (iand (iand ,nq (Lsyl lzxQuoLess (iand (iand ,np (iand ,nq ,nr)) (iand ,less ,is)))) ,oct))))
						(opsSym (mEqTrd (Lsyl ioCatC (iand (Lsyl lz_leWord (iand (iand ,nm ,nq) (iand ,r (Lsyl lzxQuoOne (iand (iand ,nq ,nr) ,is))))) ,refl))
							(Lsyl lz_consCat (iand ,r (iand (Lsyl lzxLeSeq (iand ,nm ,nq)) (Lsyl lzxOneSeq ,oct))))))))))
		(theorem F lzxRemE ((W M R class) (bound q set)) #"paRem W M R -> paLT R M /\ E. q (finiteNat q /\ pAdd (pMul q M) R = W)" 'Lid)
		(theorem F lzxPos () #"paLT mz u100" (proof (by lia)))
		(theorem F lzxTopMore ((M P class) (bound w c q r set)) #"(pNat M /\ pNat P) /\ lz_top M P -> lz_top (ms M) (pMul u100 P)"
			`(!! iald w (!! iald c (exp
				,(uses '(r) `(Lmpd ,(pth 'anr 'anl 'anl) (La1i (ax_mp lzxPos (ax_mp ,(bkM-nat 256) (!! word_remTotal r)))))
					(uses '(q) '(Lsyl anr (Lsyl (!! lzxRemE q) (Lsyl anr anr)))
						`(Lsyl lzxMoreAt (iand ,(fst (up 2)) (iand ,(snd (up 2)) (iand
							(iand (Lsyl indNatCv ,(fst 'anr)) (iand (Lsyl indNatCv ,(fst (at 2 1))) (Lsyl anl (Lsyl (!! lzxRemE q) ,(snd (at 2 1))))))
							,(snd 'anr)))))))))))
		(theorem F pub lz_topMore ((M P class)) #"(pNat M /\ pNat P) /\ lz_top M P -> lz_top (ms M) (pMul u100 P)" (named '(!! lzxTopMore w c q r)))

		# -- The first of the 8 octets

		(theorem F lzxWider ((M class) (i set)) #"(pNat M /\ ~ paLT u8 M) /\ (pNat i /\ paLT i M) -> paLT i u8" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lzxCatC ((A B N D class)) #"A = B -> bytes_cat A N D = bytes_cat B N D" (proof (by congr)))
		(theorem F lzxTake ((M W class) (bound y i b set)) #"(pNat M /\ ~ paLT u8 M) /\ pNat W -> seq_take (mem_raw_le u8 W) M = mem_raw_le M W"
			(let* ((is (λ (d) `(Lsyl xLeAt ,(snd (at d 1))))) (words `(Lsyl lzxLeSeq (iand (La1i ,(bkM-nat 8)) anr))))
				`(Lmpd
					(!! opsUseNat y anr (!! iald i (!! iald b (ibid
						(exp ,(note '(mpbid (La1i seq_takeAt) anr)
							`(mpbird ,(is 3) (iand ,(fst 'anr) (Lsyl anr (mpbid ,(is 3) ,(snd 'anr)))))))
						(exp ,(note `(mpbid ,(is 2) anr)
							`(mpbird (La1i seq_takeAt) (iand ,(fst 'anr) (mpbird ,(is 3)
								(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl lzxWider (iand ,(fst (up 3)) (iand (Lsyl indNatCv ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))))) ,(snd 'anr)))))))))))
					(sylc (!! bytes_ext i b) (Lsyl skmTakeSeq (iand ,words anl)) (Lsyl lzxLeSeq (iand ,(fst 'anl) anr))))))
		(theorem F lzxTakeIs ((M W class)) #"(pNat M /\ ~ paLT u8 M) /\ pNat W -> seq_take (mem_raw_le u8 W) M = mem_raw_le M W" (named '(!! lzxTake y i b)))
		(theorem F lzxStarts ((M W class) (bound d set))
			#"(pNat M /\ ~ paLT u8 M) /\ yb_bits u40 W -> x_seq (seq_drop (mem_raw_le u8 W) M) /\ mem_raw_le u8 W = io_cat (mem_raw_le M W) (seq_drop (mem_raw_le u8 W) M)"
			(let* ((nw (fst (snd 'anr))) (nm (fst 'anl)) (all `(Lsyl (bi1i seq_bytes) (Lsyl lzxLeSeq (iand (La1i ,(bkM-nat 8)) ,nw)))) (gap '(Lsyl anr anr)) (nd '(Lsyl indNatCv (Lsyl anl anr)))
					(of (λ (rule) `(Lmpd ,gap (Lmpd ,nd (sylc ,rule (Lsyl ,all anl) (Lsyl ,nm anl)))))))
				(uses '(d) `(Lsyl (!! skmGap d) (iand (iand ,nm (La1i ,(bkM-nat 8))) ,(snd 'anl)))
					`(iand (Lsyl x_seqView (Lsyl (bi2i seq_bytes) ,(of 'seq_dropSeq)))
						(opsSym (mEqTrd (Lsyl lzCatLenC (Lsyl x_seqLength (Lsyl lzxLeSeq (iand (Lsyl ,nm anl) (Lsyl ,nw anl)))))
							(mEqTrd (opsSym (Lsyl lzxCatC (Lsyl lzxTakeIs (iand (Lsyl anl anl) (Lsyl ,nw anl))))) ,(of 'seq_takeDrop))))))))
		(theorem F pub lz_leStarts ((M W class))
			#"(pNat M /\ ~ paLT u8 M) /\ yb_bits u40 W -> x_seq (seq_drop (mem_raw_le u8 W) M) /\ mem_raw_le u8 W = io_cat (mem_raw_le M W) (seq_drop (mem_raw_le u8 W) M)"
			(named '(!! lzxStarts d)))))
