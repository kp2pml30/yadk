# An octet of an object, on its way to the buffer
(define-library (frontend lisp lower proof copied)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof ops) F) frontend/lisp/lower/proof/ops:)
		(prefix (only (frontend lisp lower proof stored) F) frontend/lisp/lower/proof/stored:)
		(prefix (only (frontend sx baseline proof nums) F) frontend/sx/baseline/proof/nums:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/copied"))
		(import-unit F frontend/lisp/lower/proof/ops:F)
		(import-unit F frontend/lisp/lower/proof/stored:F)
		(import-unit F frontend/sx/baseline/proof/nums:F)
		(define V 'xSetS)

		(theorem F pub lz_octetsKeep ((H G X S N class)) #"lz_grows H G /\ lz_octets H X S N -> lz_octets G X S N" '(imp lzOctetsKeep))
		(theorem F lzCopyParts ((H X S N class) (bound o r b s d set))
			#"lz_octets H X S N -> E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has H o yo_refKind r b s d) /\ (bytes_seq S N /\ bytes_slice d u8 N = S))" 'Lid)
		(theorem F lzCopySeq ((H X S N class) (bound o r b s d set)) #"lz_octets H X S N -> bytes_seq S N" (uses '(o r b s d) '(!! lzCopyParts o r b s d) (pth 'anr 'anr 'anl)))
		(theorem F pub lz_octetsSeq ((H X S N class)) #"lz_octets H X S N -> bytes_seq S N" (named 'lzCopySeq))

		# -- The octets before it

		(theorem F lzCopyFit ((J N class)) #"(pNat J /\ pNat N) /\ paLT J N -> ~ paLT N (pAdd J u1)" (proof (by lia :cert ((0 1)))))
		(theorem F lzCopyZero ((J class)) #"pNat J -> pAdd mz J = J" (proof (by lia)))
		(theorem F lzOctetNext ((S N class) (j set) (bound b q1 q2 q3 q4 set))
			#"bytes_seq S N /\ (pNat j /\ paLT j N) -> E. b ((bytes_at S j b /\ yb_bits u8 b) /\ io_cat (seq_take S j) (mem_raw_le u1 b) = seq_take S (pAdd j u1))"
			(let*
				((seq (λ (d) `(Lsyl anl ,(up d)))) (nj (λ (d) (pth (up d) 'anr 'anl))) (nn (λ (d) `(Lsyl bytes_nat ,(seq d))))
					(fit (λ (d) `(Lsyl lzCopyFit (iand (iand ,(nj d) ,(nn d)) ,(pth (up d) 'anr 'anr)))))
					(bound '(Lsyl anr (Lsyl sknBound (iand (Lsyl anl anl) anr)))))
				(map-ex '(b) `(sylc (!! seq_total b) (Lsyl (bi1i seq_bytes) anl) (iand (Lsyl lit_fin ,(fst 'anr)) ,(snd 'anr)))
					`(iand
						(iand anr (Lsyl skn_bits8 (iand (word_belowNat ,bound) (Lsyl anr ,bound))))
						,(note `(Lsyl sklCut (iand (iand (La1i pZeroNat) (iand (iand ,(nj 1) (La1i ,(bkM-nat 1))) (iand ,(nn 1) ,(fit 1)))) ,(fst `(Lsyl (!! sklWhole q1 q2 q3 q4) ,(seq 1)))))
							`(mEqTrd (Lsyl ioCatC (iand ,refl (mEqTrd (Lsyl sknLe1 (Lsyl ,bound anl))
									(opsSym (mEqTrd (Lsyl skmSliceAtC (Lsyl lzCopyZero ,(nj 2))) (Lsyl (!! sknSlice1 q1 q2 q3 q4) (iand ,(seq 2) ,(at 2 1))))))))
								(mEqTrd (Lsyl lzCatLenC (Lsyl x_seqLength ,(pth 'anr 'anl 'anl 'anr))) (opsSym ,(snd 'anr)))))))))
		(theorem F pub lz_octetNext ((S N class) (j set) (bound b set))
			#"bytes_seq S N /\ (pNat j /\ paLT j N) -> E. b ((bytes_at S j b /\ yb_bits u8 b) /\ io_cat (seq_take S j) (mem_raw_le u1 b) = seq_take S (pAdd j u1))"
			(named '(!! lzOctetNext b)))

		# -- The read

		(theorem F lzCopyBuf ((D S N class)) #"bytes_seq S N /\ bytes_slice D u8 N = S -> skm_buf D u8 N S"
			(let ((len '(Lsyl x_seqLength anl)) (nat '(Lsyl bytes_nat anl)))
				`(iand (iand (iand (La1i ,(bkM-nat 8)) ,nat) (iand (Lsyl x_seqView anl) (mpbird (noteqd (Lsyl ordLtCongR ,len)) (Lsyl sklNoLtSelf ,nat))))
					(iand (mpbird (Lsyl xSeqC anr) anl) (mEqTrd (Lsyl skmSliceLenC ,len) anr)))))
		(define given #"((xSet H /\ xSet M) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((skv_is G A (pr yo_any X) /\ skv_is G I (pr (yb_bv u40) (pAdd u8 j))) /\ (lz_octets H X S N /\ bytes_at S j c)) -> skv_op P (yo_readOctets u1 A I) H M G (pr (yb_bv u8) c) H M")
		(theorem F lzOctetRead ((P H M G A I X S N class) (j c set) (bound o r b s d set) (hA #"xSet A") (hI #"xSet I")) given
			(uses '(o r b s d) `(Lsyl (!! lzCopyParts o r b s d) ,(pth 'anr 'anr 'anl))
				(let ((q (λ path (apply pth (cons 'anl path)))) (seq (pth 'anr 'anr 'anl)))
					`(Lsyl (skv_opReadOctets hA hI ,(num 1) ,(num 8) skn8Is)
						(iand ,(q 'anl 'anl)
							(iand
								(iand
									(iand (mpbid (Lsyl lzAtObject ,(pth 'anr 'anl 'anl)) ,(q 'anr 'anl 'anl)) (Lsyl lzObjectOf (iand ,(q 'anl 'anr 'anl) ,(pth 'anr 'anl 'anr))))
									(iand ,(q 'anr 'anl 'anr) (Lsyl skn_load (iand (Lsyl lzCopyBuf ,(snd 'anr)) ,(q 'anr 'anr 'anr)))))
								(iand (Lsyl abpD_natSet (sylc pAddNat (La1i ,(bkM-nat 8)) (word_belowNat (Lsyl anl (Lsyl sknBound (iand ,seq ,(q 'anr 'anr 'anr))))))) (La1i ,V))))))))
		(theorem F pub lz_octetRead ((P H M G A I X S N class) (j b set) (hA #"xSet A") (hI #"xSet I"))
			#"((xSet H /\ xSet M) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((skv_is G A (pr yo_any X) /\ skv_is G I (pr (yb_bv u40) (pAdd u8 j))) /\ (lz_octets H X S N /\ bytes_at S j b)) -> skv_op P (yo_readOctets u1 A I) H M G (pr (yb_bv u8) b) H M"
			(named '(lzOctetRead hA hI)))
		))
