# Transpiled once from R3.2.1/stage/R2.1.1/loader/span.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 loader span)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 cpu host) F) R3.2.1/stage/R2.1.1/cpu/host:)
		(prefix (only (R3.2.1 stage R2.1.1 loader loader) F) R3.2.1/stage/R2.1.1/loader/loader:)
		(prefix (only (R1.2.1 bytes slice) F) R1.2.1/bytes/slice:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/loader/span"))
		(import-unit F R3.2.1/stage/R2.1.1/cpu/host:F)
		(import-unit F R3.2.1/stage/R2.1.1/loader/loader:F)
		(import-unit F R1.2.1/bytes/slice:F)
		(theorem F spanBump
			((G wff) (X Y class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (lt #"G -> paLT X Y"))
			#"G -> paLT X (Tb0 Y)"
			(fresh
				'(!! opsUse d lt @ word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl ny))
					(mEqTrd (opsSym (Daddass (Lsyl pSuccNat (anwl nx)) (Lsyl indNatCv anrl) (anwl ny)))
						(Lsyl Taddeq1 anrr)))))
		(theorem F spanWiden ((G wff) (X Y class) (nx #"G -> pNat X") (b #"G -> (pNat Y /\ paLT X Y)"))
			#"G -> (pNat (Tb0 Y) /\ paLT X (Tb0 Y))"
			'(iand (sylc pAddNat (Lsyl anl b) (Lsyl anl b)) (spanBump nx (Lsyl anl b) (Lsyl anr b))))
		(theorem F spanWiden4 ((G wff) (X Y class) (nx #"G -> pNat X") (b #"G -> (pNat Y /\ paLT X Y)"))
			#"G -> (pNat (Tb0 (Tb0 (Tb0 (Tb0 Y)))) /\ paLT X (Tb0 (Tb0 (Tb0 (Tb0 Y)))))"
			'(spanWiden nx (spanWiden nx (spanWiden nx (spanWiden nx b)))))
		(theorem F spanCanonical64 ((G wff) (X class) (nx #"G -> pNat X") (b #"G -> paLT X u800000000000"))
			#"G -> paLT X word_mod64"
			'(Lsyl anr @ spanWiden nx @ spanWiden4 nx @ spanWiden4 nx @ spanWiden4 nx @ spanWiden4 nx @ iand
				(La1i tu800000000000) b))
		(theorem F spanLtLE
			((G wff) (X Y Z class) (nx #"G -> pNat X") (l #"G -> paLT X Y") (r #"G -> (Y = Z \/ paLT Y Z)"))
			#"G -> paLT X Z"
			'(Lmpd r @ eord (exp @ mpbid (Lsyl ordLtCongR anr) (anwl l))
				(exp @ Lmpd anr (sylc ordTrans (anwl nx) (anwl l)))))
		(theorem F spanLoaded64
			((G wff) (M J class) (elf #"G -> x_elf M") (nj #"G -> pNat J") (bound #"G -> paLT J (x_len M)"))
			#"G -> paLT (x_addr J) word_mod64"
			'(spanCanonical64 (sylc pAddNat (La1i tu400000) nj) @ spanLtLE (sylc pAddNat (La1i tu400000) nj)
				(bytes_shiftLt (La1i tu400000) nj bound) (Lsyl (eori orr orl) (Lsyl (anwll anrr) elf))))
		(theorem F spanPreimage ((P Q class)) #"P = Q -> x_preimage P = x_preimage Q"
			(fresh '(!! mAbsCond i @ aneq2d Teqeq2)))
		(theorem F spanOffset ((G wff) (P J class) (nj #"G -> pNat J") (e #"G -> P = x_addr J"))
			#"G -> x_offset P = J"
			(fresh
				'(Lmpd (Lsyl x_classPEqs (mEqTrd (Lsyl spanPreimage e) (Lsyl (!! x_setOfPreimage i) nj)))
					(Lsyl (!! pTheid i) nj))))
		(theorem F spanRx
			((G wff) (M P J class) (e #"G -> P = x_addr J") (off #"G -> x_offset P = J")
				(lt #"G -> paLT J (x_len M)"))
			#"G -> x_rx M P"
			'(iand (mEqTrd (Lsyl Taddeq2 off) (opsSym e)) (mpbird (Lsyl word_ltCongL off) lt)))
		(theorem F spanRead
			((G wff) (M A C class) (i set) (seq #"G -> x_seq M") (sl #"G -> bytes_seq (bytes_slice M A C) C")
				(wi #"G -> word_below C i"))
			#"G -> x_at (bytes_slice M A C) i = x_at M (pAdd A i)"
			(fresh
				'(!! opsUse b (Lmpd wi (Lsyl (!! xSqTotal b) sl)) @ !! opsUse j
					(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) anr)) @ mEqTrd
					(anwl (Lmpd anr (Lsyl x_atRead (anwl sl)))) @ opsSym @ mEqTrd (Lsyl x_atCong anrl)
					(Lmpd anrr (Lsyl x_atRead (anwll seq))))))
		(theorem F spanPhysical
			((G wff) (M P J V class) (elf #"G -> x_elf M") (nj #"G -> pNat J") (lt #"G -> paLT J (x_len M)")
				(e #"G -> P = x_addr J") (v #"G -> V = x_at M J"))
			#"G -> (paLT P word_mod64 /\ x_rx M P) /\ V = x_byte M P"
			'(iand
				(iand (mpbird (Lsyl word_ltCongL e) (spanLoaded64 elf nj lt)) (spanRx e (spanOffset nj e) lt))
				(mEqTrd v (opsSym (Lsyl x_atCong (spanOffset nj e))))))
		(theorem F spanPoint
			((G wff) (M A C class) (i set) (elf #"G -> x_elf M") (na #"G -> pNat A")
				(sl #"G -> bytes_seq (bytes_slice M A C) C")
				(lim #"G -> (pAdd A C = x_len M \/ paLT (pAdd A C) (x_len M))") (wi #"G -> word_below C i"))
			#"G -> (paLT (pAdd (x_addr A) i) word_mod64 /\ x_rx M (pAdd (x_addr A) i)) /\ x_at (bytes_slice M A C) i = x_byte M (pAdd (x_addr A) i)"
			'(spanPhysical elf (sylc pAddNat na (word_belowNat wi))
				(spanLtLE (sylc pAddNat na (word_belowNat wi))
					(bytes_shiftLt na (word_belowNat wi) (Lsyl anr wi)) lim)
				(Daddass (La1i tu400000) na (word_belowNat wi)) (spanRead (Lsyl an3l elf) sl wi)))
		(theorem F spanAll
			((G wff) (M A C class) (elf #"G -> x_elf M") (na #"G -> pNat A")
				(sl #"G -> bytes_seq (bytes_slice M A C) C")
				(lim #"G -> (pAdd A C = x_len M \/ paLT (pAdd A C) (x_len M))"))
			#"G -> x_span M (x_addr A) C (bytes_slice M A C)"
			(fresh
				'(iand (iand (Lsyl x_seqView sl) (Lsyl x_seqLength sl))
					(!! iald i @ exp @ spanPoint (anwl elf) (anwl na) (anwl sl) (anwl lim) anr))))
		(theorem F pub x_loadedSlice ((M A C class))
			#"x_elf M -> pNat A -> pNat C -> (pAdd A C = x_len M \/ paLT (pAdd A C) (x_len M)) -> x_span M (x_addr A) C (bytes_slice M A C)"
			'(exp @ exp @ exp @ spanAll an3l anllr
				(Lmpd anr (Lmpd anlr (sylc bytes_sliceSeq (Lsyl an3l an3l) anllr))) anr))
		(theorem F pub x_loadedEndSlice ((M class))
			#"x_elf M -> x_span M (x_addr (x_len M)) mz (bytes_slice M (x_len M) mz)"
			'(Lmpd (orld (Dadd02 (Lsyl x_elfLengthNat an3l)))
				(Lmpd (La1i pZeroNat) (Lmpd (Lsyl x_elfLengthNat an3l) x_loadedSlice))))))
