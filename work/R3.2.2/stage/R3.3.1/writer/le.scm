# Transpiled once from R3.2.2/stage/R3.3.1/writer/le.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R3.3.1 writer le)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R3.3.1 writer divmod) F) R3.2.2/stage/R3.3.1/writer/divmod:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R3.3.1/writer/le"))
		(import-unit F R3.2.2/stage/R3.3.1/writer/divmod:F)
		# Eight little-endian octets of X; the last one is the whole rest, an octet when X < 2^64
		(def F wr_le64 ((X class)) class
			#"bytes_cat (bytes_cat (bytes_cat (bytes_one (wr_lo X)) u1 (bytes_one (wr_lo (wr_hi X)))) u2 (bytes_cat (bytes_one (wr_lo (wr_hi (wr_hi X)))) u1 (bytes_one (wr_lo (wr_hi (wr_hi (wr_hi X))))))) u4 (bytes_cat (bytes_cat (bytes_one (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X)))))) u1 (bytes_one (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))))) u2 (bytes_cat (bytes_one (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))))) u1 (bytes_one (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))))))")
		(theorem F wrLe_hiNat ((X class)) #"pNat X -> pNat (wr_hi X)"
			'(Lsyl anrl wr_divmod))
		(theorem F wrLe_digit ((X class)) #"pNat X -> x_digit (wr_lo X) (wr_hi X) = X"
			'(Lsyl anrr wr_divmod))
		(theorem F wrLe_byte ((X class)) #"pNat X -> pNat (wr_lo X) /\ paLT (wr_lo X) word_mod8"
			'(Lsyl anl wr_divmod))
		(theorem F wrLe_wrap ((X Y class) (e #"pNat (wr_hi X) -> Y = wr_hi X"))
			#"pNat X -> x_digit (wr_lo X) Y = X"
			'(mEqTrd (Lsyl Taddeq2 (Tmuleq2d (Lsyl e wrLe_hiNat))) wrLe_digit))
		(theorem F wrLe_hiLt ((X K L class) (nk #"pNat K") (e #"pMul word_mod8 K = L"))
			#"pNat X /\ paLT X L -> pNat (wr_hi X) /\ paLT (wr_hi X) K"
			'(iand (Lsyl wrLe_hiNat anl)
				(Lmpd (mpbird (La1i (ordLtCongR e)) anr) (Lmpd (La1i nk) (Lsyl wr_hiBound anl)))))
		(theorem F wrLe_scaleOne ((A class)) #"pNat A -> pMul u1 A = A"
			'(mEqTrd (La1i (Tmuleq1 Tb10)) (Dmul11 Lid)))
		(theorem F wrLe_twice ((A B C class) (b #"pNat B") (e #"pNat A -> pMul B A = C"))
			#"pNat A -> pMul (Tb0 B) A = Tb0 C"
			'(mEqTrd (Daddmul (La1i b) (La1i b) Lid) (Lsyl Tb0eq e)))
		(theorem F wrLe_scale ((A class))
			#"pNat A -> pMul word_mod8 A = Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 A)))))))"
			'(wrLe_twice tu80 @ wrLe_twice tu40 @ wrLe_twice tu20 @ wrLe_twice tu10 @ wrLe_twice tu8 @
				wrLe_twice tu4 @ wrLe_twice tu2 @ wrLe_twice tu1 @ wrLe_scaleOne))
		(theorem F wrLe_scale2 ((A class))
			#"pNat A -> pMul u10000 A = Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 A)))))))))))))))"
			'(wrLe_twice tu8000 @ wrLe_twice tu4000 @ wrLe_twice tu2000 @ wrLe_twice tu1000 @ wrLe_twice tu800
				@ wrLe_twice tu400 @ wrLe_twice tu200 @ wrLe_twice tu100 @ wrLe_twice tu80 @ wrLe_twice tu40 @
				wrLe_twice tu20 @ wrLe_twice tu10 @ wrLe_twice tu8 @ wrLe_twice tu4 @ wrLe_twice tu2 @
				wrLe_twice tu1 @ wrLe_scaleOne))
		(theorem F wrLe_one ((L class)) #"pNat L /\ paLT L word_mod8 -> bytes_seq (bytes_one L) u1"
			'(mpbid (La1i (xSqCong (Teqcom Tb10))) (sylc bytes_oneSeqC anl anr)))
		(theorem F wrLe_digitNat ((G wff) (B H class) (b #"G -> pNat B") (h #"G -> pNat H"))
			#"G -> pNat (x_digit B H)"
			'(sylc pAddNat b (wrLe_radix h)))
		(theorem F wrLe_two
			((G wff) (P Q R K class) (np #"G -> pNat P") (nq #"G -> pNat Q") (nr #"G -> pNat R")
				(nk #"G -> pNat K"))
			#"G -> pAdd P (pMul K (pAdd Q (pMul K R))) = pAdd (pAdd P (pMul K Q)) (pMul (pMul K K) R)"
			'(mEqTrd (Lsyl Taddeq2 (Dmuladd nk nq (sylc pMulNat nk nr))) @ mEqTrd
				(opsSym (Daddass np (sylc pMulNat nk nq) (sylc pMulNat nk (sylc pMulNat nk nr)))) @ Lsyl
				Taddeq2 (opsSym (Dmulass nk nk nr))))
		(theorem F wrLe_two8
			((G wff) (P Q R class) (np #"G -> pNat P") (nq #"G -> pNat Q") (nr #"G -> pNat R"))
			#"G -> x_digit P (x_digit Q R) = pAdd (x_digit P Q) (pMul u10000 R)"
			'(mEqTrd (wrLe_two np nq nr (La1i word_mod8Nat))
				(Lsyl Taddeq2 (La1i (Tmuleq1 (ax_mp tu100 wrLe_scale))))))
		(theorem F wr_le64Value ((X class))
			#"pNat X -> x_le64 (wr_lo X) (wr_lo (wr_hi X)) (wr_lo (wr_hi (wr_hi X))) (wr_lo (wr_hi (wr_hi (wr_hi X)))) (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X))))) (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))) (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))) = X"
			'(wrLe_wrap @ wrLe_wrap @ wrLe_wrap @ wrLe_wrap @ wrLe_wrap @ wrLe_wrap wrLe_digit))
		(theorem F wr_le64Bytes ((X class))
			#"pNat X -> paLT X word_mod64 -> ((pNat (wr_lo X) /\ paLT (wr_lo X) word_mod8) /\ (pNat (wr_lo (wr_hi X)) /\ paLT (wr_lo (wr_hi X)) word_mod8)) /\ ((pNat (wr_lo (wr_hi (wr_hi X))) /\ paLT (wr_lo (wr_hi (wr_hi X))) word_mod8) /\ (pNat (wr_lo (wr_hi (wr_hi (wr_hi X)))) /\ paLT (wr_lo (wr_hi (wr_hi (wr_hi X)))) word_mod8)) /\ (((pNat (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X))))) /\ paLT (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X))))) word_mod8) /\ (pNat (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) /\ paLT (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) word_mod8)) /\ ((pNat (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))) /\ paLT (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))) word_mod8) /\ (pNat (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))) /\ paLT (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))))) word_mod8)))"
			'(exp
				(iand
					(iand
						(iand (Lsyl wrLe_byte anl)
							(Lsyl wrLe_byte
								(Lsyl anl (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid))))
						(iand
							(Lsyl wrLe_byte
								(Lsyl anl (Lsyl (wrLe_hiLt tu1000000000000 (ax_mp tu1000000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid))))
							(Lsyl wrLe_byte
								(Lsyl anl (Lsyl (wrLe_hiLt tu10000000000 (ax_mp tu10000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000000000 (ax_mp tu1000000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid)))))))
					(iand
						(iand
							(Lsyl wrLe_byte
								(Lsyl anl (Lsyl (wrLe_hiLt tu100000000 (ax_mp tu100000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu10000000000 (ax_mp tu10000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000000000 (ax_mp tu1000000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid))))))
							(Lsyl wrLe_byte
								(Lsyl anl (Lsyl (wrLe_hiLt tu1000000 (ax_mp tu1000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000 (ax_mp tu100000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu10000000000 (ax_mp tu10000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000000000 (ax_mp tu1000000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid))))))))
						(iand
							(Lsyl wrLe_byte
								(Lsyl anl (Lsyl (wrLe_hiLt tu10000 (ax_mp tu10000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000 (ax_mp tu1000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000 (ax_mp tu100000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu10000000000 (ax_mp tu10000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000000000 (ax_mp tu1000000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid))))))))
							(Lsyl (wrLe_hiLt tu100 (ax_mp tu100 wrLe_scale))
								(Lsyl (wrLe_hiLt tu10000 (ax_mp tu10000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000 (ax_mp tu1000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000 (ax_mp tu100000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu10000000000 (ax_mp tu10000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu1000000000000 (ax_mp tu1000000000000 wrLe_scale)) (Lsyl (wrLe_hiLt tu100000000000000 (ax_mp tu100000000000000 wrLe_scale)) Lid))))))))))))
		(theorem F wr_le64Seq ((X class)) #"pNat X -> paLT X word_mod64 -> bytes_seq (wr_le64 X) u8"
			'(exp
				(sylc bytes_catSeq
					(sylc bytes_catSeq
						(sylc bytes_catSeq
							(Lsyl wrLe_one (Lsyl anl (Lsyl anl (Lsyl anl (sylc wr_le64Bytes anl anr)))))
							(Lsyl wrLe_one (Lsyl anr (Lsyl anl (Lsyl anl (sylc wr_le64Bytes anl anr))))))
						(sylc bytes_catSeq
							(Lsyl wrLe_one (Lsyl anl (Lsyl anr (Lsyl anl (sylc wr_le64Bytes anl anr)))))
							(Lsyl wrLe_one (Lsyl anr (Lsyl anr (Lsyl anl (sylc wr_le64Bytes anl anr)))))))
					(sylc bytes_catSeq
						(sylc bytes_catSeq
							(Lsyl wrLe_one (Lsyl anl (Lsyl anl (Lsyl anr (sylc wr_le64Bytes anl anr)))))
							(Lsyl wrLe_one (Lsyl anr (Lsyl anl (Lsyl anr (sylc wr_le64Bytes anl anr))))))
						(sylc bytes_catSeq
							(Lsyl wrLe_one (Lsyl anl (Lsyl anr (Lsyl anr (sylc wr_le64Bytes anl anr)))))
							(Lsyl wrLe_one (Lsyl anr (Lsyl anr (Lsyl anr (sylc wr_le64Bytes anl anr))))))))))
		# The ELF reader groups the same octets as half, word and quad
		(theorem F wr_quad
			((A B C D E F G H class) (hA #"pNat A") (hB #"pNat B") (hC #"pNat C") (hD #"pNat D")
				(hE #"pNat E") (hF #"pNat F") (hG #"pNat G") (hH #"pNat H"))
			#"pAdd (pAdd (pAdd A (pMul u100 B)) (pMul u10000 (pAdd C (pMul u100 D)))) (pMul u100000000 (pAdd (pAdd E (pMul u100 F)) (pMul u10000 (pAdd G (pMul u100 H))))) = x_le64 A B C D E F G H"
			(let*
				((a '(La1i hA)) (b '(La1i hB)) (c '(La1i hC)) (d '(La1i hD)) (e '(La1i hE)) (f '(La1i hF))
					(g '(La1i hG)) (h '(La1i hH)))
				(let* ((nT `(wrLe_digitNat ,e (wrLe_digitNat ,f (wrLe_digitNat ,g ,h)))))
					`(ax_mp tru
						(opsSym
							(mEqTrd (wrLe_two8 ,a ,b (wrLe_digitNat ,c (wrLe_digitNat ,d ,nT)))
								(mEqTrd (Lsyl Taddeq2 (Tmuleq2d (wrLe_two8 ,c ,d ,nT))) (mEqTrd (wrLe_two (wrLe_digitNat ,a ,b) (wrLe_digitNat ,c ,d) ,nT (La1i tu10000)) (mEqTrd (Lsyl Taddeq2 (La1i (Tmuleq1 (ax_mp tu10000 wrLe_scale2)))) (Lsyl Taddeq2 (Tmuleq2d (wrLe_two8 ,e ,f (wrLe_digitNat ,g ,h)))))))))))))))
