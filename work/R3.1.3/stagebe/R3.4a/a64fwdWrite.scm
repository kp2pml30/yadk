# Transpiled once from R3.1.3/stagebe/R3.4a/a64fwdWrite.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.4a a64fwdWrite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.4a a64fwdSlot) F) R3.1.3/stagebe/R3.4a/a64fwdSlot:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk image) F) R3.1.3/stagebe/R3.2.3/bk/image:)
		(prefix (only (R2.2-zf.1a seq ops) F) R2.2-zf.1a/seq/ops:)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.4a/a64fwdWrite"))
		(import-unit F R3.1.3/stagebe/R3.4a/a64fwdSlot:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/image:F)
		(import-unit F R2.2-zf.1a/seq/ops:F)
		(theorem F pub a64f_writeSeq
			((M N A W K T class) (s #"bytes_seq M N") (w #"bytes_seq W K") (na #"pNat A") (nt #"pNat T")
				(e #"pAdd (pAdd A K) T = N"))
			#"bytes_seq (seq_write M A W K) N"
			'(mpbir seq_bytes (seq_writeSeq (mpbi seq_bytes s) (mpbi seq_bytes w) na nt e)))
		(theorem F pub a64f_writeIn
			((M A W K class) (i j set) (na #"pNat A") (lj #"word_below K j") (e #"pAdd A j = i"))
			#"x_at (seq_write M A W K) i = x_at W j"
			(fresh
				'(!! ax_gen k @ bitr (!! x_atEdge b) @ bicom @ bitr (!! x_atEdge b) @ bicom @ !! exeqi b @
					aneq1i (seq_writeIn na lj e))))
		(theorem F a64f_noWin ((A K class) (i set) (na #"pNat A"))
			#"paLT i A \/ ~ paLT i (pAdd A K) -> ~ seq_win A K i"
			(fresh
				'(eori
					(con2 @ !! eex j @ inotda @ word_noUp
						(mpbid (Lsyl bNatCong anlr) (sylc pAddNat (La1i na) (Lsyl indNatCv (Lsyl anll anl))))
						(Lsyl indNatCv (Lsyl anll anl)) anr anlr)
					(con3 @ !! eex j @ mpbid (Lsyl word_ltCongL anr) @ bkM_addLtD (La1i na)
						(Lsyl indNatCv anll) anlr))))
		(theorem F pub a64f_writeOut
			((M A W K class) (i set) (na #"pNat A") (outside #"paLT i A \/ ~ paLT i (pAdd A K)"))
			#"x_at (seq_write M A W K) i = x_at M i"
			(fresh
				'(!! ax_gen k @ bitr (!! x_atEdge b) @ bicom @ bitr (!! x_atEdge b) @ bicom @ !! exeqi b @
					aneq1i (seq_writeOut (a64f_noWin na outside)))))
		(theorem F a64f_inD ((M A W K class) (i j set) (na #"pNat A"))
			#"word_below K j -> pAdd A j = i -> x_at (seq_write M A W K) i = x_at W j"
			(fresh
				'(exp @ !! iald k @ bitr3g (bicom (!! x_atEdge b)) (bicom (!! x_atEdge b)) @ !! exeqd b @
					aneq1d @ Lmpd anr (Lmpd anl (La1i (ax_mp na seq_writeIn))))))
		(theorem F pub a64f_inAt ((M A W K J class) (na #"pNat A") (nj #"pNat J") (lj #"paLT J K"))
			#"x_at (seq_write M A W K) (pAdd A J) = x_at W J"
			(fresh
				'(ax_mp tru @ !! opsUseNat i (La1i (pAddNat na nj)) @ !! opsUseNat j (La1i nj) @ mEqTrd
					(Lsyl x_atCong (opsSym (anwl anrr))) @ mEqTrd
					(Lmpd (mEqTrd (Lsyl Taddeq2 anrr) (opsSym (anwl anrr)))
						(Lsyl (a64f_inD na) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (La1i lj)))))
					(Lsyl x_atCong anrr))))
		(theorem F a64f_fileAt
			((M N A W K T J class) (s #"bytes_seq M N") (w #"bytes_seq W K") (na #"pNat A") (nt #"pNat T")
				(e #"pAdd (pAdd A K) T = N") (nj #"pNat J") (lj #"paLT J K"))
			#"a64_at (seq_write M A W K) (x_addr A) J (x_at W J)"
			'(wrW_fetchAt (a64f_writeSeq s w na nt e) (pAddNat na nj)
				(mpbi (ordLtCongR e)
					(wrW_ltAddR (pAddNat na nj) nt (ax_mp tru (bkM_addLtD (La1i na) (La1i nj) (La1i lj)))))
				(ax_mp tru (Daddass (La1i tu400000) (La1i na) (La1i nj))) (a64f_inAt na nj lj)))
		(theorem F pub a64f_readAfter
			((M N A V T class) (s #"bytes_seq M N") (v #"x_word V") (na #"pNat A") (nt #"pNat T")
				(e #"pAdd (pAdd A u8) T = N"))
			#"a64_rd (seq_write M A (wr_le64 V) u8) (x_addr A) V"
			(mm1-proof
				(let*
					((oct
							(lambda (k)
								(list 'a64f_fileAt 's '(wr_le64Seq (ax_mp v anl) (ax_mp v anr)) 'na 'nt 'e (bkM-nat k) (bkM-lt k 8)))))
					(let*
						((f (lambda (k) (list 'ax_mp (oct k) 'anl)))
							(b (lambda (k) (list 'La1i (list 'ax_mp (oct k) 'anr)))))
						(fresh
							`(iani
								(iani (iani (iani (iani ,(f 0) ,(f 1)) ,(f 2)) ,(f 3)) (iani (iani (iani ,(f 4) ,(f 5)) ,(f 6)) ,(f 7)))
								(Teqcom (Teqtr (ax_mp tru (x_digitEq ,(b 0) (x_digitEq ,(b 1) (x_digitEq ,(b 2) (x_digitEq ,(b 3) (x_digitEq ,(b 4) (x_digitEq ,(b 5) (x_digitEq ,(b 6) ,(b 7))))))))) (bkI_le64Rd (ax_mp v anl))))))))))
		(theorem F a64f_outD ((M A W K class) (i set) (na #"pNat A"))
			#"pNat i -> (paLT i A \/ ~ paLT i (pAdd A K)) -> x_at (seq_write M A W K) i = x_at M i"
			(fresh
				'(La1i @ !! iald k @ bitr3g (bicom (!! x_atEdge b)) (bicom (!! x_atEdge b)) @ !! exeqd b @
					aneq1d @ Lsyl seq_writeOut (a64f_noWin na))))
		(theorem F pub a64f_store64
			((M N A V T class) (s #"bytes_seq M N") (v #"x_word V") (na #"pNat A") (nt #"pNat T")
				(e #"pAdd (pAdd A u8) T = N"))
			#"a64_wr M (x_addr A) V (seq_write M A (wr_le64 V) u8)"
			(mm1-proof
				(let*
					((sq '(a64f_writeSeq s (wr_le64Seq (ax_mp v anl) (ax_mp v anr)) na nt e))
						(off '(La1i (x_offsetAddr na))))
					(fresh
						`(iani
							(iani (iani (x_seqView ,sq) (Teqtr (x_seqLength ,sq) (Teqcom (x_seqLength s))))
								(a64f_readAfter s v na nt e))
							(!! ax_gen i
								(exp (Lmpd (mpbid (oreqd (Lsyl ordLtCongR ,off) (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 ,off)))) anr) (Lsyl (a64f_outD na) anl)))))))))))
