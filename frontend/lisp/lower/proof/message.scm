# The line of a message, octet after octet
(define-library (frontend lisp lower proof message)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof said) F) frontend/lisp/lower/proof/said:)
		(prefix (only (frontend lisp lower proof copied) F) frontend/lisp/lower/proof/copied:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/message"))
		(import-unit F frontend/lisp/lower/proof/said:F)
		(import-unit F frontend/lisp/lower/proof/copied:F)
		(define head-seq '(ax_mp lz_headIs anr))
		(define head `(La1i (ax_mp ,head-seq x_seqView)))

		(theorem F lzLineZero ((N class)) #"pNat N -> pNat mz /\ ~ paLT N mz" (proof (by lia)))
		(theorem F lzLineUpTo ((J N class)) #"(pNat J /\ pNat N) /\ paLT J N -> pNat J /\ ~ paLT N J" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzLineTake ((S K J class)) #"K = J -> seq_take S K = seq_take S J" (proof (by congr)))
		(theorem F lzLineOneC ((R class) (x set)) #"x = R -> (mem_raw_le u1 x = bytes_one x <-> mem_raw_le u1 R = bytes_one R)" (proof (by congr)))
		(theorem F lzLineLtC ((R N class) (x set)) #"x = R -> (paLT x N <-> paLT R N)" (proof (by congr)))
		(theorem F lzLineOne ((R class) (bound x set)) #"pNat R /\ paLT R u100 -> mem_raw_le u1 R = bytes_one R"
			`(!! opsUse x (Lsyl abpD_natSet anl)
				(mpbid (Lsyl lzLineOneC anr) (Lsyl sknLe1 (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(fst 'anl))) (mpbird (Lsyl lzLineLtC anr) ,(snd 'anl)))))))

		(theorem F pub lz_lineStart ((C L class)) #"bytes_seq C L -> io_cat mz lz_head = io_cat lz_head (seq_take C mz)"
			`(mEqTrd (La1i (ax_mp ,head-seq ioCatNilL)) (opsSym (Lsyl ioCatNil (iand ,head
				(Lsyl sklNone (iand (Lsyl skmTakeSeq (iand Lid (Lsyl lzLineZero bytes_nat))) (La1i (iani mEqId mEqId)))))))))

		(define line #"((x_seq T /\ bytes_seq D N) /\ io_cat T D = io_cat lz_head (seq_take C j))")
		# T and D with W behind them are the start of the line with W behind it, by LINE; SEQ says that W is a sequence
		(define (behind line seq)
			`(mEqTrd (opsSym (Lsyl lz_catAssoc (iand ,(fst line) ,seq))) (Lsyl ioCatC (iand ,(snd line) ,refl))))
		(theorem F lzLineNext ((T D N C L class) (j set) (bound b set))
			(str line #" /\ (bytes_seq C L /\ (pNat j /\ paLT j L)) -> E. b ((bytes_at C j b /\ yb_bits u8 b) /\ io_cat T (io_cat D (mem_raw_le u1 b)) = io_cat lz_head (seq_take C (pAdd j u1)))")
			(map-ex '(b) '(Lsyl (!! lz_octetNext b) anr)
				(note `(Lsyl anr (Lsyl sknBound (iand ,(pth (up 1) 'anr 'anl) ,(pth 'anr 'anl 'anl))))
					(let* ((given (up 2)) (seq `(mpbird (Lsyl xSeqC (Lsyl sknLe1 anr)) (Lsyl ioOneSeq anr))) (text (pth given 'anr 'anl))
							(part `(Lsyl skmTakeSeq (iand ,text (Lsyl lzLineUpTo (iand (iand ,(pth given 'anr 'anr 'anl) (Lsyl bytes_nat ,text)) ,(pth given 'anr 'anr 'anr)))))))
						`(iand ,(fst (at 2 1)) (mEqTrd ,(behind (fst given) seq)
							(mEqTrd (Lsyl lz_catAssoc (iand (iand ,head ,part) ,seq)) (Lsyl lzCatT ,(snd (at 2 1))))))))))
		(theorem F pub lz_lineNext ((T D N C L class) (j set) (bound b set))
			(str line #" /\ (bytes_seq C L /\ (pNat j /\ paLT j L)) -> E. b ((bytes_at C j b /\ yb_bits u8 b) /\ io_cat T (io_cat D (mem_raw_le u1 b)) = io_cat lz_head (seq_take C (pAdd j u1)))")
			'(!! lzLineNext b))

		(define lf `(ax_mp (iani ,(bkM-nat 10) ,(bkM-lt 10 256)) (!! lzLineOne x)))
		(define lf-seq `(ax_mp (iani ,(bkM-nat 10) ,(bkM-lt 10 256)) lzOneSeq))
		(theorem F lzLineEnd ((T D N C L class) (j set) (bound x i b k l set))
			(str line #" /\ (bytes_seq C L /\ j = L) -> io_cat T (io_cat D (mem_raw_le u1 sxt_lf)) = lk_said C")
			`(mEqTrd ,(behind 'anl `(La1i (mpbir (ax_mp ,lf xSeqC) ,lf-seq)))
				(Lsyl ioCatC (iand
					(Lsyl lzCatT (mEqTrd (Lsyl lzLineTake ,(snd 'anr)) (Lsyl anr (Lsyl (!! sklWhole i b k l) ,(fst 'anr)))))
					(La1i ,lf)))))
		(theorem F pub lz_lineEnd ((T D N C L class) (j set))
			(str line #" /\ (bytes_seq C L /\ j = L) -> io_cat T (io_cat D (mem_raw_le u1 sxt_lf)) = lk_said C") (named 'lzLineEnd))
		(theorem F pub lz_linePart ((X C L class) (j set))
			#"(bytes_seq C L /\ (pNat j /\ ~ paLT L j)) /\ X = io_cat lz_head (seq_take C j) -> io_starts (lk_said C) X"
			(let ((text (fst 'anl)))
				`(mpbird (Lsyl ioStartsC anr) (Lsyl ioStartsTake (iand
					(iand
						(Lsyl lzStartsCut (iand (Lsyl x_seqView (Lsyl lzCatBytes (iand (La1i ,head-seq) ,text)))
							(Lsyl ioStartsAll (iand (Lsyl x_seqView (Lsyl lz_saidSeq ,text)) ,refl))))
						,head)
					(Lsyl skmTakeSeq anl))))))
		))
