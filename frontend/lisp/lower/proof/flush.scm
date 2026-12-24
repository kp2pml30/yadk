# Block `put` with what the buffer of the runtime has
(define-library (frontend lisp lower proof flush)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend lisp source machine) flat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof put) F) frontend/lisp/lower/proof/put:)
		(prefix (only (frontend lisp lower proof stored) F) frontend/lisp/lower/proof/stored:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/flush"))
		(import-unit F frontend/lisp/lower/proof/put:F)
		(import-unit F frontend/lisp/lower/proof/stored:F)
		(define V 'xSetS)
		(define qs '(i b w j k q))

		(theorem F lzNilSeq () #"x_seq mz" '(ax_mp bytes_emptySeq x_seqView))
		(theorem F lzNilLen () #"x_len mz = mz" '(ax_mp bytes_emptySeq x_seqLength))
		(theorem F lzNoneOver ((A N class)) #"pNat A /\ pNat N -> pNat A /\ ((pNat mz /\ pNat N) /\ ~ paLT N mz)" (proof (by lia)))
		(theorem F lzBufEmpty ((M U class) (bound i b w j k q set)) #"lz_buffer M U -> skm_buf M U u10000 mz"
			(let ((nn `(La1i ,(bkM-nat 65536))) (nu (pth 'anl 'anl)))
				(note `(Lsyl lzNoneOver (iand ,nu ,nn))
					`(iand
						(iand (iand ,(fst 'anr) ,nn) (iand (La1i lzNilSeq) (mpbird (La1i (ax_mp (ax_mp lzNilLen ordLtCongR) con3b)) ,(snd (snd 'anr)))))
						(iand (Lsyl anr anl) (mEqTrd (La1i (ax_mp lzNilLen skmSliceLenC)) (Lsyl (!! sklSliceAt0 i b j)
							(Lsyl (!! skmReadHead ,@qs) (iand anr (Lsyl anr anl))))))))))
		(theorem F pub lz_bufEmpty ((M U class)) #"lz_buffer M U -> skm_buf M U u10000 mz" `(!! lzBufEmpty ,@qs))

		(theorem F lzFlushNums ((U N class)) #"(pNat U /\ pNat N) /\ (paLT U u800000000000 /\ ~ paLT u10000 N) -> ~ paLT u100000000 N /\ paLT (pAdd U N) word_mod64" (proof (by lia :cert (((1 1)) ((0 1) (1 1))))))
		(theorem F lzFlushPut ((M S F U N class) (g t h set) (bound i b w j k q set))
			#"((skm_buf M U u10000 S /\ paLT U u800000000000) /\ x_len S = N) /\ (t = mz /\ h = g) -> lz_putting M S F g U N t h"
			(let*
				((of (λ (d . steps) `(Lsyl ,(apply pth steps) ,(pth (up d) 'anl 'anl 'anl)))) (len (λ (d) (pth (up d) 'anl 'anr))) (nu (λ (d) (of d 'anl 'anl 'anl)))
					(nn (λ (d) `(mpbid (Lsyl bNatCong ,(len d)) (Lsyl bytes_nat ,(of d 'anl 'anr 'anl))))) (fit (λ (d) `(mpbid (noteqd (Lsyl ordLtCongR ,(len d))) ,(of d 'anl 'anr 'anr))))
					(is '(mEqTrd (Lsyl skmSliceLenC (opsSym (Lsyl anr anl))) (Lsyl (Lsyl anr anr) (Lsyl anl (Lsyl anl anl))))))
				`(iand
					(iand (iand ,(nu 0) ,(nn 0)) (Lsyl lzFlushNums (iand (iand ,(nu 0) ,(nn 0)) (iand ,(pth 'anl 'anl 'anr) ,(fit 0)))))
					(iand
						(iand (mpbird (Lsyl lzSeqTC ,(fst 'anr)) (La1i lzNilSeq)) (Lsyl lzWritesNil anr))
						(iand
							(Lsyl (!! skmReadHead ,@qs) (iand (iand ,(nu 0) (iand (iand ,(nn 0) ,(of 0 'anl 'anl 'anr)) ,(fit 0))) ,(of 0 'anr 'anl)))
							(mEqTrd (Lsyl ioCatC (iand ,(fst 'anr) ,is)) (Lsyl ioCatNilL ,(of 0 'anl 'anr 'anl))))))))

		(define to-text #"(sxd_from1 (sxd_cons (yb_bv u1) (sxd_cons yo_any (sxd_cons yo_any (sxd_cons yo_any mz)))))")
		(define (code o) (str "(lz_hasRuntime P /\\ skv_is P " o " (pr " to-text " J))"))
		(define (stmt f u n o x y z)
			(str "((" (code o) " /\\ (pNat " f " /\\ lz_mayWrite T s " f " S g)) /\\ (lz_putAfter I T P R H M J S " f " " x " " y " " z
				" s g /\\ ((skm_buf M " u " u10000 S /\\ paLT " u " u800000000000) /\\ x_len S = " n ")) -> skr_run I T P R H M (lz_putEnv "
				f " " u " " n " " o " " x " " y " " z ") lzb_49 (pr s (pr g g)))"))
		(theorem F lzFlushSets ((I T P R H M J S class) (bound f u n o x y z s g t h i b w j k q set) (hJ #"xSet J")) (stmt "f" "u" "n" "o" "x" "y" "z")
			(wits `((t ,(num 0)) (h ,V))
				`(mpbid (Lsyl lzRunC (Lsyl xEq2 (Lsyl xEq2 anr)))
					(Lsyl (!! lz_put f u n o x y z s g t h hJ) (iand (Lsyl anl ,(up 2)) (iand ,(pth (up 2) 'anr 'anl)
						(Lsyl (!! lzFlushPut ,@qs) (iand ,(pth (up 2) 'anr 'anr) (iand ,(at 2 1) anr)))))))))
		(theorem F lzFlushC ((I T P R H M J S F U N O X Y Z class) (f u n o x y z s g set))
			(str "((f = F /\\ (u = U /\\ n = N)) /\\ (o = O /\\ (x = X /\\ (y = Y /\\ z = Z)))) -> (" (stmt "f" "u" "n" "o" "x" "y" "z") " <-> " (stmt "F" "U" "N" "O" "X" "Y" "Z") ")")
			(proof (by congr)))
		(theorem F lzFlushD ((I T P R H M J S F U N O X Y Z class) (bound f u n o x y z s g t h i b w j k q set)
				(hJ #"xSet J") (hO #"xSet O") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z")) (stmt "F" "U" "N" "O" "X" "Y" "Z")
			(let ((buf (pth 'anr 'anr 'anl 'anl)))
				`(!! opsUse f (Lsyl abpD_natSet ,(pth 'anl 'anr 'anl))
					(!! opsUse u (Lsyl abpD_natSet (Lsyl ,(pth 'anl 'anl 'anl) (Lsyl ,buf anl)))
						(!! opsUse n (Lsyl abpD_natSet (mpbid (Lsyl bNatCong ,(pth (up 2) 'anr 'anr 'anr)) (Lsyl bytes_nat (Lsyl ,(pth 'anl 'anr 'anl) (Lsyl ,buf ,(up 2))))))
							,(wits '((o hO) (x hX) (y hY) (z hZ))
								`(Lmpd ,(up 7) (mpbid (Lsyl lzFlushC (iand (iand ,(at 7 1) (iand ,(at 7 2) ,(at 7 3))) (iand ,(at 7 4) (iand ,(at 7 5) (iand ,(at 7 6) ,(at 7 7))))))
									(La1i (!! lzFlushSets f u n o x y z s g t h i b w j k q hJ))))))))))
		(theorem F pub lz_flush ((I T P R H M J S F U N O X Y Z class) (bound s g set)
				(hJ #"xSet J") (hO #"xSet O") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z")) (stmt "F" "U" "N" "O" "X" "Y" "Z")
			'(!! lzFlushD f u n o x y z s g t h i b w j k q hJ hO hX hY hZ))
		))
