# A new object with all its slots and octets
(define-library (frontend lisp lower proof filled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof build) F) frontend/lisp/lower/proof/build:)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/filled"))
		(import-unit F frontend/lisp/lower/proof/build:F)
		(import-unit F logic/nat/peano/ops/summand:F)

		(define (object r b s d) (str "(yb_set G o (yo_object yo_refKind " r " " b " " s " " d "))"))
		(define (after j) (str "((lz_storeOnce " j " /\\ lz_storeOk " j ") /\\ lz_grows H " j ") /\\ "))
		(define filled (object "R" "B" "S" "D"))
		(theorem F lzGrowsNew ((H G class) (o set)) #"lz_newIn H G o -> lz_grows H G" (named '(Lsyl anl anl)))
		(theorem F lzObjectSet ((K R B S D class)) #"xSet D -> xSet (yo_object K R B S D)" '(Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet abpD_prSet))))
		(theorem F pub lz_filled ((H G R B S D class) (o set))
			(str "((lz_storeOnce H /\\ lz_storeOk H) /\\ (lz_newIn H G o /\\ pNat o)) /\\ (((xSet R /\\ xSet B) /\\ (xSet S /\\ xSet D)) /\\ lz_whole R B S D) -> "
				(after filled) "skv_obj " filled " o R B S D")
			(let ((o-set `(Lsyl abpD_natSet ,(pth 'anl 'anr 'anr))))
				(note `(iand (iand ,o-set ,(fst 'anr)) (Lsyl skv_here (iand ,o-set (Lsyl lzObjectSet ,(pth 'anr 'anl 'anr 'anr)))))
					(note `(Lsyl lz_newSet ,(pth 'anl 'anl 'anr 'anl))
						(let ((given (λ path (apply pth (cons (up 2) path)))))
							`(iand
								(iand (Lsyl lz_newStore (iand (iand ,(given 'anl 'anl) (iand anr ,(given 'anl 'anr 'anr))) (iand anlr ,(given 'anr 'anr)))) (Lsyl lzGrowsNew anr))
								anlr))))))

		(theorem F lzEight8 () #"pMul u8 u8 = u40" (proof (by lia)))
		(theorem F lzWordTail ((M class)) #"pNat M -> pAdd (pAdd mz u8) M = pAdd u8 M" (proof (by lia)))
		(theorem F lzWordSeq ((W class) (bound y set)) #"yb_bits (pMul u8 u8) W -> bytes_seq (mem_raw_le u8 W) u8"
			`(!! opsUseNat y ,(pth 'anr 'anl) (Lsyl xLeSeq (iand (iand (La1i ,(bkM-nat 8)) ,(fst 'anr)) ,(snd 'anr)))))
		(theorem F lzWordIs ((W class)) #"yb_bits (pMul u8 u8) W -> bytes_seq (mem_raw_le u8 W) u8" (named 'lzWordSeq))
		(theorem F pub lz_worded ((D B M W E class))
			#"(bytes_seq D B /\ (pNat M /\ pAdd u8 M = B)) /\ mem_raw_storeRel D mz u8 W E -> bytes_seq E B /\ mem_raw_loadRel E mz u8 W"
			`(iand
				(mpbird (Lsyl xSeqC ,(pth 'anr 'anr 'anr)) (Lsyl (bi2i seq_bytes)
					(Lmpd (mEqTrd (Lsyl lzWordTail ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)) (Lmpd ,(pth 'anl 'anr 'anl) (Lmpd (La1i pZeroNat)
						(Lmpd (Lsyl (bi1i seq_bytes) (Lsyl lzWordIs ,(pth 'anr 'anr 'anl))) (Lsyl seq_writeSeq (Lsyl (bi1i seq_bytes) ,(pth 'anl 'anl)))))))))
				(Lmpd anr (La1i (ax_mp pZeroNat mem_raw_storeLoad)))))

		# -- The objects of small values

		(theorem F lzWholeI ((R B S D class) (bound p x set)) #"A. p (paLT p R -> E. x skv_is S p x) /\ bytes_seq D B -> lz_whole R B S D" 'Lid)
		(theorem F lzAddMs ((A B class) (bound x y d u v set) (ha #"xSet A")) #"pNat B -> pAdd A (ms B) = ms (pAdd A B)"
			'(!! opsUse x (La1i ha) @ !! opsUseNat y anl @ !! opsUseSucc d @ !! opsUsePlus y u (anwl anrl) @ !! opsUseSucc v @
				!! opsAddStep x y d u v (anw4l anr) (anw3l anrr) (anw3l anrl) anllr anlr anr))
		(theorem F lzPredNat ((p set) (bound a b n set)) #"pNat (ms p) -> pNat p"
			`(!! opsUse a (La1i xSetS) (!! opsUse b (La1i successorExists) (mpbid (Lsyl bNatCong ,(at 2 1)) (Lsyl indNatCv (sylc finitePred anr
				(sylc (!! natSet n) (mpbird (Lsyl bNatCong (Lsyl Tsuceq ,(at 2 1))) ,(up 2)) (Lsyl mSuccBridge anr))))))))
		(theorem F lzLessNat ((p set) (bound d a b n x y e u v set)) #"paLT p mz -> pNat p"
			(uses '(d) '(Lsyl Lid Lid) (note `(mEqTrd (Lsyl (!! lzAddMs x y e u v skvMsSet) (Lsyl indNatCv ,(fst 'anr))) (Lsyl Tsuceq ,(snd 'anr)))
				`(Lsyl (!! lzPredNat a b n) (Lmpd (mpbird (Lsyl bNatCong anr) (La1i (ax_mp pZeroNat pSuccNat))) (Lmpd (Lsyl pSuccNat (Lsyl indNatCv ,(fst 'anlr)))
					(Lsyl pAddNatL (mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (ax_mp pZeroNat pPeano1))))))))))
		(theorem F lzNoLess ((p set) (Q wff)) #"paLT p mz -> Q" (named '(sylc absurd (Lsyl ordZeroLeast (!! lzLessNat q1 q2 q3 q4 q5 q6 q7 q8 q9)) Lid)))
		(theorem F lzNoSlots ((B S D class) (bound p x set)) #"bytes_seq D B -> lz_whole mz B S D"
			'(Lsyl (!! lzWholeI p x) (iand (La1i (!! ax_gen p lzNoLess)) Lid)))
		(theorem F lzZeroSlots ((B S D class)) #"bytes_seq D B -> lz_whole mz B S D" (named 'lzNoSlots))
		(theorem F lzZeros () #"bytes_seq (seq_rep mz u8) u8" (named `(bi2i seq_bytes (ax_mp ,(bkM-nat 8) skmRepSeq))))
		(theorem F lzEight0 ()#"pAdd u8 mz = u8" (proof (by lia)))
		(define small (object "mz" "u8" "(seq_rep (yo_ofObj mz) mz)" "E"))
		(theorem F pub lz_newSmall ((Y C H G V W E class) (o set) (hV #"xSet V") (hW #"xSet W"))
			(str "((lz_storeOnce H /\\ lz_storeOk H) /\\ yo_makes H mz u8 o G) /\\ ((mem_raw_storeRel (seq_rep mz u8) mz u8 W E /\\ xSet E) /\\ lz_small Y V W) -> "
				(after small) "lz_rep Y C " small " (yo_ofObj o) V")
			(note `(Lsyl lz_worded (iand (La1i (iani lzZeros (iani ,(bkM-nat 0) lzEight0))) ,(pth 'anr 'anl 'anl)))
				(note
					`(Lsyl lz_filled (iand
						(iand ,(pth 'anl 'anl 'anl) (Lsyl lz_newMade (iand ,(pth 'anl 'anl 'anr) (La1i (mt anr ,(ne 8 0))))))
						(iand
							(iand (La1i (iani ,(num 0) ,(num 8))) (iand (La1i (ax_mp (iani ,(bkM-nat 0) (xSetP ,(num 1) ,(num 0))) skv_repSet)) ,(pth 'anl 'anr 'anl 'anr)))
							(Lsyl lzZeroSlots ,(fst 'anr)))))
					`(iand ,(fst 'anr)
						(Lsyl (lz_smallIs (xSetP ,(num 1) xSetS) hV hW)
							(iand (Lsyl lz_objectWord (iand ,(snd 'anr) ,(snd 'anlr))) ,(pth (up 2) 'anr 'anr)))))))
))
