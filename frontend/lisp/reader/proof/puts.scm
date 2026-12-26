# The 8 words that `constant` writes are the record of a constant
(define-library (frontend lisp reader proof puts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof slots) F) frontend/lisp/reader/proof/slots:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/puts"))
		(import-unit F frontend/lisp/reader/proof/slots:F)
		(define str string-append)

		# -- A word of the record, from the load at its offset
		(theorem F lrcPutAtC ((M A B X class)) "A = B -> (mem_raw_loadRel M A u8 X <-> mem_raw_loadRel M B u8 X)" (proof (by congr)))
		(theorem F lrcPutWord ((M P J K X class) (h "pMul u8 J = K")) "mem_raw_loadRel M (pAdd P K) u8 X -> blv_word M P J X"
			`(bi1i (ax_mp (ax_mp h ,(sym 'Taddeq2)) lrcPutAtC)))
		(theorem F lrcAtStart ((P class)) "pNat P -> P = pAdd P (pMul u8 mz)" (proof (by lia)))
		(theorem F lrcPutFirst ((M P X class)) #"pNat P /\ mem_raw_loadRel M P u8 X -> blv_word M P mz X" '(mpbid (Lsyl lrcPutAtC (Lsyl lrcAtStart anl)) anr))

		# -- The record of 8 words
		(theorem F lrcWordValue ((O P J X Y class)) "X = Y -> (blv_word O P J X <-> blv_word O P J Y)" (proof (by congr)))
		(theorem F lrcPutC ((I N A B C D V J O E F G H W class)) #"I = J /\ (N = O /\ (A = E /\ (B = F /\ (C = G /\ (D = H /\ V = W))))) -> blv_put I N A B C D V = blv_put J O E F G H W" (proof (by congr)))
		(theorem F lrcWordsPut ((O P E I N A B C D V class) (bound k n a b c d v set) (hI "xSet I") (hN "xSet N") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hD "xSet D") (hV "xSet V"))
			(flat #"((blv_word O P mz I /\ blv_word O P u1 N) /\ (blv_word O P u2 E /\ blv_word O P (Tb1 u1) A)) /\
				((blv_word O P u4 B /\ blv_word O P (Tb1 u2) C) /\ (blv_word O P (Tb0 (Tb1 u1)) D /\ blv_word O P (Tb1 (Tb1 u1)) V)) ->
				lrcWords O P (blv_put I N A B C D V) E")
			(let* ((l (fst (up 7))) (r (snd (up 7))) (w (λ (i p) `(mpbird (Lsyl lrcWordValue ,(at 7 i)) ,p))))
				`(!! xPut k hI (!! xPut n hN (!! xPut a hA (!! xPut b hB (!! xPut c hC (!! xPut d hD (!! xPut v hV
					(iand ,(sym `(Lsyl lrcPutC (iand ,(at 7 1) (iand ,(at 7 2) (iand ,(at 7 3) (iand ,(at 7 4) (iand ,(at 7 5) (iand ,(at 7 6) ,(at 7 7)))))))))
						(iand (iand (iand ,(w 1 (fst (fst l))) ,(w 2 (snd (fst l)))) (iand ,(fst (snd l)) ,(w 3 (snd (snd l)))))
							(iand (iand ,(w 4 (fst (fst r))) ,(w 5 (snd (fst r)))) (iand ,(w 6 (fst (snd r))) ,(w 7 (snd (snd r))))))))))))))))

		# -- From the memory that the way of `small-word` leaves
		(theorem F lrcAfterNone ((P class)) "pNat P -> pAdd (pAdd P u40) (pMul u8 mz) = pAdd P u40" (proof (by lia)))
		(theorem F lrcOneMore ((T class)) "pNat T -> pAdd T (ms mz) = ms T" (proof (by lia)))
		(theorem F lrcCursorC ((P Q T S class)) #"P = Q /\ T = S -> blv_at P T = blv_at Q S" (proof (by congr)))
		(define (load k x) (str "mem_raw_loadRel M (pAdd p " k ") u8 " x))
		(define eight
			(str "mem_raw_loadRel M p u8 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u2))))) /\\ (" (load "u8" "mz") #" /\ (" (load "u10" "mz") #" /\ (" (load "(Tb0 (Tb0 (Tb0 (Tb1 u1))))" "mz") #" /\ ("
				(load "u20" "mz") #" /\ (" (load "(Tb0 (Tb0 (Tb0 (Tb1 u2))))" "S") #" /\ (" (load "(Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))" "mz") #" /\ " (load "(Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))" "v") "))))))"))
		(theorem F pub lrc_smallPut ((M Y L S X class) (p t set) (bound v set) (hS "xSet S"))
			(str #"(lz_small Y X v /\ (pNat p /\ pNat t)) /\ (" eight ") -> blv_slot M Y L (blv_at p t) S X (blv_at (pAdd p u40) (ms t))")
			(let* ((ws (λ (i) (let loop ((i i) (p 'anr)) (if (= i 0) p (loop (- i 1) (snd p))))))
					(w (λ (i) (if (= i 0) `(Lsyl lrcPutFirst (iand ,(fst (snd 'anl)) ,(fst (ws 0))))
						`(Lsyl (lrcPutWord ,(bkM-mul 8 i)) ,(if (= i 7) (ws 7) (fst (ws i))))))))
				`(Lsyl lrcSmallPut (iand ,(fst 'anl) (Lsyl lrcRecordPut (iand
					(Lsyl (!! lrcWordsPut k1 n1 a1 b1 c1 d1 v1 ,(num-set 86) ,(num-set 0) ,(num-set 0) ,(num-set 0) hS ,(num-set 0) xSetS)
						(iand (iand (iand ,(w 0) ,(w 1)) (iand ,(w 2) ,(w 3))) (iand (iand ,(w 4) ,(w 5)) (iand ,(w 6) ,(w 7)))))
					,(sym `(Lsyl lrcCursorC (iand (Lsyl lrcAfterNone ,(fst (snd 'anl))) (Lsyl lrcOneMore ,(snd (snd 'anl))))))))))))
))
