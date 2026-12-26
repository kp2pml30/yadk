# Stores of 1 octet, for walk.scm: a unit with such a walk imports this one
(define-library (backend baseline proof octetput)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof walk) le)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend baseline proof octetloads) F) backend/baseline/proof/octetloads:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/octetput"))
		(import-unit F backend/baseline/proof/octetloads:F)
		(define str string-append)

		(define can #"((pNat Q /\ mem_raw_readable M Q u1) /\ yb_bits u8 V)")
		(define eight `(La1i ,(bkM-mul 8 1)))
		(def F pub blm_putOne ((M Q V class)) class (str "ws_if " can " (seq_write M Q (mem_raw_le u1 V) u1) M"))
		(theorem F blm_bits8 ((X class)) #"yb_bits u8 X -> yb_bits (pMul u8 u1) X" `(mpbird ,(congr 'congr_yb_bits eight same) Lid))
		(theorem F pub blm_octetBits ((X class)) #"pNat X /\ paLT X u100 -> yb_bits u8 X"
			`(iand (La1i (iani (iani ,(bkM-nat 8) ,(bkM-lt 0 8)) ,(le 8 64))) (iand anl (mpbird (Lsyl ordLtCongR (La1i blm_pow8)) anr))))
		(define size '(iand (orld (La1i mEqId)) (Lsyl anr anl)))
		(theorem F pub blm_storedOne ((M Q V class)) (str can " -> mem_raw_storeRel M Q u1 V (blm_putOne M Q V)")
			`(iand ,size (iand (Lsyl blm_bits8 anr) ws_ifT)))
		(theorem F pub blm_putOneSet ((M Q V class) (hM "xSet M")) "xSet (blm_putOne M Q V)"
			(named `(cases
				(Lmpd (sylc (!! abp_storeSet m hM) (Lsyl anl anl) (iand ,size (Lsyl blm_bits8 anr)))
					(!! eximd m (exp (mEqTrd (Lsyl anr (Lsyl anr anr)) (opsSym (Lsyl ws_ifT anl))))))
				(mpbird (Lsyl blm_setC ws_ifF) (La1i hM)))))
		(theorem F pub blm_putOneSame ((M Q V class)) (str can " -> mem_raw_loadRel (blm_putOne M Q V) Q u1 V") '(sylc mem_raw_storeLoad (Lsyl anl anl) blm_storedOne))

		# -- What it keeps
		(define (kept yes to) `(exp (casesd (exp ,yes) (exp (mpbird ,to anlr)))))
		(define same-memory '(Lsyl ws_ifF anr))
		(theorem F blm_putOneRead ((M Q V B N class)) "mem_raw_readable M B N -> mem_raw_readable (blm_putOne M Q V) B N"
			`(casesd (exp ,(mps 'abp_readKeep '(Lsyl (Lsyl anl anl) anr) '(Lsyl blm_storedOne anr) 'anl))
				(exp (mpbird ,(congr 'congr_mem_raw_readable same-memory same same) anl))))
		(theorem F pub blm_putOneKeep ((M Q V B X class)) #"(pNat B /\ blm_beside Q B) -> mem_raw_loadRel M B u8 X -> mem_raw_loadRel (blm_putOne M Q V) B u8 X"
			(kept (mps 'abp_loadKeep '(Lsyl (Lsyl anl anl) anr) '(Lsyl anl anll) '(Lsyl (eor orr orl) (Lsyl anr anll)) '(Lsyl blm_storedOne anr) 'anlr)
				(congr 'congr_mem_raw_loadRel same-memory same same same)))
		(def F blm_other ((B Q class)) wff #"~ paLT Q (pAdd B u1) \/ ~ paLT B (pAdd Q u1)")
		(theorem F blm_otherUp ((B Q J class)) #"((pNat B /\ pNat Q) /\ (pNat J /\ paLT J u1)) /\ ~ paLT B (pAdd Q u1) -> ~ pAdd Q J = B" (proof (by lia :cert (lt ((1 1) (0 1))))))
		(theorem F blm_otherDown ((B Q J class)) #"((pNat B /\ pNat Q) /\ (pNat J /\ paLT J u1)) /\ ~ paLT Q (pAdd B u1) -> ~ pAdd Q J = B" (proof (by lia :cert (gt ((1 1))))))
		(theorem F blm_otherNot ((B Q J class)) #"((pNat B /\ pNat Q) /\ blm_other B Q) /\ (pNat J /\ paLT J u1) -> ~ pAdd Q J = B"
			'(Lmpd (Lsyl anr anl) (eord (exp (Lsyl blm_otherDown (iand (iand (Lsyl anl anll) anlr) anr))) (exp (Lsyl blm_otherUp (iand (iand (Lsyl anl anll) anlr) anr))))))
		(theorem F blm_otherIn ((Q class) (b set)) #"(pNat b /\ pNat Q) /\ blm_other b Q -> ~ seq_win Q u1 b"
			(named '(mtd (La1i (ax_mp tru notnot1)) (!! opsElim j (exp (sylc absurd (Lsyl blm_otherNot (iand anl (iand (word_belowNat (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr))))) (Lsyl anr anr)))))))
		(theorem F blm_putOneOctet ((M Q V class) (b x set)) #"pNat b /\ blm_other b Q -> bytes_at M b x -> bytes_at (blm_putOne M Q V) b x"
			(kept '(Lmpd anlr (Lsyl bi2 (sylc abp_atKeep (Lsyl blm_otherIn (iand (iand (Lsyl anl anll) (Lsyl (Lsyl anl anl) anr)) (Lsyl anr anll))) (Lsyl blm_storedOne anr))))
				'(Lsyl bkM_atCongM (Lsyl ws_ifF anr))))

		# -- The octet at Q lies in a span of S
		(def F blm_subOne ((S Q class) (dummy b set)) wff #"A. b (blm_clear b S -> pNat b -> blm_beside Q b) /\ A. b (blm_free b S -> pNat b -> blm_other b Q)")
		(define (meets k)
			(λ (n v) (str #"(((pNat X /\ pNat Y) /\ pNat Q) /\ pNat B) /\ " (if (eq? v 'up) (str "(~ paLT Y (pAdd Q u1) /\\ ~ paLT B Y) -> ~ paLT B (pAdd Q u1)") (str "(~ paLT Q X /\\ ~ paLT X (pAdd B " k ")) -> ~ paLT Q (pAdd B " k ")")))))
		(theorem F blm_oneUp ((X Y Q B class)) ((meets "u1") 0 'up) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blm_oneDown ((X Y Q B class)) ((meets "u8") 0 'down) (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blm_oneDown1 ((X Y Q B class)) ((meets "u1") 0 'down) (proof (by lia :cert ((1 1) (0 1)))))
		(define (meet down)
			(let ((way (λ (lemma or end) `(exp (,or (Lsyl ,lemma (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) (iand ,(pth 'anl 'anl 'anl 'anr end) anr))))))))
				`(Lmpd anr (eord ,(way 'blm_oneUp 'orrd 'anr) ,(way down 'orld 'anl)))))
		(theorem F blm_oneMeet ((X Y Q B class)) #"(blm_octetIn X Y Q /\ pNat B) /\ (~ paLT B Y \/ ~ paLT X (pAdd B u8)) -> blm_beside Q B" (meet 'blm_oneDown))
		(theorem F blm_oneMeet1 ((X Y Q B class)) #"(blm_octetIn X Y Q /\ pNat B) /\ (~ paLT B Y \/ ~ paLT X (pAdd B u1)) -> blm_other B Q" (meet 'blm_oneDown1))
		(define F (congr-lemmas F '((blm_octetIn 3 #t))))
		(theorem F blm_subOneAt1 ((S Q class) (bound x y b set)) #"pr x y e. S /\ blm_octetIn x y Q -> blm_subOne S Q"
			(let ((all (λ (lemma) `(!! iald b (exp (exp (Lsyl ,lemma (iand (iand (Lsyl anr anll) anr) (Lmpd (Lsyl anl anll) (Lsyl (!! eal y) (Lsyl (!! eal x) anlr)))))))))))
				`(iand ,(all 'blm_oneMeet) ,(all 'blm_oneMeet1))))
		(theorem F pub blm_subOneAt ((S Q X Y class) (hX "xSet X") (hY "xSet Y")) #"pr X Y e. S /\ blm_octetIn X Y Q -> blm_subOne S Q"
			(of-names '((x hX) (y hY)) '(imp (and (wcel (pr x y) S) (blm_octetIn x y Q)) (blm_subOne S Q)) '(!! blm_subOneAt1 x y b)))
		(define (same-load p) `(Lsyl (!! eal x) (Lsyl (!! eal b) (Lsyl anl ,p))))
		(define (same-read p) `(Lsyl (!! eal l) (Lsyl (!! eal b) (Lsyl anl (Lsyl anr ,p)))))
		(define (same-octet p) `(Lsyl (!! eal x) (Lsyl (!! eal b) (Lsyl anr (Lsyl anr ,p)))))
		(theorem F pub blm_samePutOne ((S M N Q V class)) #"blm_same S M N /\ blm_subOne S Q -> blm_same S M (blm_putOne N Q V)"
			(named `(iand
				(!! iald b (!! iald x (exp (syld (Lmpd anr ,(same-load 'anll))
					(Lsyl blm_putOneKeep (iand anrl (Lmpd anrl (Lmpd anrr (Lsyl (!! eal b) (Lsyl anl anlr))))))))))
				(iand (!! iald b (!! iald l (syld ,(same-read 'anl) (La1i blm_putOneRead))))
					(!! iald b (!! iald x (exp (syld (Lmpd anr ,(same-octet 'anll))
						(Lsyl blm_putOneOctet (iand anrl (Lmpd anrl (Lmpd anrr (Lsyl (!! eal b) (Lsyl anr anlr))))))))))))))

		# -- The op
		(theorem F blm_placeOne1 ((B K C E Q class))
			#"((pNat B /\ pNat K) /\ (pNat C /\ (pAdd C u1 = E /\ ~ paLT K E))) /\ Q = pAdd B C -> pNat Q /\ (~ paLT Q B /\ ~ paLT (pAdd B K) (pAdd Q u1))" (proof (by lia :cert (#false (((1 -1)) ((1 1) (0 1) (2 1)))))))
		(theorem F pub blm_placeOne ((M B K C E Q class) (hC "pNat C") (hE "pAdd C u1 = E") (hK "~ paLT K E"))
			#"blm_area M B K /\ Q = pAdd B C -> pNat Q /\ mem_raw_readable M Q u1"
			(let ((in `(Lsyl blm_placeOne1 (iand (iand ,(pth 'anl 'anl 'anl) (La1i (iani hC (iani hE hK)))) anr))))
				`(iand ,(fst in) ,(mps 'abp_winRead (pth 'anl 'anl 'anl 'anl) (fst in) `(La1i ,(bkM-nat 1)) (pth in 'anr 'anl) (pth in 'anr 'anr) '(Lsyl anr anl)))))
		(theorem F blm_doesStoreOne ((P L G M A B X Y M2 class) (hA "xSet A") (hB "xSet B") (hX "xSet X") (hY "xSet Y"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u8) Y -> mem_raw_storeRel M X u1 Y M2 -> abp_ybFunOp (mem_raw_store A u1 B) /\ yb_op P L (mem_raw_store A u1 B) G M mz M2 mz"
			`(exp ,(mps `(obl_doesStore hA ,(num 1) hB hX hY) `(iand (Lsyl anl anl) (mpbird ,(congr 'congr_yb_at same same `(Lsyl congr_yb_bv ,eight) same) (Lsyl anr anl))) 'anr)))
		(theorem F pub blm_doOne ((P L R N G X Y Q V J K class) (b set) (hN "xSet N") (hG "xSet G") (hX "xSet X") (hY "xSet Y") (hQ "xSet Q") (hV "xSet V") (hJ "xSet J"))
			(str #"(yb_layout P L /\ (yb_at G X (yb_bv u40) Q /\ yb_at G Y (yb_bv u8) V)) /\ ((pNat Q /\ mem_raw_readable N Q u1) /\ yb_bits u8 V) -> "
				"blp_goes P L R (blm_putOne N Q V) G J b K -> blp_goes P L R N G (yb_do (mem_raw_store X u1 Y) J) b (ms K)")
			`(Lsyl (blp_do hN (blm_putOneSet hN) hG (xSetP ,(num 2) (xSetP ,(num 1) (xSetP hX (xSetP ,(num 1) hY)))) hJ)
				(iand (Lsyl anl anl) (sylc (blm_doesStoreOne hX hY hQ hV) (Lsyl anr anl) (Lsyl blm_storedOne anr)))))
))
