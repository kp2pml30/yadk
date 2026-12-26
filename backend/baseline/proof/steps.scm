# Ops of the compiler at places of its memory: what walk.scm applies, 1 lemma for each op and each address
#
# A place is an address `Q` with `Q = pAdd B C`, `C` a closed offset. `S` has pairs of a start and an end, the only octets that may change
(define-library (backend baseline proof steps)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend baseline proof memory) F) backend/baseline/proof/memory:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/steps"))
		(import-unit F backend/baseline/proof/memory:F)
		(define str string-append)

		# --Powers of 2
		(define F
			(fold
				(λ (F n)
					(let ((name (λ (n) (string->symbol (str "blm_pow" (number->string n))))))
						(define statement (str "pow2 " (number-text n) " = " (number-text (expt 2 n))))
						(define term
							(if (= n 0) `(Teqtr (ax_mp tu2 word_powZero) ,(bkM-suc 0))
								`(Teqtr
									(Teqtr (Teqtr (ax_mp (Teqcom ,(bkM-suc (- n 1))) word_powIdx) (ax_mp ,(bkM-nat (- n 1)) (ax_mp tu2 word_powSucc))) (Tmuleq1 ,(name (- n 1))))
									,(bkM-mul (expt 2 (- n 1)) 2))))
						(put F 'decls (cons (list 'theorem (name n) 'local (assert-text "theorem" (name n) '() statement) (cons term '())) (get F 'decls '())))))
				F (iota 0 1 65)))

		# --Places
		# K octets at B
		(def F blm_area ((M B K class)) wff #"((pNat B /\ pNat K) /\ ~ paLT u800000000000 (pAdd B K)) /\ mem_raw_readable M B K")
		(theorem F pub blm_zero ((B class)) "pNat B -> B = pAdd B mz" (proof (by lia)))
		(theorem F blm_placeIn ((B K C E Q class))
			#"((pNat B /\ pNat K) /\ (pNat C /\ (pAdd C u8 = E /\ ~ paLT K E))) /\ Q = pAdd B C -> pNat Q /\ (~ paLT Q B /\ ~ paLT (pAdd B K) (pAdd Q u8))" (proof (by lia :cert (#false (((1 -1)) ((1 1) (0 1) (2 1)))))))
		(theorem F pub blm_place ((M B K C E Q class) (hC "pNat C") (hE "pAdd C u8 = E") (hK "~ paLT K E"))
			#"blm_area M B K /\ Q = pAdd B C -> pNat Q /\ mem_raw_readable M Q u8"
			(let ((in `(Lsyl blm_placeIn (iand (iand ,(pth 'anl 'anl 'anl) (La1i (iani hC (iani hE hK)))) anr))))
				`(iand ,(fst in) ,(mps 'abp_winRead (pth 'anl 'anl 'anl 'anl) (fst in) `(La1i ,(bkM-nat 8)) (pth in 'anr 'anl) (pth in 'anr 'anr) '(Lsyl anr anl)))))
		(theorem F blm_sumLow2 ((B K C class))
			#"((pNat B /\ pNat K) /\ ~ paLT u800000000000 (pAdd B K)) /\ (pNat C /\ ~ paLT K C) -> pNat (pAdd B C) /\ paLT (pAdd B C) u1000000000000" (proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F pub blm_atBits ((M B K C class) (hC "pNat C") (hK "~ paLT K C")) #"blm_area M B K -> yb_bits u40 (pAdd B C)"
			'(Lsyl obl_bits48 (Lsyl blm_sumLow2 (iand anl (La1i (iani hC hK))))))
		(theorem F blm_baseLow ((B K class)) #"((pNat B /\ pNat K) /\ ~ paLT u800000000000 (pAdd B K)) -> pNat B /\ paLT B u1000000000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F pub blm_baseBits ((M B K class)) "blm_area M B K -> yb_bits u40 B" '(Lsyl obl_bits48 (Lsyl blm_baseLow anl)))
		(theorem F pub blm_sumTo ((M B K C D E Q class) (hC "pNat C") (hD "pNat D") (hE "pAdd C D = E") (hK "~ paLT K E") (hN "pNat E"))
			#"blm_area M B K /\ Q = pAdd B C -> cgr_sum Q D (pAdd B E)"
			`(iand (mEqTrd (Lsyl Taddeq1 anr) (Lsyl blm_sumOf (iand (iand ,(pth 'anl 'anl 'anl 'anl) (La1i (iani hC hD))) (La1i hE))))
				(Lsyl (blm_atBits hN hK) anl)))
		(theorem F blm_toZero ((B Q class)) #"pNat B /\ Q = pAdd B mz -> pAdd Q mz = B" (proof (by lia :cert ((0 1)))))
		(theorem F pub blm_sumBack ((M B K class)) "blm_area M B K -> cgr_sum B mz B"
			`(iand (Lsyl blm_toZero (iand ,(pth 'anl 'anl 'anl) (Lsyl blm_zero ,(pth 'anl 'anl 'anl)))) blm_baseBits))
		(theorem F blm_flip ((X Y Z class)) #"(pNat X /\ pNat Y) /\ pAdd X Y = Z -> pAdd Y X = Z" (proof (by lia :cert ((0 1)))))
		(theorem F pub blm_sumFlip ((X Y Z class)) #"(pNat X /\ pNat Y) /\ cgr_sum X Y Z -> cgr_sum Y X Z"
			'(iand (Lsyl blm_flip (iand anl (Lsyl anl anr))) (Lsyl anr anr)))

		# --Words that are apart
		# the octets from X to before Y and from V to before W
		(def F blm_apart ((X Y V W class)) wff #"~ paLT X W \/ ~ paLT V Y")
		(theorem F pub blm_apartFlip ((X Y V W class)) "blm_apart X Y V W -> blm_apart V W X Y" '(eor orr orl))
		(theorem F blm_offUp1 ((B Q R C D E class)) #"((pNat B /\ (pNat C /\ pNat D)) /\ (pAdd D u8 = E /\ ~ paLT C E)) /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ ~ paLT Q (pAdd R u8)" (proof (by lia :cert (#false ((2 1) (0 1) (1 -1) (3 1))))))
		(theorem F blm_offDown1 ((B Q R C D E class)) #"((pNat B /\ (pNat C /\ pNat D)) /\ (pAdd C u8 = E /\ ~ paLT D E)) /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ ~ paLT R (pAdd Q u8)" (proof (by lia :cert (#false ((1 1) (0 1) (2 -1) (3 1))))))
		(define (off lemma or) `(Lmpd (Lsyl ,lemma (iand (iand (iand anl (La1i (iani hC hD))) (La1i (iani hE hL))) anr)) (exp (iand (Lsyl anl anr) (,or (Lsyl anr anr))))))
		# 2 offsets from the same base
		(theorem F pub blm_offOver ((B Q R C D E class) (hC "pNat C") (hD "pNat D") (hE "pAdd D u8 = E") (hL "~ paLT C E"))
			#"pNat B /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ blm_off Q R" (off 'blm_offUp1 'orld))
		(theorem F pub blm_offUnder ((B Q R C D E class) (hC "pNat C") (hD "pNat D") (hE "pAdd C u8 = E") (hL "~ paLT D E"))
			#"pNat B /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ blm_off Q R" (off 'blm_offDown1 'orrd))
		# the word at Q among the octets from X to before Y
		(def F blm_in ((X Y Q class)) wff #"((pNat X /\ pNat Y) /\ pNat Q) /\ (~ paLT Q X /\ ~ paLT Y (pAdd Q u8))")
		(theorem F blm_withinNat ((B C Q class)) #"(pNat B /\ pNat C) /\ Q = pAdd B C -> pNat Q" (proof (by lia)))
		(theorem F blm_within1 ((B Q C E D G class))
			#"((pNat B /\ pNat C) /\ (pNat D /\ pNat G)) /\ ((pAdd C u8 = E /\ (~ paLT C D /\ ~ paLT G E)) /\ Q = pAdd B C) -> ~ paLT Q (pAdd B D) /\ ~ paLT (pAdd B G) (pAdd Q u8)" (proof (by lia :cert (((2 1) (1 -1)) ((1 1) (0 1) (3 1))))))
		(theorem F pub blm_within ((B Q C E D G class) (hC "pNat C") (hE "pAdd C u8 = E") (hD "pNat D") (hG "pNat G") (hL "~ paLT C D") (hH "~ paLT G E"))
			#"pNat B /\ Q = pAdd B C -> blm_in (pAdd B D) (pAdd B G) Q"
			(let ((given '(iand (iand (iand anl (La1i hC)) (La1i (iani hD hG))) (iand (La1i (iani hE (iani hL hH))) anr))))
				`(iand (iand (iand (Lmpd (La1i hD) (Lsyl pAddNat anl)) (Lmpd (La1i hG) (Lsyl pAddNat anl))) (Lsyl blm_withinNat (iand (iand anl (La1i hC)) anr))) (Lsyl blm_within1 ,given))))
		(theorem F blm_offFar1 ((X Y V W Q R class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ ((pNat V /\ pNat W) /\ pNat R)) /\ (~ paLT X W /\ (~ paLT Q X /\ ~ paLT W (pAdd R u8))) -> ~ paLT Q (pAdd R u8)" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F blm_offFar2 ((X Y V W Q R class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ ((pNat V /\ pNat W) /\ pNat R)) /\ (~ paLT V Y /\ (~ paLT R V /\ ~ paLT Y (pAdd Q u8))) -> ~ paLT R (pAdd Q u8)" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F pub blm_offFar ((X Y V W Q R class)) #"(blm_in X Y Q /\ blm_in V W R) /\ blm_apart X Y V W -> pNat Q /\ blm_off Q R"
			(let ((q (λ path (apply pth (cons 'anl (cons 'anl (cons 'anl path)))))) (r (λ path (apply pth (cons 'anl (cons 'anl (cons 'anr path)))))))
				`(iand ,(pth 'anl 'anl 'anl 'anr) (Lmpd anr (eord
					(exp (orld (Lsyl blm_offFar1 (iand (iand ,(q 'anl) ,(r 'anl)) (iand anr (iand ,(q 'anr 'anl) ,(r 'anr 'anr)))))))
					(exp (orrd (Lsyl blm_offFar2 (iand (iand ,(q 'anl) ,(r 'anl)) (iand anr (iand ,(r 'anr 'anl) ,(q 'anr 'anr))))))))))))

		# --What a part of the compiler does to the memory, kept through a store
		(def F blm_sub ((S Q class) (dummy b set)) wff #"A. b (blm_clear b S -> pNat b -> blm_off b Q) /\ A. b (blm_free b S -> pNat b -> blm_beside b Q)")
		(theorem F blm_meetUp ((X Y Q B class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ pNat B) /\ (~ paLT Y (pAdd Q u8) /\ ~ paLT B Y) -> ~ paLT B (pAdd Q u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blm_meetDown ((X Y Q B class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ pNat B) /\ (~ paLT Q X /\ ~ paLT X (pAdd B u8)) -> ~ paLT Q (pAdd B u8)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blm_meetDown1 ((X Y Q B class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ pNat B) /\ (~ paLT Q X /\ ~ paLT X (pAdd B u1)) -> ~ paLT Q (pAdd B u1)" (proof (by lia :cert ((1 1) (0 1)))))
		(define (meet down)
			(let ((way (λ (lemma or end) `(exp (,or (Lsyl ,lemma (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) (iand ,(pth 'anl 'anl 'anl 'anr end) anr))))))))
				`(Lmpd anr (eord ,(way 'blm_meetUp 'orld 'anr) ,(way down 'orrd 'anl)))))
		(theorem F blm_meet ((X Y Q B class)) #"(blm_in X Y Q /\ pNat B) /\ (~ paLT B Y \/ ~ paLT X (pAdd B u8)) -> blm_off B Q" (meet 'blm_meetDown))
		(theorem F blm_meet1 ((X Y Q B class)) #"(blm_in X Y Q /\ pNat B) /\ (~ paLT B Y \/ ~ paLT X (pAdd B u1)) -> blm_beside B Q" (meet 'blm_meetDown1))
		(define F (congr-lemmas F '((blm_in 3 #t) (blm_clear 2 #t) (blm_same 3 #t))))
		(theorem F blm_subAt1 ((S Q class) (bound x y b set)) #"pr x y e. S /\ blm_in x y Q -> blm_sub S Q"
			(let ((all (λ (lemma) `(!! iald b (exp (exp (Lsyl ,lemma (iand (iand (Lsyl anr anll) anr) (Lmpd (Lsyl anl anll) (Lsyl (!! eal y) (Lsyl (!! eal x) anlr)))))))))))
				`(iand ,(all 'blm_meet) ,(all 'blm_meet1))))
		(theorem F pub blm_subAt ((S Q X Y class) (hX "xSet X") (hY "xSet Y")) #"pr X Y e. S /\ blm_in X Y Q -> blm_sub S Q"
			(of-names '((x hX) (y hY)) '(imp (and (wcel (pr x y) S) (blm_in x y Q)) (blm_sub S Q)) '(!! blm_subAt1 x y b)))
		(theorem F pub blm_spanHas ((X Y class) (hX "xSet X") (hY "xSet Y")) "pr X Y e. blm_span X Y"
			(named `(ax_mp tru (Lsyl (!! xRelI a b hX hY) (!! xPut a hX (!! xPut b hY (iand (iand anlr anr) (iand anlr anr))))))))
		(theorem F blm_andAt ((S T class) (p set)) #"p ec. S \/ p ec. T -> p ec. blm_and S T" (named '(bi2i (!! mBeta x (oreqd xClel xClel)))))
		(define (part-in or) (named `(ax_mp h (Lsyl (bi2i (!! df_clel z)) (Lsyl (!! eximi z (iand anl (Lsyl blm_andAt (,or anr)))) (bi1i (!! df_clel z)))))))
		(theorem F pub blm_andLeft ((S T A class) (h "A e. S")) "A e. blm_and S T" (part-in 'orld))
		(theorem F pub blm_andRight ((S T A class) (h "A e. T")) "A e. blm_and S T" (part-in 'orrd))
		(theorem F pub blm_same0 ((S M class)) "T. -> blm_same S M M" (named '(iand (!! iald b (!! iald x (La1i (exp anr)))) (iand (!! iald b (!! iald l (La1i Lid))) (!! iald b (!! iald x (La1i (exp anr))))))))
		(define (same-load p) `(Lsyl (!! eal x) (Lsyl (!! eal b) (Lsyl anl ,p))))
		(define (same-read p) `(Lsyl (!! eal l) (Lsyl (!! eal b) (Lsyl anl (Lsyl anr ,p)))))
		(define (same-octet p) `(Lsyl (!! eal x) (Lsyl (!! eal b) (Lsyl anr (Lsyl anr ,p)))))
		(theorem F pub blm_samePut ((S M N Q V class)) #"blm_same S M N /\ blm_sub S Q -> blm_same S M (blm_put N Q V)"
			(named `(iand
				(!! iald b (!! iald x (exp (syld (Lmpd anr ,(same-load 'anll))
					(Lsyl blm_putKeep (iand anrl (Lmpd anrl (Lmpd anrr (Lsyl (!! eal b) (Lsyl anl anlr))))))))))
				(iand (!! iald b (!! iald l (syld ,(same-read 'anl) (La1i blm_putRead))))
					(!! iald b (!! iald x (exp (syld (Lmpd anr ,(same-octet 'anll))
						(Lsyl blm_putOctet (iand anrl (Lmpd anrl (Lmpd anrr (Lsyl (!! eal b) (Lsyl anr anlr))))))))))))))
		(theorem F blm_sameLoad1 ((S M N class) (bound b x set)) #"blm_same S M N /\ (pNat b /\ blm_clear b S) -> mem_raw_loadRel M b u8 x -> mem_raw_loadRel N b u8 x"
			(named `(Lmpd anr ,(same-load 'anl))))
		(theorem F pub blm_sameLoad ((S M N B X class) (hB "xSet B") (hX "xSet X")) #"blm_same S M N /\ (pNat B /\ blm_clear B S) -> mem_raw_loadRel M B u8 X -> mem_raw_loadRel N B u8 X"
			(of-names '((b hB) (x hX)) '(imp (and (blm_same S M N) (and (pNat b) (blm_clear b S))) (imp (mem_raw_loadRel M b (u8) x) (mem_raw_loadRel N b (u8) x))) '(!! blm_sameLoad1 b x)))
		(theorem F blm_sameOctet ((S M N class) (bound b x set)) #"blm_same S M N /\ (pNat b /\ blm_free b S) -> bytes_at M b x -> bytes_at N b x"
			(named `(Lmpd anr ,(same-octet 'anl))))
		(theorem F blm_sameRead1 ((S M N class) (bound b l set)) "blm_same S M N -> mem_raw_readable M b l -> mem_raw_readable N b l" (named (same-read 'Lid)))
		(theorem F pub blm_sameRead ((S M N B K class) (hB "xSet B") (hK "xSet K")) "blm_same S M N -> mem_raw_readable M B K -> mem_raw_readable N B K"
			(of-names '((b hB) (l hK)) '(imp (blm_same S M N) (imp (mem_raw_readable M b l) (mem_raw_readable N b l))) '(!! blm_sameRead1 b l)))
		(theorem F pub blm_sameArea ((S M N B K class) (hB "xSet B") (hK "xSet K")) #"blm_same S M N /\ blm_area M B K -> blm_area N B K"
			'(iand (Lsyl anl anr) (sylc (blm_sameRead hB hK) anl (Lsyl anr anr))))
		(theorem F blm_sameThen1 ((S M N O class) (bound b x l set)) #"blm_same S M N /\ blm_same S N O -> blm_same S M O"
			`(iand (!! iald b (!! iald x (exp (syld (Lsyl (!! blm_sameLoad1 b x) (iand anll anr)) (Lsyl (!! blm_sameLoad1 b x) (iand anlr anr))))))
				(iand (!! iald b (!! iald l (syld (Lsyl (!! blm_sameRead1 b l) anl) (Lsyl (!! blm_sameRead1 b l) anr))))
					(!! iald b (!! iald x (exp (syld (Lsyl (!! blm_sameOctet b x) (iand anll anr)) (Lsyl (!! blm_sameOctet b x) (iand anlr anr)))))))))
		(theorem F pub blm_sameThen ((S M N O class)) #"blm_same S M N /\ blm_same S N O -> blm_same S M O" (named '(!! blm_sameThen1 b x l)))

		# --Ops
		(define (does f op nat) `(exp (iand (La1i (ax_mp tru ,f)) (iand ,op ,nat))))
		(define (int-op bits form) `(Lsyl abp_opInt (iand (iand ,same ,bits) ,form)))
		(define bits-nat '(Lsyl anl anr))
		(theorem F blm_funTrunc ((k a set)) "T. -> abp_ybFunOp (yb_trunc k a)"
			(named (dis 9 28 (put-names '() `((c ,V) (d ,V)) (λ (lf eq) (lf '(= (yb_trunc k a) (yb_trunc c d)) same))))))
		(theorem F blm_doesTrunc1 ((P L G M class) (a k w x z set))
			#"yb_at G a (yb_bv w) x -> (~ paLT w k /\ paRem x (pow2 k) z) /\ yb_bits k z -> obl_does P L (yb_trunc k a) G M (yb_bv k) z"
			(does 'blm_funTrunc (int-op 'anrr '(orrd (Lsyl abp_int1Trunc (iand anl anrl)))) `(Lsyl ,bits-nat anrr)))
		(define w64 (list 'w (num 64)))
		(theorem F blm_doesTrunc2 ((P L G M A K X Z class) (hA "xSet A") (hK "xSet K") (hX "xSet X") (hZ "xSet Z"))
			#"yb_at G A (yb_bv u40) X -> (~ paLT u40 K /\ paRem X (pow2 K) Z) /\ yb_bits K Z -> obl_does P L (yb_trunc K A) G M (yb_bv K) Z"
			(of-names (list w64 '(a hA) '(k hK) '(x hX) '(z hZ))
				'(imp (yb_at G a (yb_bv w) x) (imp (and (and (not (paLT w k)) (paRem x (pow2 k) z)) (yb_bits k z)) (obl_does P L (yb_trunc k a) G M (yb_bv k) z))) 'blm_doesTrunc1))
		# K bits of a word, D the power
		(theorem F pub blm_doesTrunc ((P L G M A K D X Z class) (hA "xSet A") (hK "xSet K") (hX "xSet X") (hZ "xSet Z") (hP "pow2 K = D")
				(hB #"(pNat K /\ paLT mz K) /\ ~ paLT u40 K"))
			#"yb_at G A (yb_bv u40) X -> pNat Z /\ paRem X D Z -> obl_does P L (yb_trunc K A) G M (yb_bv K) Z"
			(let ((same-power `(La1i (ax_mp hP Teqcom))))
				`(exp (sylc (blm_doesTrunc2 hA hK hX hZ) anl (iand (iand (La1i (anri hB)) (mpbird (Lsyl congr_paRem (iand ,same (iand (La1i hP) ,same))) anrr))
					(iand (La1i hB) (iand anrl (mpbird (Lsyl congr_paLT (iand ,same (La1i hP))) (Lsyl anl anrr)))))))))
		(theorem F blm_doesZext1 ((P L G M class) (a k w x set)) #"yb_at G a (yb_bv w) x -> ~ paLT k w /\ yb_bits k x -> obl_does P L (yb_zext k a) G M (yb_bv k) x"
			(does 'obl_funZext (int-op 'anrr '(orrd (Lsyl abp_int1Zext (iand anl anrl)))) `(Lsyl ,bits-nat anrr)))
		(theorem F pub blm_doesZext ((P L G M A K X class) (hA "xSet A") (hK "xSet K") (hX "xSet X") (hB "~ paLT u40 K"))
			#"yb_at G A (yb_bv K) X -> yb_bits u40 X -> obl_does P L (yb_zext u40 A) G M (yb_bv u40) X"
			`(exp (sylc ,(of-names (list (list 'k (num 64)) '(a hA) '(w hK) '(x hX))
				'(imp (yb_at G a (yb_bv w) x) (imp (and (not (paLT k w)) (yb_bits k x)) (obl_does P L (yb_zext k a) G M (yb_bv k) x))) 'blm_doesZext1) anl (iand (La1i hB) anr))))
		# sums and differences modulo 2^64
		(define wrap-names '((a hA) (b hB) (x hX) (y hY) (z hZ)))
		(define (wrap-shape op rem bits)
			(define (text a b x y z w) (string-append "yb_at G " a " (yb_bv " w ") " x #" /\ yb_at G " b " (yb_bv " w ") " y " -> " (rem x y z w) #" /\ " (bits x z w) " -> obl_does P L (" op " " a " " b ") G M (yb_bv " w ") " z))
			text)
		(define add-wrap (wrap-shape "yb_add" (λ (x y z w) (string-append "paRem (pAdd " x " " y ") (pow2 " w ") " z)) (λ (x z w) (string-append "yb_bits " w " " z))))
		(define sub-wrap (wrap-shape "yb_sub" (λ (x y z w) (string-append "paRem (pAdd " z " " y ") (pow2 " w ") " x)) (λ (x z w) (string-append "(yb_bits " w " " x #" /\ yb_bits " w " " z ")"))))
		(theorem F blm_doesAddWrap1 ((P L G M class) (a b w x y z set)) (add-wrap "a" "b" "x" "y" "z" "w")
			(does 'obl_funAdd (int-op 'anrr '(orld (Lsyl abp_int2Add (iand anl anrl)))) `(Lsyl ,bits-nat anrr)))
		(theorem F pub blm_doesAddWrap ((P L G M A B X Y Z class) (hA "xSet A") (hB "xSet B") (hX "xSet X") (hY "xSet Y") (hZ "xSet Z")) (add-wrap "A" "B" "X" "Y" "Z" "u40")
			(of-names (cons w64 wrap-names) '(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y)) (imp (and (paRem (pAdd x y) (pow2 w) z) (yb_bits w z))
				(obl_does P L (yb_add a b) G M (yb_bv w) z))) 'blm_doesAddWrap1))
		(theorem F blm_doesSubWrap1 ((P L G M class) (a b w x y z set)) (sub-wrap "a" "b" "x" "y" "z" "w")
			(does 'obl_funSub (int-op '(Lsyl anr anrr) '(orld (Lsyl abp_int2Sub (iand anl anrl)))) `(Lsyl ,bits-nat (Lsyl anr anrr))))
		(theorem F pub blm_doesSubWrap ((P L G M A B X Y Z class) (hA "xSet A") (hB "xSet B") (hX "xSet X") (hY "xSet Y") (hZ "xSet Z")) (sub-wrap "A" "B" "X" "Y" "Z" "u40")
			(of-names (cons w64 wrap-names) '(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y)) (imp (and (paRem (pAdd z y) (pow2 w) x) (and (yb_bits w x) (yb_bits w z)))
				(obl_does P L (yb_sub a b) G M (yb_bv w) z))) 'blm_doesSubWrap1))
		# the word of a block, by way of its code value
		(theorem F pub blm_doesWord ((P L G M A B S K class) (hA "xSet A") (hB "xSet B") (hS "xSet S") (hK "xSet K"))
			#"(yb_layout P L /\ pr B (pr S K) e. P) /\ yb_at G A (yb_code S) (blm_word L B) -> obl_does P L (code_ptr_word A) G M (yb_bv u40) (blm_word L B)"
			'(sylc (obl_doesWord hA hS blm_wordSet) anr (Lsyl (Lsyl anl anr) (Lsyl anr (Lsyl (blm_blockWord hB (xSetP hS hK)) anl)))))

		# --A store of 8 octets
		(theorem F pub blm_do ((P L R N G X Y Q V J K class) (b set) (hN "xSet N") (hG "xSet G") (hX "xSet X") (hY "xSet Y") (hQ "xSet Q") (hV "xSet V") (hJ "xSet J"))
			(str #"(yb_layout P L /\ (yb_at G X (yb_bv u40) Q /\ yb_at G Y (yb_bv u40) V)) /\ ((pNat Q /\ mem_raw_readable N Q u8) /\ yb_bits u40 V) -> "
				"blp_goes P L R (blm_put N Q V) G J b K -> blp_goes P L R N G (yb_do (mem_raw_store X u8 Y) J) b (ms K)")
			`(Lsyl (blp_do hN (blm_putSet hN) hG (xSetP ,(num 2) (xSetP ,(num 1) (xSetP hX (xSetP ,(num 8) hY)))) hJ)
				(iand (Lsyl anl anl) (sylc (cgr_doesStore hX hY hQ hV) (Lsyl anr anl) (Lsyl blm_stored anr)))))
		(theorem F blm_loadBits ((M Q X class)) "mem_raw_loadRel M Q u8 X -> yb_bits u40 X" `(mpbid ,(congr 'congr_yb_bits `(La1i ,(bkM-mul 8 8)) same) (Lsyl anl anr)))
		# --The first N octets of the word V that was stored at Q, also when a later store has the others
		(def F blm_low ((M Q N V class) (dummy i b set)) wff #"A. i A. b ((word_below N i /\ bytes_at (mem_raw_le u8 V) i b) -> pr (pAdd Q i) b e. M)")
		(define (sum-in at) `(Lmpd (Lsyl (bi1i xEdge) ,at) (Lsyl xElL (Lsyl xEq1 (Lsyl anr anr)))))
		(theorem F pub blm_putLow ((M Q N V class)) #"(pNat Q /\ mem_raw_readable M Q u8) /\ yb_bits u40 V -> blm_low (blm_put M Q V) Q N V"
			(named `(!! iald i (!! iald b (exp
				(!! opsUseNat j (sylc pAddNat (Lsyl anl anll) (word_belowNat (Lsyl anl anr)))
					,(sum-in `(mpbird (Lsyl bkM_atCongM (Lsyl ws_ifT (Lsyl anl anl)))
						(Lmpd (Lsyl anr anlr) (Lsyl bi2 ,(mps 'seq_writeIn '(Lsyl anl (Lsyl anl anll)) '(Lsyl (Lsyl anl (bi1i (!! xLeRaw x))) (Lsyl anr anlr)) '(opsSym (Lsyl anr anr)))))))))))))
		(theorem F blm_lowUp ((Q R N I class)) #"((pNat Q /\ pNat R) /\ (pNat N /\ (pNat I /\ paLT I N))) /\ ~ paLT Q (pAdd R u8) -> ~ paLT (pAdd Q I) (pAdd R u8)" (proof (by lia :cert ((1 1)))))
		(theorem F blm_lowDown ((Q R N I class)) #"((pNat Q /\ pNat R) /\ (pNat N /\ (pNat I /\ paLT I N))) /\ ~ paLT R (pAdd Q N) -> ~ paLT R (pAdd (pAdd Q I) u1)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blm_lowBeside ((Q R N I class)) #"((pNat Q /\ pNat R) /\ (pNat N /\ (pNat I /\ paLT I N))) /\ (~ paLT Q (pAdd R u8) \/ ~ paLT R (pAdd Q N)) -> blm_beside (pAdd Q I) R"
			'(Lmpd anr (eord (exp (orld (Lsyl blm_lowUp (iand anll anr)))) (exp (orrd (Lsyl blm_lowDown (iand anll anr)))))))
		(define F (congr-lemmas F '((blm_beside 2 #t))))
		(theorem F pub blm_lowKeep ((M Q N V R X class))
			#"((pNat Q /\ pNat R) /\ pNat N) /\ (~ paLT Q (pAdd R u8) \/ ~ paLT R (pAdd Q N)) -> blm_low M Q N V -> blm_low (blm_put M R X) Q N V"
			(let ((i '(word_belowNat (Lsyl anl anlr))))
				(named `(exp (!! iald i (!! iald b (exp
					(!! opsUseNat j (sylc pAddNat (Lsyl anl (Lsyl anl (Lsyl anl anll))) (word_belowNat (Lsyl anl anr)))
						,(sum-in `(Lmpd (Lsyl (bi2i xEdge) (Lmpd (Lmpd anlr (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl anr anll)))) (Lsyl xElL (Lsyl xEq1 (opsSym (Lsyl anr anr))))))
							(Lsyl blm_putOctet (iand (mpbird (Lsyl bNatCong (Lsyl anr anr)) (sylc pAddNat (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anll)))) ,i))
								(mpbird ,(congr 'congr_blm_beside '(Lsyl anr anr) same)
									(Lsyl blm_lowBeside (iand (iand (Lsyl anl (Lsyl anl (Lsyl anl anll))) (iand (Lsyl anr (Lsyl anl (Lsyl anl anll))) (iand ,i (Lsyl anr (Lsyl anl anlr)))))
										(Lsyl anr (Lsyl anl anll)))))))))))))))))
		# for walk.scm: a store that is apart from the whole word, and one at an offset E or more from the same base
		(theorem F blm_lowLess ((Q R N class)) #"((pNat Q /\ pNat R) /\ (pNat N /\ ~ paLT u8 N)) /\ ~ paLT R (pAdd Q u8) -> ~ paLT R (pAdd Q N)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blm_lowOff ((Q R N class)) #"((pNat Q /\ pNat R) /\ (pNat N /\ ~ paLT u8 N)) /\ blm_off Q R -> ((pNat Q /\ pNat R) /\ pNat N) /\ (~ paLT Q (pAdd R u8) \/ ~ paLT R (pAdd Q N))"
			'(iand (iand anll (Lsyl anl anlr)) (Lmpd anr (eord (exp (orld anr)) (exp (orrd (Lsyl blm_lowLess (iand anll anr))))))))
		(theorem F blm_lowNear1 ((B Q R C D N E class)) #"((pNat B /\ (pNat C /\ pNat D)) /\ ((pNat N /\ pAdd C N = E) /\ ~ paLT D E)) /\ (Q = pAdd B C /\ R = pAdd B D) -> ~ paLT R (pAdd Q N)" (proof (by lia :cert ((1 1) (0 1) (2 -1) (3 1)))))
		(theorem F blm_lowNear ((B Q R C D N E class) (hC "pNat C") (hD "pNat D") (hN #"pNat N /\ pAdd C N = E") (hL "~ paLT D E"))
			#"(pNat Q /\ pNat R) /\ (pNat B /\ (Q = pAdd B C /\ R = pAdd B D)) -> ((pNat Q /\ pNat R) /\ pNat N) /\ (~ paLT Q (pAdd R u8) \/ ~ paLT R (pAdd Q N))"
			'(iand (iand anl (La1i (ax_mp hN anl))) (orrd (Lsyl blm_lowNear1 (iand (iand (iand anrl (La1i (iani hC hD))) (La1i (iani hN hL))) anrr)))))
		(theorem F blm_lowAt1 ((M Q N V class) (bound i b set)) #"blm_low M Q N V /\ (word_below N i /\ bytes_at (mem_raw_le u8 V) i b) -> pr (pAdd Q i) b e. M"
			(named '(imp (Lsyl (!! eal b) (!! eal i)))))
		# what holds for all memories, for that at the end of a walk
		(theorem F blm_forAll ((A class) (bound m set) (P Q (wff m)) (S T wff) (hA "xSet A") (hP "m = A -> (P <-> S)") (hQ "m = A -> (Q <-> T)")) "A. m (P -> Q) -> S -> T"
			'(Lsyl (!! eex m (mpbid (imeqd (Lsyl hP anr) (Lsyl hQ anr)) anl)) (Lsyl (!! alanex m) (iand Lid (La1i hA)))))
		# --Numbers and shifts, for walk.scm
		(theorem F blm_bitsOf ((X class)) #"pNat X /\ paLT X u10000000000000000 -> yb_bits u40 X" 'obl_ltBits)
		(theorem F blm_zeroMore ((Z class)) "pNat Z -> pAdd (pMul u10000000000000000 mz) Z = Z" (proof (by lia)))
		(theorem F blm_shl ((D X Z class)) #"(pNat X /\ yb_bits u40 Z) /\ pMul D X = Z -> cgr_shl D X Z"
			(named `(iand anl ,(put-names '() `((q ,(num 0))) (λ (lf eq) (lf '(and (pNat q) (= (pAdd (pMul (u10000000000000000) q) Z) (pMul D X)))
				`(iand (La1i ,(bkM-nat 0)) (mEqTrd (Lsyl blm_zeroMore (Lsyl (Lsyl anl anr) anlr)) (opsSym anr)))))))))
		(theorem F blm_shr ((D X Z E class)) #"(pNat Z /\ (pNat E /\ paLT E D)) /\ (pAdd (pMul D Z) E = X /\ paLT Z u10000000000000000) -> cgr_shr D X Z" (named '(!! cgr_shrI r p)))
		(theorem F blm_rem ((D X Z Q class)) #"((pNat Q /\ pNat Z) /\ paLT Z D) /\ pAdd (pMul Q D) Z = X -> paRem X D Z"
			(named `(iand (Lsyl anr anl) (!! opsUseNat p (Lsyl anll anl) ,(put-names '() `((q ,V)) (λ (lf eq) (lf '(and (finiteNat q) (= (pAdd (pMul q D) Z) X))
				'(iand (Lsyl anl anr) (mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl anr anr))) (Lsyl anr anl))))))))))
		(theorem F blm_one ((N class)) "pNat N -> ms N = pAdd u1 N" (proof (by lia)))
		# as many steps more
		(theorem F pub blm_more ((A B N class)) #"(pNat N /\ pNat A) /\ ms A = B -> ms (pAdd A N) = pAdd B N" (proof (by lia :cert ((0 1)))))
))
