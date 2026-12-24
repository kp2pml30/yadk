# The words of a request, and what the last 2 blocks of a collection calculate from them
(define-library (backend collector proof asked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend collector proof ends) F) backend/collector/proof/ends:)
		(prefix (only (backend collector proof picks) F) backend/collector/proof/picks:)
		(prefix (only (backend collector proof grown) F) backend/collector/proof/grown:)
		(prefix (only (backend collector proof outside) F) backend/collector/proof/outside:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/asked"))
		(import-unit F backend/collector/proof/ends:F)
		(import-unit F backend/collector/proof/picks:F)
		(import-unit F backend/collector/proof/grown:F)
		(import-unit F backend/collector/proof/outside:F)
		(define str string-append)
		(define (g d . path) (apply pth (cons (up d) path)))
		(define (n k) `(La1i ,(bkM-nat k)))

		# -- The words

		(def F cgd_asked ((W B X J K W1 O1 K1 W2 Y2 O2 K2 class)) wff (str
			#"(((cgc_word W (pAdd B u8) J /\ cgc_word W (pAdd B u10) K) /\ "
			#"(cgc_word W (pAdd B u20) W1 /\ (cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1)))))) O1 /\ cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1))))))) K1))) /\ "
			#"((cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) W2 /\ cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) Y2) /\ "
			#"(cgc_word W (pAdd B u40) O2 /\ cgc_word W (pAdd B (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1))))))) K2))) /\ "
			#"(yb_bits u40 (pAdd O1 X) /\ (yb_bits u40 (pAdd Y2 X) /\ yb_bits u40 (pAdd O2 X)))"))
		(define roots "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(define (asked w) (str "cgd_asked " w " B X J K W1 O1 K1 W2 Y2 O2 K2"))
		# all of it, from (WORD K PATH) for that at B + K, which is at PATH of the old one
		(define (words word)
			`(iand (iand (iand (iand ,(word 8 'anl 'anl 'anl) ,(word 16 'anl 'anl 'anr)) (iand ,(word 32 'anl 'anr 'anl) (iand ,(word 40 'anl 'anr 'anr 'anl) ,(word 72 'anl 'anr 'anr 'anr))))
				(iand (iand ,(word 48 'anr 'anl 'anl) ,(word 56 'anr 'anl 'anr)) (iand ,(word 64 'anr 'anr 'anl) ,(word 80 'anr 'anr 'anr)))) (Lsyl anr anr)))
		(define place #"(pNat B /\ (pNat K /\ (paLT (Tb1 (Tb1 u1)) K /\ paLT K (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1)))))))))")
		(define (spot nat k) `(iand ,nat (La1i (iani ,(bkM-nat k) (iani ,(bkM-lt 7 k) ,(bkM-lt k 81))))))
		(theorem F cgd_offLow ((B K A class)) (str place #" /\ pNat A -> ~ paLT (pAdd B u8) (pAdd A u8) -> ~ paLT (pAdd B K) (pAdd A u8)") (proof (by lia :cert ((2 1) (0 1)))))
		(theorem F cgd_offHigh ((B K A class)) (str place #" /\ pNat A -> ~ paLT A " roots " -> ~ paLT A (pAdd (pAdd B K) u8)") (proof (by lia :cert ((1 1) (2 1)))))
		(theorem F cgd_inPage ((B K class)) (str place #" -> (pNat (pAdd B K) /\ pNat u8) /\ (~ paLT (pAdd B K) B /\ ~ paLT (pAdd B u10000) (pAdd (pAdd B K) u8))") (proof (by lia :cert (#false (#false ((1 1)))))))
		(theorem F cgd_inPageIs ((B K class)) (str place " -> obl_within (pAdd B K) u8 B u10000") 'cgd_inPage)
		(theorem F cgd_offAt ((B K A class))
			(str place #" /\ (pNat A /\ (~ paLT (pAdd B u8) (pAdd A u8) \/ ~ paLT A " roots ")) -> obl_clear A u8 (pAdd B K) u8")
			`(Lmpd ,(pth 'anr 'anr) (orimd (Lsyl cgd_offLow (iand anl (Lsyl anl anr))) (Lsyl cgd_offHigh (iand anl (Lsyl anl anr))))))
		(theorem F pub cgd_askedStore ((W B X J K W1 O1 K1 W2 Y2 O2 K2 A V U class))
			(str #"(((pNat B /\ pNat A) /\ (~ paLT (pAdd B u8) (pAdd A u8) \/ ~ paLT A " roots #")) /\ mem_raw_storeRel W A u8 V U) /\ " (asked "W") " -> " (asked "U"))
			(let ((nat-b (pth 'anl 'anl 'anl 'anl)) (nat-a (pth 'anl 'anl 'anl 'anr)))
				(words (λ (k . path) (mps 'cgs_wordKeep
					`(iand (iand (iand ,nat-a (sylc pAddNat ,nat-b ,(n k))) (Lsyl cgd_offAt (iand ,(spot nat-b k) (iand ,nat-a ,(pth 'anl 'anl 'anr))))) ,(pth 'anl 'anr))
					(apply pth (append '(anr anl) path)))))))
		(theorem F cgd_offRoots ((B K class)) (str place " -> ~ paLT " roots " (pAdd (pAdd B K) u8)") (proof (by lia :cert ((1 1)))))
		(theorem F pub cgd_askedKept ((W U O P T E D N B X J K W1 O1 K1 W2 Y2 O2 K2 class))
			(str #"((cgm_kept W U O P T E D N /\ cgm_sides B O P T E) /\ ((pNat D /\ pNat N) /\ D = " roots #")) /\ " (asked "W") " -> " (asked "U"))
			(let* ((sides (λ path (apply pth (append '(anl anl anr) path)))) (nat-b (sides 'anl 'anl 'anl)))
				(words (λ (k . path) (mps 'cgu_keptWord
					`(iand (iand ,(pth 'anl 'anl 'anl) (iand (iand ,(sides 'anl 'anl 'anr) ,(sides 'anl 'anr)) ,(pth 'anl 'anr 'anl)))
						(iand (sylc pAddNat ,nat-b ,(n k)) (iand ,(mps 'cgm_pageOff (sides) `(Lsyl cgd_inPageIs ,(spot nat-b k)))
							(orrd (mpbird (noteqd ,(congr 'congr_paLT (pth 'anl 'anr 'anr) same)) (Lsyl cgd_offRoots,(spot nat-b k)))))))
					(apply pth (append '(anr anl) path)))))))
		(theorem F cgd_fieldFits ((B C class)) #"(pNat B /\ ~ paLT u800000000000 B) /\ (pNat C /\ paLT C (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1))))))) -> pNat (pAdd B C) /\ paLT (pAdd B C) u10000000000000000"
			(proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F pub cgd_field ((M B C V class))
			#"((pNat B /\ ~ paLT u800000000000 B) /\ (pNat C /\ paLT C (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u1)))))))) /\ cgc_word M (pAdd B C) V -> cgr_field M B C (pAdd B C) V"
			`(iand (iand ,same (Lsyl obl_ltBits (Lsyl cgd_fieldFits anl))) anr))

		# -- The end of an object and its counts, for Y octets in 8 I

		(define ctx (str #"((((pNat X /\ pNat Y) /\ (pNat G /\ ~ paLT u800000000000 G)) /\ (paLT X u80000000 /\ paLT Y u100000000)) /\ "
			#"(((pNat I /\ C = pMul u8 I) /\ (~ paLT C Y /\ paLT C (pAdd Y u8))) /\ (obl_region V X C G N /\ pAdd G N = E)))"))
		(define t1 "(pAdd Y (Tb1 (Tb1 (Tb1 u1))))")
		(define t3 "(pAdd (pAdd I u1) X)")
		(theorem F cgd_until1 ((X Y G V N E C I class)) (str ctx " -> pNat " t1 #" /\ paLT " t1 " u10000000000000000") (proof (by lia :cert (#false ((6 1))))))
		(theorem F cgd_until2 ((X Y G V N E C I D class)) (str ctx #" /\ (pNat D /\ pAdd (ms C) D = pAdd Y u8) -> (pNat (pAdd I u1) /\ (pNat D /\ paLT D u8)) /\ (pAdd (pMul u8 (pAdd I u1)) D = "
			t1 #" /\ paLT (pAdd I u1) u10000000000000000)") (proof (by lia :cert ((#false (#false ((4 1) (8 1)))) (((4 1) (0 -1)) ((0 -1) (4 1) (7 1)))))))
		(theorem F cgd_until3 ((X Y G V N E C I class)) (str ctx " -> pNat " t3 #" /\ paLT " t3 " u10000000000000000") (proof (by lia :cert (#false ((5 1) (0 -1) (8 1) (6 1))))))
		(theorem F cgd_until4 ((X Y G V N E C I class)) (str ctx " -> ((pNat " t3 #" /\ pNat N) /\ pNat mz) /\ (pAdd (pMul u10000000000000000 mz) N = pMul u8 " t3 #" /\ paLT N u10000000000000000)") (proof (by lia :cert (#false (((1 -1) (0 1) (2 1)) ((2 1) (1 -1) (8 1) (5 8) (6 1)))))))
		(theorem F cgd_until5 ((X Y G V N E C I class)) (str ctx #" -> pNat N /\ paLT N u8000000000000000") (proof (by lia :cert (#false ((2 1) (1 -1) (8 1) (5 8) (6 1))))))
		(theorem F cgd_until6 ((G N E class)) #"((pNat G /\ ~ paLT u800000000000 G) /\ (pNat N /\ paLT N u8000000000000000)) /\ pAdd G N = E -> pNat E /\ paLT E u10000000000000000" (proof (by lia :cert (#false ((0 -1) (2 1) (1 1))))))
		(theorem F cgd_untilAt ((X Y G V N E C I class) (bound d q1 q2 set)) (str ctx " -> cgr_until X Y G " t1 " (pAdd I u1) " t3 " N E")
			(let ((bits (λ (f) `(Lsyl obl_ltBits ,f))))
				`(iand (iand (iand (iand ,same ,(bits 'cgd_until1))
						(Lmpd ,(pth 'anr 'anl 'anr 'anr) ,(elim '(d) `(Lsyl (!! cgr_shrI q1 q2) (Lsyl cgd_until2 (iand anl (iand (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr))))))))
					(iand (iand ,same ,(bits 'cgd_until3)) (Lsyl (!! cgr_shlI q1 q2) cgd_until4)))
					(iand ,(pth 'anr 'anr 'anr) ,(bits `(Lsyl cgd_until6 (iand (iand ,(pth 'anl 'anl 'anr) cgd_until5) ,(pth 'anr 'anr 'anr))))))))
		(define F (congr-lemmas F '((cgr_until 8 #t) (cgr_counted 5 #t))))
		(theorem F cgd_untilSome ((x y g v n e k i set) (bound a b c d r q1 q2 set))
			#"(((pNat x /\ pNat y) /\ (pNat g /\ ~ paLT u800000000000 g)) /\ (paLT x u80000000 /\ paLT y u100000000)) /\ (((pNat i /\ k = pMul u8 i) /\ (~ paLT k y /\ paLT k (pAdd y u8))) /\ (obl_region v x k g n /\ pAdd g n = e)) -> E. a E. b E. c E. d cgr_until x y g a b c d e"
			(put-names '() '((a cge_sumSet) (b cge_sumSet) (c cge_sumSet) (d xSetS)) (λ (lf eq) (lf '(cgr_until x y g a b c d e) '(!! cgd_untilAt r q1 q2)))))
		(theorem F pub cgd_until ((x y g v n e h set) (bound k a b c d i r q1 q2 set))
			#"((pNat x /\ pNat y) /\ (pNat g /\ ~ paLT u800000000000 g)) /\ ((cgc_head x y h /\ cgc_tile v x y g n) /\ pAdd g n = e) -> E. a E. b E. c E. d cgr_until x y g a b c d e"
			`(Lmpd ,(pth 'anr 'anl 'anr) ,(elim '(k) `(Lmpd (Lsyl anl (Lsyl (!! cgi_roundE i) ,(fst (at 1 1)))) ,(elim '(i)
				`(Lsyl (!! cgd_untilSome a b c d r q1 q2) (iand (iand ,(g 2 'anl) ,(g 2 'anr 'anl 'anl 'anl)) (iand (iand ,(at 2 2) (Lsyl anr (Lsyl (!! cgi_roundE i) ,(fst (at 2 1))))) (iand ,(snd (at 2 1)) ,(g 2 'anr 'anr))))))))))
		(define head #"((pNat X /\ pNat Y) /\ cgc_head X Y H) /\ T = pMul u100000000 (pAdd X u80000000)")
		(theorem F cgd_counted1 ((X Y H T class)) (str head #" -> pNat (pAdd X u80000000) /\ paLT (pAdd X u80000000) u10000000000000000") (proof (by lia :cert (#false ((2 1))))))
		(theorem F cgd_counted2 ((X Y H T class)) (str head #" -> ((pNat (pAdd X u80000000) /\ pNat T) /\ pNat mz) /\ (pAdd (pMul u10000000000000000 mz) T = pMul u100000000 (pAdd X u80000000) /\ paLT T u10000000000000000)")
			(proof (by lia :cert (#false (((1 1)) ((1 1) (2 4294967296)))))))
		(theorem F cgd_counted3 ((X Y H T class)) (str head " -> pAdd T Y = H") (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F pub cgd_counted ((x y h set) (bound a b t q1 q2 set)) #"(pNat x /\ pNat y) /\ cgc_head x y h -> E. a E. b cgr_counted x y a b h"
			`(!! opsUseNat t (sylc pMulNat ,(n (expt 2 32)) (sylc pAddNat ,(pth 'anl 'anl) ,(n (expt 2 31))))
				,(put-names '() '((a cge_sumSet) (b xSetS)) (λ (lf eq) (lf '(cgr_counted x y a b h)
					(let ((by (λ (f) `(Lsyl ,f (iand anl (Lsyl anr anr))))))
						`(iand (iand ,same (Lsyl obl_ltBits ,(by 'cgd_counted1))) (iand (Lsyl (!! cgr_shlI q1 q2) ,(by 'cgd_counted2)) (iand ,(by 'cgd_counted3) (Lsyl cge_headBits anl))))))))))

		# -- A shift

		(theorem F cgd_powC ((X Y class)) "X = Y -> (paLT mz (pow2 X) <-> paLT mz (pow2 Y))" (proof (by congr)))
		(theorem F cgd_twice ((P class)) #"pNat P /\ paLT mz P -> paLT mz (pMul P u2)" (proof (by lia :cert ((0 1)))))
		(theorem F cgd_powSome ((N class) (bound x y set)) "pNat N -> paLT mz (pow2 N)"
			`(!! interpInd x y cgd_powC cgd_powC cgd_powC cgd_powC
				(mpbir (ordLtCongR (ax_mp ,(bkM-nat 2) word_powZero)) (ax_mp pZeroNat ordLtSuccSelf))
				(exp (mpbird (Lsyl ordLtCongR (sylc word_powSucc ,(n 2) anl)) (Lsyl cgd_twice (iand (La1i word_powNat) anr))))))
		(theorem F cgd_onlyMore ((Q M D X class)) #"(pNat Q /\ pNat D) /\ (pAdd (ms mz) D = M /\ X = pAdd (pMul Q D) Q) -> M = ms D /\ ~ paLT X Q" (proof (by lia :cert (((0 -1)) ((1 -1))))))
		(theorem F cgd_timesSome ((Q M class) (bound d set)) #"pNat Q /\ paLT mz M -> ~ paLT (pMul Q M) Q"
			(let ((nat-d '(Lsyl indNatCv (Lsyl anl anr))) (nat-q (pth (up 1) 'anl)))
				`(Lmpd anr ,(elim '(d) `(Lmpd (Lsyl cgd_onlyMore (iand (iand ,nat-q ,nat-d) (iand (Lsyl anr anr) (sylc pMulS ,nat-q ,nat-d))))
					(exp (mpbird (noteqd ,(congr 'congr_paLT '(Lsyl Tmuleq2 (Lsyl anl anr)) same)) (Lsyl anr anr))))))))
		(theorem F cgd_shifted1 ((F Q R X class)) (str #"((pNat F /\ paLT F u10000000000000000) /\ (pNat Q /\ pNat R)) /\ ((pNat X /\ pAdd X R = F) /\ ~ paLT X Q) -> paLT Q u10000000000000000 /\ ~ paLT F Q") (proof (by lia :cert (((2 1) (0 1) (1 1)) ((2 1) (0 1))))))
		(theorem F pub cgd_shifted ((F H class) (bound q r d x y q1 q2 set)) #"(pNat F /\ paLT F u10000000000000000) /\ pNat H -> E. q (cgr_shr (pow2 H) F q /\ (pNat q /\ ~ paLT F q))"
			(let* ((pow '(La1i word_powNat)) (r-nat (λ (d) `(Lsyl indNatCv ,(fst (at d 1))))) (q-nat (λ (d) `(Lsyl indNatCv ,(fst (at d 2)))))
					(sizes `(Lsyl cgd_shifted1 (iand (iand ,(g 2 'anl) (iand ,(q-nat 2) ,(r-nat 2)))
						(iand (iand (sylc pMulNat ,(q-nat 2) ,pow) ,(snd (at 2 2))) (Lsyl (!! cgd_timesSome d) (iand ,(q-nat 2) (Lsyl (!! cgd_powSome x y) ,(g 2 'anr)))))))))
				`(Lmpd ,(mps '(!! word_remTotal r) pow '(Lsyl (!! cgd_powSome x y) anr) (pth 'anl 'anl)) ,(elim '(r) `(Lmpd ,(pth (at 1 1) 'anr 'anr)
					(!! eximd q (exp (iand
						(Lsyl (!! cgr_shrI q1 q2) (iand (iand ,(q-nat 2) (iand ,(r-nat 2) ,(pth (at 2 1) 'anr 'anl))) (iand (Lsyl obl_mulCom (iand (iand ,(q-nat 2) ,pow) ,(snd (at 2 2)))) ,(fst sizes))))
						(iand ,(q-nat 2) ,(snd sizes))))))))))
		(define F (congr-lemmas F '((cgd_asked 12 #t))))
	))
