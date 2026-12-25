# The sizes that the collector works out from the word below an object's octets
(define-library (backend collector proof sizes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/sizes"))
		(import-unit F backend/collector/proof/walk:F)
		(import-unit F backend/collector/proof/copy:F)
		(define str string-append)
		(def F cgr_sum ((X Y Z class)) wff #"pAdd X Y = Z /\ yb_bits u40 Z")
		(def F cgr_shl ((D X Z class) (dummy q set)) wff #"(pNat X /\ yb_bits u40 Z) /\ E. q (pNat q /\ pAdd (pMul u10000000000000000 q) Z = pMul D X)")
		(def F cgr_shr ((D X Z class) (dummy r set)) wff #"yb_bits u40 Z /\ E. r ((pNat r /\ paLT r D) /\ pAdd (pMul D Z) r = X)")

		# --The shifts of the machine
		(define word-set (list 'w (num 64)))
		(theorem F cgr_doesShl1 ((P L G M class) (a k w x z set))
			#"yb_at G a (yb_bv w) x -> paRem (pMul x (pow2 k)) (pow2 w) z /\ yb_bits w z -> obl_does P L (yb_shl k a) G M (yb_bv w) z"
			`(exp (iand (La1i (ax_mp tru obl_funShl)) (iand
				(Lsyl abp_opInt (iand (iand ,same anrr) (orrd (Lsyl abp_int1Shl (iand anl anrl))))) (Lsyl (Lsyl anl anr) anrr)))))
		(theorem F cgr_doesShl2 ((P L G M A K X Z class) (hA #"xSet A") (hK #"xSet K") (hX #"xSet X") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X -> paRem (pMul X (pow2 K)) (pow2 u40) Z /\ yb_bits u40 Z -> obl_does P L (yb_shl K A) G M (yb_bv u40) Z"
			(of-names (cons word-set '((a hA) (k hK) (x hX) (z hZ)))
				'(imp (yb_at G a (yb_bv w) x) (imp (and (paRem (pMul x (pow2 k)) (pow2 w) z) (yb_bits w z)) (obl_does P L (yb_shl k a) G M (yb_bv w) z))) 'cgr_doesShl1))
		(theorem F cgr_shlRem ((K D X Z class) (hD #"pNat D") (hP #"pow2 K = D")) #"cgr_shl D X Z -> paRem (pMul X (pow2 K)) (pow2 u40) Z /\ yb_bits u40 Z"
			(named `(iand (iand (Lsyl (Lsyl anr anr) (Lsyl anr anl)) (Lmpd anr (!! eximd q (exp (iand (Lsyl obl_natFin anrl)
					(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq2 (La1i abp_pow64)) (Dmulcom anrl (La1i ,(bkM-nat (expt 2 64))))))
						(mEqTrd anrr (mEqTrd (Dmulcom (La1i hD) ,(pth 'anl 'anl 'anl)) (Lsyl Tmuleq2 (La1i (ax_mp hP Teqcom)))))))))))
				(Lsyl anr anl))))
		(theorem F pub cgr_doesShl ((P L G M A K D X Z class) (hA #"xSet A") (hK #"xSet K") (hX #"xSet X") (hZ #"xSet Z") (hD #"pNat D") (hP #"pow2 K = D"))
			#"yb_at G A (yb_bv u40) X -> cgr_shl D X Z -> obl_does P L (yb_shl K A) G M (yb_bv u40) Z"
			(named '(exp (sylc (cgr_doesShl2 hA hK hX hZ) anl (Lsyl (cgr_shlRem hD hP) anr)))))
		(theorem F pub cgr_doesShr ((P L G M A K D X Z class) (hA #"xSet A") (hK #"xSet K") (hX #"xSet X") (hZ #"xSet Z") (hD #"pNat D") (hP #"pow2 K = D"))
			#"yb_at G A (yb_bv u40) X -> cgr_shr D X Z -> obl_does P L (yb_lshr K A) G M (yb_bv u40) Z"
			(named `(exp (Lmpd (Lsyl anr anr) (!! opsElim r (exp ,(mps `(obl_doesLshr hA hK hD hX ,V hZ) '(iand anll (La1i hP)) 'anr '(Lsyl anl anlr))))))))
		(theorem F cgr_suc32 () #"ms u20 = Tb1 u10" (bkM-suc 32))
		(theorem F cgr_twice () #"T. -> pMul u100000000 u2 = u200000000" (proof (by lia)))
		(theorem F pub cgr_pow33 () #"pow2 (Tb1 u10) = u200000000"
			`(Teqtr (ax_mp (Teqcom cgr_suc32) word_powIdx) (Teqtr (ax_mp ,(bkM-nat 32) (ax_mp tu2 word_powSucc)) (Teqtr (Tmuleq1 obl_pow32) (ax_mp tru cgr_twice)))))
		(theorem F cgr_suc31 () #"ms (Tb1 (Tb1 (Tb1 (Tb1 u1)))) = u20" (bkM-suc 31))
		(theorem F cgr_doubled ((X class)) #"pNat X /\ pMul X u2 = u100000000 -> Tb0 X = Tb0 u80000000" (proof (by lia :cert ((0 1)))))
		(theorem F cgr_halved ((X class)) #"pNat X /\ pMul X u2 = u100000000 -> X = u80000000" (mps 'sxn_b0inj 'anl `(La1i ,(bkM-nat (expt 2 31))) 'cgr_doubled))
		(theorem F pub cgr_pow31 () #"pow2 (Tb1 (Tb1 (Tb1 (Tb1 u1)))) = u80000000"
			`(ax_mp (iani word_powNat (Teqtr (Teqcom (ax_mp ,(bkM-nat 31) (ax_mp tu2 word_powSucc))) (Teqtr (ax_mp cgr_suc31 word_powIdx) obl_pow32))) cgr_halved))

		# --The numbers
		# under a name P for the number Q and one more for P
		(define (under . path) (apply pth (cons 'anl (cons 'anl path))))
		(define there '(mEqTrd anr (Lsyl anrr anl)))
		(theorem F cgr_shlI ((D X Z Q class) (bound q p set)) #"((pNat X /\ pNat Z) /\ pNat Q) /\ (pAdd (pMul u10000000000000000 Q) Z = pMul D X /\ paLT Z u10000000000000000) -> cgr_shl D X Z"
			`(iand (iand ,(pth 'anl 'anl 'anl) (Lsyl obl_ltBits (iand ,(pth 'anl 'anl 'anr) anrr)))
				(!! opsUseNat p anlr (!! xPut q ,V (iand (mpbird (Lsyl obl_natC ,there) ,(under 'anl 'anr))
					(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 ,there)) ,(under 'anr 'anl)))))))
		(theorem F cgr_shrI ((D X Z E class) (bound r p set)) #"(pNat Z /\ (pNat E /\ paLT E D)) /\ (pAdd (pMul D Z) E = X /\ paLT Z u10000000000000000) -> cgr_shr D X Z"
			`(iand (Lsyl obl_ltBits (iand anll anrr))
				(!! opsUseNat p ,(pth 'anl 'anr 'anl) (!! xPut r ,V (iand
					(iand (mpbird (Lsyl obl_natC ,there) ,(under 'anl 'anr 'anl)) (mpbird ,(congr 'congr_paLT there same) ,(under 'anl 'anr 'anr)))
					(mEqTrd (Lsyl Taddeq2 ,there) ,(under 'anr 'anl)))))))
		(def F cgr_counts ((H V R E W B S Q C class)) wff
			#"(cgr_shl u2 H V /\ (cgr_shr u200000000 V R /\ cgr_shl u8 R E)) /\ ((cgr_shl u100000000 H W /\ cgr_shr u100000000 W B) /\ (cgr_sum B (Tb1 (Tb1 u1)) S /\ (cgr_shr u8 S Q /\ cgr_shl u8 Q C)))")
		(define F (congr-lemmas F '((cgr_shl 3 #t) (cgr_shr 3 #t) (cgr_sum 3 #t) (cgr_counts 9 #t))))
		(define (given p) (str #"(pNat r /\ pNat b) -> (paLT r u80000000 /\ paLT b u100000000) /\ h = pAdd (pAdd u8000000000000000 (pMul u100000000 r)) b -> " p))
		(theorem F cgr_head1 ((r b h set)) (given #"pAdd (pMul u10000000000000000 u1) (pAdd (pMul u200000000 r) (pMul u2 b)) = pMul u2 h") (proof (by lia :cert ((0 -2)))))
		(theorem F cgr_head2 ((r b h set)) (given #"paLT (pAdd (pMul u200000000 r) (pMul u2 b)) u10000000000000000") (proof (by lia :cert ((1 8589934592) (2 2)))))
		(theorem F cgr_head3 ((r b h set)) (given #"paLT (pMul u2 b) u200000000") (proof (by lia :cert ((2 2)))))
		(theorem F cgr_head4 ((r b h set)) (given #"paLT r u10000000000000000") (proof (by lia :cert ((1 1)))))
		(theorem F cgr_head5 ((r b h set)) (given #"paLT (pMul u8 r) u10000000000000000") (proof (by lia :cert ((1 8)))))
		(theorem F cgr_head6 ((r b h set)) (given #"pAdd (pMul u10000000000000000 (pAdd u80000000 r)) (pMul u100000000 b) = pMul u100000000 h") (proof (by lia :cert ((0 -4294967296)))))
		(theorem F cgr_head7 ((r b h set)) (given #"paLT (pMul u100000000 b) u10000000000000000") (proof (by lia :cert ((2 4294967296)))))
		(theorem F cgr_head8 ((r b h set)) (given #"paLT b u10000000000000000") (proof (by lia :cert ((2 1)))))
		(theorem F cgr_head9 ((r b h set)) (given #"paLT (pAdd b (Tb1 (Tb1 u1))) u10000000000000000") (proof (by lia :cert ((2 1)))))
		(theorem F cgr_zeroSlots ((r set)) #"pNat r -> pAdd (pMul u10000000000000000 mz) (pMul u8 r) = pMul u8 r" (proof (by lia)))
		(theorem F cgr_noRest ((b set)) #"pNat b -> pAdd (pMul u100000000 b) mz = pMul u100000000 b" (proof (by lia)))
		(theorem F cgr_zeroOctets ((c k set)) #"(pNat c /\ pNat k) -> c = pMul u8 k -> pAdd (pMul u10000000000000000 mz) c = pMul u8 k" (proof (by lia :cert ((0 1)))))
		# the remainder D of B + 7
		(define (rounds p) (str #"((pNat b /\ pNat k) /\ pNat d) -> paLT b u100000000 -> pAdd (pMul u8 k) d = pAdd b (Tb1 (Tb1 u1)) -> " p))
		(theorem F cgr_roundLt ((b k d set)) (rounds #"paLT k u10000000000000000") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgr_roundLt8 ((b k d set)) (rounds #"paLT (pMul u8 k) u10000000000000000") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgr_restLt ((b k d set)) #"((pNat b /\ pNat k) /\ pNat d) -> ~ paLT (pMul u8 k) b -> pAdd (pMul u8 k) d = pAdd b (Tb1 (Tb1 u1)) -> paLT d u8" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgr_roundLe ((b k set)) #"(pNat b /\ pNat k) -> paLT (pMul u8 k) (pAdd b u8) -> ~ paLT (pAdd b (Tb1 (Tb1 u1))) (pMul u8 k)" (proof (by lia :cert ((0 1)))))

		(define at-is (str #"(((pNat r /\ pNat b) /\ (pNat k /\ pNat d)) /\ (cgc_head r b h /\ c = pMul u8 k)) /\ (~ paLT (pMul u8 k) b /\ pAdd (pMul u8 k) d = pAdd b (Tb1 (Tb1 u1)))"))
		(define nats (pth 'anl 'anl 'anl))
		(define nr (fst nats))
		(define nb (snd nats))
		(define nk (pth 'anl 'anl 'anr 'anl))
		(define nd (pth 'anl 'anl 'anr 'anr))
		(define head (pth 'anl 'anr 'anl))
		(define eight-k (pth 'anl 'anr 'anr))
		(define (const n) `(La1i ,(bkM-nat n)))
		(define (times n x) `(sylc pMulNat ,(const n) ,x))
		(define (plus x y) `(sylc pAddNat ,x ,y))
		(define (of-head lemma) (mps lemma nats head))
		(define (of-round lemma) (mps lemma `(iand (iand ,nb ,nk) ,nd) `(Lsyl (Lsyl anr anl) ,head) 'anrr))
		(define (shl x z q eq lt) `(Lsyl (!! cgr_shlI q1 q2) (iand (iand (iand ,x ,z) ,q) (iand ,eq ,lt))))
		(define (shr z e less eq lt) `(Lsyl (!! cgr_shrI q1 q2) (iand (iand ,z (iand ,e ,less)) (iand ,eq ,lt))))
		(define sized
			(let ((v (plus (times (expt 2 33) nr) (times 2 nb))) (w (times (expt 2 32) nb)) (s (plus nb (const 7)))
					(h `(mpbird (Lsyl obl_natC (Lsyl anr ,head)) ,(plus (plus (const (expt 2 63)) (times (expt 2 32) nr)) nb)))
					(c `(mpbird (Lsyl obl_natC ,eight-k) ,(times 8 nk))))
				`(iand
					(iand ,(shl h v (const 1) (of-head 'cgr_head1) (of-head 'cgr_head2))
						(iand ,(shr nr (times 2 nb) (of-head 'cgr_head3) same (of-head 'cgr_head4))
							,(shl nr (times 8 nr) '(La1i pZeroNat) `(Lsyl cgr_zeroSlots ,nr) (of-head 'cgr_head5))))
					(iand (iand ,(shl h w (plus (const (expt 2 31)) nr) (of-head 'cgr_head6) (of-head 'cgr_head7))
							,(shr nb '(La1i pZeroNat) `(La1i ,(bkM-lt 0 (expt 2 32))) `(Lsyl cgr_noRest ,nb) (of-head 'cgr_head8)))
						(iand (iand ,same (Lsyl obl_ltBits (iand ,s ,(of-head 'cgr_head9))))
							(iand ,(shr nk nd (mps 'cgr_restLt `(iand (iand ,nb ,nk) ,nd) 'anrl 'anrr) 'anrr (of-round 'cgr_roundLt))
								,(shl nk c '(La1i pZeroNat) (mps 'cgr_zeroOctets `(iand ,c ,nk) eight-k)
									`(mpbird ,(congr 'congr_paLT eight-k same) ,(of-round 'cgr_roundLt8)))))))))
		(theorem F cgr_countsAre ((r b h c k d set) (bound q1 q2 set)) (str at-is
				#" -> cgr_counts h (pAdd (pMul u200000000 r) (pMul u2 b)) r (pMul u8 r) (pMul u100000000 b) b (pAdd b (Tb1 (Tb1 u1))) k c")
			sized)
		# names for V, E, W and S, and K for Q
		(theorem F cgr_countsAt ((r b h c k d set) (bound v e w s q p1 p2 p3 p4 q1 q2 set)) (str at-is #" -> E. v E. e E. w E. s E. q (cgr_counts h v r e w b s q c /\ e = pMul u8 r)")
			(let ((is (λ (i) `(mEqTrd ,(at 9 (+ i 4)) (Lsyl anr ,(at 9 i)))))
					(sizes (list (plus (times (expt 2 33) nr) (times 2 nb)) (times 8 nr) (times (expt 2 32) nb) (plus nb (const 7)))))
				(fold (λ (p i) `(!! opsUseNat ,(list-ref '(p1 p2 p3 p4) i) (Lsyl ,(list-ref sizes i) ,(up i)) ,p))
					(foldr (λ (x p) `(!! xPut ,x ,V ,p))
						`(iand
							(mpbird ,(congr 'congr_cgr_counts same (is 1) same (is 2) (is 3) same (is 4) 'anr same) (Lsyl (!! cgr_countsAre q1 q2) ,(up 9)))
							,(is 2))
						'(v e w s q))
					'(3 2 1 0))))
		(theorem F cgr_rest ((A B class) (bound d set)) #"(pNat A /\ pNat B) -> ~ paLT A B -> E. d (finiteNat d /\ pAdd B d = A)"
			`(exp (Lmpd ,(mps 'word_compare 'anll 'anlr) (eord (exp anr) (exp (sylc absurd anlr anr))))))
		(theorem F pub cgr_countsOf ((r b h c set) (bound v e w s q set))
			#"(pNat r /\ pNat b) /\ (cgc_head r b h /\ cgc_round b c) -> E. v E. e E. w E. s E. q (cgr_counts h v r e w b s q c /\ e = pMul u8 r)"
			(let* ((nb '(Lsyl anlr anl)) (k 'anr) (nk 'anrl) (rest (pth 'anl 'anr 'anr 'anr)) (nd '(Lsyl indNatCv anrl)))
				(named `(Lmpd ,(pth 'anr 'anr 'anl) (!! opsElim k (exp
					(Lmpd ,(mps '(!! cgr_rest d) `(iand ,(plus nb (const 7)) ,(times 8 nk))
							`(Lmpd (mpbid (Lsyl congr_paLT (iand (Lsyl anr ,k) ,same)) (Lsyl anr ,rest)) ,(mps 'cgr_roundLe `(iand ,nb ,nk))))
						(!! opsElim d (exp (Lsyl (!! cgr_countsAt v e w s q p1 p2 p3 p4 p5 p6) (iand
							(iand (iand ,(pth 'anl 'anl 'anl) (iand (Lsyl ,nk anl) ,nd)) (iand (Lsyl anrl anll) (Lsyl (Lsyl anr ,k) anl)))
							(iand (mpbid (noteqd (Lsyl congr_paLT (iand (Lsyl (Lsyl anr ,k) anl) ,same))) (Lsyl (Lsyl anl ,rest) anl)) anrr))))))))))))
		))
