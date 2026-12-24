# The end of a collection: the blocks behind the loops, up to the target
(define-library (backend collector proof ending)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) mps elim)
		(only (backend collector proof kept) sym)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof spaceless) F) backend/collector/proof/spaceless:)
		(prefix (only (backend collector proof spacious) F) backend/collector/proof/spacious:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ending"))
		(import-unit F backend/collector/proof/spaceless:F)
		(import-unit F backend/collector/proof/spacious:F)
		(define str string-append)
		(define g (λ (d . path) (apply pth (cons (up d) path))))
		(define size "(natv (sx_arg2 V))")
		(define room (str "L (natv (sx_arg1 V)) " size " A I "))
		# what is known, how the run goes on without and with room, and the run
		(define (given B O T X J K W1 O1 K1 W3 Y2 O2 K2 G) (str
			#"((cgm_roomed V /\ (cgr_has P0 L0 N0 (natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z))))) (cg_end (sx_arg2 V) (sx_arg3 V) (sx_arg4 V) N0) /\ "
			#"cgr_has P0 L0 N0 (natv (nat_add N0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) cg_make)) /\ "
			"(((cgm_ready W " room B " " O " P Q " T " " X #" R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 " B " u8 " T #" U))) /\ "
			"((cgd_asked W " B " " X " " J " " K " " W1 " " O1 " " K1 " " W3 " " Y2 " " O2 " " K2 #" /\ (((pNat " J #" /\ pNat " K #") /\ ~ (" J #" = mz /\ " K #" = mz)) /\ E. h cgc_head " J " " K #" h)) /\ "
			"(cgm_collected M W2 " room B " " O " P " T " " X " R Z u " G #" /\ paLT mz R))"))
		(define (onward B O T X J K W1 O1 K1 W3 Y2 O2 K2 G) (str
			"A. n A. q (cgd_free M U " room O " P " T " " X " R Z n " G " q -> "
			"cgr_leads P0 L0 R0 " W3 " n (sxd_from1 (cgr_w " G " (cgr_w q (cgr_w (pAdd " Y2 " " X ") (cgr_w (pAdd " O2 " " X ") (cgr_w " K2 " mz)))))) b) -> "
			"A. n A. o A. e A. q (cgd_made M U " room O " P " T " " X " R Z " J " " K " n " G " o e q -> "
			"cgr_leads P0 L0 R0 " W1 " n (sxd_from1 (cgr_w e (cgr_w q (cgr_w " X " (cgr_w (pAdd " O1 " " X ") (cgr_w " K1 " mz)))))) b) -> "
			"cgr_ok P0 L0 R0 (natv (nat_add N0 (sx_B1 (sx_B0 (sx_B1 sx_Z))))) u (sxd_from1 (cgr_w " B " (cgr_w " G " mz))) b"))
		(define names '("B" "O" "T" "X" "J" "K" "W1" "O1" "K1" "W3" "Y2" "O2" "K2" "g"))
		(define (goal ns) (str (apply given ns) " -> " (apply onward ns)))

		# --Both cases, with the place of the object and the last word of the half
		(theorem F cgje_placed ((P0 L0 R0 N0 V M W W2 U L A I P Q R Z class) (b u B O T X J K W1 O1 K1 W3 Y2 O2 K2 g r l i d set) (bound k h n o e q set))
			(str "(" (apply given names) #" /\ ((cgc_tile r J K g l /\ pAdd g l = i) /\ (pNat d /\ pAdd d u8 = pAdd T " size "))) -> " (apply onward names))
			(let ((known `(iand ,(g 3 'anl) (iand ,(g 3 'anr 'anl) (iand ,(g 3 'anr 'anr) anr)))))
				`(exp (exp (casesd
					(exp ,(mps '(!! cgd_spaceless k h n q) known (g 2 'anr)))
					(exp ,(mps '(!! cgd_spacious k h n o e q) known (g 1 'anr))))))))

		# --The numbers, from the state
		(theorem F cgje_words ((M W L C S A I B O P T X R Z U G class)) "cgm_collected M W L C S A I B O P T X R Z U G -> cgm_words T G"
			(named `(!! eex w (!! eex f (!! eex i (!! eex a ,(pth 'anr 'anl 'anl 'anl)))))))
		(theorem F cgje_end_ ((T S class)) #"pNat T /\ (pNat S /\ ~ paLT S u8) -> ~ paLT (pAdd T S) u8" (proof (by lia :cert ((0 1)))))
		(theorem F cgje_last_ ((D Y class)) #"(pNat D /\ pNat Y) /\ pAdd u8 D = Y -> pAdd D u8 = Y" (proof (by lia :cert ((0 1)))))
		(theorem F cgje_region_ ((G R C V N class))
			#"(((pNat G /\ pNat R) /\ pNat C) /\ (pNat V /\ pNat N)) /\ (V = pAdd (pAdd G (pMul u8 R)) u8 /\ N = pAdd (pAdd (pMul u8 R) u8) C) -> pAdd G N = pAdd V C"
			(proof (by lia :cert ((0 -1) (1 1)))))
		# what is a natural in `given`
		(define ready (λ path (apply pth (cons `(Lsyl (!! cgu_readyE n9) ,(pth 'anl 'anr 'anl 'anl 'anl)) path))))
		(define halves (λ path (apply pth (cons `(Lsyl (!! cgu_halvesOf j9) ,(ready 'anl 'anl 'anl)) path))))
		(define o-t `(Lsyl cgu_halfNats (iand ,(halves 'anl 'anl 'anl) ,(halves 'anl 'anr))))
		(define counts (λ path (apply pth (append '(anr anl anr anl anl) path))))
		(define (asked . path) `(Lsyl anl (Lsyl anr (Lsyl cgs_wordBits ,(apply pth (append '(anr anl anl anl) path))))))
		(define g-nat `(Lsyl anl (Lsyl (!! cgu_wordsPast j9) (iand ,(snd o-t) (Lsyl cgje_words ,(pth 'anr 'anr 'anl))))))
		(define nats (list (halves 'anl 'anl 'anl 'anl) (fst o-t) (snd o-t) (ready 'anr 'anr 'anr 'anl 'anl 'anl) (counts 'anl) (counts 'anr)
			(asked 'anl 'anr 'anl) (asked 'anl 'anr 'anr 'anl) (asked 'anl 'anr 'anr 'anr) (asked 'anr 'anl 'anl) (asked 'anr 'anl 'anr) (asked 'anr 'anr 'anl) (asked 'anr 'anr 'anr) g-nat))

		(theorem F cgje_sets ((P0 L0 R0 N0 V M W W2 U L A I P Q R Z class) (b u B O T X J K W1 O1 K1 W3 Y2 O2 K2 g set) (bound k h n o e q set)) (goal names)
			# 1 the round octets, 2 the address, 3 what it takes, 4 its end, 5 the last word of the half
			(let* ((of (λ (d p) `(Lsyl ,p ,(up d)))) (nj (λ (d) (of d (counts 'anl)))) (ng (λ (d) (of d g-nat))) (nt (λ (d) (of d (snd o-t)))) (nc (λ (d) `(Lsyl cgi_roundNat ,(at d 1))))
					(n (λ (d i) `(Lsyl indNatCv ,(fst (at d i))))) (is (λ (d i) (snd (at d i)))) (plus (λ (p q) `(sylc pAddNat ,p ,q))) (slots (λ (d) `(sylc pMulNat ,eight ,(nj d))))
					(s-is (λ (d) `(Lsyl anl (Lsyl cgp_roomS ,(g d 'anl 'anl 'anl))))) (end (λ (d) (plus (nt d) (fst (s-is d))))))
				(named `(Lmpd (Lsyl (!! cgi_roundSome c1) ,(counts 'anr)) ,(elim '(c1)
					`(!! opsUseNat r1 ,(plus (plus (ng 1) (slots 1)) eight) (!! opsUseNat l1 ,(plus (plus (slots 2) eight) (nc 2)) (!! opsUseNat i1 ,(plus (ng 3) (n 3 3))
						(Lmpd ,(mps '(!! cgc_left d1) `(iand ,eight ,(end 4)) `(Lsyl cgje_end_ (iand ,(nt 4) ,(s-is 4)))) ,(elim '(d1)
							`(Lsyl (!! cgje_placed k h n o e q) (iand ,(up 5) (iand
								(iand (Lsyl (!! cgi_tileI c1) (iand ,(at 5 1) (iand
										(iand (iand ,(n 5 2) ,(nj 5)) (iand ,(nc 5) (iand ,(ng 5) ,(n 5 3))))
										(iand ,(sym (is 5 2)) (Lsyl cgje_region_ (iand (iand (iand (iand ,(ng 5) ,(nj 5)) ,(nc 5)) (iand ,(n 5 2) ,(n 5 3))) (iand ,(is 5 2) ,(is 5 3))))))))
									,(sym (is 5 4)))
								(iand ,(n 5 5) (Lsyl cgje_last_ (iand (iand ,(n 5 5) ,(end 5)) ,(is 5 5)))))))))))))))))

		# --For all classes that are sets
		(define sets '(b1 o3 t1 x1 j1 k3 w1 o1 k1 w3 y2 o2 k2 g1))
		(define set-names (map symbol->string sets))
		(theorem F cgje_toClass ((P0 L0 R0 N0 V M W W2 U L A I P Q R Z B O T X J K W1 O1 K1 W3 Y2 O2 K2 g class) (b u b1 o3 t1 x1 j1 k3 w1 o1 k1 w3 y2 o2 k2 g1 set) (bound k h n o e q set))
			(str (foldr (λ (eq s) (if s (str eq #" /\ (" s ")") eq)) #f (zip (λ (a c) (str a " = " c)) set-names names)) " -> ((" (goal set-names) ") <-> (" (goal names) "))")
			(proof (by congr)))
		(theorem F pub cgd_ends ((P0 L0 R0 N0 V M W W2 U L A I B O P Q T X R Z J K W1 O1 K1 W3 Y2 O2 K2 g class) (b u set) (bound k h n o e q set) (hW #"xSet W") (hI #"xSet I")) (goal names)
			(let ((all (length sets)))
				(named (let loop ((xs sets) (ps nats) (d 0))
					(if (null? xs)
						`(Lmpd ,(up all) (mpbid (Lsyl (!! cgje_toClass k h n o e q) ,(foldr (λ (i p) (if p `(iand ,(snd (at all i)) ,p) (snd (at all i)))) #f (iota 1 1 (+ all 1))))
							(La1i (!! cgje_sets k h n o e q))))
						`(!! opsUseNat ,(car xs) (Lsyl ,(car ps) ,(up d)) ,(loop (cdr xs) (cdr ps) (+ d 1))))))))
	))
