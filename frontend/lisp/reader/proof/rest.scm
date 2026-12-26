# The text that is left, and the run of the machine over the text before it
(define-library (frontend lisp reader proof rest)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof table) F) frontend/lisp/reader/proof/table:)
		(prefix (only (frontend lisp lower proof octet-list) F) frontend/lisp/lower/proof/octet-list:)
		(prefix (only (frontend lisp push reads) F) frontend/lisp/push/reads:)
		(prefix (only (logic seq ops) F) logic/seq/ops:)
		(prefix (only (logic bytes empty) F) logic/bytes/empty:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rest"))
		(import-unit F frontend/lisp/reader/proof/table:F)
		(import-unit F frontend/lisp/lower/proof/octet-list:F)
		(import-unit F frontend/lisp/push/reads:F)
		(import-unit F logic/seq/ops:F)
		(import-unit F logic/bytes/empty:F)
		(define nil-set (tset '(0 . 0)))
		(define given-set `(xSetP ,nil-set (xSetP (xSetP ,(num-set 23) xSetS) ,(num-set 0))))
		(define (pair p q) `(sylc xPairEq ,p ,q))

		# -- The octets of T from the place P on are S, and the list R is them
		(def F lrn_from ((S T P class) (dummy i b set)) wff #"A. i A. b (pNat i -> (pr i b e. S <-> pr (pAdd P i) b e. T))")
		(def F lrn_rest ((T P R class) (dummy s set)) wff #"E. s (lp_octets R s /\ lrn_from s T P)")
		(theorem F lrnFromC ((S T P I B J C class)) (flat #"I = J /\ B = C ->
			((pNat I -> (pr I B e. S <-> pr (pAdd P I) B e. T)) <-> (pNat J -> (pr J C e. S <-> pr (pAdd P J) C e. T)))") (proof (by congr)))
		(theorem F lrnFromAt ((S T P I class) (b set) (hi #"xSet I")) #"lrn_from S T P -> pNat I -> (pr I b e. S <-> pr (pAdd P I) b e. T)"
			(use-all '(i1 b1) (list (the 'I 'hi) 'b) 'lrnFromC))
		(theorem F lrnRestOfC ((S X R L T P class)) #"S = X /\ R = L -> (lp_octets R S /\ lrn_from S T P <-> lp_octets L X /\ lrn_from X T P)" (proof (by congr)))
		(theorem F lrnRestPut ((T P R class) (s set)) #"lp_octets R s /\ lrn_from s T P -> lrn_rest T P R"
			`(!! xPut s1 xSetS (mpbird (Lsyl lrnRestOfC (iand anr ,refl)) anl)))

		# an octet of the text, as a pair and as a byte
		(theorem F lrnBytePair ((T class) (p c set)) #"bytes_at T p c <-> pr p c e. T"
			`(ibii
				(Lsyl (bi2i (!! df_clel t1)) (!! eximi t1 (iand (Lsyl (bi1i xOp) anl) anr)))
				(Lsyl (!! eximi t1 (iand (Lsyl (bi2i xOp) anl) anr)) (bi1i (!! df_clel t1)))))
		(theorem F lrnPlaceC ((T P Q C class)) #"P = Q -> (pr P C e. T <-> pr Q C e. T)" (proof (by congr)))
		(theorem F lrnBytesC ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)" (proof (by congr)))
		(theorem F lrnPlaceZero ((P class)) #"pNat P -> pAdd P mz = P" (proof (by lia)))
		(theorem F lrnPlaceStart ((I class)) #"pNat I -> I = pAdd mz I" (proof (by lia)))
		(theorem F lrnPlaceNext ((P I class)) #"pNat P /\ pNat I -> pAdd P (ms I) = pAdd (ms P) I" (proof (by lia)))
		(theorem F lrnConsOf ((l s set)) #"lp_octets l s -> seq_of s (x_len s) seq_octets" '(Lsyl (bi1i seq_bytes) lz_listedSeq))
		(define conses #"(lp_octets l s /\ r = seq_cons b s)")
		(theorem F lrnFirstIs ((T P class) (s b set)) #"lrn_from s T P /\ pNat P -> (pr mz b e. s <-> pr P b e. T)"
			`(bitrd (mpd (La1i ,(nat 0)) (Lsyl (lrnFromAt ,(num-set 0)) anl)) (Lsyl lrnPlaceC (Lsyl lrnPlaceZero anr))))
		(theorem F lrnHeadIs ((l s r b c set)) (str conses #" -> (pr mz c e. r <-> c = b)")
			`(!! opsUse i1 (La1i ,(num-set 0)) (bitr3d (Lsyl lrnPlaceC anr) (bitr3d (La1i lrnBytePair)
				(bitrd (Lsyl lrnBytesC ,(snd 'anl)) (mpd anr (Lsyl seq_consHead (Lsyl lrnConsOf ,(fst 'anl)))))))))
		(theorem F lrnTailIs ((l s r i b c set)) (str conses #" /\ pNat i -> (pr (ms i) c e. r <-> pr i c e. s)")
			`(!! opsUse j1 (La1i lrnSuccSet) (bitr3d (Lsyl lrnPlaceC anr) (bitr3d (La1i lrnBytePair)
				(bitrd (Lsyl lrnBytesC ,(snd (fst 'anl))) (bitrd
					(mpd anr (mpd (Lsyl (!! lhoFin n1) ,(snd 'anl)) (Lsyl seq_consTail (Lsyl lrnConsOf ,(fst (fst 'anl))))))
					(La1i lrnBytePair)))))))
		(theorem F lrnFromNext ((T P class) (l s r b set) (bound i c set)) (str conses #" /\ (lrn_from r T P /\ pNat P) -> lrn_from s T (ms P)")
			(let ((from (snd (fst 'Lid))))
				`(!! iald i (!! iald c (exp (bitr3d
					(Lsyl lrnTailIs (iand ,(fst 'anl) anr))
					(bitrd (mpd (Lsyl pSuccNat anr) (Lsyl (lrnFromAt lrnSuccSet) ,(fst (snd 'anl))))
						(Lsyl lrnPlaceC (Lsyl lrnPlaceNext (iand ,(snd (snd 'anl)) anr))))))))))
		(theorem F lrnFromStart ((T class) (bound i b set)) #"lrn_from T T mz"
			`(ax_mp tru (!! iald i (!! iald b (exp (Lsyl lrnPlaceC (Lsyl lrnPlaceStart anr)))))))
		(theorem F lrnRestOfAll ((T N class) (l set)) #"bytes_seq T N /\ (lp_octets l T /\ lrn_from T T mz) -> lrn_rest T mz l"
			`(!! opsUse s1 (Lsyl lhoSet anl) (Lsyl (!! iex s1) (mpbird (Lsyl lrnRestOfC (iand anr ,refl)) ,(snd (up 1))))))
		(theorem F lrnNextOfC ((T P R L K class) (c set)) #"L = K -> (R = lp_c c L /\ lrn_rest T P L <-> R = lp_c c K /\ lrn_rest T P K)" (proof (by congr)))
		# what is known of the rest R, with the octets S
		(define nat-p (λ (n) (fst (fst (up n)))))
		(define octets (λ (n) (fst (at n 1))))
		(define first-is (λ (n) `(Lsyl lrnFirstIs (iand ,(snd (at n 1)) ,(nat-p n)))))
		(theorem F pub lrn_restNext ((T P class) (r c set) (bound l set)) #"(pNat P /\ lrn_rest T P r) /\ pr P c e. T -> E. l (r = lp_c c l /\ lrn_rest T (ms P) l)"
			(let ((first (λ (n) `(mpbird ,(first-is n) ,(snd (up n))))))
				(open (snd 'anl) (list '(s)
					(open `(Lsyl (!! lz_octetsCase b q z) ,(fst 'anr))
						(list '() `(!! opsUse i1 (La1i ,(num-set 0)) (sylc absurd (La1i bytes_emptyAt)
							(mpbid (Lsyl lrnBytesC ,(down (snd 'anr))) (Lsyl (bi2i lrnBytePair) (mpbird (Lsyl lrnPlaceC anr) ,(first 3)))))))
						(list '(b q z)
							(let* ((of (fst (fst 'anr))) (tail `(iand ,of ,(snd (snd 'anr)))) (c-b `(mpbid (Lsyl lrnHeadIs ,tail) ,(first 2))))
								`(!! xPut l xSetS (mpbird (Lsyl lrnNextOfC anr) (iand
									,(tr (down (fst (snd 'anr))) (pair refl (pair (pair refl (sym (down c-b))) refl)))
									(Lsyl lrnRestPut (iand ,(down of) (Lsyl (!! lrnFromNext i2 c2) (iand ,(down tail) (iand ,(snd (at 3 1)) ,(nat-p 3))))))))))))))))
		(theorem F lrnAtPlaceC ((T P B C class)) #"B = C -> (pr P B e. T <-> pr P C e. T)" (proof (by congr)))
		(theorem F lrnSomeAt ((T P class) (b set) (bound c set)) #"pr P b e. T -> E. c pr P c e. T" '(!! xPut c xSetS (mpbird (Lsyl lrnAtPlaceC anr) anl)))
		(theorem F pub lrn_restEnd ((T P class) (r set) (bound c set)) #"(pNat P /\ lrn_rest T P r) /\ ~ E. c pr P c e. T -> r = lm_nil"
			(open (snd 'anl) (list '(s)
				(open `(Lsyl (!! lz_octetsCase b q z) ,(fst 'anr))
					(list '() (fst 'anr))
					(list '(b q z)
						`(sylc absurd ,(snd (up 2)) (Lsyl (!! lrnSomeAt c) (mpbid ,(first-is 2)
							(mpbird (Lsyl lrnHeadIs (iand ,(fst (fst 'anr)) ,(snd (snd 'anr)))) ,refl)))))))))

		# -- The machine comes from the begin of the text to X with K open, before the place P
		(def F lrn_back ((L R X K class) (dummy y set)) wff #"A. y (lrn_reaches (lr_at3 R X K) y -> lrn_reaches (lr_at3 L lr_none (pr (lr_open u1 lm_nil) mz)) y)")
		(def F lrn_sofar ((T P X K class) (dummy l r set)) wff #"E. l E. r ((lp_octets l T /\ lrn_rest T P r) /\ lrn_back l r X K)")
		(theorem F lrnSoAt ((L R X K class) (bound y set)) #"lrn_back L R X K -> lrn_reaches (lr_at3 R X K) y -> lrn_reaches (lr_at3 L lr_none (pr (lr_open u1 lm_nil) mz)) y" '(!! eal y))
		(theorem F lrnSoAll ((G wff) (L R X K class) (bound y set)
				(h #"G -> lrn_reaches (lr_at3 R X K) y -> lrn_reaches (lr_at3 L lr_none (pr (lr_open u1 lm_nil) mz)) y")) #"G -> lrn_back L R X K" '(!! iald y h))
		(theorem F lrnReachC ((R Q M K class) (y set)) #"R = Q -> (lrn_reaches (lr_at3 R M K) y <-> lrn_reaches (lr_at3 Q M K) y)" (proof (by congr)))
		(define (so-back from before) `(!! lrnSoAll y1 (exp (Lmpd ,from (Lsyl (!! lrnSoAt y1) ,(down before))))))
		(define is `(Lsyl lrnReachC ,(down (snd 'anl))))
		(theorem F lrnSoGo ((L X K Z J class) (r set)) #"lrn_back L r X K /\ lrn_go X K Z J -> lrn_back L r Z J"
			(so-back `(Lmpd anr (Lsyl lhtRunAt (Lsyl (!! lrnGoAt y1) ,(snd 'anl)))) 'anl))
		(theorem F lrnSoHeld ((L X K Z J class) (r c q set)) #"(lrn_back L r X K /\ r = lp_c c q) /\ lrn_goHeld c X K Z J -> lrn_back L r Z J"
			(so-back `(mpbird ,is (Lmpd (mpbid ,is anr) (Lsyl lhtHeldAt (Lsyl (!! lrnGoHeldAt y1) ,(snd 'anl))))) (fst 'anl)))
		(theorem F lrnSoPath ((L X K Z J class) (r c q set)) #"(lrn_back L r X K /\ r = lp_c c q) /\ lrn_goPath c X K Z J -> lrn_back L q Z J"
			(so-back `(mpbird ,is (Lmpd anr (Lsyl lhtPathAt (Lsyl (!! lrnGoPathAt y1) ,(snd 'anl))))) (fst 'anl)))
		(theorem F lrnSofarC ((T P X K L R M Q class)) #"L = M /\ R = Q -> ((lp_octets L T /\ lrn_rest T P R) /\ lrn_back L R X K <-> (lp_octets M T /\ lrn_rest T P Q) /\ lrn_back M Q X K)" (proof (by congr)))
		(theorem F lrnSofarPut ((T P X K class) (l r set)) #"(lp_octets l T /\ lrn_rest T P r) /\ lrn_back l r X K -> lrn_sofar T P X K"
			`(!! xPut l1 xSetS (!! xPut r1 xSetS (mpbird (Lsyl lrnSofarC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))

		# octets have a list
		(theorem F lrnSomeListC ((S T class) (bound l set)) #"S = T -> (E. l lp_octets l S <-> E. l lp_octets l T)" (proof (by congr)))
		(theorem F lrnListOf ((C S class) (bound l set) (hc #"xSet C")) #"lp_octets C S -> E. l lp_octets l S"
			`(!! xPut l hc (mpbird (Lsyl lhoOctetsC (iand anr ,refl)) anl)))
		(theorem F lrnListAgain ((S class) (bound l q set)) #"E. l lp_octets l S -> E. q lp_octets q S" '(!! eex l (!! lrnListOf q xSetS)))
		(theorem F lrnSomeList ((S N class) (bound l set)) #"seq_of S N seq_octets -> E. l lp_octets l S"
			`(!! seq_induction s1 t1 x1 n1 (!! lrnSomeListC l) (!! lrnSomeListC l) (!! lrnSomeListC l) (!! lrnSomeListC l)
				(ax_mp lz_octetsNil (!! lrnListOf l ,nil-set))
				(exp (exp ,(open '(Lsyl (!! lrnListAgain l q) anr) (list '(q)
					`(Lsyl (!! lrnListOf l ,(tset '(2 (8 . x1) . q)))(Lsyl lz_octetsCons (iand (Lsyl (bi1i seq_octetsAt) ,(snd (fst (up 1)))) anr)))))))))
		(theorem F pub lrn_sofarStart ((I class)) #"x_seq I -> lrn_sofar (io_cat I (bytes_one sxt_lf)) mz lr_none (pr (lr_open u1 lm_nil) mz)"
			(let ((seq `(sylc bytes_catSeq Lid (La1i (ax_mp ,(lt 10 256) (ax_mp ,(nat 10) bytes_oneSeqC))))))
				(open `(Lsyl (!! lrnSomeList l) (Lsyl (bi1i seq_bytes) ,seq)) (list '(l)
					`(Lsyl lrnSofarPut (iand (iand anr (Lsyl lrnRestOfAll (iand ,(down seq) (iand anr (La1i (!! lrnFromStart i1 b1)))))) (!! lrnSoAll y1 (La1i Lid))))))))
		(define (on-with next)
			(open (snd (fst 'anl)) (list '(l r)
				(open `(Lsyl (!! lrn_restNext q) (iand (iand ,(fst (fst (fst (up 1)))) ,(snd (fst 'anr))) ,(snd (fst (up 1))))) (list '(q)
					(next `(iand (iand ,(down (snd 'anr)) ,(fst 'anr)) ,(snd (up 2)))))))))
		(define at-octet #"((pNat P /\ lrn_sofar T P X K) /\ pr P c e. T) /\ ")
		(theorem F pub lrn_sofarHeld ((T P X K Z J class) (c set)) (str at-octet "lrn_goHeld c X K Z J -> lrn_sofar T P Z J")
			(on-with (λ (back) `(Lsyl lrnSofarPut (iand ,(down (fst 'anr)) (Lsyl lrnSoHeld ,back))))))
		(theorem F pub lrn_sofarPath ((T P X K Z J class) (c set)) (str at-octet "lrn_goPath c X K Z J -> lrn_sofar T (ms P) Z J")
			(on-with (λ (back) `(Lsyl lrnSofarPut (iand (iand ,(down (fst (fst 'anr))) ,(snd 'anr)) (Lsyl lrnSoPath ,back))))))
		(theorem F pub lrn_sofarGo ((T P X K Z J class)) #"lrn_sofar T P X K /\ lrn_go X K Z J -> lrn_sofar T P Z J"
			(open 'anl (list '(l r) `(Lsyl lrnSofarPut (iand ,(fst 'anr) (Lsyl lrnSoGo (iand ,(snd 'anr) ,(snd (up 1)))))))))

		# -- The whole text
		(theorem F lrnReachHere ((S class) (y set) (hs #"xSet S")) #"S = y -> lrn_reaches S y" '(lhrHere hs))
		(theorem F lrnGoEndAt ((M K N J class) (bound y set)) #"lrn_goEnd M K N J -> lrn_reaches (lr_at3 lm_nil N J) y -> lrn_reaches (lr_at3 lm_nil M K) y" '(!! eal y))
		(theorem F lrnReads ((I D class) (bound l y s1 n1 set))
			(flat #"((x_seq I /\ lp_octets l (io_cat I (bytes_one sxt_lf))) /\ y = lr_at3 lm_nil (lr_give D) mz) /\
				lrn_reaches (lr_at3 l lr_none (pr (lr_open u1 lm_nil) mz)) y -> lr_reads I D")
			(open 'anr (list '(s1) (open (snd 'anr) (list '(n1)
				`(iand ,(fst (fst (fst (up 2)))) ,(ex '(l) `(iand ,(snd (fst (fst (up 2)))) ,(ex '(s1 y n1) `(iand (iand ,(fst (at 2 1)) ,(snd (fst (up 2)))) anr))))))))))
		(theorem F pub lrn_sofarEnds ((I P K class) (d set) (bound c set))
			(flat #"((x_seq I /\ (pNat P /\ ~ E. c pr P c e. io_cat I (bytes_one sxt_lf))) /\ lrn_sofar (io_cat I (bytes_one sxt_lf)) P lr_none K) /\
				lrn_goEnd lr_none K (lr_give d) mz -> lr_reads I d")
			(open (snd 'anl) (list '(l r)
				(let* ((before (up 2)) (text (snd (fst (fst before)))) (so (at 2 1)))
					`(!! opsUse y1 (La1i ,given-set) (Lsyl (!! lrnReads l y1 s1 n1) (iand
						(iand (iand ,(fst (fst (fst before))) ,(fst (fst so))) anr)
						(Lmpd
							(mpbird (Lsyl lrnReachC (Lsyl (!! lrn_restEnd c) (iand (iand ,(fst text) ,(snd (fst so))) ,(snd text))))
								(Lmpd (Lsyl (lrnReachHere ,given-set) (opsSym anr)) (Lsyl (!! lrnGoEndAt y1) ,(snd before))))
							(Lsyl (!! lrnSoAt y1) ,(snd so))))))))))
))
