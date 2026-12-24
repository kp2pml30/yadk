(define-library (example link acc)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof tac) im-ex map-ex renamed with-sets up at fst snd pth ex same pS num ne named note uses split wits put-as cong2 to tr2 all-of)
		(frontend sx baseline proof exec)
		(only (model yair link tac) el el-ex el-and el-or leaf)
		(only (model yair link rel) or-in)
		(only (model yair link step) V vars inj iands state-eq)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:)
		(prefix (only (model yair link cause) F) model/yair/link/cause:)
		(prefix (only (model yair link frame) F) model/yair/link/frame:)
		(prefix (only (example link ends) F) example/link/ends:))
	(export F ac-sets)
	(begin
		(define F (unit "example/link/acc"))
		(import-unit F example/link/ends:F)
		(import-unit F model/yair/link/cause:F)
		(import-unit F model/yair/link/frame:F)
		(import-unit F backend/object/proof/zeros:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(def F ac_tObj () class #"sxd_from1 (sxd_cons yo_any (sxd_cons yo_any mz))")
		(def F ac_tNone () class #"sxd_from1 (sxd_cons yo_any mz)")
		(def F ac_tVal () class #"sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons yo_any mz)))")
		(def F ac_tNew () class #"sxd_from1 (sxd_cons (yb_code ac_tObj) (sxd_cons (yb_code ac_tNone) (sxd_cons yo_any mz)))")
		(def F ac_tMade () class #"sxd_from1 (sxd_cons yo_any (sxd_cons (yb_code ac_tObj) (sxd_cons yo_any mz)))")
		(def F ac_tFull () class #"sxd_from1 (sxd_cons (yb_code ac_tNone) (sxd_cons yo_any mz))")
		(def F ac_tAdd () class #"sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_code ac_tObj) (sxd_cons yo_any mz))))")
		(def F ac_tGet () class #"sxd_from1 (sxd_cons yo_any (sxd_cons (yb_code ac_tVal) (sxd_cons yo_any mz)))")
		(def F ac_new () class #"yb_let u4 (yb_const u40 mz) (yb_let (Tb1 u2) (yb_const u40 u8) (yo_new u4 (Tb1 u2) (Tb0 (Tb1 u1)) (sxd_from1 (sxd_from1 (sxd_cons u1 (sxd_cons (Tb1 u1) mz)))) (Tb1 (Tb1 u1)) (sxd_from1 (sxd_cons u2 (sxd_cons (Tb1 u1) mz)))))")
		(def F ac_made () class #"yb_jumpInd u2 (sxd_from1 (sxd_cons u1 (sxd_cons (Tb1 u1) mz)))")
		(def F ac_full () class #"yb_jumpInd u1 (sxd_from1 (sxd_cons u2 mz))")
		(def F ac_add () class #"yb_let (Tb1 u2) (yb_const u40 mz) (yb_let (Tb0 (Tb1 u1)) (yo_readOctets u8 u1 (Tb1 u2)) (yb_let (Tb1 (Tb1 u1)) (yb_add (Tb0 (Tb1 u1)) u2) (yb_do (yo_writeOctets u8 u1 (Tb1 u2) (Tb1 (Tb1 u1))) (yb_jumpInd (Tb1 u1) (sxd_from1 (sxd_cons u1 (sxd_cons u4 mz)))))))")
		(def F ac_get () class #"yb_let u4 (yb_const u40 mz) (yb_let (Tb1 u2) (yo_readOctets u8 u1 u4) (yb_jumpInd u2 (sxd_from1 (sxd_cons u1 (sxd_cons (Tb1 u2) (sxd_cons (Tb1 u1) mz))))))")
		(def F ac_prog () class #"yb_set (yb_set (yb_set (yb_set (yb_set mz (Tb1 u2) (pr ac_tNew ac_new)) (Tb0 (Tb1 u1)) (pr ac_tMade ac_made)) (Tb1 (Tb1 u1)) (pr ac_tFull ac_full)) u8 (pr ac_tAdd ac_add)) (Tb1 u4) (pr ac_tGet ac_get)")
		(def F ac_cNew () class #"pr u10 (pr mz mz)")
		(def F ac_cAdd ((T class)) class #"pr u10 (pr u1 T)")
		(def F ac_cGet ((T class)) class #"pr u10 (pr u2 T)")
		(def F ac_ev ((A B class)) class #"pr u10 (pr A B)")
		(def F ac_vObj ((T X class)) class #"sxd_from1 (sxd_cons (pr yo_any T) (sxd_cons (pr yo_any X) mz))")
		(def F ac_vNone ((X class)) class #"sxd_from1 (sxd_cons (pr yo_any X) mz)")
		(def F ac_vVal ((T Z X class)) class #"sxd_from1 (sxd_cons (pr yo_any T) (sxd_cons (pr (yb_bv u40) Z) (sxd_cons (pr yo_any X) mz)))")
		(def F ac_N ((dummy w t set)) class #"{w | E. t ((w = pr (Tb1 u2) (pr ac_tNew ac_cNew) \/ w = pr u8 (pr ac_tAdd (ac_cAdd t))) \/ w = pr (Tb1 u4) (pr ac_tGet (ac_cGet t)))}")
		(def F ac_newQ ((dummy w h m g set)) class #"{w | E. h E. m E. g w = pr ac_cNew (pr (yl_at h m g) (ac_ev mz mz))}")
		(def F ac_addQ ((J class) (dummy w h m g t a n set)) class #"{w | E. h E. m E. g E. t E. a E. n ( w = pr (ac_cAdd t) (pr (yl_at h m g) (ac_ev u1 n)) /\ (pr t (pr a h) e. J /\ (yb_at g u1 yo_any t /\ (yb_at g u2 (yb_bv u40) n /\ yb_bits u40 n))))}")
		(def F ac_getQ ((J class) (dummy w h m g t a set)) class #"{w | E. h E. m E. g E. t E. a ( w = pr (ac_cGet t) (pr (yl_at h m g) (ac_ev u2 mz)) /\ (pr t (pr a h) e. J /\ yb_at g u1 yo_any t))}")
		(def F ac_Q ((J class)) class #"yl_or ac_newQ (yl_or (ac_addQ J) (ac_getQ J))")
		(def F ac_sum ((J F T N H I class) (dummy a z set)) wff #"E. a E. z ((pr T (pr a H) e. J /\ pr T (pr z I) e. J) /\ (yb_bits u40 z /\ paRem (pAdd a N) (pow2 u40) z)) /\ yl_only F T H I")
		(def F ac_madeR ((J F class) (dummy w h m g i x t set)) class #"{w | E. h E. m E. g E. i E. x E. t (w = pr ac_cNew (pr (yl_at h m g) (pr (ac_ev (Tb1 u1) u1) (pr u1 (yl_at i m (ac_vObj t x))))) /\ (yb_at g (Tb1 u1) yo_any x /\ (pr t (pr mz i) e. J /\ (yl_only F t h i /\ yl_fresh F t h))))}")
		(def F ac_fullR ((dummy w h m g x set)) class #"{w | E. h E. m E. g E. x (w = pr ac_cNew (pr (yl_at h m g) (pr (ac_ev (Tb1 u1) mz) (pr u2 (yl_at h m (ac_vNone x))))) /\ yb_at g (Tb1 u1) yo_any x)}")
		(def F ac_addR ((J F class) (dummy w h m g i x t n set)) class #"{w | E. h E. m E. g E. i E. x E. t E. n (w = pr (ac_cAdd t) (pr (yl_at h m g) (pr (ac_ev u4 mz) (pr (Tb1 u1) (yl_at i m (ac_vObj t x))))) /\ ((yb_at g u2 (yb_bv u40) n /\ yb_at g u4 yo_any x) /\ ac_sum J F t n h i))}")
		(def F ac_getR ((J class) (dummy w h m g x t z set)) class #"{w | E. h E. m E. g E. x E. t E. z (w = pr (ac_cGet t) (pr (yl_at h m g) (pr (ac_ev (Tb1 u2) z) (pr u2 (yl_at h m (ac_vVal t z x))))) /\ (pr t (pr z h) e. J /\ yb_at g (Tb1 u1) yo_any x))}")
		(def F ac_R ((J F class)) class #"yl_or (yl_or (ac_madeR J F) ac_fullR) (yl_or (ac_addR J F) (ac_getR J))")
		(def F ac_laws ((J F class) (dummy t a b h n i set)) wff #"yl_hides J F /\ A. t A. a A. h (pr t (pr a h) e. J -> A. b (pr t (pr b h) e. J -> b = a) /\ A. n (yb_bits u40 n -> E. i ac_sum J F t n h i))")
		(def F ac_J ((dummy w t a h o s d set)) class #"{w | E. t E. a E. h E. o E. s E. d (w = pr t (pr a h) /\ (t = yo_ofObj o /\ (skv_obj h o mz u8 s d /\ mem_raw_loadRel d mz u8 a)))}")
		(def F ac_F ((dummy w t h o set)) class #"{w | E. t E. h E. o (w = pr (pr t h) o /\ t = yo_ofObj o)}")

		(define F (congr-lemmas F '((ac_sum 6 #t) (yl_only 4 #t) (yl_fresh 3 #t) (ac_vObj 2 #f) (ac_vNone 1 #f) (ac_vVal 3 #f) (ac_ev 2 #f) (ac_cAdd 1 #f) (ac_cGet 1 #f))))

		# A class {w | E. VS (w = T /\ C)}, or without C: what is in it, and a tuple T that is
		(define (at-of vs cond?) `(!! mBeta x ,(foldr (λ (v k) `(!! exeqd ,v ,k)) (if cond? '(aneq1d (Lsyl Teqeq1 (bi2i mSetEq))) '(Lsyl Teqeq1 (bi2i mSetEq))) vs)))
		(define AT (pS (pS V V) V))
		(define OBJ (pS (num 7) (num 0) (num 8) V V))
		(define (ev-set a b) (pS (num 16) a b))
		(define OBJS `(skxFromSet (skxConsSet (xSetP ,ANY ,V) (skxConsSet (xSetP ,ANY ,V) ,Z))))
		(define NONES `(skxFromSet (skxConsSet (xSetP ,ANY ,V) ,Z)))
		(define VALS `(skxFromSet (skxConsSet (xSetP ,ANY ,V) (skxConsSet (xSetP ,BV64 ,V) (skxConsSet (xSetP ,ANY ,V) ,Z)))))
		(define (in-of at vs set cond?)
			`(!! opsUse w1 (La1i ,set) (Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i ,at) ,(ex vs (if cond? '(iand anr anl) 'anr)))))))

		(theorem F acJAt ((w set) (bound t a h o s d set)) #"w ec. ac_J <-> E. t E. a E. h E. o E. s E. d (w = pr t (pr a h) /\ (t = yo_ofObj o /\ (skv_obj h o mz u8 s d /\ mem_raw_loadRel d mz u8 a)))"
			(at-of '(t a h o s d) #t))
		(theorem F acJIn ((bound t a h o s d set)) #"t = yo_ofObj o /\ (skv_obj h o mz u8 s d /\ mem_raw_loadRel d mz u8 a) -> pr t (pr a h) e. ac_J"
			(in-of '(!! acJAt t a h o s d) '(t a h o s d) (vars 3) #t))
		(theorem F acJOut ((t a h set) (bound o s d set)) #"pr t (pr a h) e. ac_J -> E. o E. s E. d (t = yo_ofObj o /\ (skv_obj h o mz u8 s d /\ mem_raw_loadRel d mz u8 a))"
			(named (wits `((w1 ,(vars 3)))
				(el '(Lsyl (bi1i (!! acJAt t1 a1 h1 o s d)) (Lsyl ylMem (iand anr anl)))
					(el-ex '(t1 a1 h1) (list 'Lcom12 (im-ex '(o s d)
						(let* ((e (inj V (vars 2) V (vars 2) (tr2 (at 2 1) (fst 'anr)))) (f (inj V V V V (snd e))))
							(renamed `((t . ,(fst e)) (a . ,(fst f)) (h . ,(snd f)))
								(λ (lf rl eq) (rl '(and (= t (yo_ofObj o)) (and (skv_obj h o mz u8 s d) (mem_raw_loadRel d mz u8 a))) (snd 'anr))))))))))))

		(theorem F acPutObj ((h o s d set)) #"T. -> skv_obj (yb_set h o (yo_object yo_refKind mz u8 s d)) o mz u8 s d"
			`(iand (La1i (iani ,V (iani (iani ,(num 0) ,(num 8)) (iani ,V ,V)))) (Lsyl skv_here (La1i (iani ,V ,OBJ)))))
		(theorem F acWord ((N X class)) #"yb_bits N X -> pNat X" '(Lsyl anl anr))
		(theorem F acLoadBits ((d a set)) #"mem_raw_loadRel d mz u8 a -> yb_bits u40 a" '(mpbid (La1i (ax_mp skv64 skvBitsC)) (Lsyl anl anr)))
		(theorem F acLoadFits ((d a set)) #"mem_raw_loadRel d mz u8 a -> mem_raw_size u8 /\ mem_raw_writable d mz u8" 'anl)
		(define pow-nat '(ax_mp word_mod64Nat (bi2i (bNatCong abp_pow64))))
		(theorem F acPos ((A M class)) #"(pNat A /\ pNat M) /\ paLT A M -> paLT mz M" (proof (by lia :cert ((0 1)))))
		(theorem F acWraps ((a n set) (bound z set)) #"yb_bits u40 a /\ yb_bits u40 n -> E. z (yb_bits u40 z /\ paRem (pAdd a n) (pow2 u40) z)"
			(map-ex '(z) `(Lmpd (sylc pAddNat (Lsyl acWord anl) (Lsyl acWord anr))
					(Lmpd (Lsyl acPos (iand (iand (Lsyl acWord anl) (La1i ,pow-nat)) (Lsyl anr (Lsyl anr anl)))) (La1i (ax_mp ,pow-nat (!! word_remTotal z)))))
				`(iand (iand (La1i skxOk64) (iand (Lsyl bNatCv ,(fst 'anr)) (Lsyl anl ,(snd 'anr)))) ,(snd 'anr))))
		(theorem F acStep ((a n d set) (bound z x set))
			#"mem_raw_loadRel d mz u8 a /\ yb_bits u40 n -> E. z E. x ((yb_bits u40 z /\ paRem (pAdd a n) (pow2 u40) z) /\ (mem_raw_storeRel d mz u8 z x /\ mem_raw_loadRel x mz u8 z))"
			(map-ex '(z) '(Lsyl (!! acWraps z) (iand (Lsyl acLoadBits anl) anr))
				(map-ex '(x) `(Lmpd (iand (Lsyl acLoadFits (Lsyl anl anl)) (mpbird (La1i (ax_mp skv64 skvBitsC)) ,(fst 'anr)))
						(La1i (ax_mp ,(bkM-nat 0) (!! abp_storeSet x ,V))))
					`(iand ,(at 2 1) (iand anr (sylc mem_raw_storeLoad (La1i ,(bkM-nat 0)) anr))))))
		(theorem F acLoadD ((d e a set)) #"d = e -> (mem_raw_loadRel d mz u8 a <-> mem_raw_loadRel e mz u8 a)" (proof (by congr)))
		(theorem F acSumI ((J F T N H I K class)) #"I = K -> (ac_sum J F T N H I <-> ac_sum J F T N H K)" (proof (by congr)))
		# What is private to an object is itself
		(theorem F acFAt ((w set) (bound t h o set)) #"w ec. ac_F <-> E. t E. h E. o (w = pr (pr t h) o /\ t = yo_ofObj o)" (at-of '(t h o) #t))
		(define (not-by p) `(Lmpd (exp ,p) (La1i inot)))
		(theorem F acFIn ((t h o set)) #"t = yo_ofObj o -> pr (pr t h) o e. ac_F"
			(named (wits `((w1 ,(pS (vars 2) V)))
				`(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! acFAt t1 h1 o1))
							,(put-as 't1 V (put-as 'h1 V (put-as 'o1 V
											`(iand (mEqTrd ,(at 4 1) (opsSym ,(cong2 (cong2 (at 4 2) (at 4 3)) (at 4 4))))
												(mEqTrd ,(at 4 2) (mEqTrd ,(up 4) (Lsyl xEq2 (opsSym ,(at 4 4)))))))))))))))
		(theorem F acFOut ((t h o set)) #"pr (pr t h) o e. ac_F -> t = yo_ofObj o"
			(named (wits `((w1 ,(pS (vars 2) V)))
				(uses '(t1 h1 o1) '(Lsyl (bi1i (!! acFAt t1 h1 o1)) (Lsyl ylMem (iand anr anl)))
					(let* ((a (inj (vars 2) V (vars 2) V (tr2 (at 2 1) (fst 'anr)))) (b (inj V V V V (fst a))))
						`(mEqTrd ,(fst b) (mEqTrd ,(snd 'anr) (Lsyl xEq2 (opsSym ,(snd a))))))))))
		(theorem F acElI ((A B C class)) #"A = B -> (C e. A <-> C e. B)" (proof (by congr)))
		# a new or changed object o is all that changes
		(theorem F acOnly ((bound t h o i o1 x set) (W class)) #"t = yo_ofObj o /\ i = yb_set h o W -> yl_only ac_F t h i"
			(let*
				((t-is (λ (k) (fst (up k)))) (i-is (λ (k) (snd (up k)))) (no-f (λ (k) `(Lsyl (Lsyl anr anr) ,(up k))))
					(ne (not-by `(sylc absurd ,(snd (snd 'anl)) (Lsyl acFIn (mEqTrd ,(t-is 2) (Lsyl xEq2 (opsSym anr))))))))
				(named `(Lsyl (bi2i (!! ylOnlyAt o1 x)) (!! iald o1 (exp (iand
					(!! iald x (ibid
						(exp (mpbird (Lsyl acElI ,(i-is 2)) (Lsyl (ylSetI ,V ,V) (orrd (iand (Lsyl ,ne anl) anr)))))
						(exp ,(split `(Lsyl (ylSetE ,V ,V) (mpbid (Lsyl acElI ,(i-is 2)) anr))
								`(sylc absurd (Lsyl ,ne ,(up 2)) ,(fst 'anr)) (snd 'anr)))))
					,(not-by `(sylc absurd ,(snd (snd 'anl)) (Lsyl acFIn (Lsyl acFOut anr)))))))))))
		(theorem F acSameO ((t o o1 set)) #"t = yo_ofObj o /\ t = yo_ofObj o1 -> o1 = o" (snd (inj (num 1) V (num 1) V (tr2 'anr 'anl))))
		(theorem F acFresh ((bound t h o o1 set)) #"t = yo_ofObj o /\ ~ yl_has h o -> yl_fresh ac_F t h"
			`(Lsyl (bi2i (!! ylFreshAt o1)) (!! iald o1 (exp
				(mpbird (noteqd (Lsyl congr_yl_has (iand ,same (Lsyl acSameO (iand ,(fst 'anl) (Lsyl acFOut anr)))))) ,(snd 'anl))))))
		(theorem F acSumAt ((J F T N H I class) (bound a z set)) #"ac_sum J F T N H I <-> E. a E. z ((pr T (pr a H) e. J /\ pr T (pr z I) e. J) /\ (yb_bits u40 z /\ paRem (pAdd a N) (pow2 u40) z)) /\ yl_only F T H I" '(ibii Lid Lid))
		(theorem F acSum ((bound t h o s d a n z x set))
			#"(t = yo_ofObj o /\ (skv_obj h o mz u8 s d /\ mem_raw_loadRel d mz u8 a)) /\ ((yb_bits u40 z /\ paRem (pAdd a n) (pow2 u40) z) /\ mem_raw_loadRel x mz u8 z) -> ac_sum ac_J ac_F t n h (yb_set h o (yo_object yo_refKind mz u8 s x))"
			(with-sets `((i (La1i (abp_setSet ,V ,(pS V OBJ)))))
				(λ (d lf rl eq)
					(lf '(ac_sum ac_J ac_F t n h i)
						`(Lsyl (bi2i (!! acSumAt a z)) (iand ,(ex '(a z)
							`(iand
								(iand (Lsyl (!! acJIn t a h o s d) ,(fst (up d)))
									(Lsyl (!! acJIn t z i o s x) (iand ,(fst (fst (up d))) (iand ,(rl '(skv_obj i o mz u8 s x) '(La1i (ax_mp tru acPutObj))) ,(snd (snd (up d)))))))
								,(fst (snd (up d)))))
							(Lsyl (!! acOnly t h o i o1 x1) (iand ,(fst (fst (up d))) ,(at d 1)))))))))
		(theorem F acLawAt ((J F class) (bound t a b h n i set))
			#"ac_laws J F <-> yl_hides J F /\ A. t A. a A. h (pr t (pr a h) e. J -> A. b (pr t (pr b h) e. J -> b = a) /\ A. n (yb_bits u40 n -> E. i ac_sum J F t n h i))" '(ibii Lid Lid))
		(theorem F acObjIs ((H O R B S D class)) #"skv_obj H O R B S D -> skv_is H O (yo_object yo_refKind R B S D)" 'anr)
		(theorem F acOne ((h t a b o s d o1 s1 d1 set))
			#"(t = yo_ofObj o /\ (skv_obj h o mz u8 s d /\ mem_raw_loadRel d mz u8 a)) /\ (t = yo_ofObj o1 /\ (skv_obj h o1 mz u8 s1 d1 /\ mem_raw_loadRel d1 mz u8 b)) -> b = a"
			(note (snd (inj (num 1) V (num 1) V (tr2 (fst 'anl) (fst 'anr))))
				(let ((obj (λ (p) `(Lsyl acObjIs ,(fst (snd (p (up 2))))))))
					(wits `((w ,OBJ))
						(note `(Lsyl skv_only (iand ,(obj fst) (sylc xElL ,(cong2 `(opsSym ,(at 2 1)) '(opsSym anr)) (Lsyl skv_val ,(obj snd)))))
							(let* ((e (inj (num 7) (pS (num 0) (num 8) V V) (num 7) (pS (num 0) (num 8) V V) (tr2 'anr (at 3 2))))
									(f (inj (num 0) (pS (num 8) V V) (num 0) (pS (num 8) V V) (snd e))) (g (inj (num 8) (vars 2) (num 8) (vars 2) (snd f))) (h (inj V V V V (snd g))))
								`(Lsyl skvLoadOnly (iand ,(snd (snd (fst (up 3)))) (mpbird (Lsyl acLoadD ,(snd h)) ,(snd (snd (snd (up 3)))))))))))))
		(theorem F acAgree ((h i t o1 set) (bound o x set)) #"A. o (pr (pr t h) o e. ac_F -> A. x (pr o x e. h <-> pr o x e. i)) -> pr (pr t h) o1 e. ac_F -> A. x (pr o1 x e. h <-> pr o1 x e. i)"
			(let ((e '(Lsyl ylElL (Lsyl xEq1 (bi2i mSetEq))))) `(!! get o (bi1d (imeqd (Lsyl ylElL (Lsyl xEq2 (bi2i mSetEq))) (!! aleqd x (bieqd ,e ,e)))))))
		(theorem F acMoveIs ((h i set) (O W class) (bound x set)) #"A. x (pr O x e. h <-> pr O x e. i) /\ skv_is h O W -> skv_is i O W"
			(let ((is '(Lsyl (bi1i (!! lkIsAt x)) anr))) `(Lsyl (bi2i (!! lkIsAt x)) (iand ,(fst is) (Lmpd ,(snd is) (Lsyl (!! al2imi x (bi1d bieq1)) anl))))))
		(theorem F acHidesAt ((bound t a h o i x set))
			#"pr t (pr a h) e. ac_J -> A. o (pr (pr t h) o e. ac_F -> yl_has h o) /\ A. i (A. o (pr (pr t h) o e. ac_F -> A. x (pr o x e. h <-> pr o x e. i)) -> pr t (pr a i) e. ac_J /\ A. o (pr (pr t i) o e. ac_F -> pr (pr t h) o e. ac_F))"
			(named (uses '(o1 s1 d1) '(Lsyl (!! acJOut o1 s1 d1) Lid)
				(let ((t-is (λ (k) (fst (at (+ k 1) 1)))) (obj (λ (k) (fst (snd (at (+ k 1) 1))))) (load (λ (k) (snd (snd (at (+ k 1) 1))))))
					`(iand
						(!! iald o (exp (mpbird (Lsyl congr_yl_has (iand ,same (Lsyl acSameO (iand ,(t-is 1) (Lsyl acFOut anr))))) (Lsyl (yoHasI ,OBJ) (Lsyl skv_val (Lsyl acObjIs ,(obj 1)))))))
						(!! iald i (exp (iand
							(Lsyl (!! acJIn t a i o1 s1 d1) (iand ,(t-is 1) (iand
								(iand ,(fst (obj 1)) (Lsyl (!! acMoveIs x) (iand (Lmpd (Lsyl acFIn ,(t-is 1)) (Lsyl (!! acAgree o x) anr)) (Lsyl acObjIs ,(obj 1)))))
								,(load 1))))
							(La1i (!! ax_gen o (Lsyl acFIn acFOut)))))))))))
		(theorem F acHides () #"yl_hides ac_J ac_F"
			(named '(ax_mp tru (Lsyl (bi2i (!! ylHidesAt t a h o i x)) (La1i (!! ax_gen t (!! ax_gen a (!! ax_gen h (!! acHidesAt t a h o i x)))))))))
		(theorem F pub ac_lawful () #"ac_laws ac_J ac_F"
			(named `(ax_mp tru (Lsyl (bi2i (!! acLawAt t a b h n i)) (iand (La1i acHides) (!! iald t (!! iald a (!! iald h (exp
				,(uses '(o s d) '(Lsyl (!! acJOut o s d) anr)
					`(iand (!! iald b (exp ,(uses '(o1 s1 d1) '(Lsyl (!! acJOut o1 s1 d1) anr) `(Lsyl acOne (iand ,(at 3 1) anr)))))
						(!! iald n (exp ,(uses '(z x) `(Lsyl (!! acStep z x) (iand ,(snd (snd (at 2 1))) anr))
							(put-as 'i `(abp_setSet ,V ,(pS V OBJ))
								`(mpbird (Lsyl acSumI anr) (Lsyl (!! acSum t h o s d a n z x) (iand ,(at 4 1) (iand ,(fst (at 4 3)) ,(snd (snd (at 4 3))))))))))))))))))))))
		(theorem F pub ac_others ((bound s t a h n i set)) #"(pr s (pr a h) e. ac_J /\ ~ s = t) /\ ac_sum ac_J ac_F t n h i -> pr s (pr a i) e. ac_J"
			(named (fst `(Lsyl (!! yl_frame s t a h i) (iand (iand (La1i acHides) ,(fst 'anl)) (iand (Lsyl (Lsyl anr (bi1i (!! acSumAt a1 z1))) anr)
								(Lsyl (bi2i (!! ylApartInAt o1)) (!! iald o1 ,(not-by `(sylc absurd ,(snd (fst 'anl)) (mEqTrd (Lsyl acFOut ,(fst 'anr)) (opsSym (Lsyl acFOut ,(snd 'anr))))))))))))))

		# The interface. X is <c, <<<h, m>, g>, Y>>
		(define (tup c y) (pS c AT y))
		(define (row c y) (str "pr " c " (pr (yl_at h m g) " y ")"))
		(define TYPES `(skxFromSet (skxConsSet ,ANY (skxConsSet ,ANY ,Z))))
		(define NONE `(skxFromSet (skxConsSet ,ANY ,Z)))
		(define TVAL `(skxFromSet (skxConsSet ,ANY (skxConsSet ,BV64 (skxConsSet ,ANY ,Z)))))
		(define (CODE s) (pS (num 1) s))
		(define TNEW `(skxFromSet (skxConsSet ,(CODE TYPES) (skxConsSet ,(CODE NONE) (skxConsSet ,ANY ,Z)))))
		(define TADD `(skxFromSet (skxConsSet ,ANY (skxConsSet ,BV64 (skxConsSet ,(CODE TYPES) (skxConsSet ,ANY ,Z))))))
		(define TGET `(skxFromSet (skxConsSet ,ANY (skxConsSet ,(CODE TVAL) (skxConsSet ,ANY ,Z)))))

		(define (ac-sets k) (cdr (assq k (list (cons 'obj TYPES) (cons 'none NONE) (cons 'val TVAL) (cons 'new TNEW) (cons 'add TADD) (cons 'get TGET) (cons 'objs OBJS) (cons 'nones NONES) (cons 'vals VALS)))))

		# what a program knows of a name of the interface by its contract
		(theorem F acNAt ((w set) (bound t set)) #"w ec. ac_N <-> E. t ((w = pr (Tb1 u2) (pr ac_tNew ac_cNew) \/ w = pr u8 (pr ac_tAdd (ac_cAdd t))) \/ w = pr (Tb1 u4) (pr ac_tGet (ac_cGet t)))"
			(let ((e '(Lsyl Teqeq1 (bi2i mSetEq)))) `(!! mBeta x (!! exeqd t (oreqd (oreqd ,e ,e) ,e)))))
		(define N-SETS (list (cons TNEW (pS (num 16) Z Z)) (cons TADD (pS (num 16) (num 1) V)) (cons TGET (pS (num 16) (num 2) V))))
		(define (row-in b i side)
			(let ((c (list-ref N-SETS i)))
				`(ax_mp tru (!! opsUse w1 (La1i ,(pS (num b) (car c) (cdr c))) (Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! acNAt t)) (Lsyl (!! iex t) ,side))))))))
		(theorem F acNNew ((bound t set)) #"pr (Tb1 u2) (pr ac_tNew ac_cNew) e. ac_N" (row-in 5 0 '(orld (orld anr))))
		(theorem F acNAdd ((bound t set)) #"pr u8 (pr ac_tAdd (ac_cAdd t)) e. ac_N" (row-in 8 1 '(orld (orrd anr))))
		(theorem F acNGet ((bound t set)) #"pr (Tb1 u4) (pr ac_tGet (ac_cGet t)) e. ac_N" (row-in 9 2 '(orrd anr)))
		(theorem F acNOut ((S class) (b c set) (bound t set) (hS #"xSet S")) #"pr b (pr S c) e. ac_N -> E. t (((b = Tb1 u2 /\ S = ac_tNew) /\ c = ac_cNew \/ (b = u8 /\ S = ac_tAdd) /\ c = ac_cAdd t) \/ (b = Tb1 u4 /\ S = ac_tGet) /\ c = ac_cGet t)"
			(named (wits `((w1 ,(pS V 'hS V)))
				(map-ex '(t) '(Lsyl (bi1i (!! acNAt t)) (Lsyl ylMem (iand anr anl)))
					(let ((arm (λ (d b i)
								(let* ((c (list-ref N-SETS i)) (e (inj V (pS 'hS V) (num b) (pS (car c) (cdr c)) (tr2 (at d 1) 'anr))) (f (inj 'hS V (car c) (cdr c) (snd e))))
									`(iand (iand ,(fst e) ,(fst f)) ,(snd f))))))
						`(Lmpd anr (orimd (exp ,(split 'anr `(orld ,(arm 4 5 0)) `(orrd ,(arm 4 8 1)))) (exp ,(arm 3 9 2)))))))))

		(theorem F acNewQAt ((w set) (bound h m g set)) #"w ec. ac_newQ <-> E. h E. m E. g w = pr ac_cNew (pr (yl_at h m g) (ac_ev mz mz))" (at-of '(h m g) #f))
		(theorem F acAddQAt ((J class) (w set) (bound h m g t a n set))
			#"w ec. ac_addQ J <-> E. h E. m E. g E. t E. a E. n (w = pr (ac_cAdd t) (pr (yl_at h m g) (ac_ev u1 n)) /\ (pr t (pr a h) e. J /\ (yb_at g u1 yo_any t /\ (yb_at g u2 (yb_bv u40) n /\ yb_bits u40 n))))"
			(at-of '(h m g t a n) #t))
		(theorem F acGetQAt ((J class) (w set) (bound h m g t a set))
			#"w ec. ac_getQ J <-> E. h E. m E. g E. t E. a (w = pr (ac_cGet t) (pr (yl_at h m g) (ac_ev u2 mz)) /\ (pr t (pr a h) e. J /\ yb_at g u1 yo_any t))"
			(at-of '(h m g t a) #t))
		(theorem F acMadeAt ((J F class) (w set) (bound h m g i x1 t set))
			#"w ec. ac_madeR J F <-> E. h E. m E. g E. i E. x1 E. t (w = pr ac_cNew (pr (yl_at h m g) (pr (ac_ev (Tb1 u1) u1) (pr u1 (yl_at i m (ac_vObj t x1))))) /\ (yb_at g (Tb1 u1) yo_any x1 /\ (pr t (pr mz i) e. J /\ (yl_only F t h i /\ yl_fresh F t h))))"
			(at-of '(h m g i x1 t) #t))
		(theorem F acFullAt ((w set) (bound h m g x1 set))
			#"w ec. ac_fullR <-> E. h E. m E. g E. x1 (w = pr ac_cNew (pr (yl_at h m g) (pr (ac_ev (Tb1 u1) mz) (pr u2 (yl_at h m (ac_vNone x1))))) /\ yb_at g (Tb1 u1) yo_any x1)"
			(at-of '(h m g x1) #t))
		(theorem F acAddRAt ((J F class) (w set) (bound h m g i x1 t n set))
			#"w ec. ac_addR J F <-> E. h E. m E. g E. i E. x1 E. t E. n (w = pr (ac_cAdd t) (pr (yl_at h m g) (pr (ac_ev u4 mz) (pr (Tb1 u1) (yl_at i m (ac_vObj t x1))))) /\ ((yb_at g u2 (yb_bv u40) n /\ yb_at g u4 yo_any x1) /\ ac_sum J F t n h i))"
			(at-of '(h m g i x1 t n) #t))
		(theorem F acGetRAt ((J class) (w set) (bound h m g x1 t z set))
			#"w ec. ac_getR J <-> E. h E. m E. g E. x1 E. t E. z (w = pr (ac_cGet t) (pr (yl_at h m g) (pr (ac_ev (Tb1 u2) z) (pr u2 (yl_at h m (ac_vVal t z x1))))) /\ (pr t (pr z h) e. J /\ yb_at g (Tb1 u1) yo_any x1))"
			(at-of '(h m g x1 t z) #t))
		(define NEW (pS (num 16) Z Z))
		(define (one k) (pS (num 16) (num k) V))
		(define (answer a b k g) (pS (ev-set a b) (num k) (pS (pS V V) g)))
		(define (sides ss set p) (foldr (λ (side p) (or-in side set p)) p ss))
		(theorem F acQNew ((J class) (bound h m g set)) (str (row "ac_cNew" "(ac_ev mz mz)") " e. ac_Q J")
			(let ((set (tup NEW (ev-set Z Z)))) (named `(ax_mp tru ,(sides '(orld) set (in-of '(!! acNewQAt h m g) '(h m g) set #f))))))
		(theorem F acQAdd ((J class) (bound h m g t a n set)) (str "pr t (pr a h) e. J /\\ (yb_at g u1 yo_any t /\\ (yb_at g u2 (yb_bv u40) n /\\ yb_bits u40 n)) -> " (row "(ac_cAdd t)" "(ac_ev u1 n)") " e. ac_Q J")
			(let ((set (tup (one 1) (ev-set (num 1) V)))) (named (sides '(orrd orld) set (in-of '(!! acAddQAt h m g t a n) '(h m g t a n) set #t)))))
		(theorem F acQGet ((J class) (bound h m g t a set)) (str "pr t (pr a h) e. J /\\ yb_at g u1 yo_any t -> " (row "(ac_cGet t)" "(ac_ev u2 mz)") " e. ac_Q J")
			(let ((set (tup (one 2) (ev-set (num 2) Z)))) (named (sides '(orrd orrd) set (in-of '(!! acGetQAt h m g t a) '(h m g t a) set #t)))))
		(theorem F acRMade ((J F class) (bound h m g i x1 t set)) #"yb_at g (Tb1 u1) yo_any x1 /\ (pr t (pr mz i) e. J /\ (yl_only F t h i /\ yl_fresh F t h)) -> pr ac_cNew (pr (yl_at h m g) (pr (ac_ev (Tb1 u1) u1) (pr u1 (yl_at i m (ac_vObj t x1))))) e. ac_R J F"
			(let ((set (tup NEW (answer (num 3) (num 1) 1 OBJS)))) (named (sides '(orld orld) set (in-of '(!! acMadeAt h m g i x1 t) '(h m g i x1 t) set #t)))))
		(theorem F acRFull ((J F class) (bound h m g x1 set)) #"yb_at g (Tb1 u1) yo_any x1  -> pr ac_cNew (pr (yl_at h m g) (pr (ac_ev (Tb1 u1) mz) (pr u2 (yl_at h m (ac_vNone x1))))) e. ac_R J F"
			(let ((set (tup NEW (answer (num 3) Z 2 NONES)))) (named (sides '(orld orrd) set (in-of '(!! acFullAt h m g x1) '(h m g x1) set #t)))))
		(theorem F acRAdd ((J F class) (bound h m g i x1 t n set)) #"(yb_at g u2 (yb_bv u40) n /\ yb_at g u4 yo_any x1) /\ ac_sum J F t n h i -> pr (ac_cAdd t) (pr (yl_at h m g) (pr (ac_ev u4 mz) (pr (Tb1 u1) (yl_at i m (ac_vObj t x1))))) e. ac_R J F"
			(let ((set (tup (one 1) (answer (num 4) Z 3 OBJS)))) (named (sides '(orrd orld) set (in-of '(!! acAddRAt h m g i x1 t n) '(h m g i x1 t n) set #t)))))
		(theorem F acRGet ((J F class) (bound h m g x1 t v set)) #"pr t (pr v h) e. J /\ yb_at g (Tb1 u1) yo_any x1  -> pr (ac_cGet t) (pr (yl_at h m g) (pr (ac_ev (Tb1 u2) v) (pr u2 (yl_at h m (ac_vVal t v x1))))) e. ac_R J F"
			(let ((set (tup (one 2) (answer (num 5) V 2 VALS)))) (named (sides '(orrd orrd) set (in-of '(!! acGetRAt h m g x1 t v) '(h m g x1 t v) set #t)))))

		# and nothing else
		(theorem F acNewQOut ((c h m g e set)) (str (row "c" "e") " e. ac_newQ -> c = ac_cNew /\\ e = ac_ev mz mz")
			(named (wits `((w1 ,(tup V V)))
				(uses '(h1 m1 g1) '(Lsyl (bi1i (!! acNewQAt h1 m1 g1)) (Lsyl ylMem (iand anr anl)))
					(let* ((p (inj V (pS AT V) NEW (pS AT (ev-set Z Z)) (tr2 (at 2 1) 'anr))) (q (inj AT V AT (ev-set Z Z) (snd p)))) `(iand ,(fst p) ,(snd q)))))))
		# h, m and g from the equation P of 2 `yl_at`
		(define (parts p) (let* ((a (inj (vars 2) V (vars 2) V p)) (b (inj V V V V (fst a)))) `((h . ,(fst b)) (m . ,(snd b)) (g . ,(snd a)))))
		(theorem F acAddQOut ((J class) (c h m g e set) (bound t a n set))
			(str (row "c" "e") " e. ac_addQ J -> E. t E. a E. n ((c = ac_cAdd t /\\ e = ac_ev u1 n) /\\ (pr t (pr a h) e. J /\\ (yb_at g u1 yo_any t /\\ (yb_at g u2 (yb_bv u40) n /\\ yb_bits u40 n))))")
			(named (wits `((w1 ,(tup V V)))
				(el '(Lsyl (bi1i (!! acAddQAt h1 m1 g1 t a n)) (Lsyl ylMem (iand anr anl)))
					(el-ex '(h1 m1 g1) (list 'Lcom12 (im-ex '(t a n)
						(let* ((p (inj V (pS AT V) (one 1) (pS AT (ev-set (num 1) V)) (tr2 (at 2 1) (fst 'anr)))) (q (inj AT V AT (ev-set (num 1) V) (snd p))))
							`(iand (iand ,(fst p) ,(snd q)) ,(renamed (parts (fst q))
								(λ (lf rl eq) (rl '(and (wcel (pr t (pr a h)) J) (and (yb_at g u1 yo_any t) (and (yb_at g u2 (yb_bv u40) n) (yb_bits u40 n)))) (snd 'anr)))))))))))))
		(theorem F acGetQOut ((J class) (c h m g e set) (bound t a set))
			(str (row "c" "e") " e. ac_getQ J -> E. t E. a ((c = ac_cGet t /\\ e = ac_ev u2 mz) /\\ (pr t (pr a h) e. J /\\ yb_at g u1 yo_any t))")
			(named (wits `((w1 ,(tup V V)))
				(el '(Lsyl (bi1i (!! acGetQAt h1 m1 g1 t a)) (Lsyl ylMem (iand anr anl)))
					(el-ex '(h1 m1 g1) (list 'Lcom12 (im-ex '(t a)
						(let* ((p (inj V (pS AT V) (one 2) (pS AT (ev-set (num 2) Z)) (tr2 (at 2 1) (fst 'anr)))) (q (inj AT V AT (ev-set (num 2) Z) (snd p))))
							`(iand (iand ,(fst p) ,(snd q)) ,(renamed (parts (fst q))
								(λ (lf rl eq) (rl '(and (wcel (pr t (pr a h)) J) (yb_at g u1 yo_any t)) (snd 'anr)))))))))))))
))
