# `rt` is made before all constants, with the address of the buffer
(define-library (frontend lisp lower proof opens)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY set-of-body)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof blocks) block-of)
		(prefix (only (frontend lisp lower proof makers) F) frontend/lisp/lower/proof/makers:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/opens"))
		(import-unit F frontend/lisp/lower/proof/makers:F)
		(define V 'xSetS)
		(def F lz_makeRt ((N L class)) class
			(flat #"yb_let u2 (yb_const u40 N) (yb_let (Tb1 u1) (yb_const u40 u8)
				(yo_new u2 (Tb1 u1) L (sxd_from1 (sxd_from1 (sxd_cons u1 mz))) u1 (sxd_from1 mz)))"))
		(def F lz_openRt ((J class)) class
			#"yb_let (Tb1 u1) (yb_const u40 mz) (yb_do (yo_writeOctets u8 u1 (Tb1 u1) u2) (yb_let u2 (yo_toAny u1) J))")
		(def F lz_wordType () class #"sxd_from1 (sxd_cons (yb_bv u40) mz)")
		(def F lz_rtTypes () class #"sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) mz))")
		(def F lz_slotsIn ((L N class) (dummy i v set)) wff #"A. i A. v (pr i v e. L -> pNat i /\ paLT i N)")

		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (word v) (pS BV64 v))
		(define OBJ (pS ANY (pS (num 1) V)))
		(define (const-of p) `(iand (Lsyl (skv_opConst ,(num 64)) (iand anr ,p)) (La1i (xPairNe ,BV64))))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,(num n) ,v)) skvSetSet))
		(define (past n k p) `(Lsyl skv_there (iand (La1i ,(ne n k)) ,p)))
		(define (here n v) `(La1i (ax_mp (iani ,(num n) ,v) skv_here)))
		(define (bits n) `(La1i (ax_mp (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 64))) skxBits)))

		# -- The block of the new object
		(theorem F lzmSlots ((L N class) (bound i v set)) #"lz_slotsIn L N -> pr i v e. L -> pNat i /\ paLT i N" (all-of '(i v) 'Lid))
		(theorem F lzmReady ((Y C L K S N class) (bound i v set)) #"lz_slotsIn L N -> lz_slotsReady Y C L K S mz"
			`(Lsyl (!! lzbReadyI i v) (!! iald i (!! iald v (exp
				(sylc absurd (Lsyl ordZeroLeast (Lsyl anl (Lmpd ,(fst 'anr) (Lsyl (!! lzmSlots i v) anl)))) ,(snd 'anr)))))))
		(theorem F lzmFits () #"~ paLT u8 (pAdd mz u8)" (proof (by lia)))
		(theorem F lzmWordC ((M U D A B class)) #"A = B -> (pr M A e. U /\ mem_raw_loadRel D mz u8 A <-> pr M B e. U /\ mem_raw_loadRel D mz u8 B)" (proof (by congr)))
		(theorem F lzmBuffer ((M U D A class) (bound u set) (hA #"xSet A")) #"pr M A e. U /\ mem_raw_loadRel D mz u8 A -> E. u (pr M u e. U /\ mem_raw_loadRel D mz u8 u)"
			(put-as 'u 'hA '(mpbird (Lsyl lzmWordC anr) anl)))
		(theorem F lzmBegunI ((U Y C L K H M N S D class) (z set) (bound u set))
			(flat #"(((lz_storeOnce K /\ lz_storeOk K) /\ lz_makingOf K H N u8 S D z) /\ lz_whole N u8 S D) /\
				(E. u (pr M u e. U /\ mem_raw_loadRel D mz u8 u) /\ lz_slotsReady Y C L K S mz) -> lz_begun U Y C L K H M N S D mz z") 'Lid)
		(define obj #"(yo_object yo_refKind N u8 (lz_empty N) d)")
		(theorem F lzmBegun ((U Y C L K H M N A class) (z d set) (bound u i v set) (hA #"xSet A"))
			(str #"(((lz_storeOnce K /\ lz_storeOk K) /\ (pr M A e. U /\ yb_bits u40 A)) /\ ((pNat N /\ lz_slotsIn L N) /\ lz_makingOf K H N u8 (lz_empty N) d z)) /\ "
				#"lz_laid d u8 (io_cat mz (mem_raw_le u8 A)) (pAdd mz u8) -> lz_begun U Y C L K H M N (lz_empty N) d mz z")
			`(Lsyl (!! lzmBegunI u) (iand
				(iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr 'anr)) (Lsyl lz_wholeNew (iand ,(pth 'anl 'anr 'anl 'anl) ,(snd 'anr))))
				(iand (Lsyl (!! lzmBuffer u hA) (iand ,(pth 'anl 'anl 'anr 'anl) (Lsyl anr (Lsyl lz_laidFirst (iand anr ,(pth 'anl 'anl 'anr 'anr))))))
					(Lsyl (!! lzmReady i v) ,(pth 'anl 'anr 'anl 'anr))))))
		(define given (str #"((lz_storeOnce K /\ lz_storeOk K) /\ (pr M A e. U /\ yb_bits u40 A)) /\ (((pNat N /\ lz_slotsIn L N) /\ lz_makingOf K H N u8 (lz_empty N) (seq_rep mz u8) o) /\ "
			#"(lz_starting I T P X U Y C L M N mz J B /\ xSet K))"))
		(define env "(sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) A) mz)))")
		(theorem F lzmOne ((A class) (o set)) (str "skv_is " env " u1 (pr yo_any (yo_ofObj o))") `(lzyOne (xSetP ,(num 1) ,V)))
		(theorem F lzmTwo ((A class) (o set) (hA #"xSet A")) (str "skv_is " env " u2 (pr (yb_bv u40) A)") `(lzyTwo ,(word 'hA)))
		(define env-set `(skxFromSet (skxConsSet ,OBJ (skxConsSet ,(word 'hA) ,(num 0)))))
		(define store (pS (num 10) (num 9) (num 8) (num 1) (num 3) (num 2)))
		(define name-it (pS (num 5) (num 2) (pS (num 10) (num 0) (num 1)) 'hJ))
		(define open-set (pS (num 5) (num 3) (number (num 0)) (pS (num 6) store name-it)))
		(theorem F lzmOpen ((I T P X U Y C L M N J B H A K class) (o set) (bound d u i v set) (hA #"xSet A") (hJ #"xSet J"))
			(str given " -> skr_run I T P X H M " env " (lz_openRt J) B")
			(let* ((base (λ (d . path) (apply pth (cons (up d) path)))) (making (λ (d) (base d 'anr 'anl 'anr))) (zero (word (num 0))) (e3 (set-of env-set 3 zero)))
				`(skr_sets
					(skr_let ,(num 3) ,(number (num 0)) ,(pS (num 6) store name-it) ,(const-of (bits 0))
						,(uses '(d) `(Lsyl (!! lzvStore d) (iand ,(pth (making 1) 'anr 'anl 'anr 'anr 'anr) (iand (La1i (ax_mp ,(bkM-nat 8) lz_laidNone)) (iand (iand ,(bits 0) ,(base 1 'anl 'anr 'anr)) (La1i lzmFits)))))
							`(skr_do ,store ,name-it
								(Lsyl (skv_opWriteOctets ,(num 1) ,(num 3) ,(num 2) ,(num 8) ,(num 64) lzEight8)
									(iand ,(at 2 1) (iand
										(iand
											(iand ,(past 1 3 '(La1i lzmOne)) ,(pth (making 2) 'anr))
											(iand (iand ,(here 3 zero) ,(past 2 3 '(La1i (lzmTwo hA)))) ,(fst 'anr)))
										(La1i (iani (iani ,(num 0) hA) ,V)))))
								(skr_let ,(num 2) ,(pS (num 10) (num 0) (num 1)) hJ
									(iand (Lsyl (skv_opOfAny ,(num 1) ,(pS (num 1) V))
											(iand (iand (Lsyl skvSetSet (iand ,(fst (at 2 1)) (La1i (iani ,V (ax_mp ,V lzObjectSet))))) ,(snd (at 2 1))) ,(past 1 3 '(La1i lzmOne))))
										(La1i (xPairNe ,ANY)))
									(Lmpd
										(iand
											(Lsyl (!! lzmBegun u i v hA) (iand
												(iand ,(base 2 'anl) (iand ,(base 2 'anr 'anl 'anl)
													(Lsyl lzyMakingSet (iand ,(making 2) (iand ,(pth (making 2) 'anr 'anl 'anr 'anr 'anl) (La1i ,V))))))
												,(snd 'anr)))
											(iand ,(here 2 OBJ) ,(base 2 'anr 'anr 'anr)))
										(Lsyl (lz_startingAt ,(set-of e3 2 OBJ)) ,(base 2 'anr 'anr 'anl))))))))))

		# -- The block before it
		(define start "(sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz))")
		(define args "(sxd_from1 (sxd_from1 (sxd_cons u1 mz)))")
		(define after (str "(yb_set (yb_set " start " u2 (pr (yb_bv u40) N)) (Tb1 u1) (pr (yb_bv u40) u8))"))
		(theorem F lzmFirst ((A class) (hA #"xSet A")) (str "skv_is " start " u1 (pr (yb_bv u40) A)")
			`(mpbi (ax_mp skxOne lzNameC) (ax_mp (ax_mp ,(word 'hA) skv_cons0) skv_from1)))
		(theorem F lzmKept ((A N class) (hA #"xSet A")) (str "skv_is " after " u1 (pr (yb_bv u40) A)")
			`(ax_mp (iani ,(ne 1 3) (ax_mp (iani ,(ne 1 2) (lzmFirst hA)) skv_there)) skv_there))
		(theorem F lzmEnv ((A N o class) (hA #"xSet A")) (str "yo_newArgs " after " " args " o = " env)
			`(Teqtr skv_newArgs (ax_mp (ax_mp (Teqtr (ax_mp (lzmKept hA) skv_argsCons) (ax_mp skv_argsNil (ax_mp mEqId sxd_consEq))) (ax_mp mEqId sxd_consEq)) sxd_from1Eq)))
		(theorem F lzmTypes ((A o class) (hA #"xSet A") (hO #"xSet (yo_ofObj o)")) (str "yb_types " env " = lz_rtTypes")
			`(Teqtr skv_typesFrom (ax_mp
				(Teqtr (ax_mp (iani ,ANY hO) skv_typesCons) (ax_mp (Teqtr (ax_mp (iani ,BV64 hA) skv_typesCons) (ax_mp skv_typesNil (ax_mp mEqId sxd_consEq))) (ax_mp mEqId sxd_consEq)))
				sxd_from1Eq)))
		(theorem F lzmNotEmpty ((N class)) #"~ (N = mz /\ u8 = mz)" `(mt anr ,(ne 8 0)))
		(theorem F lzmMade ((H N G class) (o set)) #"yo_makes H N u8 o G /\ yb_bits u40 N -> lz_makingOf H G N u8 (lz_empty N) (seq_rep mz u8) o"
			`(Lsyl lzyMade (iand anl (iand (iand anr ,(bits 8)) (La1i ,(ne 8 0))))))
		(theorem F lzmBitsNat ((N class)) #"yb_bits u40 N -> pNat N" (pth 'anr 'anl))
		(theorem F lzmGivesUp ((I T P X M B H class) (bound h set)) #"xSet H /\ lz_mayGiveUp I T P X M B -> skr_run I T P X H M (sxd_from1 mz) lzb_1 B"
			`(!! opsUse h anl (mpbid (Lsyl lzRunSame (iand anr ,refl)) (Lsyl (!! lzwGivesUp h) ,(pth 'anl 'anr)))))
		(define opens (str #"((lz_storeOnce H /\ lz_storeOk H) /\ (pr M A e. U /\ yb_bits u40 A)) /\ "
			#"(((yb_bits u40 N /\ lz_slotsIn L N) /\ (skv_is P K (pr lz_rtTypes (lz_openRt J)) /\ skv_is P u1 (pr (sxd_from1 mz) lzb_1))) /\ "
			#"(lz_starting I T P X U Y C L M N mz J B /\ lz_mayGiveUp I T P X M B)) -> skr_run I T P X H M " start " (lz_makeRt N K) B"))
		(theorem F lzmOpens ((I T P X U Y C L M N J B H A K class) (bound o k d u i v h set) (hA #"xSet A") (hN #"xSet N") (hK #"xSet K") (hJ #"xSet J")) opens
			(let* ((none `(skxFromSet ,(num 0))) (args-set `(skxFromSet (skxFromSet (skxConsSet ,(num 1) ,(num 0))))) (make (pS (num 12) (num 2) (num 3) (pS 'hK args-set) (num 1) none))
					(base (λ (d . path) (apply pth (cons (up d) path)))))
				`(skr_sets
					(skr_let ,(num 2) ,(number 'hN) ,(pS (num 5) (num 3) (number (num 8)) make) ,(const-of (base 1 'anr 'anl 'anl 'anl))
						(skr_let ,(num 3) ,(number (num 8)) ,make ,(const-of (bits 8))
							(!! skr_new o k ,(num 2) ,(num 3) hK ,args-set ,(num 1) ,none hN ,(num 8) (skxFromSet (skxConsSet ,ANY (skxConsSet ,BV64 ,(num 0)))) ,open-set ,none
								,(set-of-body (cadr (block-of 1)))
								(iand ,(past 2 3 (here 2 (word 'hN))) ,(here 3 (word (num 8))))
								(iand (Lsyl skv_okFrom (Lsyl skv_okFrom (Lsyl skv_okCons (iand (La1i (lzmKept hA)) (La1i skv_okNil))))) (La1i (!! skv_noOne o)))
								(La1i (Teqtr (skxTypesI (lzmEnv hA)) (lzmTypes hA ,(pS (num 1) (num 0)))))
								,(base 1 'anr 'anl 'anr 'anl)
								(La1i (ax_mp skv_okNil skv_okFrom)) (La1i (Teqtr (skxTypesI skxNoArgs) skxNoTypes)) ,(base 1 'anr 'anl 'anr 'anr)
								(mpbird (La1i (ax_mp (lzmEnv hA) skxEnvC))
									(Lsyl (!! lzmOpen d u i v hA hJ) (iand ,(base 2 'anl) (iand
										(iand (iand (Lsyl lzmBitsNat ,(base 2 'anr 'anl 'anl 'anl)) ,(base 2 'anr 'anl 'anl 'anr)) (Lsyl lzmMade (iand anr ,(base 2 'anr 'anl 'anl 'anl))))
										(iand ,(base 2 'anr 'anr 'anl) ,(fst (at 2 1)))))))
								(mpbird (La1i (ax_mp skxNoArgs skxEnvC)) (Lsyl (!! lzmGivesUp h) (iand ,(fst (at 2 1)) ,(base 2 'anr 'anr 'anr))))))))))
		(theorem F pub lz_opens ((I T P X U Y C L M N J B H A K class) (hA #"xSet A") (hN #"xSet N") (hK #"xSet K") (hJ #"xSet J")) opens
			(named '(!! lzmOpens o k d u i v h hA hN hK hJ)))
))
