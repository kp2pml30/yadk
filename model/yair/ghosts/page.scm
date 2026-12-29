(define-library (model yair ghosts page)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (model yair bottom access) inj pS ne sel pow2-num)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model yair ghosts map) F) model/yair/ghosts/map:)
		(prefix (only (model yair ghosts call) F) model/yair/ghosts/call:)
		(prefix (only (model yair ghosts swap) F) model/yair/ghosts/swap:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/page"))
		(import-unit F model/yair/ghosts/map:F)
		(import-unit F model/yair/ghosts/call:F)
		(import-unit F model/yair/ghosts/swap:F)
		(import-unit F logic/word/lia:F)
		(def F ex_pageWork () class
			#"yb_do (mem_raw_store u2 u8 u1) (yb_let (Tb1 u2) (mem_raw_load u2 u8) (yb_do (mem_raw_forget u2 u1) (linux_amd64_exit (Tb1 u2))))")
		(def F ex_pageTest () class
			#"yb_let (Tb1 u1) (yb_const u40 u800000000000) (yb_let u4 (yb_ltu (Tb1 u1) u2) (yb_branch u4 (linux_amd64_exit u2) ex_pageWork))")
		(def F ex_pageBody () class #"yb_let u1 (yb_const u40 u1000) (yb_let u2 (linux_amd64_mmap u1) ex_pageTest)")
		(def F ex_page () class #"yg_just (pr mz (pr mz ex_pageBody))")
		(define V 'yg_setS)
		(define (n k) (list 'yg_setN (bkM-nat k)))
		(define limit (expt 2 47))
		(define words (expt 2 64))

		# The bodies as sets
		(define (set-exit k) (pS (n 4) (n 3) (n k)))
		(define set-forget (pS (n 6) (pS (n 2) (n 2) (n 2) (n 1)) (set-exit 5)))
		(define set-load (pS (n 5) (n 5) (pS (n 2) (n 0) (n 2) (n 8)) set-forget))
		(theorem F ex_setWork () #"yg_set ex_pageWork" (pS (n 6) (pS (n 2) (n 1) (n 2) (n 8) (n 1)) set-load))
		(theorem F ex_setArms () #"yg_set (yb_branch u4 (linux_amd64_exit u2) ex_pageWork)" (pS (n 7) (n 4) (set-exit 2) 'ex_setWork))
		(theorem F ex_setLess () #"yg_set (yb_ltu (Tb1 u1) u2)" (pS (n 1) (n 3) (n 3) (n 2)))
		(theorem F ex_setDecide () #"yg_set (yb_let u4 (yb_ltu (Tb1 u1) u2) (yb_branch u4 (linux_amd64_exit u2) ex_pageWork))" (pS (n 5) (n 4) 'ex_setLess 'ex_setArms))
		(theorem F ex_setTest () #"yg_set ex_pageTest" (pS (n 5) (n 3) (pS (n 0) (n 0) (n 64) (n limit)) 'ex_setDecide))
		(theorem F ex_setMap () #"yg_set (yb_let u2 (linux_amd64_mmap u1) ex_pageTest)" (pS (n 5) (n 2) (pS (n 4) (n 2) (n 1)) 'ex_setTest))
		(theorem F ex_setBody () #"yg_set ex_pageBody" (pS (n 5) (n 1) (pS (n 0) (n 0) (n 64) (n 4096)) 'ex_setMap))

		# Numbers
		(define (word-bits k)
			`(iani (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))) (iani ,(bkM-nat k) (mpbir (ordLtCongR ,(pow2-num 64)) ,(bkM-lt k words)))))
		(theorem F ex_bitsLength () #"yb_bits u40 u1000" (word-bits 4096))
		(theorem F ex_bitsLimit () #"yb_bits u40 u800000000000" (word-bits limit))
		(theorem F ex_errorHigh ((R E A B C D class))
			#"((pNat R /\ pNat E) /\ ((pNat A /\ pNat B) /\ (pNat C /\ pNat D))) /\ ((pAdd R E = B /\ paLT E C) /\ (pAdd A C = D /\ paLT D B)) -> paLT A R" (proof (by lia :cert ((1 1) (3 1) (0 -1) (2 1)))))
		(theorem F ex_pageLow ((R A C class)) #"(pNat R /\ (pNat A /\ pNat C)) /\ ~ paLT A (pAdd R C) -> ~ paLT A R" (proof (by lia :cert ((0 1)))))
		(theorem F ex_wordFits ((R A B C K class))
			#"((pNat R /\ (pNat A /\ pNat B)) /\ (pNat C /\ pNat K)) /\ ((paLT A B /\ paLT K C) /\ ~ paLT A (pAdd R C)) -> ~ paLT B (pAdd R K)" (proof (by lia :cert ((2 1) (1 1) (0 1)))))
		(theorem F ex_errorAbove ((R class)) #"linux_amd64_error R -> paLT u800000000000 R"
			`(imp (Lcom12 (!! eex e (Lcom12 (exp (Lsyl ex_errorHigh (iand
				(iand (iand anl (Lsyl indNatCv ,(sel 'anr 'anl 'anl 'anl)))
					(La1i (iani (iani ,(bkM-nat limit) ,(bkM-nat words)) (iani ,(bkM-nat 4096) ,(bkM-nat (+ limit 4096))))))
				(iand (iand ,(sel 'anr 'anr) ,(sel 'anr 'anl 'anl 'anr)) (La1i (iani ,(bkM-add limit 4096) ,(bkM-lt (+ limit 4096) words))))))))))))

		# The page as a word and the rest of it
		(define (trans x y) `(ax_mp ,y (ax_mp ,x sp_leTrans)))
		(theorem F ex_back ((A B C class)) #"sp_le (yg_and A (yg_and B C)) (yg_and (yg_and A B) C)"
			(trans 'sp_comm (trans 'sp_assoc (trans 'sp_comm (trans 'sp_assoc 'sp_comm)))))
		(theorem F ex_cut ((A B C Q class)) #"sp_le A (yg_and B C) -> sp_le (yg_and A Q) (yg_and B (yg_and C Q))"
			'(sylc sp_leTrans (sylc sp_mono Lid (La1i sp_leId)) (La1i sp_assoc)))
		(theorem F ex_glue ((A B C Q class)) #"sp_le (yg_and B C) A -> sp_le (yg_and B (yg_and C Q)) (yg_and A Q)"
			'(sylc sp_leTrans (La1i ex_back) (sylc sp_mono Lid (La1i sp_leId))))
		(theorem F ex_rangeC ((P L R A B W X Q G J class) (n set))
			#"A = B /\ W = X -> (yg_ok P L n (yg_and (yg_range yg_all R A W) Q) G J <-> yg_ok P L n (yg_and (yg_range yg_all R B X) Q) G J)" (proof (by congr)))
		(theorem F ex_zerosC ((A B class)) #"A = B -> seq_rep mz A = seq_rep mz B" (proof (by congr)))
		(theorem F ex_lengthC ((W A B class)) #"A = B -> (bytes_seq W A <-> bytes_seq W B)" (proof (by congr)))
		(define sum (bkM-add 8 4088))
		(define size8 '(ax_mp mEqId orr))
		(define zeros `(ax_mp ,(bkM-nat 4088) yg_zeros))
		(define octets `(mpbi (ax_mp ,sum ex_lengthC) (ax_mp ,zeros (ax_mp (ax_mp (mpbir (ax_mp exw_64 exw_bitsC) ex_bitsLength) (ax_mp ,size8 mem_raw_leSeq)) bytes_catSeq))))

		# What the name KEY has, with the proof that its value is a set, after the name K is set
		(define (old key k set-of p) `(Lmpd ,p (Lmpd (La1i ,(ne key k)) (Lsyl yb_atOld (iand (La1i ,(n key)) ,set-of)))))
		(define set-length '(La1i (ax_mp ex_bitsLength yg_wordSet)))
		(define set-limit '(La1i (ax_mp ex_bitsLimit yg_wordSet)))
		(define (set-word p) `(Lsyl yg_prSet (Lsyl yg_natSet ,p)))
		(define (put k env set-of) `(Lsyl yg_envPut (iand ,env (iand (La1i ,(n k)) ,set-of))))
		(define (new k set-of) `(Lsyl yb_atNew (iand (La1i ,(n k)) ,set-of)))
		(theorem F ex_workOk ((P L Q G R class) (bound n set))
			#"((finiteNat n /\ yg_env G) /\ (yb_at G u1 (yb_bv u40) u1000 /\ yb_at G u2 (yb_bv u40) R)) /\ (pNat R /\ ~ paLT u800000000000 (pAdd R u1000)) -> yg_ok P L n (yg_and (yg_range yg_all R u1000 (seq_rep mz u1000)) Q) G ex_pageWork"
			(lets
				((fin (sel 'anl 'anl 'anl)) (env (sel 'anl 'anl 'anr)) (at1 (sel 'anl 'anr 'anl)) (at2 (sel 'anl 'anr 'anr)) (nat-r (sel 'anr 'anl))
					(env5 (put 5 env set-length)) (sets (λ (a b c) `(La1i (iani ,a (iani ,b ,c)))))
					(exit `(Lmpd ,(new 5 set-length) (Lmpd (iand ,env5 (La1i (iani ,(n 5) ,(n 4096)))) (Lsyl (!! yg_okExit n) ,fin))))
					(forget `(Lmpd ,exit (Lmpd (iand (iand ,(old 2 5 (set-word nat-r) at2) ,(old 1 5 set-length at1)) (iand ,nat-r (La1i ,octets)))
						(Lmpd (iand ,env5 ,(sets (n 2) (n 1) (set-exit 5))) (Lsyl (!! yg_okForget n) ,fin)))))
					(whole `(sylc yg_okLe (La1i (ax_mp (ax_mp ,zeros yg_wordRange) ex_glue)) (mpbird (La1i (ax_mp (iani ,sum mEqId) ex_rangeC)) ,forget)))
					(load `(sylc exw_load (iand (iand (iand ,fin ,env) ,(sets (n 2) (n 5) set-forget)) (iand (La1i yg_allShare) ,at2)) ,whole))
					(store `(sylc exw_store (iand (iand (iand ,fin ,env) ,(sets (n 2) (n 1) set-load)) (iand (iand ,at2 ,at1) (La1i ex_bitsLength))) ,load))
					(fits `(Lsyl ex_wordFits (iand (iand (iand ,nat-r (La1i (iani ,(bkM-nat limit) ,(bkM-nat words)))) (La1i (iani ,(bkM-nat 4096) ,(bkM-nat 8))))
						(iand (La1i (iani ,(bkM-lt limit words) ,(bkM-lt 8 4096))) ,(sel 'anr 'anr))))))
				`(mpbid (La1i (ax_mp (iani ,sum (ax_mp ,sum ex_zerosC)) ex_rangeC))
					(sylc yg_okLe (Lsyl ex_cut (Lsyl yg_rangeWord (iand (iand ,nat-r ,fits) (La1i (iani ,size8 ,(bkM-nat 4088)))))) ,store))))

		# The test. `Z` is the value of the name 4
		(theorem F ex_giveC ((P L Q G X V W J class) (n set)) #"V = W -> (yg_ok P L n Q (yb_set G X V) J <-> yg_ok P L n Q (yb_set G X W) J)" (proof (by congr)))
		(theorem F ex_giveOk ((P L Q G X F J W class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set X /\ (yg_set F /\ yg_set J)) -> yg_gives P L G F (yg_just W) -> yg_ok P L n Q (yb_set G X W) J -> yg_ok P L n Q G (yb_let X F J)"
			`(exp (exp (exp (Lmpd (!! iald v (exp (mpbird (Lsyl ex_giveC (Lsyl (bi1i yg_justAt) anr)) anlr))) (Lmpd ,(at 3 2) (Lmpd ,(at 3 1) (Lsyl (!! yg_okLet n v) ,(up 3)))))))))
		(theorem F ex_oneOrZero ((X Y Z class)) #"paLT X Y /\ Z = u1 \/ ~ paLT X Y /\ Z = mz -> Z = u1 \/ Z = mz" '(eori (orld anr) (orrd anr)))
		(theorem F ex_testOk ((P L Q G R Z class) (bound n set))
			#"(((finiteNat n /\ yg_env G) /\ yb_at G u2 (yb_bv u40) R) /\ pNat R) /\ (paLT u800000000000 R /\ Z = u1 \/ ~ paLT u800000000000 R /\ Z = mz) -> (Z = mz -> yg_ok P L n Q (yb_set (yb_set G (Tb1 u1) (pr (yb_bv u40) u800000000000)) u4 (pr (yb_bv u1) Z)) ex_pageWork) -> yg_ok P L n Q G ex_pageTest"
			(lets
				((h (sel 'anl 'anl)) (fin (sel h 'anl 'anl 'anl)) (env (sel h 'anl 'anl 'anr)) (at2 (sel h 'anl 'anr)) (nat-r (sel h 'anr)) (less (sel 'anl 'anr))
					(set-r (set-word nat-r)) (set-z `(Lsyl yg_prSet (Lsyl yg_lessSet ,less)))
					(env3 (put 3 env set-limit)) (at23 (old 2 3 set-r at2)) (env4 (put 4 env3 set-z)) (at24 (old 2 4 set-r at23))
					(exit `(Lmpd ,at24 (Lmpd (iand ,env4 (iand (La1i ,(n 2)) (Lsyl yg_natSet ,nat-r))) (Lsyl (!! yg_okExit n) ,fin))))
					(branch `(Lmpd anr (Lmpd (exp (Lsyl ,exit anl)) (Lmpd (iand ,(new 4 set-z) (Lsyl ex_oneOrZero ,less))
						(Lmpd (iand ,env4 (La1i (iani ,(n 4) (iani ,(set-exit 2) ex_setWork)))) (Lsyl (!! yg_okBranch n) ,fin))))))
					(gives `(Lmpd ,less (Lmpd (iand ,(new 3 set-limit) ,at23)
						(Lsyl yg_givesLtu (iand ,env3 (iand (La1i (iani ,(n 3) ,(n 2))) (iand (La1i ,(n limit)) (Lsyl yg_natSet ,nat-r))))))))
					(decide `(Lmpd ,branch (Lmpd ,gives (Lmpd (iand ,env3 (La1i (iani ,(n 4) (iani ex_setLess ex_setArms)))) (Lsyl (!! ex_giveOk n) ,fin))))))
				`(exp (Lmpd ,decide (Lmpd (La1i ex_bitsLimit) (Lmpd (iand ,env (La1i (iani ,(n 3) ex_setDecide))) (Lsyl (!! yg_okConst n) ,fin)))))))

		# The body. An error is above the limit and a page ends below it, so the word of the name 2 tells which of the 2 it is
		(theorem F ex_bodyOk ((P L Q G class) (bound n set)) #"finiteNat n /\ yg_env G -> yg_ok P L n Q G ex_pageBody"
			(lets
				((env1 (λ (p) (put 1 p set-length)))
					# with a result `r` that is an error or a page: both say first that it is a number
					(nat-r (fst 'anr)) (set-r (set-word nat-r)) (env2 (put 2 (env1 (snd 'anl)) set-r)) (at2 (new 2 set-r))
					(start `(iand (iand (iand ,(fst 'anl) ,env2) ,at2) ,nat-r))
					(error `(sylc (!! ex_testOk n) (iand ,start (orld (iand (Lsyl ex_errorAbove anr) (La1i mEqId)))) (La1i (sylc absurd (La1i ,(ne 1 0)) Lid))))
					(low `(Lsyl ex_pageLow (iand (iand ,nat-r (La1i (iani ,(bkM-nat limit) ,(bkM-nat 4096)))) (Lsyl anr anr))))
					(z-set `(La1i ,(pS (pS (n 0) (n 1)) (n 0))))
					(over (λ (key set-of p) (old key 4 set-of (old key 3 set-of p))))
					(work `(Lsyl (!! ex_workOk n) (iand (iand (iand ,(fst 'anl) ,(put 4 (put 3 env2 set-limit) z-set))
						(iand ,(over 1 set-length (old 1 2 set-length (new 1 set-length))) ,(over 2 set-r at2))) anr)))
					(page `(sylc (!! ex_testOk n) (iand ,start (orrd (iand ,low (La1i mEqId)))) (exp (Lsyl ,work anl)))))
				(named `(Lmpd (Lmpd (!! iald r (exp ,page)) (Lmpd (!! iald r (exp ,error)) (Lmpd (iand ,(new 1 set-length) (La1i ,(bkM-nat 4096)))
						(Lmpd (iand ,(env1 'anr) (La1i (iani ,(n 2) (iani ,(n 1) ex_setTest)))) (Lsyl (!! yg_okMmap n r) anl)))))
					(Lmpd (La1i ex_bitsLength) (Lmpd (iand anr (La1i (iani ,(n 1) ex_setMap))) (Lsyl (!! yg_okConst n) anl)))))))
		(theorem F ex_bodyAt ((P L Q class) (n g set)) #"finiteNat n /\ yg_env g -> yg_ok P L n Q g ex_pageBody"
			`(Lsyl (!! yg_okSteps m) (!! iald m (exp (Lsyl (!! ex_bodyOk m) (iand (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anll) anlr))))))

		# The program. All may enter its block
		(theorem F ex_pageIn () #"pr mz (pr mz ex_pageBody) e. ex_page" `(ax_mp ,(pS (n 0) (n 0) 'ex_setBody) yg_justI))
		(theorem F ex_pageC ((P L Q G K J class) (n set)) #"K = J -> (yg_ok P L n Q G K <-> yg_ok P L n Q G J)" (proof (by congr)))
		(theorem F ex_pageBlocks ((L class)) #"yg_blocks ex_page L ex_any"
			(named `(!! ax_gen n (!! ax_gen b (!! ax_gen s (!! ax_gen k (!! ax_gen g (mpbird
				(Lsyl ex_pageC ,(snd (inj V V (n 0) 'ex_setBody (snd (inj V (pS V V) (n 0) (pS (n 0) 'ex_setBody) '(Lsyl yg_justE (Lsyl anr anl)))))))
				(Lsyl ex_bodyAt (iand (Lsyl anl anl) ,(sel 'anr 'anl 'anl)))))))))))
		(theorem F ex_pageOpens ((n set)) #"yg_enters n sp_emp mz (yg_of ex_any mz)"
			(named `(!! ax_gen j (!! ax_gen h (a1i (mpbir (ax_mp ,(pS V (n 0) V) yg_ofAt) (ax_mp ,(pS (n 0) V (n 0) V) ex_anyI)))))))
		(theorem F pub ex_pageStarts ((bound s set)) #"E. s s ec. yb_start ex_page"
			`(ax_mp ex_setBody (!! opsUse k Lid (!! opsUse t (La1i ,(pS (n 0) (n 0) V)) (!! put s (exp (mpbird (Lsyl yg_isC anl)
				(Lsyl (Lsyl (!! ex_startI k) (Lsyl (!! iex k) (iand (sylc yg_elL (Lsyl yg_prEq2 (Lsyl yg_prEq2 (opsSym anlr))) (La1i ex_pageIn)) anr))) anr))))))))

		# A layout: block 0 has the word 0
		(define here `(ax_mp ,(pS (n 0) (n 0)) yg_justI))
		(define (parts p) (inj V V (n 0) (n 0) `(Lsyl yg_justE ,p)))
		(define (body p) (snd (inj V V (n 0) (pS (n 0) 'ex_setBody) `(Lsyl yg_justE ,p))))
		(define word '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)))
		(theorem F ex_pageLayout () #"yb_layout ex_page (yg_just (pr mz mz))"
			(named `(iani (iani
				(!! ax_gen b (!! ax_gen d (!! opsUse z (La1i ,(n 0)) (!! put w (exp (iand
					(sylc yg_elL (sylc yg_prEq (opsSym ,(fst (inj V V (n 0) (pS (n 0) 'ex_setBody) '(Lsyl yg_justE (Lsyl anl anr))))) (opsSym ,word)) (La1i ,here))
					(lit_belowRep (La1i pZeroNat) (La1i ,(bkM-lt 0 words)) ,word)))))))
				(!! ax_gen b (!! ax_gen c (!! ax_gen d (exp (mEqTrd ,(snd (parts 'anl)) (opsSym ,(snd (parts 'anr)))))))))
				(!! ax_gen b (!! ax_gen c (!! ax_gen w (!! ax_gen d (!! ax_gen e (exp (exp (exp (mEqTrd ,(body 'anlr) (opsSym ,(body 'anr))))))))))))))
		(theorem F ex_layoutC ((P L K class)) #"L = K -> (yb_layout P L <-> yb_layout P K)" (proof (by congr)))
		(theorem F pub ex_pagePlaced ((bound l set)) #"E. l yb_layout ex_page l"
			`(ax_mp (ax_mp ,(pS (n 0) (n 0)) yg_justSet) (!! eximi l (mpbird (Lsyl ex_layoutC Lid) (La1i ex_pageLayout)))))
		(theorem F pub ex_pageOk ((L class) (s k t set)) #"yb_layout ex_page L -> s ec. yb_start ex_page -> foldVal s (yg_go ex_page L) k t -> ~ run_ub (yb_step ex_page L) t"
			'(Lmpd (La1i (!! ax_gen n (a1i ex_pageOpens))) (Lsyl (!! yg_program n) (iand Lid (La1i ex_pageBlocks)))))
))
