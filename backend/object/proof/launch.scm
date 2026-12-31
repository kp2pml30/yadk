# The start of the output, up to the first block of the program
(define-library (backend object proof launch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend object proof bodies) F) backend/object/proof/bodies:)
		(prefix (only (backend object proof fresh) F) backend/object/proof/fresh:)
		(prefix (only (backend object proof wraps) F) backend/object/proof/wraps:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/launch"))
		(import-unit F backend/object/proof/bodies:F)
		(import-unit F backend/object/proof/fresh:F)
		(import-unit F backend/object/proof/wraps:F)
		(define str string-append)
		(define Z (num 0))
		(define N1 (num 1))
		(define N2 (num 2))
		(define n64 (num 64))
		# the arena has C octets, between 2^12 and 2^48 by the hypotheses hC, hG and hL
		(define n-size '(xSetN hC))
		(define size-bits '(obl_bits48 (iani hC hL)))
		(define word (pS Z n64))
		(define bit (pS Z N1))
		(define from1 'sxd_from1Set)
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define (front-set x y) `(ax_mp ,(cons-set x (cons-set y Z)) ,from1))
		(define start-args `(obl_argsSetC ,Z (ax_mp ,Z ,from1)))
		(define void-set `(abp_setSet ,Z (xSetP ,Z ,(pS (num 7) Z Z Z Z))))
		(define nowhere-set `(abp_setSet ,Z (xSetP ,Z ,Z)))
		(define block1 `(obl_msSetC ,Z))
		(define (jump-set x y) (pS (num 8) block1 (front-set x y)))

		(def F obl_waits ((C A J class) (dummy m t set)) wff
			#"E. m E. t (((m = mz /\ abp_ybEnv t) /\ yb_at t mz (yb_bv u40) C) /\ A = yb_state m t (yb_let u1 (linux_amd64_mmap mz) J))")
		(define none-code "(yb_let u1 (yb_const u40 mz) (yb_jump (ms mz) (obl_front u1 u1 mz)))")
		(define test-code (str "(yb_let mz (yb_ltu u2 u1) (yb_branch mz " none-code " (yb_jump (ms mz) (obl_front u1 u2 mz))))"))
		(def F obl_arena () class (str "yb_let u2 (yb_add u1 mz) " test-code))
		(define none-set (pS (num 5) N1 (pS Z Z n64 Z) (jump-set N1 N1)))
		(define test-set (pS (num 5) Z (pS N1 (num 3) N2 N1) (pS (num 7) Z none-set (jump-set N1 N2))))

		# --Nothing in, nothing out
		(theorem F obl_noPair ((A class)) #"~ A e. mz" '(mt obl_inNone (ax_mp tru notnot1)))
		(theorem F obl_noRel ((bound a b set) (P (wff a b)) (h #"~ P")) #"relationClass a b P = mz"
			(named '(ax_mp tru (Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ ibid
				(exp @ Lsyl (!! eex a @ !! eex b @ sylc absurd (La1i h) anr) (Lsyl (bi1i relationBit) anr))
				(exp @ sylc absurd (La1i mNoBits) anr)))))
		(theorem F obl_argsNone () #"yb_args mz (sxd_from1 mz) = mz" (named '(!! obl_noRel i v (!! nexi x (mt anr obl_noPair)))))
		(theorem F obl_typesNone () #"yb_types mz = mz" (named '(!! obl_noRel i t (!! nexi x obl_noPair))))
		(theorem F obl_okNone ((G class)) #"yb_argsOk G mz"
			(named '(iani (!! ax_gen i (!! ax_gen x obl_inNone)) (!! ax_gen i (!! ax_gen x (!! ax_gen y obl_inNone))))))
		(theorem F obl_fitsNone () #"obl_fitsEnv mz" (named '(!! ax_gen y (!! ax_gen v obl_inNone))))
		(theorem F obl_namesNone ((L A N class)) #"obl_names L A mz N" (named '(!! ax_gen x (!! ax_gen v obl_inNone))))
		(theorem F obl_upNone () #"obl_up mz mz" (named '(!! ax_gen i (!! ax_gen y (ibii obl_inNone (!! eex x (Lsyl obl_inNone anl)))))))

		# --To the first block, with the arena from R to Q
		(define launching "(((obl_matched X /\\ P = sxd_cons U (sxd_prog (ol_blocks X))) /\\ yb_layout P D) /\\ b ec. yo_start (yod_prog X))")
		(define to " e. obl_expand (yb_step P D) (obl_rel L)")
		(define (store r q) (str "obl_store n mz obl_void L obl_nowhere " r " " q))
		(theorem F obl_startOf ((P class) (b set) (bound k set)) #"b ec. yo_start P -> E. k (pr mz (pr mz k) e. P /\ b = yo_state obl_void mz mz k)"
			(named '(bi1i (!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))))))
		(define jump-is
			(str launching " /\\ ((abp_ybEnv g /\\ (yb_at g X1 (yb_bv u40) R1 /\\ yb_at g X2 (yb_bv u40) Q1)) /\\ " (store "R1" "Q1") ") -> pr (yb_state n g (yb_jump (ms mz) (obl_front X1 X2 mz))) b" to))
		(theorem F obl_launchJump1 ((X P U D L R1 Q1 X1 X2 class) (n g b set) (bound k s t set) (h1 #"xSet X1") (h2 #"xSet X2") (hR #"xSet R1") (hQ #"xSet Q1"))
			jump-is
			(let* ((k-is (at 2 1)) (sides (pth (up 2) 'anl 'anl)) (given (λ path (apply pth (cons (up 2) (cons 'anr path)))))
					(block '(ax_mp obl_argsNone congr_yb_types)) (leads (snd (at 2 2))) (body (pth (at 2 2) 'anl 'anr)))
				`(Lmpd (Lsyl (!! obl_startOf k) anlr) (!! opsElim k (exp
					(Lmpd (Lsyl (!! obl_entersBody s t ,Z ,start-args ,V) (iand (Lsyl (Lsyl anl anll) anl)
							(iand (sylc xElL (sylc xPairEq ,same (sylc xPairEq (La1i (ax_mp (Teqtr ,block obl_typesNone) Teqcom)) ,same)) (Lsyl anl anr))
								(La1i (ax_mp obl_fitsNone obl_fitsArgs)))))
						,(elim '(s t)
							(mps `(obl_entersRun ,block1 sxd_trSet ,(front-set 'h1 'h2))
								`(iand (iand (Lsyl anr ,sides) ,(given 'anl 'anl))
									,(mps `(obl_entersOf ,Z h1 h2 hR hQ)
										`(iand (iand (La1i (iani obl_namesNone obl_upNone)) (iand (La1i (ax_mp obl_okNone (bi2i (ax_mp (iani mEqId sxd_from1Z) congr_yb_argsOk)))) ,(given 'anl 'anl)))
											(iand ,(given 'anl 'anr) (Lsyl anl ,leads)))
										`(Lsyl anr ,leads)))
								(mps 'obl_goodNext
									`(Lsyl (obl_relGood ,void-set ,Z ,start-args ,nowhere-set hR hQ) (iand ,body
										(mEqTrd (Lsyl anr ,k-is) ,(congr 'congr_yo_state same same '(La1i (ax_mp obl_argsNone Teqcom)) (pth (at 2 2) 'anl 'anl)))))
									(given 'anr))))))))))
		(theorem F obl_launchJump ((X P U D L R1 Q1 X1 X2 class) (n g b set) (h1 #"xSet X1") (h2 #"xSet X2") (hR #"xSet R1") (hQ #"xSet Q1")) jump-is
			(named '(obl_launchJump1 h1 h2 hR hQ)))

		# --Runs of 1 op after the other
		(theorem F obl_runDoes ((P L R X F J U Y class) (m g b set) (bound g2 set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ obl_does P L F g m U Y -> A. g2 (g2 = yb_set g X (pr U Y) /\ abp_ybEnv g2 -> pr (yb_state m g2 J) b e. obl_expand (yb_step P L) R) -> pr (yb_state m g (yb_let X F J)) b e. obl_expand (yb_step P L) R"
			`(exp ,(mps '(!! obl_runLet g2 hX hF hJ (xSetP hU hY)) `(iand anll (iand (Lsyl anl anlr) (iand ,(pth 'anlr 'anr 'anl) (La1i (xPairNe hU)))))
				`(Lmpd anr (Lsyl (!! alimd g2 (imim1d (exp (iand anr ,(mps '(obl_setEnv hX hU hY) 'anr '(Lsyl (Lsyl anr anr) anlr) '(Lsyl anr anll)))))) anl)))))
		(define (small n) `(obl_bits48 (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 48)))))
		# what the environment has at the depth D, by the fact i of it that it is one with X set
		(define (here d x t v) `(Lsyl (obl_setHere ,x (xSetP ,t ,v)) ,(fst (at d d))))
		(define (there d x t v a t2 v2 ne old) `(mpbird ,(mps `(obl_setThere ,x (xSetP ,t ,v) ,a (xSetP ,t2 ,v2)) (fst (at d d)) `(La1i ,ne)) ,old))
		(define (envs d) (snd (at d d)))
		(define layout '(Lsyl anr anl))

		(theorem F obl_launchNone ((X P U D L class) (n g b set) (bound g2 set))
			(str "(" launching " /\\ abp_ybEnv g) /\\ n = mz -> pr (yb_state n g " none-code ") b" to)
			(mps `(!! obl_runDoes g2 ,N1 ,(pS Z Z n64 Z) ,(jump-set N1 N1) ,word ,Z) `(iand (iand (Lsyl ,layout anll) anlr) (La1i (ax_mp ,(small 0) (obl_doesConst ,n64 ,Z))))
				`(!! iald g2 (exp ,(let ((p (here 1 N1 word Z)))
					`(Lsyl (obl_launchJump ,N1 ,N1 ,Z ,Z) (iand (Lsyl anll anl) (iand (iand ,(envs 1) (iand ,p ,p))
						(mpbird ,(congr 'congr_obl_store '(Lsyl anr anl) same same same same same same) (La1i obl_unmapped))))))))))
		(theorem F obl_launchTest ((X P U D L class) (n g r q b set) (bound g2 set))
			(str "(" launching " /\\ abp_ybEnv g) /\\ ((yb_at g u2 (yb_bv u40) q /\\ yb_at g u1 (yb_bv u40) r) /\\ (paLT q r /\\ n = mz \\/ ~ paLT q r /\\ " (store "r" "q") ")) -> pr (yb_state n g " test-code ") b" to)
			(let ((case-of (λ (y does run) (mps `(!! obl_runDoes g2 ,Z ,(pS N1 (num 3) N2 N1) ,(pS (num 7) Z none-set (jump-set N1 N2)) ,bit ,y)
						`(iand (iand ,(pth 'anl 'anl 'anl 'anl 'anr),(pth 'anl 'anl 'anr)) ,(mps `(obl_doesLtu ,N2 ,N1 ,V ,V ,y) (pth 'anl 'anr 'anl) does))
						`(!! iald g2 (exp ,(mps `(,run ,Z ,none-set ,(jump-set N1 N2))
							`(iand (iand ,(pth (up 2) 'anl 'anl 'anl 'anr),(envs 2)) ,(here 2 Z bit y))
							(if (eq? y Z)
								`(Lsyl (obl_launchJump ,N1 ,N2 ,V ,V) (iand ,(pth (up 2) 'anl 'anl) (iand (iand ,(envs 2) (iand
									,(there 2 Z bit y N1 word V (ne 1 0) (pth (up 2) 'anr 'anl 'anr)) ,(there 2 Z bit y N2 word V (ne 2 0) (pth (up 2) 'anr 'anl 'anl)))) (Lsyl anr anlr))))
								`(Lsyl (!! obl_launchNone g3) (iand (iand ,(pth (up 2) 'anl 'anl) ,(envs 2)) (Lsyl anr anlr)))))))))))
				`(Lmpd (Lsyl anr anr) (eord (exp ,(case-of N1 `(orld (iand (Lsyl anl anr) ,same)) 'obl_runBranch1)) (exp ,(case-of Z `(orrd (iand (Lsyl anl anr) ,same)) 'obl_runBranch0))))))

		# --The arena that `mmap` gives
		(theorem F obl_endBelow ((Q class)) #"pNat Q -> ~ paLT u800000000000 Q -> paLT Q u1000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F obl_endAfter ((C R Q class)) #"pNat R /\ (pNat C /\ pNat Q) -> pAdd R C = Q -> ~ paLT Q R" (proof (by lia :cert ((0 1)))))
		(define mapped "linux_amd64_mmapRel m C r n")
		(define add-set (pS N1 Z N1 Z))
		(theorem F obl_launchAdd ((C X P U D L class) (m n g r b set) (bound q g2 set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str "((" launching " /\\ abp_ybEnv g) /\\ m = mz) /\\ ((yb_at g u1 (yb_bv u40) r /\\ yb_at g mz (yb_bv u40) C) /\\ " mapped ") -> pr (yb_state n g obl_arena) b" to)
			(let* ((run (λ (d does after) (mps `(!! obl_runDoes g2 ,N2 ,add-set ,test-set ,word ,V)
							`(iand (iand ,(pth (up d) 'anl 'anl 'anl 'anl 'anr) ,(pth (up d) 'anl 'anl 'anr)) ,does)
							`(!! iald g2 (exp ,(let ((k (+ d 1)))
								`(Lsyl (!! obl_launchTest g3) (iand (iand ,(pth (up k) 'anl 'anl 'anl) ,(envs k))
									(iand (iand ,(here k N2 word V) ,(there k N2 word V N1 word V (ne 1 2) (pth (up k) 'anr 'anl 'anl))) ,(after k))))))))))
					(ats (λ (d) (pth (up d) 'anr 'anl))))
				(named `(Lmpd (Lsyl anr anr) (eord
					(exp (Lmpd (Lsyl (!! obl_errorWraps q hC hG hL) (Lsyl anl anr)) (!! opsElim q (exp
						,(run 2 (mps `(obl_doesWrap ,N1 ,Z ,V ,n-size ,V) (ats 2) '(Lsyl anl anr))
							(λ (k) `(orld (iand ,(snd (at k 2)) (mEqTrd ,(snd (at k 1)) ,(pth (up k) 'anl 'anr))))))))))
					(exp (!! opsUseNat q (sylc pAddNat ,(pth 'anr 'anl 'anl 'anl) (La1i hC))
						,(let* ((mm (λ (k) (at k 1))) (r-nat (λ (k) (pth (mm k) 'anl 'anl 'anl))) (sum (λ (k) `(opsSym ,(snd (at k 2)))))
								(top (λ (k) `(mpbid (noteqd (Lsyl ordLtCongR ,(sum k))) ,(pth (mm k) 'anl 'anr)))))
							(run 2 (mps `(obl_doesAdd ,N1 ,Z ,V ,n-size ,V) (ats 2)
									`(iand ,(sum 2) (Lsyl obl_bits48 (iand (Lsyl indNatCv ,(fst (at 2 2))) (sylc obl_endBelow (Lsyl indNatCv ,(fst (at 2 2))) ,(top 2))))))
								(λ (k) `(orrd (iand (sylc obl_endAfter (iand ,(r-nat k) (iand (La1i hC) (Lsyl indNatCv ,(fst (at k 2))))) ,(sum k))
									(sylc (obl_mapped ,n-size) (iand (iand ,(r-nat k) (La1i hC)),(pth (mm k) 'anl 'anr))
										(iand (mEqTrd ,(pth (mm k) 'anr 'anr) ,(congr 'congr_seq_write (pth (up k) 'anl 'anr) same same same)) ,(sum k)))))))))))))))

		# --The step of `mmap`
		(define mmap-set (pS (num 4) N2 Z))
		(define arena-set (pS (num 5) N2 add-set test-set))
		(theorem F obl_launched1 ((C X P U D L class) (a e c b set) (bound m t e2 r2 v n c2 r g k1 x1 f1 j1 r1 set)
				(hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str launching " -> obl_waits C a obl_arena -> pr a (pr e c) e. yb_step P D -> e = mz /\\ pr c b" to)
			(let* ((base (up 5)) (waits (pth base 'anr)) (env (pth waits 'anl 'anl 'anr)) (size-at (pth waits 'anl 'anr)) (g-is (at 5 5)) (facts (at 5 4))
					(ends `(xInjD ,V ,V ,V ,V ,(at 5 1))) (rel (pth facts 'anl 'anr)) (val (pS word V)))
				(define count-is (mps `(obl_oneAt ,Z ,word ,V ,n-size) `(Lsyl anl ,env) (pth facts 'anl 'anl) size-at))
				(define rel-is `(mpbid ,(congr 'congr_linux_amd64_mmapRel same count-is same same) ,rel))
				(define env-up (mps `(obl_setEnv ,N1 ,word ,V) g-is `(Lsyl anl (Lsyl obl_bitsWord (sylc obl_mmapBits (La1i ,size-bits) ,rel-is))) env))
				(define state-is
					`(mEqTrd ,(snd ends) (mEqTrd ,(pth (at 5 2) 'anr 'anr)
						,(congr 'congr_yb_state same `(mEqTrd ,(congr 'congr_yb_set same same (snd facts)) (opsSym ,g-is)) same))))
				(define goes-on
					(mps '(!! obl_launchAdd q9 g9 hC hG hL) `(iand (iand (iand ,(pth base 'anl 'anl 'anl) ,env-up) ,(pth waits 'anl 'anl 'anl))
						(iand (iand (Lsyl (obl_setHere ,N1 ,val) ,g-is)
							(mpbird ,(mps `(obl_setThere ,N1 ,val ,Z (xSetP ,word ,n-size)) g-is `(La1i ,(ne 0 1))) ,size-at)) ,rel-is))))
				`(exp (exp (Lmpd anlr (!! opsElim m (!! opsElim t (exp
					(Lmpd (sylc (!! obl_letOutcome k1 x1 f1 j1 r1 e2 r2 v n ,N1 ,mmap-set ,arena-set) (La1i tru) (sylc xElL (Lsyl xEq1 (Lsyl anr anr)) anlr))
						(!! opsElim e2 (!! opsElim r2 (obl_leftIn ,(elim '(v n)
							`(Lmpd (Lsyl (!! obl_mmapOf c2 r ,Z) ,(fst (at 2 2))) (obl_leftIn ,(elim '(c2 r)
								`(!! opsUse g (La1i (abp_setSet ,V (xSetP ,N1 ,val)))
									(iand (mEqTrd ,(fst ends) ,(at 5 3)) (sylc xElL (Lsyl xEq1 (opsSym ,state-is)) ,goes-on)))))))))))))))))))
		(theorem F pub obl_launched ((C X P U D L class) (a e c b set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str launching " -> obl_waits C a obl_arena -> pr a (pr e c) e. yb_step P D -> e = mz /\\ pr c b" to) (named '(obl_launched1 hC hG hL)))

		(define waits-is '(and (and (and (= m1 (mz)) (abp_ybEnv t1)) (yb_at t1 (mz) T SIZE)) (= a1 (yb_state m1 t1 K))))
		(theorem F obl_mmapOp ((C P D M M2 class) (g r set) (hC #"pNat C"))
			#"yb_at g mz (yb_bv u40) C /\ linux_amd64_mmapRel M C r M2 -> yb_op P D (linux_amd64_mmap mz) g M (pr (yb_bv u40) r) M2 mz"
			(of-names `((c1 ,n-size)) '(imp (and (yb_at G N T c1) (linux_amd64_mmapRel M c1 r M2)) OP) `(obl_ybMmap ,Z)))
		(theorem F obl_waitsGo1 ((C P D J class) (a set) (bound m t r p set) (hC #"pNat C") (hJ #"xSet J")) #"obl_waits C a J -> ~ run_ub (yb_step P D) a"
			(named `(!! eex m (!! eex t (Lmpd (La1i (!! obl_mmapCan r)) (!! opsElim r (exp (Lsyl (!! obl_canStep p) ,(with-names `((e1 ,Z)) (λ (e-lf e-eq)
				(put-names '() `((p ,(pS V V `(abp_setSet ,V (xSetP ,N1 ,(pS word V))) 'hJ))) (λ (lf eq) (lf '(wcel (pr a p) S)
					`(sylc xElL (Lsyl xEq1 (opsSym ,(pth (up 2) 'anr))) (Lsyl (obl_stepLetC ,N1 ,mmap-set hJ ,(pS word V))
						(iand ,(e-lf '(yb_op P1 D1 F1 G1 M1 V1 M2 e1) '(Lsyl (obl_mmapOp hC) (iand (Lsyl anlr anl) anr))) (La1i obl_wordNz)))))))))))))))))
		(theorem F pub obl_waitsGo ((C P D J class) (a set) (hC #"pNat C") (hJ #"xSet J")) #"obl_waits C a J -> ~ run_ub (yb_step P D) a" (named '(obl_waitsGo1 hC hJ)))
		(def F obl_waitsIn ((C J R class) (b set) (dummy a set)) wff #"A. a (obl_waits C a J -> pr a b e. R)")
		(theorem F obl_waitsAt ((C J R class) (b set) (bound a set)) #"obl_waitsIn C J R b -> obl_waits C a J -> pr a b e. R" (named '(!! eal a)))
		(theorem F obl_launchTo1 ((C P D R J class) (s b set) (bound a m g g2 set) (hC #"pNat C") (hL #"paLT C u1000000000000") (hJ #"xSet J"))
			#"yb_layout P D -> s = yb_state mz mz (yb_let mz (yb_const u40 C) (yb_let u1 (linux_amd64_mmap mz) J)) -> obl_waitsIn C J R b -> pr s b e. obl_expand (yb_step P D) R"
			(let* ((after (pS (num 5) N1 mmap-set 'hJ)) (state (pS V V after)))
				`(exp (exp (!! opsUse m (La1i ,Z) (!! opsUse g (La1i ,Z)
					(sylc xElL (Lsyl xEq1 (opsSym (mEqTrd ,(pth (up 2) 'anl 'anr) ,(congr 'congr_yb_state `(opsSym ,(at 2 1)) '(opsSym anr) same))))
						,(mps `(!! obl_runDoes g2 ,Z ,(pS Z Z n64 n-size) ,after ,word ,n-size)
							`(iand (iand ,(pth (up 2) 'anl 'anl) (mpbird ,(congr 'congr_abp_ybEnv 'anr) (La1i abpD_envMz))) (La1i (ax_mp ,size-bits (obl_doesConst ,n64 ,n-size))))
							`(!! iald g2 (exp (Lsyl (obl_runEnd ,state) (!! opsUse a (La1i ,state) (sylc xElL (Lsyl xEq1 anr)
								,(mps '(!! obl_waitsAt a) (pth (up 4) 'anr) (put-names '() `((m1 ,V) (t1 ,V)) (λ (lf eq) (lf waits-is
									`(iand (iand (iand ,(at 4 1) ,(snd (at 4 3))) (Lsyl ,(here 3 Z word n-size) anl)) anr))))))))))))))))))
		(theorem F pub obl_launchTo ((C P D R J class) (s b set) (hC #"pNat C") (hL #"paLT C u1000000000000") (hJ #"xSet J"))
			#"yb_layout P D -> s = yb_state mz mz (yb_let mz (yb_const u40 C) (yb_let u1 (linux_amd64_mmap mz) J)) -> obl_waitsIn C J R b -> pr s b e. obl_expand (yb_step P D) R"
			(named '(obl_launchTo1 hC hL hJ)))
		))
