# What the pass writes at a new object, as the terms of the proof
(define-library (frontend lisp lower proof written)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) refl sym tr fst snd)
		(only (frontend lisp push letters) mp* is-nat value)
		(only (frontend sx baseline proof tac) at up pth note case-ex)
		(only (frontend lisp source machine) flat)
		(prefix (only (bootstrap sx-compiler decode nat lsum) F) bootstrap/sx-compiler/decode/nat/lsum:)
		(prefix (only (frontend lisp lower proof terms) F) frontend/lisp/lower/proof/terms:)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/written"))
		(import-unit F frontend/lisp/lower/proof/terms:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lsum:F)
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(is-nat n)))
		(define (val n) `(La1i ,(value n)))
		(define (all . ps) (foldr (λ (p q) (if q `(iand ,p ,q) p)) #false ps))
		(define (inc-ty p) `(Lsyl nat_incTy ,p))
		(define (inc-is p is) (tr `(Lsyl sxa_incV ,p) `(Lsyl Tsuceq ,is)))

		# -- The free names
		(theorem F lzkThree ((N class)) #"pNat N -> pAdd (Tb1 u1) N = pAdd N (Tb1 u1)" (proof (by lia)))
		(theorem F lzkAddC ((A B N class)) #"A = B -> pAdd A N = pAdd B N" (proof (by congr)))
		(theorem F pub lz_toFree ((N class)) #"sx_isNat N -> natv (s_lz_to N) = lz_free (natv N)"
			(tr (mp* 'sxa_addV (nat 3) 'Lid) (tr `(Lsyl lzkAddC ,(val 3)) '(Lsyl lzkThree natvNat))))
		(define (to-ty p) `(Lsyl ,(mp* 's_lz_toTy 'Lid) ,p))
		(define (to-is p) `(Lsyl lz_toFree ,p))

		# -- The writes
		(define (num-is x-nat c-nat k-ty k-is)
			(tr `(Lsyl lzhNum (iand (iand ,x-nat ,c-nat) ,k-ty)) `(Lsyl lzhLetC ,(all refl refl k-is))))
		(define (do-ty op) (mp* 'sx_isOTerm_oDo op 'anr))
		(define (do-is op is) (tr (mp* 'yod_termDo op 'anr) `(Lsyl lzhDoC ,(all is refl))))
		(define (let-is x op k x-is op-is k-is) (tr (mp* 'yod_termLet x op k) `(Lsyl lzhLetC ,(all x-is op-is k-is))))
		(define nat-i '(Lsyl anl (Lsyl anl anl)))
		(define nat-y '(Lsyl anr (Lsyl anl anl)))
		(define nat-x '(Lsyl anr anl))
		(define set-op (mp* 'sx_isOOp_oSet (nat 1) nat-x nat-y))
		(theorem F pub lz_writtenSet ((I Y X K class))
			#"((sx_isNat I /\ sx_isNat Y) /\ sx_isNat X) /\ sx_isOTerm K -> yod_term (s_lz_set (sx_B1 sx_Z) I Y X K) = lz_setSlot (natv X) (natv I) (natv Y) (yod_term K)"
			(num-is nat-x nat-i (do-ty set-op) (do-is set-op (tr '(La1i yod_opSetSlot) `(Lsyl lzhPutC ,(all (val 1) refl refl))))))
		(theorem F lzkValC ((N A B class)) #"A = B -> yb_const N A = yb_const N B" (proof (by congr)))
		(theorem F lzkSetC ((F2 G I J Y Z K class)) #"F2 = G /\ (I = J /\ Y = Z) -> lz_setSlot F2 I Y K = lz_setSlot G J Z K" (proof (by congr)))

		(define nat-a '(Lsyl anl anl))
		(define nat-n '(Lsyl anr anl))
		(define free (to-ty nat-n))
		(define free-is (to-is nat-n))
		(define next (inc-ty free))
		(define next-is (inc-is free free-is))
		(define store-op (mp* 'sx_isOOp_oStore (nat 8) (nat 1) free next))
		(theorem F pub lz_writtenTag ((W N K class))
			#"(sx_isNat W /\ sx_isNat N) /\ sx_isOTerm K -> yod_term (s_lz_tag (sx_B1 sx_Z) W (s_lz_to N) (nat_inc (s_lz_to N)) K) = lz_tag (natv N) (natv W) (yod_term K)"
			(tr (num-is free (nat 0) (mp* 's_lz_numTy next nat-a (do-ty store-op))
					(num-is next nat-a (do-ty store-op)
						(do-is store-op (tr '(La1i yod_opStore) `(Lsyl lzhStoreC (iand ,(all (val 8) (val 1)) ,(all free-is next-is)))))))
				`(Lsyl lzhLetC ,(all free-is `(Lsyl lzkValC ,(val 0)) `(Lsyl lzhLetC ,(all next-is refl refl))))))
		(define set-0 (mp* 's_lz_setTy (nat 1) (nat 0) next free 'anr))
		(define any-op (mp* 'sx_isOOp_oToAny free))
		(theorem F lzkAnyC ((X Y class)) #"X = Y -> yo_toAny X = yo_toAny Y" (proof (by congr)))
		(theorem F pub lz_writtenCode ((P N K class))
			#"(sx_isNat P /\ sx_isNat N) /\ sx_isOTerm K -> yod_term (s_lz_set_code (sx_B1 sx_Z) P (s_lz_to N) K) = lz_setCode (natv N) (natv P) (yod_term K)"
			(let-is free (mp* 'sx_isOOp_oAddr nat-a) (mp* 'sx_isOTerm_oLet next any-op set-0) free-is '(La1i yod_opAddr)
				(let-is next any-op set-0 next-is (tr '(La1i yod_opToAny) `(Lsyl lzkAnyC ,free-is))
					(tr `(Lsyl lz_writtenSet (iand (iand ,(all (nat 0) next) ,free) anr)) `(Lsyl lzkSetC ,(all free-is (val 0) next-is))))))

		# -- The names from A on at the numbers below P
		(def F local lzkRun ((D P A class) (dummy x w set)) wff #"A. x A. w (pr x w e. D <-> paLT x P /\ w = pAdd A x)")
		(theorem F lzkRunI ((D P A class) (bound x w set)) #"A. x A. w (pr x w e. D <-> paLT x P /\ w = pAdd A x) -> lzkRun D P A" 'Lid)
		(theorem F lzkRunAt ((D P A class) (bound x w set)) #"lzkRun D P A -> (pr x w e. D <-> paLT x P /\ w = pAdd A x)"
			'(Lsyl (!! eal w) (!! eal x)))
		(theorem F lzkRunC ((D P A E Q B class)) #"D = E /\ (P = Q /\ A = B) -> (lzkRun D P A <-> lzkRun E Q B)" (proof (by congr)))
		(theorem F lzkUnderMore ((X P class)) #"(pNat X /\ pNat P) /\ paLT X P -> paLT (ms X) (ms P)" (proof (by lia :cert ((0 1)))))
		(theorem F lzkUnderLess ((X P class)) #"(pNat X /\ pNat P) /\ paLT (ms X) (ms P) -> paLT X P" (proof (by lia :cert ((0 1)))))
		(theorem F lzkZeroUnder ((P class)) #"pNat P -> paLT mz (ms P)" (proof (by lia)))
		(theorem F lzkAddUp ((A J class)) #"pNat A /\ pNat J -> pAdd (ms A) J = pAdd A (ms J)" (proof (by lia)))
		(theorem F lzkUnderC ((X Y P class)) #"X = Y -> (paLT X P <-> paLT Y P)" (proof (by congr)))
		(theorem F lzkAddC2 ((A X Y class)) #"X = Y -> pAdd A X = pAdd A Y" (proof (by congr)))
		(theorem F lzkUnderNat ((P class) (x set)) #"pNat P /\ paLT x P -> pNat x" `(Lsyl lzUnderNat (iand anl (Lsyl lzUnderNext anr))))
		(theorem F lzkNone ((A class) (Q wff)) #"A e. mz -> Q" '(sylc absurd (La1i skvNoMz) Lid))
		(theorem F lzkRunNone ((A class)) #"lzkRun mz mz A"
			`(ax_mp (!! ax_gen x (!! ax_gen w (ax_mp tru (ibid (La1i lzkNone) (La1i (Lsyl lzNoLess anl)))))) (!! lzkRunI x w)))

		(def F local lzkNumber ((X class) (dummy m set)) wff #"X = mz \/ E. m (pNat m /\ X = ms m)")
		(theorem F lzkNumberC ((X Y class)) #"X = Y -> (lzkNumber X <-> lzkNumber Y)" (proof (by congr)))
		(theorem F lzkNumberE ((X class) (bound m set)) #"lzkNumber X -> X = mz \/ E. m (pNat m /\ X = ms m)" 'Lid)
		(theorem F lzkNumberI ((X class) (bound m set)) #"X = mz \/ E. m (pNat m /\ X = ms m) -> lzkNumber X" 'Lid)
		(theorem F lzkNumberS ((y set)) #"pNat y -> lzkNumber y -> lzkNumber (ms y)"
			`(a1d (Lsyl (!! lzkNumberI m) (orrd (!! xPut m ,V (iand (mpbird (Lsyl bNatCong anr) anl) (Lsyl Tsuceq (Lsyl Teqcom anr))))))))
		(theorem F lzkNumberAll ((X class)) #"pNat X -> lzkNumber X"
			'(!! interpInd x y lzkNumberC lzkNumberC lzkNumberC lzkNumberC (ax_mp (ax_mp mEqId orl) (!! lzkNumberI m)) lzkNumberS))

		(define (nat-p k) (pth (up k) 'anl 'anl))
		(define (nat-first k) (pth (up k) 'anl 'anr))
		(define (row k) `(Lsyl (!! lzkRunAt j w) ,(snd (up k))))
		(define (plus-none k x-is) (tr `(Lsyl lzkAddC2 ,x-is) `(Lsyl pAdd0 ,(nat-first k))))
		(define cell '(La1i (!! sxd_consAt j)))
		(theorem F lzkRunMore ((D P A class)) #"(pNat P /\ pNat A) /\ lzkRun D P (ms A) -> lzkRun (sxd_cons A D) (ms P) A"
			`(Lsyl (!! lzkRunI x w) (!! iald x (!! iald w (ibid
				(exp (Lmpd (mpbid ,cell anr) (eord
					(exp (iand (mpbird (Lsyl lzkUnderC ,(fst 'anr)) (Lsyl lzkZeroUnder ,(nat-p 2))) ,(tr (snd 'anr) (sym (plus-none 2 (fst 'anr))))))
					,(case-ex '(j)
						(note `(mpbid ,(row 2) ,(snd 'anr))
							(note `(Lsyl lzkUnderNat (iand ,(nat-p 3) ,(fst 'anr)))
								`(iand (mpbird (Lsyl lzkUnderC ,(fst (at 4 2))) (Lsyl lzkUnderMore (iand (iand anr ,(nat-p 4)) ,(fst (at 4 3)))))
									,(tr (snd (at 4 3)) (tr `(Lsyl lzkAddUp (iand ,(nat-first 4) anr)) (sym `(Lsyl lzkAddC2 ,(fst (at 4 2)))))))))))))
				(exp (Lmpd (Lsyl (!! lzkNumberE j) (Lsyl lzkNumberAll (Lsyl lzUnderNat (iand ,(nat-p 1) ,(fst 'anr))))) (eord
					(exp (mpbird ,cell (orld (iand anr ,(tr (snd (at 2 1)) (plus-none 2 'anr))))))
					,(case-ex '(j)
						`(mpbird ,cell (orrd (Lsyl (!! iex j) (iand ,(snd 'anr) (mpbird ,(row 2)
							(iand (Lsyl lzkUnderLess (iand (iand ,(fst 'anr) ,(nat-p 2)) (mpbid (Lsyl lzkUnderC ,(snd 'anr)) ,(fst (at 2 1)))))
								,(tr (snd (at 2 1)) (tr `(Lsyl lzkAddC2 ,(snd 'anr)) (sym `(Lsyl lzkAddUp (iand ,(nat-first 2) ,(fst 'anr)))))))))))))))))))))

		# -- The names that a new object hands over
		(define (seq-body n i) (str "ws_if (sx_isNat " n ") (ws_if (sx_head " n " = sym_Z) sx_Nil (sx_Cons " i " (rec_app s_lz_seq__rc_G (ws_pr (nat_pred " n ") (nat_inc " i "))))) mz"))
		(theorem F lzkSeqBodyC ((A B C D class)) (str #"A = C /\ B = D -> " (seq-body "A" "B") " = " (seq-body "C" "D")) (proof (by congr)))
		(define seq-open (tr (mp* 's_lz_seq_eq '(Lsyl sx_indSet (Lsyl anl anl)) '(Lsyl sx_indSet (Lsyl anr anl)))
			(tr '(Lsyl lzkSeqBodyC (iand (La1i ws_fstPr) (La1i ws_sndPr))) '(Lsyl ws_ifT (Lsyl anl anl)))))
		(theorem F lzkSeqNone ((N I class)) #"(sx_isNat N /\ sx_isNat I) /\ sx_head N = sym_Z -> s_lz_seq N I = sx_Nil" (tr seq-open '(Lsyl ws_ifT anr)))
		(theorem F lzkSeqMore ((N I class)) #"(sx_isNat N /\ sx_isNat I) /\ ~ N = sx_Z -> s_lz_seq N I = sx_Cons I (s_lz_seq (nat_pred N) (nat_inc I))"
			(tr seq-open (tr `(Lsyl ws_ifF ,(mp* 'sxa_nzHead '(Lsyl anl anl) 'anr)) (mp* 'sx_Cons_eq refl '(La1i s_lz_seq__rc_app)))))
		(theorem F lzkHeadZero ((X class)) #"sx_isNat X -> natv X = mz -> sx_head X = sym_Z"
			`(exp ,(tr `(Lsyl sx_headEq ,(mp* 'natvInj 'anl '(La1i sx_isNat_Z) (tr 'anr (sym '(La1i natv_Z))))) '(La1i sx_headNode))))
		(def F local lzkSeqs ((K class) (dummy n i set)) wff #"A. n A. i ((sx_isNat n /\ sx_isNat i) /\ natv n = K -> lzkRun (sxd_nats (s_lz_seq n i)) K (natv i))")
		(theorem F lzkSeqsC ((K L class)) #"K = L -> (lzkSeqs K <-> lzkSeqs L)" (proof (by congr)))
		(theorem F lzkSeqsI ((K class) (bound n i set)) #"A. n A. i ((sx_isNat n /\ sx_isNat i) /\ natv n = K -> lzkRun (sxd_nats (s_lz_seq n i)) K (natv i)) -> lzkSeqs K" 'Lid)
		(theorem F lzkSeqsE ((K class) (bound n i set)) #"lzkSeqs K -> ((sx_isNat n /\ sx_isNat i) /\ natv n = K -> lzkRun (sxd_nats (s_lz_seq n i)) K (natv i))"
			'(Lsyl (!! eal i) (!! eal n)))
		(theorem F lzkSeqC ((N M I J K class)) (flat #"N = M /\ I = J -> (((sx_isNat N /\ sx_isNat I) /\ natv N = K -> lzkRun (sxd_nats (s_lz_seq N I)) K (natv I)) <->
			((sx_isNat M /\ sx_isNat J) /\ natv M = K -> lzkRun (sxd_nats (s_lz_seq M J)) K (natv J)))") (proof (by congr)))
		(theorem F lzkSeqsAt ((N I K class)) #"lzkSeqs K /\ ((sx_isNat N /\ sx_isNat I) /\ natv N = K) -> lzkRun (sxd_nats (s_lz_seq N I)) K (natv I)"
			`(Lmpd anr (!! opsUse n (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse i (Lsyl sx_indSet ,(pth (up 1) 'anr 'anl 'anr))
				(mpbid (Lsyl lzkSeqC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! lzkSeqsE n i) ,(fst (up 2))))))))
		(theorem F lzkNotZ ((N K class)) #"(sx_isNat N /\ pNat K) /\ natv N = ms K -> ~ N = sx_Z"
			`(casesd (exp (sylc absurd (Lsyl pPeano1 ,(snd (fst 'anl))) ,(tr (sym (snd 'anl)) (tr '(Lsyl natvEq anr) '(La1i natv_Z))))) (exp anr)))
		(theorem F lzkNatsC ((X Y class)) #"X = Y -> sxd_nats X = sxd_nats Y" (proof (by congr)))
		(define run-is (λ (d k a p) `(mpbird (Lsyl lzkRunC ,(all d k a)) ,p)))
		(theorem F lzkSeqs0 () #"lzkSeqs mz"
			(let ((n-nat '(Lsyl anl anl)))
				`(ax_mp (!! ax_gen n (!! ax_gen i
						,(run-is (tr `(Lsyl lzkNatsC (Lsyl lzkSeqNone (iand anl ,(mp* 'lzkHeadZero n-nat 'anr)))) '(La1i sxd_natsNil)) refl refl
							'(La1i lzkRunNone))))
					(!! lzkSeqsI n i))))
		(theorem F lzkSeqsUp ((k set)) #"pNat k -> lzkSeqs k -> lzkSeqs (ms k)"
			(let* ((n-nat (pth 'anr 'anl 'anl)) (i-nat (pth 'anr 'anl 'anr)) (n-is (snd 'anr)) (k-nat (fst 'anl))
					(pred-nat `(Lsyl nat_predTy ,n-nat)) (known `(iand (iand ,n-nat ,k-nat) ,n-is))
					(pred-is `(mpbid ,(mp* 'pPeano2 `(Lsyl natvNat ,pred-nat) k-nat) ,(tr (mp* 'sxa_predV n-nat `(Lsyl lzkNotZ ,known)) n-is))))
				`(exp (Lsyl (!! lzkSeqsI n i) (!! iald n (!! iald i (exp
					,(run-is
						(tr `(Lsyl lzkNatsC (Lsyl lzkSeqMore (iand ,(fst 'anr) (Lsyl lzkNotZ ,known))))
							(mp* 'sxd_natsCons i-nat (mp* 's_lz_seqTy pred-nat (inc-ty i-nat))))
						refl refl
						`(Lsyl lzkRunMore (iand (iand ,k-nat (Lsyl natvNat ,i-nat))
							,(run-is refl refl (sym `(Lsyl sxa_incV ,i-nat))
								`(Lsyl lzkSeqsAt (iand ,(snd 'anl) (iand (iand ,pred-nat ,(inc-ty i-nat)) ,pred-is))))))))))))))
		(theorem F lzkSeqsAll ((K class)) #"pNat K -> lzkSeqs K"
			'(!! interpInd x k lzkSeqsC lzkSeqsC lzkSeqsC lzkSeqsC lzkSeqs0 lzkSeqsUp))

		(theorem F lzkHandedI ((D P class) (bound x w set)) #"A. x A. w (pr x w e. D <-> paLT x P /\ w = lz_free x) -> lz_handed D P" 'Lid)
		(theorem F lzkRunHanded ((D P class)) #"pNat P /\ lzkRun D P (Tb1 u1) -> lz_handed D P"
			(let ((at-row '(Lsyl (!! lzkRunAt x w) (Lsyl anr anl))) (moved (λ (p) `(Lsyl lzkThree (Lsyl lzkUnderNat (iand ,(fst 'anl) ,p))))))
				`(Lsyl (!! lzkHandedI x w) (!! iald x (!! iald w (ibid
					(exp ,(note `(mpbid ,at-row anr) `(iand ,(fst 'anr) ,(tr (snd 'anr) `(Lsyl lzkThree (Lsyl lzkUnderNat (iand ,(pth (up 2) 'anl) ,(fst 'anr))))))))
					(exp (mpbird ,at-row (iand ,(fst 'anr) ,(tr (snd 'anr) (sym (moved (fst 'anr)))))))))))))
		(theorem F pub lz_writtenHanded ((N class)) #"sx_isNat N -> lz_handed (sxd_nats (s_lz_seq N (sx_B1 (sx_B1 sx_Z)))) (natv N)"
			`(Lsyl lzkRunHanded (iand natvNat ,(run-is refl refl (sym (val 3))
				`(Lsyl lzkSeqsAt (iand (Lsyl lzkSeqsAll natvNat) (iand (iand Lid ,(nat 3)) ,refl)))))))

		(theorem F lzkNewNames ((N class))
			#"sx_isNat N -> sxd_nats (s_lz_seq (nat_inc N) (sx_B0 (sx_B1 sx_Z))) = sxd_cons u2 (sxd_nats (s_lz_seq N (sx_B1 (sx_B1 sx_Z))))"
			(let* ((more (inc-ty 'Lid)) (not-0 `(Lsyl lzkNotZ (iand (iand ,more natvNat) (Lsyl sxa_incV Lid))))
					(three (mp* 'natvInj (inc-ty (nat 2)) (nat 3) (tr (inc-is (nat 2) (val 2)) (sym (val 3))))))
				(tr `(Lsyl lzkNatsC ,(tr `(Lsyl lzkSeqMore (iand (iand ,more ,(nat 2)) ,not-0))
						(mp* 'sx_Cons_eq refl (mp* 's_lz_seqEq 'sxa_predInc three))))
					(tr (mp* 'sxd_natsCons (nat 2) (mp* 's_lz_seqTy 'Lid (nat 3))) (mp* 'sxd_consEq (val 2) refl)))))
		(define names-ty (mp* 's_lz_seqTy (inc-ty 'anr) (nat 2)))
		(define free-n (to-ty 'anr))
		(define free-n-is (to-is 'anr))
		(define next-n (inc-ty free-n))
		(define next-n-is (inc-is free-n free-n-is))
		(define new-ty (mp* 'sx_isOTerm_oNew free-n next-n nat-n names-ty (nat 1) '(La1i sx_isList_Nil)))
		(theorem F pub lz_writtenNew ((R M N class))
			(flat #"(sx_isNat R /\ sx_isNat M) /\ sx_isNat N -> yod_term (s_lz_new R (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) M N) =
				lz_new (natv N) (natv R) (natv M) (sxd_nats (s_lz_seq N (sx_B1 (sx_B1 sx_Z))))")
			(tr (num-is free-n nat-a (mp* 's_lz_numTy next-n (nat 8) new-ty) (num-is next-n (nat 8) new-ty
					`(Lsyl yod_termNew (iand (iand (iand ,free-n ,next-n) (iand ,nat-n ,names-ty)) (iand ,(nat 1) (La1i sx_isList_Nil))))))
				`(Lsyl lzhLetC ,(all free-n-is refl `(Lsyl lzhLetC ,(all next-n-is `(Lsyl lzkValC ,(val 8))
					`(Lsyl lzhNewC (iand (iand (iand ,free-n-is ,next-n-is) (Lsyl sxd_from1Eq (Lsyl sxd_from1Eq (Lsyl lzkNewNames anr))))
						(iand ,(val 1) (Lsyl sxd_from1Eq (La1i sxd_natsNil)))))))))))))
