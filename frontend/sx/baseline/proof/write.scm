# The write loop, block 13: the octets go to stdout until none are left
(define-library (frontend sx baseline proof write)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of after)
		(only (frontend sx baseline proof read) io-step)
		(only (frontend sx baseline proof list) BIT)
		(only (frontend sx baseline proof check) branch)
		(prefix (only (frontend sx baseline proof result) F) frontend/sx/baseline/proof/result:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/write"))
		(import-unit F frontend/sx/baseline/proof/result:F)
		(define V 'xSetS)
		(define stores 'anr)
		(define (known p) `(Lsyl ,p anl))
		# BODY from hypotheses that are `known`
		(define (as-known body) `(Lmpd (La1i tru) (exp ,body)))

		# The steps of `io_traces` that the loop makes: a write, 1 per outcome, and the exit with 0
		(define RESULT `(xSetP ,(num 1) (xSetP (xSetP ,(num 0) ,V) ,V)))
		(define (io-writes t-set case)
			(io-step RESULT (pS (num 1) (num 1) V V) t-set
				`(orld (orrd (Lsyl (!! ioWriteI o w n b r)
						,(ex '(o w n b r) `(iand (iand (iand ,(at 4 1) (iand ,(fst (up 4)) ,(fst (snd (up 4))))) ,(at 4 2)) ,case)))))))
		(define answer (snd (snd (up 4))))
		(theorem F skl_ioPut ((bound i set) (F (class i)) (bound o w n b r v set))
			#"paLT mz n /\ ((bytes_seq b n /\ io_starts (io_low o) (io_cat w b)) /\ (io_moved n r /\ v = io_cat w (seq_take b r))) -> pr (io_result (io_ok o) w) (pr (linux_amd64_writeEvent u1 b r) (io_result (io_ok o) v)) e. io_step i F"
			(io-writes RESULT `(orld (iand ,(fst answer) (mEqTrd ,(at 4 3) (Lsyl xEq2 (Lsyl xEq2 ,(snd answer))))))))
		(theorem F skl_ioPutFail ((bound i set) (F (class i)) (bound o w n b r set))
			#"paLT mz n /\ ((bytes_seq b n /\ io_starts (io_low o) (io_cat w b)) /\ (r = mz \/ linux_amd64_error r)) -> pr (io_result (io_ok o) w) (pr (linux_amd64_writeEvent u1 b r) io_failed) e. io_step i F"
			(io-writes `(xSetP ,(num 2) ,(num 0)) `(orrd (iand ,answer ,(at 4 3)))))
		(theorem F sklExit0 ((S E class) (bound o w set)) #"E. o E. w (S = io_result (io_ok o) w /\ w = io_low o) /\ E = linux_amd64_exitEvent mz -> io_exit S E" '(orld (orld Lid)))
		(theorem F skl_ioDone ((bound i set) (F (class i)) (bound o w set))
			#"w = io_low o -> pr (io_result (io_ok o) w) (pr (linux_amd64_exitEvent mz) mz) e. io_step i F"
			(io-step RESULT (pS (num 60) (num 0)) (num 0)
				`(orrd (iand (Lsyl (!! sklExit0 o w) (iand ,(ex '(o w) `(iand ,(at 4 1) ,(up 4))) ,(at 4 2))) ,(at 4 3)))))

		# The octets of a buffer in 2 parts
		(define qs '(q1 q2 q3 q4 q5 q6))
		(theorem F sklNoMore ((L R N class)) #"((pNat L /\ pNat R) /\ pNat N) /\ ~ paLT N (pAdd L R) -> ~ paLT N L" (proof (by lia :cert ((0 1)))))
		(theorem F sklCut ((M A L R N class))
			#"(pNat A /\ ((pNat L /\ pNat R) /\ (pNat N /\ ~ paLT N (pAdd L R)))) /\ mem_raw_readable M A N -> ((mem_raw_readable M (pAdd A L) R /\ mem_raw_readable M A L) /\ mem_raw_readable M A (pAdd L R)) /\ bytes_slice M A (pAdd L R) = bytes_cat (bytes_slice M A L) L (bytes_slice M (pAdd A L) R)"
			(let* ((na (pth 'anl 'anl)) (nats (pth 'anl 'anr 'anl)) (nn (pth 'anl 'anr 'anr 'anl)) (fit (pth 'anl 'anr 'anr 'anr))
						(head (λ (nk le) `(Lsyl (!! skmReadHead ,@qs) (iand (iand ,na (iand (iand ,nk ,nn) ,le)) anr))))
						(all (head `(sylc pAddNat ,(fst nats) ,(snd nats)) fit)) (left (head (fst nats) `(Lsyl sklNoMore (iand (iand ,nats ,nn) ,fit)))) (right `(!! skmReadPart ,@qs)))
				(named `(iand (iand (iand ,right ,left) ,all)
					(Lsyl (!! skmCat q1 q2 q3 q4) (iand (iand (iand ,na ,nats) (iand ,left ,right)) ,all))))))

		# W was written of the octets L in the buffer at U, and C of them are left
		(def F local skl_left ((M U L W C class)) wff #"skm_buf M U u100000000 L /\ ((x_seq W /\ W = bytes_slice M U (x_len W)) /\ (pNat C /\ pAdd (x_len W) C = x_len L))")
		(define (left x)
			(case x
				((nu) (pth 'anl 'anl 'anl 'anl)) ((size) (pth 'anl 'anl 'anl 'anr)) ((all) (pth 'anl 'anl 'anr 'anl)) ((fit) (pth 'anl 'anl 'anr 'anr)) ((read) (pth 'anl 'anr 'anl))
				((all-is) (pth 'anl 'anr 'anr)) ((seq) (pth 'anr 'anl 'anl)) ((is) (pth 'anr 'anl 'anr)) ((nc) (pth 'anr 'anr 'anl)) ((sum) (pth 'anr 'anr 'anr))))
		(define len `(Lsyl skmLen ,(left 'seq)))
		(theorem F sklRest13 ((M U L W C class))
			#"skl_left M U L W C -> mem_raw_readable M (pAdd U (x_len W)) C /\ io_cat W (bytes_slice M (pAdd U (x_len W)) C) = L"
			(let ((cut `(Lsyl sklCut (iand (iand ,(left 'nu) (iand (iand ,len ,(left 'nc)) (iand ,(left 'size) (mpbird (noteqd (Lsyl ordLtCongR ,(left 'sum))) ,(left 'fit))))) ,(left 'read)))))
				`(iand ,(pth cut 'anl 'anl 'anl) (mEqTrd (Lsyl skmCatC (iand ,(left 'is) ,refl)) (mEqTrd (opsSym ,(snd cut)) (mEqTrd (Lsyl skmSliceLenC ,(left 'sum)) ,(left 'all-is)))))))
		# after R more octets, the first ones of the rest
		(define took "seq_take (bytes_slice M (pAdd U (x_len W)) C) R")
		(theorem F sklFits3 ((L C K N R class)) #"((pNat L /\ pNat C) /\ ((pNat K /\ pNat N) /\ (pAdd L C = K /\ ~ paLT N K))) /\ (pNat R /\ ~ paLT C R) -> ~ paLT N (pAdd L R)" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F sklTook ((M U L W C R class))
			(string-append "skl_left M U L W C /\\ (pNat R /\\ ~ paLT C R) -> (io_cat W (" took ") = bytes_slice M U (pAdd (x_len W) R) /\\ mem_raw_readable M U (pAdd (x_len W) R)) /\\ bytes_seq (" took ") R")
			(let* ((l (λ (x) `(Lsyl ,(left x) anl))) (lw `(Lsyl ,len anl)) (nr (fst 'anr))
						(fit `(Lsyl sklFits3 (iand (iand (iand ,lw ,(l 'nc)) (iand (iand (Lsyl skmLen ,(l 'all)) ,(l 'size)) (iand ,(l 'sum) ,(l 'fit)))) anr)))
						(cut `(Lsyl sklCut (iand (iand ,(l 'nu) (iand (iand ,lw ,nr) (iand ,(l 'size) ,fit))) ,(l 'read))))
						(head `(Lsyl (!! skmSliceHead ,@qs) (iand (sylc pAddNat ,(l 'nu) ,lw) (iand (iand ,nr ,(l 'nc)) ,(snd 'anr))))))
				(named `(iand (iand (mEqTrd (Lsyl skmCatC (iand ,(l 'is) ,head)) (opsSym ,(snd cut))) ,(pth cut 'anl 'anr)) (mpbird (Lsyl xSeqC ,head) ,(pth cut 'anl 'anl 'anl))))))
		(theorem F sklSumNext ((L R N C K T class)) #"((pNat L /\ pNat R) /\ pNat N) /\ (T = pAdd L R /\ (pAdd R N = C /\ pAdd L C = K)) -> pAdd T N = K" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F sklLeftNext ((M U L W C R N X class))
			(string-append "(skl_left M U L W C /\\ (pNat R /\\ ~ paLT C R)) /\\ ((pNat N /\\ pAdd R N = C) /\\ X = io_cat W (" took ")) -> skl_left M U L X N /\\ x_len X = pAdd (x_len W) R")
			(let* ((l (λ (x) `(Lsyl ,(left x) ,(pth 'anl 'anl)))) (is `(mEqTrd ,(snd 'anr) (Lsyl ,(pth 'sklTook 'anl 'anl) anl)))
						(seq `(mpbird (Lsyl xSeqC ,is) (Lsyl ,(pth 'sklTook 'anl 'anr) anl))) (new `(Lsyl x_seqLength ,seq)))
				`(iand (iand (Lsyl anl ,(pth 'anl 'anl)) (iand (iand (Lsyl x_seqView ,seq) (mEqTrd ,is (Lsyl skmSliceLenC (opsSym ,new))))
							(iand ,(pth 'anr 'anl 'anl) (Lsyl sklSumNext (iand (iand (iand (Lsyl ,len ,(pth 'anl 'anl)) ,(pth 'anl 'anr 'anl)) ,(pth 'anr 'anl 'anl))
								(iand ,new (iand ,(pth 'anr 'anl 'anr) ,(l 'sum))))))))
					,new)))

		# Block 13 to its branch
		(theorem F sklSums13 ((U L C K class))
			#"((pNat U /\ pNat L) /\ pNat C) /\ ((pAdd L C = K /\ ~ paLT u100000000 K) /\ ~ paLT u800000000000 (pAdd U u100000000)) -> (paLT C word_mod64 /\ ~ paLT u100000000 C) /\ (paLT (pAdd U K) word_mod64 /\ pAdd U K = pAdd C (pAdd U L))"
			(proof (by lia :cert ((((0 1) (1 1)) ((0 1) (1 1))) (((2 1) (1 1)) ((0 -1)))))))
		(theorem F sklSumLast ((L C K class)) #"pNat L /\ (pAdd L C = K /\ C = mz) -> L = K" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F sklSumMore ((U L C K class)) #"((pNat U /\ pNat L) /\ pNat C) /\ (pAdd L C = K /\ paLT mz C) -> paLT (pAdd U L) (pAdd U K)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F sklSumStep ((U L C K R class)) #"(((pNat U /\ pNat L) /\ pNat C) /\ (pAdd L C = K /\ paLT (pAdd U K) word_mod64)) /\ (pNat R /\ ~ paLT C R) -> paLT (pAdd (pAdd U L) R) word_mod64" (proof (by lia :cert ((1 1) (2 1) (0 1)))))
		(define (st x) `(Lsyl ,(left x) ,(known 'st)))
		(define lw `(Lsyl ,len ,(known 'st)))
		(define nc (st 'nc))
		(define nats `(iand (iand ,(st 'nu) ,lw) ,nc))
		(define sums `(Lsyl sklSums13 (iand ,nats (iand (iand ,(st 'sum) ,(st 'fit)) ,(known 'high)))))
		(define begin13 `(sylc pAddNat ,(st 'nu) ,lw))
		(define end13 `(sylc pAddNat ,(st 'nu) (Lsyl skmLen ,(st 'all))))
		(define args-env `((1 (Lsyl sklEnv1 ,begin13) #f) (2 (Lsyl sklEnv2 ,end13) #f)))
		(define zero '(La1i pZeroNat))
		(define one `(La1i ,(bkM-nat 1)))
		(define pos `(Lsyl sklPos (iand ,nc ,(known 'nz))))
		(define k13 (cadr (block-of 13)))
		(define fork (cadddr k13))
		(define (to-fork b case go)
			`(skr_sets ,(run-let k13 BIT (test-op 'skv_opEq stores (look args-env 1) (look args-env 2) begin13 end13 case)
				(branch b fork (look (put-test 3 b args-env) 3) go))))
		# All is written: exit 0
		(define all-same `(Lsyl sklSumLast (iand ,lw (iand ,(st 'sum) ,(known 'z)))))
		(theorem F skl_writeEnd ((s w c set) (Q wff) (I T P R H M U B class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (z #"Q -> c = mz")
				(ev #"Q -> pr B (pr (linux_amd64_exitEvent mz) mz) e. T"))
			#"Q -> skr_run I T P R H M (skl_env (pAdd U (x_len w)) (pAdd U (x_len (io_low s)))) skb_13 B"
			(to-fork 1 `(orld (iand (Lsyl Taddeq2 ,all-same) ,refl))
				(run-let (caddr fork) BV64 (const-op stores 0)
					`(skr_exit ,(num 1) ,(num 0) ,(look (put-word 1 zero (put-test 3 1 args-env)) 1) ,(known 'ev)))))
		(theorem F skl_writeDone ((bound i s w c set) (F (class i)) (Q (wff i s w c)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (z #"Q -> c = mz"))
			#"Q -> skr_run I (io_step i F) P R H M (skl_env (pAdd U (x_len w)) (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) w)"
			`(skl_writeEnd st high z ,(as-known `(Lsyl (!! skl_ioDone i s w) (mEqTrd ,(st 'is) (mEqTrd (Lsyl skmSliceLenC ,all-same) ,(st 'all-is)))))))
		(def F local skl_envW ((A E C R class)) class
			#"yb_set (yb_set (yb_set (yb_set (skl_env A E) (Tb1 u1) (pr (yb_bv u1) mz)) (Tb1 u1) (pr (yb_bv u40) C)) u4 (pr (yb_bv u40) u1)) u4 (pr (yb_bv u40) R)")
		(define rest13 (cadddr fork))
		(define write-env (put-word 4 one (put-word 3 nc (put-test 3 0 args-env))))
		(define wrote (after 3 rest13))
		(theorem F skl_toWrite ((Q wff) (I T P R H M U B class) (s w c set) (bound r m v i e d set)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (nz #"Q -> ~ c = mz")
				(go #"Q /\ linux_amd64_writeRel M u1 (pAdd U (x_len w)) c r e -> E. d (pr B (pr e d) e. T /\ skr_run I T P R H M (skl_envW (pAdd U (x_len w)) (pAdd U (x_len (io_low s))) c r) skb_wrote d)"))
			#"Q -> skr_run I T P R H M (skl_env (pAdd U (x_len w)) (pAdd U (x_len (io_low s)))) skb_13 B"
			(let ((e1 (put-test 3 0 args-env)))
				(to-fork 0 `(orrd (iand (la_ltNe ,begin13 (Lsyl sklSumMore (iand ,nats (iand ,(st 'sum) ,pos)))) ,refl))
					(run-let rest13 BV64 (word-op 'skv_opSub stores (look e1 2) (look e1 1) end13 begin13 nc (pth sums 'anl 'anl)
							`(mpbid (Lsyl skxRemC ,(pth sums 'anr 'anr)) (Lsyl skxRemSelf (iand ,end13 ,(pth sums 'anr 'anl)))))
						(run-let (after 1 rest13) BV64 (const-op stores 1)
							`(!! skr_letWrite r m v i e d ,(num 4) ,(num 4) ,(num 1) ,(num 3) ,(set-of-body wrote)
								(iand (iand ,(look write-env 4) ,(look write-env 1)) ,(look write-env 3))
								(iand (iand ,one ,begin13) (iand ,nc ,(fst `(Lsyl sklRest13 ,(known 'st)))))
								(Lsyl go (iand (Lsyl anl anl) anr))))))))

		# After the write, 1 lemma per answer of Linux. Q has the state before it, and b is all that was passed
		(define test0 (cadddr wrote))
		(define test-lt (cadddr (cadddr test0)))
		# to the test that the result, by NR a number, is over the count; ZERO is the case that it is 0, with what comes then
		(define (to-zero b nr case go)
			(let* ((e1 (put-word 5 zero (put-word 4 nr write-env))) (e2 (put-test 5 b e1)))
				`(skr_sets ,(run-let wrote BV64 (const-op stores 0)
					(run-let test0 BIT (test-op 'skv_opEq stores (look e1 4) (look e1 5) nr zero case)
						(branch b (cadddr test0) (look e2 5) (go e2)))))))
		(define (to-over b nr nonzero case go)
			(to-zero 0 nr `(orrd (iand ,nonzero ,refl)) (λ (env)
				(let ((e2 (put-test 5 b env)))
					(run-let test-lt BIT (test-op 'skv_opLtu stores (look env 3) (look env 4) nc nr case) (branch b (cadddr test-lt) (look e2 5) (go e2)))))))
		(define all-out `(mEqTrd (Lsyl ioCatC (iand ,refl ,(known 'bs))) ,(snd `(Lsyl sklRest13 ,(known 'st)))))
		(define passed
			`(iand (mpbird (Lsyl xSeqC ,(known 'bs)) ,(fst `(Lsyl sklRest13 ,(known 'st)))) (Lsyl ioStartsAll (iand (mpbird (Lsyl ioSeqC ,all-out) ,(st 'all)) (opsSym ,all-out)))))
		(define give3 `(skx_to3 ,(known 'b2) (La1i (skl_give3 (xSetP ,(num 2) ,(num 0)) (xPairNe ,(num 2))))))
		(define fits `(iand ,nc ,(pth sums 'anl 'anr)))
		(define after-run "skr_run I (io_step i F) P R H M (skl_envW (pAdd U (x_len w)) (pAdd U (x_len (io_low s))) c r) skb_wrote")
		(define failed-goal (string-append "Q -> pr (io_result (io_ok s) w) (pr (linux_amd64_writeEvent u1 b r) io_failed) e. io_step i F /\\ " after-run " io_failed"))
		(define moved-goal (string-append "Q -> pr (io_result (io_ok s) w) (pr (linux_amd64_writeEvent u1 b r) (io_result (io_ok s) x)) e. io_step i F /\\ " after-run " (io_result (io_ok s) x)"))
		(theorem F sklOver ((C R class)) #"pNat C /\ paLT C R -> ~ R = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F sklCountC ((N M R C class)) #"N = M -> (pNat N /\ pAdd R N = C <-> pNat M /\ pAdd R M = C)" (proof (by congr)))
		(theorem F skl_writeFailed ((bound i s w c b r set) (F (class i)) (Q (wff i s w c b r)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (nz #"Q -> ~ c = mz")
				(bs #"Q -> b = bytes_slice M (pAdd U (x_len w)) c") (b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)") (er #"Q -> linux_amd64_error r"))
			failed-goal
			(let* ((nr `(Lsyl sklErrNat ,(known 'er))) (over `(Lsyl sklErrLt (iand ,fits ,(known 'er)))))
				`(iand ,(as-known `(Lsyl (!! skl_ioPutFail i s w c b r) (iand ,pos (iand ,passed (orrd ,(known 'er))))))
					,(to-over 1 nr `(Lsyl sklOver (iand ,nc ,over)) `(orld (iand ,over ,refl)) (λ (env) give3)))))
		(theorem F skl_writeNone ((bound i s w c b r set) (F (class i)) (Q (wff i s w c b r)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (nz #"Q -> ~ c = mz")
				(bs #"Q -> b = bytes_slice M (pAdd U (x_len w)) c") (b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)") (z #"Q -> r = mz"))
			failed-goal
			`(iand ,(as-known `(Lsyl (!! skl_ioPutFail i s w c b r) (iand ,pos (iand ,passed (orld ,(known 'z))))))
				,(to-zero 1 `(mpbird (Lsyl bNatCong ,(known 'z)) ,zero) `(orld (iand ,(known 'z) ,refl)) (λ (env) give3))))
		# some octets are taken: again to block 13, with the new octets X
		(theorem F sklEnvA ((I T P R H M A D E B class)) #"A = D -> (skr_run I T P R H M (skl_env A E) skb_13 B <-> skr_run I T P R H M (skl_env D E) skb_13 B)" (proof (by congr)))
		(theorem F sklFrom ((U W R X class)) #"(pNat U /\ (pNat W /\ pNat R)) /\ X = pAdd W R -> pAdd (pAdd U W) R = pAdd U X" (proof (by lia :cert ((0 -1)))))
		(define add-taken (cadddr (cadddr test-lt)))
		(define is-put `(mEqTrd ,(known 'xs) (Lsyl ioCatC (iand ,refl (Lsyl ioTakeC (iand ,(known 'bs) ,refl))))))
		(theorem F skl_writeMoved ((bound i s w c b r x set) (F (class i)) (Q (wff i s w c b r x)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (nz #"Q -> ~ c = mz")
				(bs #"Q -> b = bytes_slice M (pAdd U (x_len w)) c") (cn #"Q -> pNat r /\ ~ paLT c r") (rz #"Q -> ~ r = mz") (xs #"Q -> x = io_cat w (seq_take b r)")
				(lx #"Q -> x_len x = pAdd (x_len w) r") (b13 #"Q -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)")
				(go #"Q -> skr_run I (io_step i F) P R H M (skl_env (pAdd U (x_len x)) (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) x)"))
			moved-goal
			(let* ((nr (fst (known 'cn))) (le (snd (known 'cn))) (end `(sylc pAddNat ,begin13 ,nr))
						(low `(Lsyl sklSumStep (iand (iand ,nats (iand ,(st 'sum) ,(pth sums 'anr 'anl))) ,(known 'cn)))))
				`(iand
					,(as-known
						`(Lsyl (!! skl_ioPut i s w c b r x)
							(iand ,pos (iand ,passed (iand (iand (iand (Lsyl sklPos (iand ,nr ,(known 'rz))) ,le)
											(mtd ,le (exp (Lsyl sklErrLt (iand (Lsyl ,fits anl) anr))))) ,(known 'xs))))))
					,(to-over 0 nr (known 'rz) `(orrd (iand ,le ,refl)) (λ (env)
						(run-let add-taken BV64
							(word-op 'skv_opAdd stores (look env 1) (look env 4) begin13 nr end low `(Lsyl skxRemSelf (iand ,end ,low)))
							(run-jump 13 (put-word 1 end env) '(1 2) (list (word-of end) (word-of end13)) (set-of-types (list BV64 BV64)) (set-of-body k13) (known 'b13)
								`(mpbird (Lsyl sklEnvA (Lsyl sklFrom (iand (iand ,(st 'nu) (iand ,lw ,nr)) ,(known 'lx)))) ,(known 'go)))))))))
		(define next-left (λ (rest) `(Lsyl sklLeftNext (iand (iand ,(known 'st) ,(known 'cn)) (iand ,rest ,is-put)))))
		(theorem F sklAllTaken ((R C class)) #"pNat R /\ R = C -> pNat mz /\ pAdd R mz = C" (proof (by lia :cert (#false ((0 1))))))
		(theorem F skl_writeFull ((bound i s w c b r x set) (F (class i)) (Q (wff i s w c b r x)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (nz #"Q -> ~ c = mz")
				(bs #"Q -> b = bytes_slice M (pAdd U (x_len w)) c") (cn #"Q -> pNat r /\ ~ paLT c r") (rz #"Q -> ~ r = mz") (xs #"Q -> x = io_cat w (seq_take b r)")
				(b13 #"Q -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)") (all #"Q -> r = c"))
			moved-goal
			`(!! opsUse q1 (La1i ,(num 0)) ,(let* ((zero-is 'anr) (rest `(mpbird (Lsyl sklCountC anr) (Lsyl sklAllTaken (iand ,(fst (known 'cn)) ,(known 'all))))) (next (next-left rest)))
				`(!! skl_writeMoved i s w c b r x ,(known 'st) ,(known 'high) ,(known 'nz) ,(known 'bs) ,(known 'cn) ,(known 'rz) ,(known 'xs) ,(snd next) ,(known 'b13)
					(!! skl_writeDone i s x q1 ,(fst next) ,(known 'high) anr)))))
		(theorem F skl_writeShort ((bound i s w c b r x n set) (F (class i)) (Q (wff i s w c b r x n)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)") (nz #"Q -> ~ c = mz")
				(bs #"Q -> b = bytes_slice M (pAdd U (x_len w)) c") (cn #"Q -> pNat r /\ ~ paLT c r") (rz #"Q -> ~ r = mz") (xs #"Q -> x = io_cat w (seq_take b r)")
				(b13 #"Q -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)") (rest #"Q -> pNat n /\ pAdd r n = c")
				(again #"Q /\ skl_left M U (io_low s) x n -> skr_run I (io_step i F) P R H M (skl_env (pAdd U (x_len x)) (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) x)"))
			moved-goal
			(let ((next '(Lsyl sklLeftNext (iand (iand st cn) (iand rest (mEqTrd xs (Lsyl ioCatC (iand (La1i mEqId) (Lsyl ioTakeC (iand bs (La1i mEqId)))))))))))
				`(!! skl_writeMoved i s w c b r x st high nz bs cn rz xs ,(snd next) b13 (Lsyl again (iand Lid ,(fst next))))))

		# 1 turn with C octets left, where AGAIN is that for fewer
		(theorem F sklPassed1 ((C R class) (n set)) #"(pNat C /\ (pNat R /\ paLT mz R)) /\ (finiteNat n /\ pAdd R n = C) -> paLT n C /\ (pNat n /\ pAdd R n = C)"
			(proof (by lia :cert (((0 1) (1 1)) (#false ((0 1)))))))
		(theorem F sklPassed ((C R class) (n set)) #"(pNat C /\ (pNat R /\ ~ R = mz)) /\ (finiteNat n /\ pAdd R n = C) -> paLT n C /\ (pNat n /\ pAdd R n = C)"
			`(Lsyl sklPassed1 (iand (iand ,(fst 'anl) (iand ,(pth 'anl 'anr 'anl) (Lsyl sklPos ,(pth 'anl 'anr)))) anr)))
		(theorem F skl_writeTurn ((bound i s w c x n r m v j e d b set) (F (class i)) (Q (wff i s w c)) (I P R H M U class)
				(st #"Q -> skl_left M U (io_low s) w c") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)")
				(b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)") (b13 #"Q -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)")
				(again #"Q /\ (paLT n c /\ skl_left M U (io_low s) x n) -> skr_run I (io_step i F) P R H M (skl_env (pAdd U (x_len x)) (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) x)"))
			#"Q -> skr_run I (io_step i F) P R H M (skl_env (pAdd U (x_len w)) (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) w)"
			(let* ((q (λ (n p) `(Lsyl ,p ,(up n)))) (reply (λ (n) (snd (at n 2)))) (bs (λ (n) (at n 3)))
					(out (λ (n p)
						`(mpbird (Lsyl sklOutC (iand (mEqTrd ,(fst (reply n)) (Lsyl xEq2 (Lsyl xEq2 ,(cong2 `(opsSym ,(bs n)) refl)))) anr)) ,p)))
					(facts (λ (n) (list (q n 'st) (q n 'high) (at n 1) (bs n))))
					(failed (λ (rule n p)
						(put-as 'd `(xSetP ,(num 2) ,(num 0)) (out (+ n 1) `(!! ,rule i s w c b r ,@(facts (+ n 1)) ,(q (+ n 1) 'b2) ,p)))))
					# 4: the count, 5: it is not 0
					(cut (λ (n) `(Lsyl sklTook (iand ,(q n 'st) ,(at n 4)))))
					(x-is (λ (n) `(Lsyl ioCatC (iand ,refl (Lsyl ioTakeC (iand ,(bs n) ,refl))))))
					(x-set (λ (n) `(mpbird (Lsyl abp_scSetC (mEqTrd ,(x-is n) ,(pth (cut n) 'anl 'anl))) (Lsyl abp_scSliceSet ,(pth (cut n) 'anl 'anr)))))
					(moved (λ (rule n more)
						(put-as 'd RESULT (out (+ n 1) `(!! ,rule i s w c b r x ,@(car more) ,@(facts (+ n 1)) ,(at (+ n 1) 4) ,(at (+ n 1) 5) ,(at (+ n 1) 6) ,(q (+ n 1) 'b13) ,@(cdr more))))))
					(some
						`(!! opsUse x ,(x-set 5)
							(casesd (exp ,(moved 'skl_writeFull 7 `(() ,(at 8 7))))
								(exp ,(uses '(n) `(Lsyl (!! skmGap n) (iand (iand ,(fst (at 7 4)) (Lsyl ,(left 'nc) ,(q 7 'st))) ,(snd (at 7 4))))
									(let ((rest (λ (n) `(Lsyl sklPassed (iand (iand (Lsyl ,(left 'nc) ,(q n 'st)) (iand ,(fst (at n 4)) ,(at n 5))) ,(at n 8))))))
										(moved 'skl_writeShort 8 `((n) ,(snd (rest 9)) (Lsyl again (iand ,(up 10) (iand ,(fst (rest 10)) anr))))))))))))
				`(casesd (exp (!! skl_writeDone i s w c ,(q 1 'st) ,(q 1 'high) anr))
					(exp (!! skl_toWrite r m v j e d ,(q 1 'st) ,(q 1 'high) anr
						(!! opsUse b (Lsyl abp_scSliceSet (Lsyl anl anr))
							,(split (snd (reply 3))
								`(casesd (exp ,(failed 'skl_writeNone 5 (at 6 5))) (exp ,some))
								(failed 'skl_writeFailed 4 (at 5 4)))))))))

		# Block 13 with fewer than N octets left, by induction on N
		(def F local skl_allW ((I T P R H M U S N class) (dummy c w set)) wff
			#"A. c A. w (paLT c N /\ skl_left M U (io_low S) w c -> skr_run I T P R H M (skl_env (pAdd U (x_len w)) (pAdd U (x_len (io_low S)))) skb_13 (io_result (io_ok S) w))")
		(theorem F sklAllWAt ((I T P R H M U S N class) (bound c w set))
			#"skl_allW I T P R H M U S N <-> A. c A. w (paLT c N /\ skl_left M U (io_low S) w c -> skr_run I T P R H M (skl_env (pAdd U (x_len w)) (pAdd U (x_len (io_low S)))) skb_13 (io_result (io_ok S) w))" 'Lbiid)
		(theorem F sklAllWC ((I T P R H M U S N K class) (bound c w set)) #"N = K -> (skl_allW I T P R H M U S N <-> skl_allW I T P R H M U S K)"
			'(syl5bb (!! sklAllWAt c w) @ syl6bb (!! sklAllWAt c w) @ !! aleqd c @ !! aleqd w @ imeq1d @ aneq1d ordLtCongR))
		(define ih-at (λ (goal) `(Lsyl (bi2i (!! sklAllWAt c w)) (!! iald c @ !! iald w (exp ,goal)))))
		(theorem F skl_writeLoop ((bound i s h t set) (F (class i)) (G (wff i s)) (I P R H M U N class) (high #"G -> ~ paLT u800000000000 (pAdd U u100000000)")
				(b2 #"G -> skv_is P u2 (pr (sxd_from1 mz) skb_2)") (b13 #"G -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)"))
			#"G -> pNat N -> skl_allW I (io_step i F) P R H M U s N"
			(let ((g (λ (n p) `(Lsyl ,p ,(up n)))) (h (λ (d) (at d 3))))
				(named
					`(!! interpIndD h t sklAllWC sklAllWC sklAllWC sklAllWC
						,(ih-at `(sylc absurd (Lsyl ordZeroLeast (Lsyl ,(left 'nc) ,(snd 'anr))) ,(fst 'anr)))
						(exp ,(ih-at
							`(!! skl_writeTurn i s w c x n r m v j e d b ,(snd 'anr) ,(g 3 'high) ,(g 3 'b2) ,(g 3 'b13)
								(Lmpd (iand (Lsyl sklFewer (iand (iand ,(at 4 1) ,(fst (h 4))) (iand (iand (Lsyl ,(left 'nc) ,(snd (h 4))) (Lsyl ,(left 'nc) ,(snd 'anr))) ,(fst 'anr)))) ,(snd 'anr))
									,(all-of '(n x) `(Lsyl (bi1i (!! sklAllWAt n x)) ,(at 4 2)))))))))))

		# At the start nothing is written
		(theorem F sklSliceAt0 ((M A class) (bound i b j set)) #"bytes_seq (bytes_slice M A mz) mz -> bytes_slice M A mz = mz"
			`(Lmpd (La1i (!! ax_gen i (!! ax_gen b
							(ibii (Lsyl sklNoIndex (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (absurd bytes_emptyAt)))))
				(Lmpd (La1i bytes_emptySeq) (!! bytes_ext i b))))
		(theorem F sklStartC ((M U L W K class)) #"W = mz /\ K = x_len L -> (skl_left M U L W K <-> skl_left M U L mz (x_len L))" (proof (by congr)))
		(theorem F sklSlice0 ((M U L class)) #"skm_buf M U u100000000 L -> bytes_slice M U mz = mz"
			(let ((size (pth 'anl 'anl 'anr)))
				(named `(Lsyl (!! sklSliceAt0 q7 q8 q9)
						(Lsyl (!! skmReadHead ,@qs) (iand (iand ,(pth 'anl 'anl 'anl) (iand (iand (La1i pZeroNat) ,size) (Lsyl ordZeroLeast ,size))) ,(pth 'anr 'anl)))))))
		(theorem F sklBufLen ((M U N L class)) #"skm_buf M U N L -> pNat (x_len L)" `(Lsyl skmLen ,(pth 'anl 'anr 'anl)))
		(theorem F sklLeftAll ((M U L class)) #"skm_buf M U u100000000 L -> skl_left M U L mz (x_len L)"
			(let ((no `(La1i (ax_mp mEqId sklLenNil))))
				`(iand Lid (iand (iand (La1i ioSeqNil) (opsSym (mEqTrd (Lsyl skmSliceLenC ,no) sklSlice0)))
						(iand sklBufLen (mEqTrd (Lsyl Taddeq1 ,no) (Dadd01 sklBufLen)))))))
		(theorem F sklStartRunC ((I T P R H M U E S W class)) #"W = mz -> (skr_run I T P R H M (skl_env (pAdd U (x_len W)) E) skb_13 (io_result (io_ok S) W) <-> skr_run I T P R H M (skl_env (pAdd U (x_len mz)) E) skb_13 (io_result (io_ok S) mz))" (proof (by congr)))
		# Without octets the only event is the exit with 0
		(theorem F sklLowNone ((S class)) #"S = mz -> x_len (io_low S) = mz" '(mEqTrd (Lsyl sklLenC ioLowC) (La1i (ax_mp skw_nil sklLenNil))))
		(theorem F sklLtBoth ((A B C D class)) #"A = B /\ C = D -> (paLT A C <-> paLT B D)" (proof (by congr)))
		(theorem F skl_writeEmptyE ((bound c w set) (Q wff) (I T P R H U B class) (m s set)
				(buf #"Q -> skm_buf m U u100000000 (io_low s)") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)")
				(z #"Q -> s = mz") (ev #"Q -> pr B (pr (linux_amd64_exitEvent mz) mz) e. T"))
			#"Q -> skr_run I T P R H m (skl_env U (pAdd U (x_len (io_low s)))) skb_13 B"
			`(mpbid (Lsyl sklEnvA (Lsyl sklPlusNo (iand (Lsyl ,(pth 'anl 'anl 'anl) buf) (La1i mEqId))))
				(!! opsUse c (Lsyl abpD_natSet (Lsyl sklBufLen buf)) (!! opsUse w (La1i ,(num 0))
					(mpbid (Lsyl sklEnvA (Lsyl Taddeq2 (mEqTrd (Lsyl sklLenNil anr) (opsSym (La1i (ax_mp mEqId sklLenNil))))))
						(skl_writeEnd (mpbird (Lsyl sklStartC (iand anr ,(at 2 1))) (Lsyl sklLeftAll (Lsyl buf ,(up 2)))) (Lsyl high ,(up 2))
							(mEqTrd ,(at 2 1) (Lsyl sklLowNone (Lsyl z ,(up 2)))) (Lsyl ev ,(up 2))))))))
		(theorem F sklWrittenE ((bound i s c w h t k set) (F (class i)) (Q (wff i s)) (I P R H U class) (m set)
				(buf #"Q -> skm_buf m U u100000000 (io_low s)") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)")
				(b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)")
				(b13 #"Q -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)"))
			#"Q -> skr_run I (io_step i F) P R H m (skl_env U (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) mz)"
			(let ((q (λ (p) `(Lsyl ,p ,(up 3)))) (size '(Lsyl pSuccNat (Lsyl sklBufLen buf))))
				`(mpbid (Lsyl sklEnvA (Lsyl sklPlusNo (iand (Lsyl ,(pth 'anl 'anl 'anl) buf) (La1i mEqId))))
					(!! opsUse k (Lsyl abpD_natSet ,size) (!! opsUse c (Lsyl abpD_natSet (Lsyl sklBufLen (Lsyl buf anl))) (!! opsUse w (La1i ,(num 0))
						(mpbid (Lsyl sklStartRunC anr)
							(Lmpd (iand (mpbird (Lsyl sklLtBoth (iand ,(at 3 2) ,(at 3 1))) (Lsyl ordLtSuccSelf (Lsyl sklBufLen ,(q 'buf))))
									(mpbird (Lsyl sklStartC (iand anr ,(at 3 2))) (Lsyl sklLeftAll ,(q 'buf))))
								,(all-of '(c w) `(Lsyl (bi1i (!! sklAllWAt c w))
									(Lmpd (mpbird (Lsyl bNatCong ,(at 3 1)) ,(q size)) (!! skl_writeLoop i s h t ,(q 'high) ,(q 'b2) ,(q 'b13)))))))))))))
		(theorem F pub skl_written ((bound i s set) (F (class i)) (Q (wff i s)) (I P R H U class) (m set)
				(buf #"Q -> skm_buf m U u100000000 (io_low s)") (high #"Q -> ~ paLT u800000000000 (pAdd U u100000000)")
				(b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)")
				(b13 #"Q -> skv_is P (Tb1 (Tb0 (Tb1 u1))) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_13)"))
			#"Q -> skr_run I (io_step i F) P R H m (skl_env U (pAdd U (x_len (io_low s)))) skb_13 (io_result (io_ok s) mz)"
			(named '(!! sklWrittenE i s q1 q2 q3 q4 q5 buf high b2 b13)))
))
