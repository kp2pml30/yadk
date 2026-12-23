# The read loop, blocks 0 and 3: stdin goes to the buffer until a read gives 0 octets
(define-library (frontend sx baseline proof read)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of after)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend sx baseline proof exec) F) frontend/sx/baseline/proof/exec:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/read"))
		(import-unit F frontend/sx/baseline/proof/exec:F)
		(import-unit F logic/word/lia:F)
		(define V 'xSetS)

		# The steps of `io_traces` that the loop makes, 1 per outcome of a read, and the exits with 2 and 3
		(define (io-step s-set e-set t-set any)
			(wits `((s ,s-set) (e ,e-set) (t ,t-set) (p (xSetP ,V ,V)))
				`(sylc xElL ,(cong2 (at 4 1) `(mEqTrd ,(at 4 4) ,(cong2 (at 4 2) (at 4 3)))) (Lsyl ioStepI (iand ,(at 4 4) ,any)))))
		(define (io-give c arm)
			`(ax_mp tru ,(io-step 'hB (pS (num 60) (num c)) (num 0)
				`(orrd (iand (Lsyl sklExit (iand (mpbird (noteqd (Lsyl Teqeq1 ,(at 4 1))) (La1i nb)) (,arm ,(at 4 2)))) ,(at 4 3))))))
		(theorem F sklExit ((S E class)) #"~ S = mz /\ (E = linux_amd64_exitEvent u2 \/ E = linux_amd64_exitEvent (Tb1 u1)) -> io_exit S E" (named '(orrd Lid)))
		(theorem F skl_give2 ((bound i set) (F (class i)) (B class) (hB #"xSet B") (nb #"~ B = mz"))
			#"pr B (pr (linux_amd64_exitEvent u2) mz) e. io_step i F" (io-give 2 'orld))
		(theorem F skl_give3 ((bound i set) (F (class i)) (B class) (hB #"xSet B") (nb #"~ B = mz"))
			#"pr B (pr (linux_amd64_exitEvent (Tb1 u1)) mz) e. io_step i F" (io-give 3 'orrd))
		# the context is 0 < n /\ REST, T-SET is of the state after it
		(define (io-reads t-set case)
			(io-step `(xSetP ,(num 0) ,V) (pS (num 0) (num 0) V V V) t-set
				`(orld (orld (Lsyl (!! ioReadI i a n r d)
						,(ex '(a n r d) `(iand (iand ,(at 4 1) (iand ,(fst (up 4)) ,(at 4 2))) ,case)))))))
		(define rest (snd (up 4)))
		(theorem F skl_ioMore ((bound i set) (F (class i)) (bound a n r d b set))
			#"paLT mz n /\ ((io_moved n r /\ bytes_seq d r) /\ b = io_cat a d) -> pr (io_reading a) (pr (linux_amd64_readEvent mz n r d) (io_reading b)) e. io_step i F"
			(io-reads `(xSetP ,(num 0) ,V) `(orld (orld (iand ,(fst rest) (mEqTrd ,(at 4 3) (Lsyl xEq2 ,(snd rest))))))))
		(theorem F skl_ioEnd ((bound i set) (F (class i)) (bound a n r d f set))
			#"paLT mz n /\ ((r = mz /\ d = mz) /\ io_at i F a f) -> pr (io_reading a) (pr (linux_amd64_readEvent mz n r d) (io_result f mz)) e. io_step i F"
			(io-reads (pS (num 1) V (num 0)) `(orld (orrd (iand ,(fst rest) ,(ex '(f) `(iand ,(snd rest) ,(at 4 3))))))))
		(theorem F skl_ioFail ((bound i set) (F (class i)) (bound a n r d set))
			#"paLT mz n /\ (linux_amd64_error r /\ d = mz) -> pr (io_reading a) (pr (linux_amd64_readEvent mz n r d) io_failed) e. io_step i F"
			(io-reads `(xSetP ,(num 2) ,(num 0)) `(orrd (iand ,rest ,(at 4 3)))))

		# What follows a read of R octets of C: the names 3 and 6 are C and R, 1 and 2 the start and the end of the octets
		(define got (after 8 (cadr (block-of 3))))
		(define stores 'anr)
		(define (known p) `(Lsyl ,p anl))
		(define env (zip (λ (k p) (list k (known p) #f)) '(1 2 3 4 6) '(g1 g2 g3 g4 g6)))
		(define (got-test case) (test-op 'skv_opLtu stores (look env 3) (look env 6) (known 'nc) (known 'nr) case))
		(define BIT `(xSetP ,(num 0) ,(num 1)))
		(define (branch rule k env go)
			`(,rule ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k)) ,(look env (cadr k)) ,go))
		(theorem F skl_gotError ((Q wff) (I T P R H M G B C W class) (g3 #"Q -> skv_is G (Tb1 u1) (pr (yb_bv u40) C)")
				(g6 #"Q -> skv_is G (Tb0 (Tb1 u1)) (pr (yb_bv u40) W)") (nc #"Q -> pNat C") (nr #"Q -> pNat W") (lt #"Q -> paLT C W")
				(b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)") (ev #"Q -> pr B (pr (linux_amd64_exitEvent (Tb1 u1)) mz) e. T"))
			#"Q -> skr_run I T P R H M G skb_got B"
			`(skr_sets ,(run-let got BIT (got-test `(orld (iand ,(known 'lt) ,refl)))
				(branch 'skr_branch1 (cadddr got) (put-test 5 1 env) `(skx_to3 ,(known 'b2) ,(known 'ev))))))

		# The words of the buffer, for block 3
		(def F skl_env ((A B class)) class #"sxd_from1 (sxd_cons (pr (yb_bv u40) A) (sxd_cons (pr (yb_bv u40) B) mz))")
		(define WORDS (set-of-types (list BV64 BV64)))
		(define body3 (set-of-body (cadr (block-of 3))))
		# to where 6 is tested for 0, in ENV; ARM proves the case, GO is of the branch taken there
		(define test0 (cadddr (cadddr got)))
		(define env0 (put-word 5 '(La1i pZeroNat) (put-test 5 0 env)))
		(define (to-test0 case z rule go)
			(let ((k (cadddr test0)))
				(run-let got BIT (got-test `(orrd (iand ,(known 'le) ,refl)))
					(branch 'skr_branch0 (cadddr got) (put-test 5 0 env)
						(run-let test0 BV64 (const-op stores 0)
							(run-let k BIT (test-op 'skv_opEq stores (look env0 6) (look env0 5) (known 'nr) '(La1i pZeroNat) case)
								(branch rule (cadddr k) (put-test 5 z env0) go)))))))
		(define tested (cadddr (cadddr test0)))
		(theorem F skl_gotMore ((Q wff) (I T P R H M G B A E C W class) (g1 #"Q -> skv_is G u1 (pr (yb_bv u40) A)") (g2 #"Q -> skv_is G u2 (pr (yb_bv u40) E)")
				(g3 #"Q -> skv_is G (Tb1 u1) (pr (yb_bv u40) C)") (g6 #"Q -> skv_is G (Tb0 (Tb1 u1)) (pr (yb_bv u40) W)")
				(na #"Q -> pNat A") (ne #"Q -> pNat E") (nc #"Q -> pNat C") (nr #"Q -> pNat W") (le #"Q -> ~ paLT C W") (nz #"Q -> ~ W = mz")
				(lt #"Q -> paLT (pAdd E W) word_mod64")
				(b3 #"Q -> skv_is P (Tb1 u1) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_3)")
				(go #"Q -> skr_run I T P R H M (skl_env A (pAdd E W)) skb_3 B"))
			#"Q -> skr_run I T P R H M G skb_got B"
			(let* ((k (cadddr tested)) (end `(sylc pAddNat ,(known 'ne) ,(known 'nr))) (env1 (put-test 5 0 env0)))
				`(skr_sets ,(to-test0 `(orrd (iand ,(known 'nz) ,refl)) 0 'skr_branch0
					(run-let k BV64
						(word-op 'skv_opAdd stores (look env1 2) (look env1 6) (known 'ne) (known 'nr) end (known 'lt) `(Lsyl skxRemSelf (iand ,end ,(known 'lt))))
						(run-jump 3 (put-word 2 end env1) '(1 2) (list (word-of (known 'na)) (word-of end)) WORDS body3 (known 'b3) (known 'go)))))))
		(define ANY `(xSetP ,(num 2) ,(num 0)))
		(define (new-args env) `(mEqTrd (La1i skv_newArgs) (Lsyl sxd_from1Eq (sylc sxd_consEq ,refl ,(args-are env '(1 2))))))
		(theorem F skl_gotEnd ((Q wff) (I T P R H M G B A E C W K class) (bound o j set) (hK #"xSet K")
				(g1 #"Q -> skv_is G u1 (pr (yb_bv u40) A)") (g2 #"Q -> skv_is G u2 (pr (yb_bv u40) E)")
				(g3 #"Q -> skv_is G (Tb1 u1) (pr (yb_bv u40) C)") (g4 #"Q -> skv_is G u4 (pr (yb_bv u40) mz)")
				(g6 #"Q -> skv_is G (Tb0 (Tb1 u1)) (pr (yb_bv u40) W)")
				(na #"Q -> pNat A") (ne #"Q -> pNat E") (nc #"Q -> pNat C") (nr #"Q -> pNat W") (le #"Q -> ~ paLT C W") (z#"Q -> W = mz")
				(b1 #"Q -> skv_is P u1 (pr (sxd_from1 mz) skb_1)")
				(b4 #"Q -> skv_is P u4 (pr (sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))) K)")
				(ev #"Q -> pr B (pr (linux_amd64_exitEvent u2) mz) e. T")
				(go #"Q /\ yo_makes H mz u8 o j -> skr_run I T P R j M (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) A) (sxd_cons (pr (yb_bv u40) E) mz)))) K B"))
			#"Q -> skr_run I T P R H M G skb_got B"
			(let* ((k (caddr tested)) (env1 (put-word 5 `(La1i ,(bkM-nat 8)) (put-test 5 1 env0))) (none (set-of-args '())))
				`(skr_sets ,(to-test0 `(orld (iand ,(known 'z) ,refl)) 1 'skr_branch1
					(run-let k BV64 (const-op stores 8)
						`(!! skr_new o j ,(num 4) ,(num 5) ,(num 4) (skxFromSet ,(set-of-args '(1 2))) ,(num 1) ,none ,(num 0) ,(num 8)
							,(set-of-types (list ANY BV64 BV64)) hK ,none ,(set-of-body (cadr (block-of 1)))
							(iand ,(look env1 4) ,(look env1 5))
							(iand (Lsyl skv_okFrom (Lsyl skv_okFrom ,(args-ok env1 '(1 2)))) (La1i (!! skv_noOne o)))
							(mEqTrd (Lsyl skxTypesC ,(new-args env1))
								,(from1 'skv_typesFrom (types-are (list (cons ANY `(La1i (xSetP ,(num 1) ,(num 0)))) (word-of (known 'na)) (word-of (known 'ne))))))
							,(known 'b4) (La1i (ax_mp skv_okNil skv_okFrom)) (La1i (Teqtr (skxTypesI skxNoArgs) skxNoTypes)) ,(known 'b1)
							(mpbird (Lsyl skxEnvC (Lsyl ,(new-args env1) anl)) (Lsyl go (iand (Lsyl anl anl) anr)))
							(skx_exit2 (Lsyl ,(known 'ev) anl))))))))

		# The octets A in the memory M are what was read so far, in a buffer of 2^32 octets at P that ends by 2^47
		(def F skl_inv ((M P A class)) wff #"skm_buf M P u100000000 A /\ ~ paLT u800000000000 (pAdd P u100000000)")
		(define inv-p (pth 'anl 'anl 'anl 'anl))
		(define inv-seq (pth 'anl 'anl 'anr 'anl))
		(theorem F sklSet ((M A N D class)) #"skm_buf M A N D -> xSet D"
			(let ((is (pth 'anr 'anr)))
				`(mpbid (Lsyl abp_scSetC ,is) (Lsyl abp_scSliceSet (mpbird (Lsyl xSeqC ,is) ,(pth 'anl 'anr 'anl))))))
		(theorem F sklBufDC ((M A N D D2 class)) #"D = D2 -> (skm_buf M A N D <-> skm_buf M A N D2)" (proof (by congr)))
		(theorem F sklEnvC ((A B B2 class)) #"B = B2 -> skl_env A B = skl_env A B2" (proof (by congr)))
		# A result over C is an error, and only then
		(theorem F sklErrLt1 ((C R class) (e set)) #"(pNat C /\ ~ paLT u100000000 C) /\ (pNat R /\ ((word_below u1000 e /\ paLT mz e) /\ pAdd R e = word_mod64)) -> paLT C R" (proof (by lia :cert ((1 1) (0 -1) (2 1)))))
		(theorem F sklErrE ((R class) (bound e set)) #"linux_amd64_error R -> pNat R /\ E. e ((word_below u1000 e /\ paLT mz e) /\ pAdd R e = word_mod64)" 'Lid)
		(theorem F sklErrNat ((R class)) #"linux_amd64_error R -> pNat R" (named '(Lsyl anl sklErrE)))
		(theorem F sklErrLtE ((C R class) (bound e set))#"(pNat C /\ ~ paLT u100000000 C) /\ linux_amd64_error R -> paLT C R"
			(uses '(e) '(Lsyl anr (Lsyl (!! sklErrE e) anr)) `(Lsyl sklErrLt1 (iand ,(fst 'anl) (iand (Lsyl sklErrNat ,(snd 'anl)) anr)))))
		(theorem F sklErrLt ((C R class)) #"(pNat C /\ ~ paLT u100000000 C) /\ linux_amd64_error R -> paLT C R" (named 'sklErrLtE))
		(theorem F sklSums ((P L C class)) #"((pNat P /\ (pNat L /\ pNat C)) /\ pAdd L C = u100000000) /\ ~ paLT u800000000000 (pAdd P u100000000) -> ((~ paLT u100000000 C /\ paLT C word_mod64) /\ paLT (pAdd P u100000000) word_mod64) /\ pAdd P u100000000 = pAdd C (pAdd P L)" (proof (by lia :cert (((((0 1)) ((0 1))) ((1 1))) ((0 -1))))))
		(theorem F sklEnd ((P L C R class)) #"((pNat P /\ (pNat L /\ pNat C)) /\ pAdd L C = u100000000) /\ (~ paLT u800000000000 (pAdd P u100000000) /\ (pNat R /\ ~ paLT C R)) -> paLT (pAdd (pAdd P L) R) word_mod64 /\ pAdd P (pAdd L R) = pAdd (pAdd P L) R" (proof (by lia :cert (((2 1) (1 1) (0 1)) #false))))
		(theorem F sklPos ((R class)) #"pNat R /\ ~ R = mz -> paLT mz R" '(sylc ordNonzero anl anr))

		# The same with C octets left
		(def F local skl_at ((M U A C class)) wff #"skl_inv M U A /\ (pNat C /\ pAdd (x_len A) C = u100000000)")
		(theorem F sklLen ((D class)) #"x_seq D -> pNat (x_len D)" 'bytes_nat)
		(theorem F sklNats ((M U A C class)) #"skl_at M U A C -> ((pNat U /\ (pNat (x_len A) /\ pNat C)) /\ pAdd (x_len A) C = u100000000) /\ ~ paLT u800000000000 (pAdd U u100000000)"
			`(iand (iand (iand (Lsyl ,inv-p anl) (iand (Lsyl sklLen (Lsyl ,inv-seq anl)) ,(fst 'anr))) ,(snd 'anr)) (Lsyl anr anl)))
		(define env-len "(pAdd U (x_len a))")
		(define at-nats `(Lsyl sklNats ,(known 'st)))
		(define at-sums `(Lsyl sklSums ,at-nats))
		(define nu (pth at-nats 'anl 'anl 'anl))
		(define nl (pth at-nats 'anl 'anl 'anr 'anl))
		(define nc (pth at-nats 'anl 'anl 'anr 'anr))
		(define ne-end `(sylc pAddNat ,nu ,nl))
		(define ntop `(sylc pAddNat ,nu (La1i ,(bkM-nat (expt 2 32)))))

		# The words that block 3 has for its arguments
		(theorem F sklOne () #"ms mz = u1" (proof (by lia)))
		(theorem F sklTwo () #"ms (ms mz) = u2" (proof (by lia)))
		(theorem F sklEnv1 ((A B class)) #"pNat A -> skv_is (skl_env A B) u1 (pr (yb_bv u40) A)"
			`(mpd (Lsyl skv_from1 (Lsyl skv_cons0 skxWord)) (La1i (ax_mp (iani (iani mEqId sklOne) mEqId) skv_isEq))))
		(theorem F sklEnv2 ((A B class)) #"pNat B -> skv_is (skl_env A B) u2 (pr (yb_bv u40) B)"
			`(mpd (Lsyl skv_from1 (Lsyl skv_consS (Lsyl skv_cons0 skxWord))) (La1i (ax_mp (iani (iani mEqId sklTwo) mEqId) skv_isEq))))
		(define args-env `((1 (Lsyl sklEnv1 ,nu) #f) (2 (Lsyl sklEnv2 ,ne-end) #f)))
		(define zero '(La1i pZeroNat))
		# Block 3 to its branch, whose environment BRANCH gets
		(define (drop-lets n k) (if (= n 0) k (drop-lets (- n 1) (cadddr k))))
		(define (to-branch case z rule branch-go)
			(let* ((k0 (cadr (block-of 3))) (k (λ (n) (drop-lets n k0)))
					(e1 (put-word 3 `(La1i ,(bkM-nat (expt 2 32))) args-env)) (e2 (put-word 3 ntop e1)) (e3 (put-word 3 nc e2))
					(e4 (put-word 4 zero e3)) (e5 (put-word 5 zero e4)) (e6 (put-test 5 z e5)) (top (pth at-sums 'anl 'anr)))
				`(skr_sets
					,(run-let (k 0) BV64 (const-op stores (expt 2 32))
						(run-let (k 1) BV64
							(word-op 'skv_opAdd stores (look e1 1) (look e1 3) nu `(La1i ,(bkM-nat (expt 2 32))) ntop top `(Lsyl skxRemSelf (iand ,ntop ,top)))
							(run-let (k 2) BV64
								(word-op 'skv_opSub stores (look e2 3) (look e2 2) ntop ne-end nc (pth at-sums 'anl 'anl 'anr)
									`(mpbid (Lsyl skxRemC ,(snd at-sums)) (Lsyl skxRemSelf (iand ,ntop ,top))))
								(run-let (k 3) BV64 (const-op stores 0)
									(run-let (k 4) BV64 (const-op stores 0)
										(run-let (k 5) BIT (test-op 'skv_opEq stores (look e5 3) (look e5 5) nc zero case)
											(branch rule (k 6) e6 (branch-go e6)))))))))))
		(theorem F skl_full ((Q wff) (I T P R H M U B class) (a c set) (st #"Q -> skl_at M U a c") (z #"Q -> c = mz")
				(b1 #"Q -> skv_is P u1 (pr (sxd_from1 mz) skb_1)") (ev #"Q -> pr B (pr (linux_amd64_exitEvent u2) mz) e. T"))
			#"Q -> skr_run I T P R H M (skl_env U (pAdd U (x_len a))) skb_3 B"
			(to-branch `(orld (iand ,(known 'z) ,refl)) 1 'skr_branch1 (λ (env) `(skx_to2 ,(known 'b1) ,(known 'ev)))))
		(def F local skl_envR ((A E C R class)) class
			(string-append "yb_set (yb_set (yb_set (yb_set (yb_set (yb_set (yb_set (skl_env A E) (Tb1 u1) (pr (yb_bv u40) u100000000)) (Tb1 u1) (pr (yb_bv u40) (pAdd A u100000000))) "
				"(Tb1 u1) (pr (yb_bv u40) C)) u4 (pr (yb_bv u40) mz)) (Tb1 u2) (pr (yb_bv u40) mz)) (Tb1 u2) (pr (yb_bv u1) mz)) (Tb0 (Tb1 u1)) (pr (yb_bv u40) R)"))
		(theorem F skl_toRead ((Q wff) (I T P R H M U B class) (a c set) (bound r m v i e d set) (st #"Q -> skl_at M U a c") (nz #"Q -> ~ c = mz")
				(go #"Q /\ linux_amd64_readRel M mz (pAdd U (x_len a)) c r m e -> E. d (pr B (pr e d) e. T /\ skr_run I T P R H m (skl_envR U (pAdd U (x_len a)) c r) skb_got d)"))
			#"Q -> skr_run I T P R H M (skl_env U (pAdd U (x_len a))) skb_3 B"
			(to-branch `(orrd (iand ,(known 'nz) ,refl)) 0 'skr_branch0
				(λ (env)
					`(!! skr_letRead r m v i e d ,(num 6) ,(num 4) ,(num 2) ,(num 3) ,(set-of-body got)
						(iand (iand ,(look env 4) ,(look env 2)) ,(look env 3))
						(iand (iand ,zero ,ne-end) (iand ,nc (Lsyl anr (Lsyl (!! skm_bufRest i b t j k q) (iand (Lsyl anl (Lsyl anl ,(known 'st))) (Lsyl anr ,(known 'st)))))))
						(Lsyl go (iand (Lsyl anl anl) anr))))))

		# After the read, 1 lemma per answer of Linux. Q has the state before it
		(define (got-env nr)
			(put-word 6 nr (put-test 5 0 (put-word 5 zero (put-word 4 zero (put-word 3 nc (put-word 3 ntop (put-word 3 `(La1i ,(bkM-nat (expt 2 32))) args-env))))))))
		# BODY from hypotheses that are `known`
		(define (as-known body) `(Lmpd (La1i tru) (exp ,body)))
		(define pos `(Lsyl sklPos (iand ,nc ,(known 'nz))))
		(define fits `(iand ,nc ,(pth at-sums 'anl 'anl 'anl)))
		(theorem F skl_failed ((bound i a c r d set) (F (class i)) (Q (wff i a c r d)) (I P R H M M2 U class) (st #"Q -> skl_at M U a c") (nz #"Q -> ~ c = mz")
				(er #"Q -> linux_amd64_error r /\ d = mz") (b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)"))
			#"Q -> pr (io_reading a) (pr (linux_amd64_readEvent mz c r d) io_failed) e. io_step i F /\ skr_run I (io_step i F) P R H M2 (skl_envR U (pAdd U (x_len a)) c r) skb_got io_failed"
			(let* ((nr `(Lsyl sklErrNat ,(fst (known 'er)))) (env (got-env nr)))
				(as-known
					`(iand (Lsyl (!! skl_ioFail i) (iand ,pos ,(known 'er)))
						(skl_gotError ,(look env 3) ,(look env 6) ,nc ,nr (Lsyl sklErrLt (iand ,fits ,(fst (known 'er)))) ,(known 'b2)
							(La1i (skl_give3 (xSetP ,(num 2) ,(num 0)) (xPairNe ,(num 2)))))))))
		(define count-nat (fst (known 'cn)))
		(define count-le (snd (known 'cn)))
		(define end-facts `(Lsyl sklEnd (iand ,(fst at-nats) (iand ,(snd at-nats) ,(known 'cn)))))
		(theorem F skl_short ((bound i a b c r d set) (F (class i)) (Q (wff i a b c r d)) (I P R H M M2 U class) (st #"Q -> skl_at M U a c") (nz #"Q -> ~ c = mz")
				(cn #"Q -> pNat r /\ ~ paLT c r") (rz #"Q -> ~ r = mz") (ds #"Q -> bytes_seq d r") (is #"Q -> b = io_cat a d")
				(lb #"Q -> x_len b = pAdd (x_len a) r")
				(b3 #"Q -> skv_is P (Tb1 u1) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_3)")
				(go #"Q -> skr_run I (io_step i F) P R H M2 (skl_env U (pAdd U (x_len b))) skb_3 (io_reading b)"))
			#"Q -> pr (io_reading a) (pr (linux_amd64_readEvent mz c r d) (io_reading b)) e. io_step i F /\ skr_run I (io_step i F) P R H M2 (skl_envR U (pAdd U (x_len a)) c r) skb_got (io_reading b)"
			(let ((env (got-env count-nat)))
				(as-known
					`(iand
						(Lsyl (!! skl_ioMore i)
							(iand ,pos (iand (iand (iand (iand (Lsyl sklPos (iand ,count-nat ,(known 'rz))) ,count-le)
											(mtd ,count-le (exp (Lsyl sklErrLt (iand (Lsyl ,fits anl) anr))))) ,(known 'ds)) ,(known 'is))))
						(skl_gotMore ,(look env 1) ,(look env 2) ,(look env 3) ,(look env 6) ,nu ,ne-end ,nc ,count-nat ,count-le ,(known 'rz)
							,(fst end-facts) ,(known 'b3)
							(mpbid (Lsyl skxEnvC (Lsyl sklEnvC (mEqTrd (Lsyl Taddeq2 ,(known 'lb)) ,(snd end-facts)))) ,(known 'go)))))))
		(theorem F sklLtNotC ((C R S class)) #"R = S -> (~ paLT C R <-> ~ paLT C S)" (proof (by congr)))
		# at the end of the input
		(theorem F skl_ended ((bound i a c r d f o j set) (F (class i)) (Q (wff i a c r d f)) (I P R H M M2 U K class) (hK #"xSet K")
				(st #"Q -> skl_at M U a c") (nz #"Q -> ~ c = mz") (rz #"Q -> r = mz /\ d = mz") (fa #"Q -> io_at i F a f")
				(b1 #"Q -> skv_is P u1 (pr (sxd_from1 mz) skb_1)")
				(b4 #"Q -> skv_is P u4 (pr (sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))) K)")
				(go #"Q /\ yo_makes H mz u8 o j -> skr_run I (io_step i F) P R j M2 (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) U) (sxd_cons (pr (yb_bv u40) (pAdd U (x_len a))) mz)))) K (io_result f mz)"))
			#"Q -> pr (io_reading a) (pr (linux_amd64_readEvent mz c r d) (io_result f mz)) e. io_step i F /\ skr_run I (io_step i F) P R H M2 (skl_envR U (pAdd U (x_len a)) c r) skb_got (io_result f mz)"
			(let* ((z (fst (known 'rz))) (nr `(mpbird (Lsyl bNatCong ,z) ,zero)) (env (got-env nr)))
				(as-known
					`(iand (Lsyl (!! skl_ioEnd i) (iand ,pos (iand ,(known 'rz) ,(known 'fa))))
						(!! skl_gotEnd o j hK ,(look env 1) ,(look env 2) ,(look env 3) ,(look env 4) ,(look env 6) ,nu ,ne-end ,nc ,nr
							(mpbird (Lsyl sklLtNotC ,z) (Lsyl ordZeroLeast ,nc)) ,z ,(known 'b1) ,(known 'b4)
							(La1i (skl_give2 (xSetP ,(num 1) (xSetP ,V ,(num 0))) (xPairNe ,(num 1))))
							(Lsyl go (iand (Lsyl anl anl) anr)))))))

		# The buffer after a read of R octets, and the octets D that it gave
		(theorem F sklNoIndex ((i set) (Q wff)) #"word_below mz i -> Q" '(absurd bytes_noZeroIndex))
		(theorem F sklSliceNone ((W class) (bound i b j set)) #"bytes_seq (bytes_slice W mz mz) mz -> bytes_slice W mz mz = mz"
			`(Lmpd (La1i (!! ax_gen i (!! ax_gen b
							(ibii (Lsyl sklNoIndex (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (absurd bytes_emptyAt)))))
				(Lmpd (La1i bytes_emptySeq) (!! bytes_ext i b))))
		(theorem F sklSeqC ((D E R class)) #"D = E /\ R = mz -> (bytes_seq D R <-> bytes_seq E mz)" (proof (by congr)))
		(theorem F sklSliceC ((D W R class)) #"D = bytes_slice W mz R /\ R = mz -> D = bytes_slice W mz mz" '(mEqTrd anl (Lsyl skmSliceLenC anr)))
		(theorem F sklNone ((D W R class)) #"bytes_seq D R /\ (R = mz /\ D = bytes_slice W mz R) -> D = mz"
			(let ((is '(Lsyl sklSliceC (Lsyl ancom anr))))
				(named `(mEqTrd ,is (Lsyl sklSliceNone (mpbid (Lsyl sklSeqC (iand ,is ,(fst 'anr))) anl))))))
		(theorem F sklReadC ((M U A D E R class)) #"D = E -> ((skl_inv M U (io_cat A D) /\ x_len (io_cat A D) = pAdd (x_len A) R) /\ bytes_seq D R <-> (skl_inv M U (io_cat A E) /\ x_len (io_cat A E) = pAdd (x_len A) R) /\ bytes_seq E R)"
			(proof (by congr)))
		(theorem F sklAtRead ((K M U A C W R D class))
			#"(skl_at K U A C /\ (bytes_seq W C /\ (pNat R /\ ~ paLT C R))) /\ (M = seq_write K (pAdd U (x_len A)) W C /\ D = bytes_slice W mz R) -> (skl_inv M U (io_cat A D) /\ x_len (io_cat A D) = pAdd (x_len A) R) /\ bytes_seq D R"
			(named
				`(mpbird (Lsyl sklReadC ,(pth 'anr 'anr))
					,(note `(Lsyl skm_bufRead (iand (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr)) ,(pth 'anr 'anl)))
						`(iand (iand (iand ,(fst 'anr) ,(pth 'anl 'anl 'anl 'anl 'anr)) ,(snd 'anr)) (Lsyl skmTakeSeq ,(pth 'anl 'anl 'anr)))))))
		(theorem F sklRest1 ((L R C N class) (n set)) #"(((pNat L /\ pNat C) /\ pAdd L C = u100000000) /\ (pNat R /\ paLT mz R)) /\ ((finiteNat n /\ pAdd R n = C) /\ N = pAdd L R) -> (paLT n C /\ pNat n) /\ pAdd N n = u100000000"
			(proof (by lia :cert ((((1 1) (3 1)) #false) ((2 1) (1 1) (0 1))))))
		(theorem F sklRest ((L R C N class) (n set)) #"(((pNat L /\ pNat C) /\ pAdd L C = u100000000) /\ (pNat R /\ ~ R = mz)) /\ ((finiteNat n /\ pAdd R n = C) /\ N = pAdd L R) -> (paLT n C /\ pNat n) /\ pAdd N n = u100000000"
			`(Lsyl sklRest1 (iand (iand ,(fst 'anl) (iand ,(pth 'anl 'anr 'anl) (Lsyl sklPos ,(pth 'anl 'anr)))) anr)))

		# 1 turn of block 3 with C octets left, where AGAIN is that for fewer
		(theorem F sklOutC ((I T P R H M G J B E S class) (e d set))
			#"e = E /\ d = S -> (pr B (pr e d) e. T /\ skr_run I T P R H M G J d <-> pr B (pr E S) e. T /\ skr_run I T P R H M G J S)" (proof (by congr)))
		(theorem F sklInvC ((M U A B class)) #"A = B -> (skl_inv M U A <-> skl_inv M U B)" (proof (by congr)))
		(theorem F sklLenC ((A B class)) #"A = B -> x_len A = x_len B" (proof (by congr)))
		(theorem F skl_turn ((bound i a c k r m v w e d x y f b n o j set) (F (class i)) (Q (wff i a c k)) (I P R H U K class) (hK #"xSet K")
				(st #"Q -> skl_at k U a c") (dom #"Q -> E. f io_at i F a f")
				(b1 #"Q -> skv_is P u1 (pr (sxd_from1 mz) skb_1)") (b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)")
				(b3 #"Q -> skv_is P (Tb1 u1) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_3)")
				(b4 #"Q -> skv_is P u4 (pr (sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))) K)")
				(end #"Q /\ ((skl_inv m U a /\ io_at i F a f) /\ yo_makes H mz u8 o j) -> skr_run I (io_step i F) P R j m (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) U) (sxd_cons (pr (yb_bv u40) (pAdd U (x_len a))) mz)))) K (io_result f mz)")
				(again #"Q /\ (paLT n c /\ skl_at m U b n) -> skr_run I (io_step i F) P R H m (skl_env U (pAdd U (x_len b))) skb_3 (io_reading b)"))
			#"Q -> skr_run I (io_step i F) P R H k (skl_env U (pAdd U (x_len a))) skb_3 (io_reading a)"
			(let* ((q (λ (n p) `(Lsyl ,p ,(up n)))) (reply (λ (n) (at n 3)))
					(out (λ (n p) `(mpbird (Lsyl sklOutC (iand ,(pth (reply n) 'anr 'anl) anr)) ,p)))
					(cn (λ (n) (fst (at n 4))))
					(read (λ (n)
						`(Lsyl sklAtRead (iand (iand ,(q n 'st) (iand ,(pth (reply n) 'anl 'anl) ,(cn n))) (iand ,(pth (reply n) 'anl 'anr) ,(snd (at n 4)))))))
					(failed
						(put-as 'd `(xSetP ,(num 2) ,(num 0))
							(out 5 `(!! skl_failed i a c r y ,(q 5 'st) ,(at 5 1) ,(at 5 4) ,(q 5 'b2)))))
					(ended
						(uses '(f) (q 5 'dom)
							(put-as 'd `(xSetP ,(num 1) (xSetP ,V ,(num 0)))
								(let* ((none (λ (n) `(Lsyl sklNone (iand ,(snd (read n)) (iand ,(at n 5) ,(snd (at n 4)))))))
										(same `(Lsyl ioCatNil (iand (Lsyl ,inv-seq (Lsyl anl ,(q 8 'st))) ,(none 8)))))
									(out 7 `(!! skl_ended i a c r y f o j hK ,(q 7 'st) ,(at 7 1) (iand ,(at 7 5) ,(none 7)) ,(at 7 6) ,(q 7 'b1) ,(q 7 'b4)
											(Lsyl end (iand ,(up 8) (iand (iand (mpbid (Lsyl sklInvC ,same) ,(fst (fst (read 8)))) ,(at 8 6)) ,(at 8 8))))))))))
					(short
						`(!! opsUse b (Lsyl sklSet (Lsyl anl ,(fst (fst (read 5)))))
							,(uses '(n) `(Lsyl (!! skmGap n) (iand (iand ,(fst (cn 6)) ,(fst (snd (q 6 'st)))) ,(snd (cn 6))))
								(put-as 'd `(xSetP ,(num 0) ,V)
									(let* ((len `(mEqTrd (Lsyl sklLenC ,(at 8 6)) ,(snd (fst (read 8)))))
											(nats `(Lsyl sklNats ,(q 8 'st)))
											(rest `(Lsyl sklRest (iand (iand (iand ,(pth nats 'anl 'anl 'anr) ,(pth nats 'anl 'anr)) (iand ,(fst (cn 8)) ,(at 8 5))) (iand ,(at 8 7) ,len)))))
										(out 8 `(!! skl_short i a b c r y ,(q 8 'st) ,(at 8 1) ,(cn 8) ,(at 8 5) ,(snd (read 8)) ,(at 8 6) ,len ,(q 8 'b3)
												(Lsyl again (iand ,(up 8) (iand ,(pth rest 'anl 'anl)
															(iand (mpbird (Lsyl sklInvC ,(at 8 6)) ,(fst (fst (read 8)))) (iand ,(pth rest 'anl 'anr) ,(snd rest))))))))))))))
				`(casesd
					(exp (skl_full ,(q 1 'st) anr ,(q 1 'b1) (La1i (skl_give2 (xSetP ,(num 0) ,V) (xPairNe ,(num 0))))))
					(exp (!! skl_toRead r m v w e d ,(q 1 'st) anr
						,(uses '(x y) '(Lsyl anr anr)
							(split (pth 'anr 'anr 'anr) `(casesd (exp ,ended) (exp ,short)) failed)))))))

		# Block 3 with fewer than N octets left, by induction on N
		(def F local skl_all ((I T P R H U N class) (dummy c k a set)) wff
			#"A. c A. k A. a (paLT c N /\ skl_at k U a c -> skr_run I T P R H k (skl_env U (pAdd U (x_len a))) skb_3 (io_reading a))")
		(theorem F sklAllAt ((I T P R H U N class) (bound c k a set))
			#"skl_all I T P R H U N <-> A. c A. k A. a (paLT c N /\ skl_at k U a c -> skr_run I T P R H k (skl_env U (pAdd U (x_len a))) skb_3 (io_reading a))" 'Lbiid)
		(theorem F sklAllC ((I T P R H U N M class) (bound c k a set)) #"N = M -> (skl_all I T P R H U N <-> skl_all I T P R H U M)"
			'(syl5bb (!! sklAllAt c k a) @ syl6bb (!! sklAllAt c k a) @ !! aleqd c @ !! aleqd k @ !! aleqd a @ imeq1d @ aneq1d ordLtCongR))
		(theorem F sklFewer ((C N Y class)) #"(pNat Y /\ paLT C (ms Y)) /\ ((pNat C /\ pNat N) /\ paLT N C) -> paLT N Y" (proof (by lia :cert ((1 1) (0 1)))))
		(define ih-at (λ (goal) `(Lsyl (bi2i (!! sklAllAt c k a)) (!! iald c @ !! iald k @ !! iald a (exp ,goal)))))
		(theorem F skl_loop ((bound i a m f o j s t set) (F (class i)) (G (wff i)) (I P R H U K N class) (hK #"xSet K") (dom #"G -> E. f io_at i F a f")
				(b1 #"G -> skv_is P u1 (pr (sxd_from1 mz) skb_1)") (b2 #"G -> skv_is P u2 (pr (sxd_from1 mz) skb_2)")
				(b3 #"G -> skv_is P (Tb1 u1) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_3)")
				(b4 #"G -> skv_is P u4 (pr (sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))) K)")
				(end #"G /\ ((skl_inv m U a /\ io_at i F a f) /\ yo_makes H mz u8 o j) -> skr_run I (io_step i F) P R j m (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) U) (sxd_cons (pr (yb_bv u40) (pAdd U (x_len a))) mz)))) K (io_result f mz)"))
			#"G -> pNat N -> skl_all I (io_step i F) P R H U N"
			(let ((g (λ (n p) `(Lsyl ,p ,(up n)))) (h (λ (d) (at d 3))))
				(named
					`(!! interpIndD s t sklAllC sklAllC sklAllC sklAllC
						,(ih-at `(sylc absurd (Lsyl ordZeroLeast ,(pth 'anr 'anr 'anr 'anl)) ,(fst 'anr)))
						(exp ,(ih-at
							`(!! skl_turn i a c k r m v w e d x y f b n o j hK ,(snd 'anr) ,(g 3 'dom) ,(g 3 'b1) ,(g 3 'b2) ,(g 3 'b3) ,(g 3 'b4)
								(Lsyl end (iand ,(up 4) anr))
								(Lmpd (iand (Lsyl sklFewer (iand (iand ,(at 4 1) ,(fst (h 4))) (iand (iand ,(pth (h 4) 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr 'anl)) ,(fst 'anr)))) ,(snd 'anr))
									,(all-of '(n m b) `(Lsyl (bi1i (!! sklAllAt n m b)) ,(at 4 2)))))))))))

		# Block 0, 1 lemma per answer to mmap. Its result is over 2^47 exactly if it is an error
		(theorem F sklErrHigh1 ((R class) (e set)) #"pNat R /\ ((word_below u1000 e /\ paLT mz e) /\ pAdd R e = word_mod64) -> ~ paLT R u800000000000" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F sklErrHigh ((R class) (bound e set)) #"linux_amd64_error R -> ~ paLT R u800000000000"
			(uses '(e) '(Lsyl anr (!! sklErrE e)) '(Lsyl sklErrHigh1 (iand (Lsyl sklErrNat anl) anr))))
		(theorem F sklNewLow ((R class)) #"pNat R /\ ~ paLT u800000000000 (pAdd R u100000000) -> paLT R u800000000000" (proof (by lia :cert ((0 1)))))
		(define asked (cadddr (cadddr (cadr (block-of 0)))))
		(define (after-mmap nr case z rule go)
			(let* ((e1 (put-word 1 nr (put-word 2 `(La1i ,(bkM-nat (expt 2 32))) '()))) (high `(La1i ,(bkM-nat (expt 2 47))))
					(e2 (put-word 2 high e1)) (e3 (put-test 3 z e2)) (k (cadddr asked)))
				`(skr_sets ,(run-let asked BV64 (const-op stores (expt 2 47))
					(run-let k BIT (test-op 'skv_opLtu stores (look e2 1) (look e2 2) nr high case)
						(branch rule (cadddr k) e3 (go e3)))))))
		(theorem F skl_noBuffer ((Q wff) (I T P R H M G B U class) (er #"Q -> linux_amd64_error U")
				(b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)") (ev #"Q -> pr B (pr (linux_amd64_exitEvent (Tb1 u1)) mz) e. T"))
			#"Q -> skr_run I T P R H M (yb_set (yb_set G u2 (pr (yb_bv u40) u100000000)) u1 (pr (yb_bv u40) U)) (yb_let u2 (yb_const u40 u800000000000) (yb_let (Tb1 u1) (yb_ltu u1 u2) (yb_branch (Tb1 u1) (yb_jump (Tb1 u1) (sxd_from1 (sxd_cons u1 (sxd_cons u1 mz)))) (yb_jump u2 (sxd_from1 mz))))) B"
			(named (after-mmap `(Lsyl sklErrNat ,(known 'er)) `(orrd (iand (Lsyl sklErrHigh ,(known 'er)) ,refl)) 0 'skr_branch0
					(λ (env) `(skx_to3 ,(known 'b2) ,(known 'ev))))))
		(theorem F skl_buffer ((Q wff) (I T P R H M G B U class) (nu #"Q -> pNat U") (lo #"Q -> ~ paLT u800000000000 (pAdd U u100000000)")
				(b3 #"Q -> skv_is P (Tb1 u1) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_3)")
				(go #"Q -> skr_run I T P R H M (skl_env U U) skb_3 B"))
			#"Q -> skr_run I T P R H M (yb_set (yb_set G u2 (pr (yb_bv u40) u100000000)) u1 (pr (yb_bv u40) U)) (yb_let u2 (yb_const u40 u800000000000) (yb_let (Tb1 u1) (yb_ltu u1 u2) (yb_branch (Tb1 u1) (yb_jump (Tb1 u1) (sxd_from1 (sxd_cons u1 (sxd_cons u1 mz)))) (yb_jump u2 (sxd_from1 mz))))) B"
			(let ((nr (known 'nu)))
				(after-mmap nr `(orld (iand (Lsyl sklNewLow (iand ,nr ,(known 'lo))) ,refl)) 1 'skr_branch1
					(λ (env) (run-jump 3 env '(1 1) (list (word-of nr) (word-of nr)) WORDS body3 (known 'b3) (known 'go))))))

		# The loop from an empty buffer
		(theorem F sklLenNil ((A class)) #"A = mz -> x_len A = mz" '(mEqTrd sklLenC (La1i (ax_mp bytes_emptySeq x_seqLength))))
		(theorem F sklStart ((L U C class)) #"(L = mz /\ C = u100000000) /\ pNat U -> (paLT C (ms u100000000) /\ (pNat C /\ pAdd L C = u100000000)) /\ pAdd U L = U"
			(proof (by lia :cert ((((1 1)) (#false ((0 1) (1 1)))) ((0 1))))))
		(theorem F sklBeginC ((I T P R H M U E E2 J A B class)) #"E = E2 /\ A = B -> (skr_run I T P R H M (skl_env U E) J (io_reading A) <-> skr_run I T P R H M (skl_env U E2) J (io_reading B))"
			(proof (by congr)))
		(theorem F skl_begin ((I T P R H U class) (bound c k a set))
			#"skl_all I T P R H U (ms u100000000) /\ skl_inv k U mz -> skr_run I T P R H k (skl_env U U) skb_3 (io_reading mz)"
			(wits `((c ,(num (expt 2 32))) (a ,(num 0)))
				(let* ((q (up 2)) (nil '(opsSym anr)) (inv `(Lsyl anr ,q))
						(sums `(Lsyl sklStart (iand (iand (Lsyl sklLenNil anr) ,(at 2 1)) (Lsyl ,inv-p ,inv)))))
					`(mpbid (Lsyl sklBeginC (iand ,(snd sums) anr))
						(Lmpd (iand ,(pth sums 'anl 'anl) (iand (mpbid (Lsyl sklInvC ,nil) ,inv) ,(pth sums 'anl 'anr)))
							,(all-of '(c k a) `(Lsyl (bi1i (!! sklAllAt c k a)) (Lsyl anl ,q))))))))
		(theorem F sklMmapAt ((M N R M2 class) (bound i b set))
			#"linux_amd64_mmapRel M N R M2 <-> linux_amd64_error R /\ M2 = M \/ (pNat R /\ ~ paLT u800000000000 (pAdd R N)) /\ (A. i A. b (bytes_at M i b -> ~ seq_win R N i) /\ M2 = seq_write M R (seq_rep mz N) N)" 'Lbiid)
		(theorem F sklNewNat ((M N R M2 class) (bound i b set)) #"linux_amd64_mmapRel M N R M2 -> pNat R"
			'(Lsyl (eori (Lsyl sklErrNat anl) (Lsyl anl anl)) (bi1i (!! sklMmapAt i b))))
		# Block 0 until the end of the input: a buffer, then block 4 with it, its start and the end of the octets A, all that was read
		(theorem F pub skl_input ((bound i u a m f o j set) (F (class i)) (Q (wff i)) (I P R H M G K class) (hK #"xSet K") (dom #"Q -> E. f io_at i F a f")
				(b1 #"Q -> skv_is P u1 (pr (sxd_from1 mz) skb_1)") (b2 #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)")
				(b3 #"Q -> skv_is P (Tb1 u1) (pr (sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))) skb_3)")
				(b4 #"Q -> skv_is P u4 (pr (sxd_from1 (sxd_cons yo_any (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz)))) K)")
				(end #"Q /\ ((skl_inv m u a /\ io_at i F a f) /\ yo_makes H mz u8 o j) -> skr_run I (io_step i F) P R j m (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) u) (sxd_cons (pr (yb_bv u40) (pAdd u (x_len a))) mz)))) K (io_result f mz)"))
			#"Q -> skr_run I (io_step i F) P R H M G skb_0 (io_reading mz)"
			(let* ((k0 (cadr (block-of 0))) (size `(La1i ,(bkM-nat (expt 2 32)))) (g (λ (p) `(Lsyl ,p ,(up 3)))) (rel (at 3 2))
					(new `(Lsyl skm_bufNew (iand (iand ,rel anr) ,size))))
				(named
					`(skr_sets
						,(run-let k0 BV64 (const-op stores (expt 2 32))
							`(!! skr_letMmap u k v w e d ,(num 1) ,(num 2) ,(set-of-body asked)
								(iand ,(look (put-word 2 size '()) 2) ,size)
								(casesd
									(exp (skl_noBuffer anr ,(g 'b2) (La1i (skl_give3 (xSetP ,(num 0) ,(num 0)) (xPairNe ,(num 0))))))
									(exp (skl_buffer (Lsyl sklNewNat ,rel) (Lsyl anr ,new) ,(g 'b3)
										(Lsyl (!! skl_begin c k a)
											(iand
												(Lmpd (La1i ,(bkM-nat (+ 1 (expt 2 32)))) (!! skl_loop i a m f o j s t hK ,(g 'dom) ,(g 'b1) ,(g 'b2) ,(g 'b3) ,(g 'b4)
														(Lsyl end (iand ,(up 4) anr))))
												,new)))))))))))
))
