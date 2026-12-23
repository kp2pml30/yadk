# A run through the lets of a literal body, and the exits of all blocks
(define-library (frontend sx baseline proof exec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) block-of)
		(prefix (only (frontend sx baseline proof blocks) F) frontend/sx/baseline/proof/blocks:))
	(export F BV64 look put-word put-test run-let const-op test-op word-op set-of-body set-of-args set-of-types args-ok args-are types-are from1 word-of run-jump)
	(begin
		(define F (unit "frontend/sx/baseline/proof/exec"))
		(import-unit F frontend/sx/baseline/proof/blocks:F)
		(define V 'xSetS)
		(define BV64 `(xSetP ,(num 0) ,(num 64)))

		# An environment is a list of (NAME PROOF PUT?): first what lets have put, PROOF that the value is a set, then what is known
		# of it, PROOF that this is the value at NAME. (LOOK ENV K) proves the value at K
		(define (look env k)
			(let* ((e (car env)) (put? (caddr e)))
				(cond
					((and put? (= (car e) k)) `(Lsyl skv_here (iand (La1i ,(num k)) ,(cadr e))))
					(put? `(Lsyl skv_there (iand (La1i ,(ne k (car e))) ,(look (cdr env) k))))
					((= (car e) k) (cadr e))
					(else (look (cdr env) k)))))
		# the environment with a word at K, by a proof that it is a natural, or the bit B
		(define (put-word k nat env) (cons (list k `(Lsyl skxWord ,nat) #t) env))
		(define (put-test k b env) (cons (list k `(La1i (xSetP (xSetP ,(num 0) ,(num 1)) ,(num b))) #t) env))
		(define (set-of-args xs) `(skxFromSet ,(foldr (λ (x r) `(skxConsSet ,(num x) ,r)) (num 0) xs)))
		(define tags
			'((bConst 0 0) (bAdd 1 0) (bSub 1 1) (bEq 1 2) (bLtu 1 3) (bZext 1 4) (bTrunc 1 5) (bShl 1 6) (bLshr 1 7) (bRead 4 0) (bWrite 4 1) (bMmap 4 2)))
		(define (set-of-op f)
			(if (eq? (car f) 'oB) (set-of-op (cadr f))
				(let ((t (assq (car f) tags)))
					(if (not t) (error "exec: this op is not known:" f))
					(foldr (λ (k r) `(xSetP ,(num k) ,r)) (apply pS (map num (if (memq (car f) '(bAdd bSub bShl)) (cddr f) (cdr f)))) (cdr t)))))
		# a proof that a body is a set
		(define (set-of-body k)
			(case (car k)
				((oLet) (pS (num 5) (num (cadr k)) (set-of-op (caddr k)) (set-of-body (cadddr k))))
				((oBranch) (pS (num 7) (num (cadr k)) (set-of-body (caddr k)) (set-of-body (cadddr k))))
				((oJump) (pS (num 8) (num (cadr k)) (set-of-args (caddr k))))
				((oExit) (pS (num 4) (num 3) (num (cadr k))))
				((oNew)
					(apply (λ (r b l xs m ys) (pS (num 12) (num r) (num b) (pS (num l) `(skxFromSet ,(set-of-args xs))) (num m) (set-of-args ys))) (cdr k)))
				(else (error "exec: this body is not known:" k))))
		# the let that K starts with, by its op's 1 outcome, a word of the type that TYPE proves to be a set; GO is the rest
		(define (run-let k type op go)
			(if (not (eq? (car k) 'oLet)) (error "exec: this is no let:" k))
			`(skr_let ,(num (cadr k)) ,(set-of-op (caddr k)) ,(set-of-body (cadddr k)) (iand ,op (La1i (xPairNe ,type))) ,go))
		(define (const-op stores x) `(Lsyl (skv_opConst ,(num 64)) (iand ,stores (La1i (ax_mp (iani ,(bkM-nat x) ,(bkM-lt x (expt 2 64))) skxBits)))))
		(define (test-op rule stores a b nat-a nat-b case)
			`(Lsyl (,rule ,(num 64)) (iand ,stores (iand (iand (iand ,a ,b) (iand ,nat-a ,nat-b)) ,case))))
		# a word op with the result that NAT and BELOW prove to be one, by REM
		(define (word-op rule stores a b nat-a nat-b nat below rem)
			`(Lsyl (,rule ,(num 64)) (iand ,stores (iand (iand (iand ,a ,b) (iand ,nat-a ,nat-b)) (iand (Lsyl skxBits (iand ,nat ,below)) ,rem)))))

		# The arguments XS of a jump from ENV, each the names' values by a proof of its type's and its content's set
		(define (args-ok env xs) (foldr (λ (x r) `(Lsyl skv_okCons (iand ,(look env x) ,r))) '(La1i skv_okNil) xs))
		(define (args-are env xs) (foldr (λ (x r) `(mEqTrd (Lsyl skv_argsCons ,(look env x)) (sylc sxd_consEq ,refl ,r))) '(La1i skv_argsNil) xs))
		(define (types-are vals) (foldr (λ (v r) `(mEqTrd (Lsyl skv_typesCons (iand (La1i ,(car v)) ,(cdr v))) (sylc sxd_consEq ,refl ,r))) '(La1i skv_typesNil) vals))
		(define (from1 rule p) `(mEqTrd (La1i ,rule) (Lsyl sxd_from1Eq ,p)))
		(define (word-of nat) (cons BV64 `(Lsyl abpD_natSet ,nat)))
		# to block N, S-SET and J-SET prove that its types and its body are sets
		(define (run-jump n env xs vals s-set j-set at go)
			`(skr_jump ,(num n) ,(set-of-args xs) ,s-set ,j-set (Lsyl skv_okFrom ,(args-ok env xs)) ,(from1 'skv_argsFrom (args-are env xs))
				,(from1 'skv_typesFrom (types-are vals)) ,at ,go))
		(define (set-of-types ts) `(skxFromSet ,(foldr (λ (t r) `(skxConsSet ,t ,r)) (num 0) ts)))

		(theorem F skxFromSet ((M class) (h #"xSet M")) #"xSet (sxd_from1 M)" '(ax_mp h sxd_from1Set))
		(theorem F skxConsSet ((X M class) (hX #"xSet X") (h #"xSet M")) #"xSet (sxd_cons X M)" '(ax_mp h (ax_mp hX sxd_consSet)))
		(theorem F skxWord ((X class)) #"pNat X -> xSet (pr (yb_bv u40) X)" (named `(Lsyl abpD_prSetS (iand (La1i ,BV64) abpD_natSet))))
		(theorem F skxOk64 () #"(pNat u40 /\ paLT mz u40) /\ ~ paLT u40 u40" (proof (by lia)))		(theorem F skxBits ((X class)) #"pNat X /\ paLT X word_mod64 -> yb_bits u40 X"
			`(iand (La1i skxOk64) (iand anl (mpbird (La1i (ordLtCongR abp_pow64)) anr))))
		(theorem F skxRemC ((X Y S M class)) #"X = Y -> (paRem X M S <-> paRem Y M S)" (proof (by congr)))
		(theorem F skxTypesC ((M N class)) #"M = N -> yb_types M = yb_types N" (proof (by congr)))
		(theorem F skxTypesI ((M N class) (h #"M = N")) #"yb_types M = yb_types N" '(ax_mp h skxTypesC))
		(theorem F skxEnvC ((I T P R H M G G2 K B class)) #"G = G2 -> (skr_run I T P R H M G K B <-> skr_run I T P R H M G2 K B)" (proof (by congr)))
		(theorem F skxRemSelf ((X class)) #"pNat X /\ paLT X word_mod64 -> paRem X (pow2 u40) X"
			'(Lmpd (mpbird (La1i (ordLtCongR abp_pow64)) anr) (Lmpd anl (La1i (ax_mp (ax_mp word_mod64Nat (bi2i (bNatCong abp_pow64))) word_remSmall)))))

		# The exits: C of block N, for any environment
		(define hm 'anr)
		(define (exit-of n c)
			(let ((k (cadr (block-of n))))
				`(skr_sets
					,(run-let k BV64 (const-op hm c)
						`(skr_exit ,(num 1) ,(num c) ,(look (put-word 1 `(La1i ,(bkM-nat c)) '()) 1) (Lsyl ev anl))))))
		(theorem F pub skx_exit2 ((Q wff) (I T P R H M G B class) (ev #"Q -> pr B (pr (linux_amd64_exitEvent u2) mz) e. T"))
			#"Q -> skr_run I T P R H M G skb_1 B" (exit-of 1 2))
		(theorem F pub skx_exit3 ((Q wff) (I T P R H M G B class) (ev #"Q -> pr B (pr (linux_amd64_exitEvent (Tb1 u1)) mz) e. T"))
			#"Q -> skr_run I T P R H M G skb_2 B" (exit-of 2 3))
		# a jump without arguments
		(theorem F skxNoArgs ((G class)) #"yb_args G (sxd_from1 mz) = sxd_from1 mz" '(Teqtr skv_argsFrom (ax_mp skv_argsNil sxd_from1Eq)))
		(theorem F skxNoTypes () #"yb_types (sxd_from1 mz) = sxd_from1 mz" '(Teqtr skv_typesFrom (ax_mp skv_typesNil sxd_from1Eq)))
		(define (exit-jump n rule)
			`(skr_jump ,(num n) ,(set-of-args '()) ,(set-of-args '()) ,(set-of-body (cadr (block-of n))) (La1i (ax_mp skv_okNil skv_okFrom)) (La1i skxNoArgs)
				(La1i skxNoTypes) at (,rule ev)))
		(theorem F pub skx_to2 ((Q wff) (I T P R H M G B class) (at #"Q -> skv_is P u1 (pr (sxd_from1 mz) skb_1)")
				(ev #"Q -> pr B (pr (linux_amd64_exitEvent u2) mz) e. T"))
			#"Q -> skr_run I T P R H M G (yb_jump u1 (sxd_from1 mz)) B" (exit-jump 1 'skx_exit2))
		(theorem F pub skx_to3 ((Q wff) (I T P R H M G B class) (at #"Q -> skv_is P u2 (pr (sxd_from1 mz) skb_2)")
				(ev #"Q -> pr B (pr (linux_amd64_exitEvent (Tb1 u1)) mz) e. T"))
			#"Q -> skr_run I T P R H M G (yb_jump u2 (sxd_from1 mz)) B" (exit-jump 2 'skx_exit3))
))
