(define-library (model yair ghosts call)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (model yair bottom access) inj pS ne sel)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model yair ghosts rules) F) model/yair/ghosts/rules:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/call"))
		(import-unit F model/yair/ghosts/rules:F)
		(import-unit F logic/word/lia:F)
		(def F ex_types () class #"yg_just (pr mz (yb_code mz))")
		(def F ex_pass () class #"yb_let u1 (yb_addr u2) (yb_jump u1 (yg_just (pr mz u1)))")
		(def F ex_call () class #"yb_jumpInd mz mz")
		(def F ex_stop () class #"yb_let u1 (yb_const u40 mz) (linux_amd64_exit u1)")
		(def F ex_prog ((dummy x set)) class
			#"{x | (x = pr mz (pr mz ex_pass) \/ x = pr u1 (pr ex_types ex_call)) \/ x = pr u2 (pr mz ex_stop)}")
		(define V 'yg_setS)
		(define (n k) (list 'yg_setN (bkM-nat k)))

		# Classes with 1 element
		(theorem F yg_setEl ((t set) (C class)) #"t e. C <-> t ec. C"
			'(ibii (Lsyl (!! eex x (mpbid (Lsyl yg_isC (Lsyl (bi1i mSetEq) anl)) anr)) (bi1i (!! df_clel x)))
				(Lsyl (bi2i (!! df_clel x)) (!! put x (exp (iand (Lsyl (bi2i mSetEq) anl) (mpbird (Lsyl yg_isC anl) anr)))))))
		(theorem F yg_justE ((A X class)) #"A e. yg_just X -> A = X"
			'(Lsyl (!! eex x (mEqTrd (opsSym anl) (Lsyl (bi1i yg_justAt) anr))) (bi1i (!! df_clel x))))
		(theorem F yg_justI ((X class)) #"yg_set X -> X e. yg_just X"
			'(!! opsUse x Lid (sylc yg_elL anr (Lsyl (bi2i yg_setEl) (Lsyl (bi2i yg_justAt) anr)))))
		(theorem F yg_justSet ((X class)) #"yg_set X -> yg_set (yg_just X)"
			'(!! opsUse a Lid (!! opsUse s (La1i (! pairExists a a s)) (Lsyl (!! iex s) (!! iald t (bitrd (La1i mMember)
				(bitrd (Lsyl (!! eal t) (Lsyl (bi1i (!! yg_singleAt t)) anr)) (bitrd (Lsyl Teqeq2 anlr) (La1i (bicom yg_justAt))))))))))
		(theorem F yg_opEl ((t i v set) (C class)) #"t = pr i v /\ pr i v e. C -> t ec. C" '(Lsyl (bi1i yg_setEl) (sylc yg_elL (opsSym anl) anr)))

		# The arguments of a jump with 1, and their types
		(theorem F ex_argsOut ((G A class) (t set) (bound j v x set)) #"t ec. yb_args G A -> E. j E. v E. x (zOp j v t /\ (pr j x e. A /\ pr x v e. G))"
			'(Lsyl (!! eximi j (!! eximi v (imp (!! eximd x (exp Lid))))) (bi1i relationBit)))
		(theorem F ex_argsSets ((G class) (i n u set)) #"yg_env G /\ pr n u e. G -> yb_args G (yg_just (pr i n)) = yg_just (pr i u)"
			(let ((same '(opsSym (Lsyl (bi2i mSetEq) anl))))
				`(!! iald t (ibid
					(exp ,(uses '(j v x) '(Lsyl (!! ex_argsOut j v x) anr)
						(note (inj V V V V `(Lsyl yg_justE ,(fst (snd 'anr))))
							`(Lsyl (bi2i yg_justAt) (mEqTrd (Lsyl (bi1i yg_op) ,(fst (at 3 2))) (sylc yg_prEq ,(fst 'anr)
								(Lmpd ,(snd (up 3)) (Lmpd (sylc yg_elL (Lsyl yg_prEq1 ,(snd 'anr)) ,(snd (snd (at 3 2)))) (Lsyl yg_envAt ,(fst (up 3)))))))))))
					(exp (Lsyl yg_opEl (iand (Lsyl (bi1i yg_justAt) anr) (Lsyl (bi2i (!! yg_argAt x)) (!! put x (exp
						(iand (sylc yg_elL (Lsyl yg_prEq2 ,same) (La1i (ax_mp ,(pS V V) yg_justI)))
							(sylc yg_elL (Lsyl yg_prEq1 ,same) ,(snd (fst 'anr))))))))))))))
		(theorem F ex_okSets ((G class) (i n u set)) #"pr n u e. G -> yb_argsOk G (yg_just (pr i n))"
			(let ((name (λ (p) (snd (inj V V V V `(Lsyl yg_justE ,p))))))
				(named `(iand
					(!! iald j (!! iald x (exp (!! put v (exp (sylc yg_elL (sylc yg_prEq (opsSym ,(name '(Lsyl anr anr))) (opsSym (Lsyl (bi2i mSetEq) anl))) (Lsyl anl anr)))))))
					(!! iald j (!! iald x (!! iald y (exp (exp (mEqTrd ,(name 'anlr) (opsSym ,(name 'anr))))))))))))
		(theorem F ex_typeC ((G I J T U class) (bound x set)) #"I = J /\ T = U -> (E. x yb_at G I T x <-> E. x yb_at G J U x)" (proof (by congr)))
		(theorem F ex_typeAt ((G class) (i t set) (bound x set)) #"pr i t e. yb_types G <-> E. x yb_at G i t x"
			'(bitr (bicom yg_edge) (!! relationAt i1 t1 (exp (Lsyl (!! ex_typeC x) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F ex_typesSets ((i t x set)) #"yb_types (yg_just (pr i (pr t x))) = yg_just (pr i t)"
			`(!! ax_gen s (ibii
				(Lsyl (!! eex j (!! eex v (imp (Lcom12 (!! eex y (Lcom12 (exp ,(note (inj V (pS V V) V (pS V V) '(Lsyl yg_justE anr))
					`(Lsyl (bi2i yg_justAt) (mEqTrd (Lsyl (bi1i yg_op) anll) (sylc yg_prEq anrl ,(fst (inj V V V V 'anrr))))))))))))) (bi1i relationBit))
				(Lsyl yg_opEl (iand (bi1i yg_justAt) (La1i (ax_mp (!! put y (Lsyl (Lsyl yg_elL (Lsyl yg_prEq2 (Lsyl yg_prEq2 (opsSym (bi2i mSetEq))))) Lid)
					(ax_mp ,(pS V V V) yg_justI)) (bi2i (!! ex_typeAt y)))))))))
		(theorem F ex_argsC ((G I N U I2 N2 U2 class)) #"(I = I2 /\ N = N2) /\ U = U2 -> (yb_args G (yg_just (pr I N)) = yg_just (pr I U) <-> yb_args G (yg_just (pr I2 N2)) = yg_just (pr I2 U2))"
			(proof (by congr)))
		(theorem F ex_okC ((G I N I2 N2 class)) #"I = I2 /\ N = N2 -> (yb_argsOk G (yg_just (pr I N)) <-> yb_argsOk G (yg_just (pr I2 N2)))" (proof (by congr)))
		(theorem F ex_typesC ((I T I2 T2 class) (x set)) #"I = I2 /\ T = T2 -> (yb_types (yg_just (pr I (pr T x))) = yg_just (pr I T) <-> yb_types (yg_just (pr I2 (pr T2 x))) = yg_just (pr I2 T2))"
			(proof (by congr)))
		(define (for-numbers body) `(!! opsUse i (La1i ,(n 0)) (!! opsUse m (La1i ,(n 1)) ,body)))
		(define one-value `(sylc yg_elL (sylc yg_prEq (opsSym ,(at 3 2)) (opsSym anr)) ,(snd (snd (up 3)))))
		(theorem F ex_args ((G U class)) #"yg_env G /\ (yg_set U /\ pr u1 U e. G) -> yb_args G (yg_just (pr mz u1)) = yg_just (pr mz U)"
			(for-numbers `(!! opsUse u ,(fst (snd (up 2))) (mpbid (Lsyl ex_argsC (iand (iand ,(at 3 1) ,(at 3 2)) anr))
				(Lsyl ex_argsSets (iand ,(fst (up 3)) ,one-value))))))
		(theorem F ex_argsOk ((G U class)) #"yg_env G /\ (yg_set U /\ pr u1 U e. G) -> yb_argsOk G (yg_just (pr mz u1))"
			(for-numbers `(!! opsUse u ,(fst (snd (up 2))) (mpbid (Lsyl ex_okC (iand ,(at 3 1) ,(at 3 2))) (Lsyl ex_okSets ,one-value)))))
		(theorem F ex_types1 ((T class) (x set) (ht #"yg_set T")) #"yb_types (yg_just (pr mz (pr T x))) = yg_just (pr mz T)"
			`(ax_mp tru (!! opsUse i (La1i ,(n 0)) (!! opsUse t (La1i ht) (mpbid (Lsyl ex_typesC (iand anlr anr)) (La1i ex_typesSets))))))

		# The program. Its blocks as sets
		(define set-exit (pS (n 4) (n 3) (n 1)))
		(theorem F ex_setJump () #"yg_set (yb_jump u1 (yg_just (pr mz u1)))" (pS (n 8) (n 1) `(ax_mp ,(pS (n 0) (n 1)) yg_justSet)))
		(theorem F ex_setPass () #"yg_set ex_pass" (pS (n 5) (n 1) (pS (n 0) (n 1) (n 2)) 'ex_setJump))
		(theorem F ex_setTypes () #"yg_set ex_types" `(ax_mp ,(pS (n 0) (n 1) (n 0)) yg_justSet))
		(theorem F ex_setCall () #"yg_set ex_call" (pS (n 9) (n 0) (n 0)))
		(theorem F ex_setStop () #"yg_set ex_stop" (pS (n 5) (n 1) (pS (n 0) (n 0) (n 64) (n 0)) set-exit))
		(theorem F ex_progAt ((x set)) #"x ec. ex_prog <-> (x = pr mz (pr mz ex_pass) \/ x = pr u1 (pr ex_types ex_call)) \/ x = pr u2 (pr mz ex_stop)"
			(let ((c '(Lsyl Teqeq1 (bi2i mSetEq)))) `(!! mBeta y (oreqd (oreqd ,c ,c) ,c))))
		(theorem F ex_progE ((E class)) #"E e. ex_prog -> (E = pr mz (pr mz ex_pass) \/ E = pr u1 (pr ex_types ex_call)) \/ E = pr u2 (pr mz ex_stop)"
			(let ((c '(Lsyl Teqeq1 anl))) `(Lsyl (!! eex x (mpbid (oreqd (oreqd ,c ,c) ,c) (Lsyl (bi1i ex_progAt) anr))) (bi1i (!! df_clel x)))))
		(define (in-prog set-of side) `(ax_mp ,set-of (!! opsUse x Lid (sylc yg_elL anr (Lsyl (bi2i yg_setEl) (Lsyl (bi2i ex_progAt) ,side))))))
		(theorem F ex_inPass () #"pr mz (pr mz ex_pass) e. ex_prog" (in-prog (pS (n 0) (n 0) 'ex_setPass) '(orld (orld anr))))
		(theorem F ex_inCall () #"pr u1 (pr ex_types ex_call) e. ex_prog" (in-prog (pS (n 1) 'ex_setTypes 'ex_setCall) '(orld (orrd anr))))
		(theorem F ex_inStop () #"pr u2 (pr mz ex_stop) e. ex_prog" (in-prog (pS (n 2) (n 0) 'ex_setStop) '(orrd anr)))

		# Its contracts: all may enter blocks 0 and 2, and block 1 with a `code` value that asks for nothing
		(def F local ex_any ((dummy x set)) class #"{x | x = x}")
		(def F local ex_in ((L class) (n set) (G class) (dummy w set)) wff #"E. w (yb_at G mz (yb_code mz) w /\ yg_code ex_prog L n mz w ex_any)")
		(def F local ex_rules ((L class) (dummy x j g h set)) class #"{x | A. j A. g A. h (x = pr u1 (pr j (pr g h)) -> ex_in L j g)}")
		(theorem F ex_rulesAt ((L class) (x set) (bound j g h set)) #"x ec. ex_rules L <-> A. j A. g A. h (x = pr u1 (pr j (pr g h)) -> ex_in L j g)"
			'(!! mBeta y (!! aleqd j (!! aleqd g (!! aleqd h (imeq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))
		(theorem F ex_free ((L B X class) (hb #"yg_set B") (hn #"~ B = u1")) #"yg_set X -> pr B X e. ex_rules L"
			`(!! opsUse x Lid (!! opsUse p (La1i ,(pS 'hb V)) (sylc yg_elL (mEqTrd anr (Lsyl yg_prEq2 anlr)) (Lsyl (bi2i yg_setEl) (Lsyl (bi2i (!! ex_rulesAt j g h))
				(!! iald j (!! iald g (!! iald h (exp (sylc absurd (La1i hn) ,(fst (inj 'hb V (n 1) (pS V V V) '(mEqTrd (opsSym anlr) anr))))))))))))))
		(theorem F ex_codeN ((P L S W Q class) (a b set)) #"a =s b -> (yg_code P L a S W Q <-> yg_code P L b S W Q)"
			(named '(aneq2d (!! aleqd j (!! aleqd g (!! aleqd h (!! aleqd m (!! aleqd i (imeq1d (aneq1d (aneq1d sp_flipE)))))))))))
		(theorem F ex_atG ((G H A T X class)) #"G = H -> (yb_at G A T X <-> yb_at H A T X)" (proof (by congr)))
		(theorem F ex_inC ((L G H class) (a b set)) #"a = b /\ G = H -> (ex_in L a G <-> ex_in L b H)"
			(named '(!! exeqd w (aneqd (Lsyl ex_atG anr)(Lsyl ex_codeN (Lsyl (bi1i mSetEq) anl))))))
		# A contract of block 1 as the ghosts it starts with
		(theorem F ex_ruleIn ((L G class) (j h set)) #"yg_set G /\ ex_in L j G -> pr j (pr G h) e. yg_of (ex_rules L) u1"
			`(!! opsUse g anl (mpbird (Lsyl yg_ofAt (La1i (ax_mp (ax_mp yg_setS yg_prSet) yg_prSet))) (!! opsUse p (La1i ,(pS (n 1) V V V))
				(sylc yg_elL (mEqTrd anr (Lsyl yg_prEq2 (Lsyl yg_prEq2 (Lsyl yg_prEq1 anlr)))) (Lsyl (bi2i yg_setEl) (Lsyl (bi2i (!! ex_rulesAt i f k))
					(!! iald i (!! iald f (!! iald k (exp ,(note (snd (inj (n 1) (pS V V V) (n 1) (pS V V V) '(mEqTrd (opsSym anlr) anr)))
						(let ((names (inj V (pS V V) V (pS V V) 'anr)))
							`(mpbid (Lsyl ex_inC (iand ,(fst names) (mEqTrd (opsSym ,(at 4 1)) ,(fst (inj V V V V (snd names)))))) ,(snd (up 4))))))))))))))))
		(theorem F ex_ruleOut ((L class) (bound n g h set)) #"h ec. yg_pre (yg_of (ex_rules L) u1) n g -> ex_in L n g"
			`(Lsyl (!! opsUse x (La1i ,(pS (n 1) V V V)) (Lmpd anr (Lsyl (!! eal h) (Lsyl (!! eal g) (Lsyl (!! eal n) (Lsyl (bi1i (!! ex_rulesAt n g h))
				(Lsyl (bi1i yg_setEl) (sylc yg_elL (opsSym anr) anl))))))))
				(Lsyl (bi1i (ax_mp ,(pS V V V) yg_ofAt)) (bi1i yg_preAt))))

		# Zero is a word
		(theorem F ex_powC ((X Y class)) #"X = Y -> (paLT mz (word_pow u2 X) <-> paLT mz (word_pow u2 Y))" (proof (by congr)))
		(theorem F ex_powTwice ((Q class)) #"pNat Q /\ paLT mz Q -> paLT mz (pMul Q u2)" (proof (by lia :cert ((0 1)))))
		(theorem F ex_powPos ((N class)) #"pNat N -> paLT mz (pow2 N)"
			`(!! interpInd x y ex_powC ex_powC ex_powC ex_powC
				(mpbir (ordLtCongR (ax_mp ,(bkM-nat 2) word_powZero)) (ax_mp pZeroNat ordLtSuccSelf))
				(exp (mpbird (Lsyl ordLtCongR (sylc word_powSucc (La1i ,(bkM-nat 2)) anl)) (Lsyl ex_powTwice (iand (La1i word_powNat) anr))))))
		(theorem F ex_zero () #"yb_bits u40 mz"
			`(iani (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ax_mp ,(bkM-nat 64) ordIrrefl)) (iani pZeroNat (ax_mp ,(bkM-nat 64) ex_powPos))))

		# The blocks keep their contracts
		(theorem F ex_anyI ((X class)) #"yg_set X -> X e. ex_any"
			'(!! opsUse x Lid (sylc yg_elL anr (Lsyl (bi2i yg_setEl) (La1i (mpbir (!! mBeta y (Teqeqd (bi2i mSetEq) (bi2i mSetEq))) mEqId))))))
		(theorem F ex_ofStop ((L class) (x set)) #"x ec. yg_of (ex_rules L) u2" `(mpbir yg_ofBit (ax_mp yg_setS (ex_free ,(n 2) ,(ne 2 1)))))
		(theorem F ex_anyLe ((L class)) #"sp_le ex_any (yg_of (ex_rules L) u2)" (named '(!! ax_gen h (a1i ex_ofStop))))
		# A block with a name for the number of steps that its ghosts don't have: `m = n` is the last thing known
		(define (steps body) `(Lsyl (!! yg_okSteps m) (!! iald m (exp ,body))))
		(define same-steps '(Lsyl (bi1i mSetEq) anr))
		(define (fin p) `(mpbird (Lsyl bFin ,same-steps) ,p))
		(theorem F ex_okStop ((P L Q class) (n g set)) #"finiteNat n /\ yg_env g -> yg_ok P L n Q g ex_stop"
			(let ((value '(ax_mp ex_zero yg_wordSet)) (f (fin (fst (up 1)))) (env (snd (up 1))))
				(steps `(Lmpd (Lmpd (Lsyl yb_atNew (La1i (iani ,(n 1) ,value))) (Lmpd (iand (Lsyl yg_envPut (iand ,env (La1i (iani ,(n 1) ,value)))) (La1i (iani ,(n 1) ,(n 0)))) (Lsyl (!! yg_okExit m) ,f)))
					(Lmpd (La1i ex_zero) (Lmpd (iand ,env (La1i (iani ,(n 1) ,set-exit))) (Lsyl (!! yg_okConst m) ,f)))))))
		(theorem F ex_okCall ((L class) (bound n g set)) #"finiteNat n /\ yg_env g -> yg_ok ex_prog L n (yg_pre (yg_of (ex_rules L) u1) n g) g ex_call"
			(named `(Lsyl (!! yg_okIf h (!! ex_ruleOut n g h)) (exp ,(uses '(w) 'anr (steps
				`(Lmpd (!! iald j (!! iald h (La1i (a1i (ax_mp ,(pS V (n 0) V) ex_anyI))))) (Lmpd (mpbird (Lsyl ex_codeN ,same-steps) ,(snd (at 3 2))) (Lmpd
					(iand (iand ,(snd (up 3)) (La1i (iani ,(n 0) ,V))) ,(fst (at 3 2))) (Lsyl (!! yg_okReturn m) ,(fin (fst (up 3)))))))))))))
		# What `yg_codes` says of 1 block
		(theorem F ex_codesSets ((P L C class) (n set) (bound b s k w set)) #"yg_codes P L C n -> pr b (pr s k) e. P /\ pr b w e. L -> yg_code P L n s w (yg_of C b)"
			(named '(Lsyl (!! eal w) (Lsyl (!! eal k) (Lsyl (!! eal s) (!! eal b))))))
		(theorem F ex_codesC ((P L C B S K B2 S2 K2 class) (n w set))
			#"(B = B2 /\ S = S2) /\ K = K2 -> ((pr B (pr S K) e. P /\ pr B w e. L -> yg_code P L n S w (yg_of C B)) <-> (pr B2 (pr S2 K2) e. P /\ pr B2 w e. L -> yg_code P L n S2 w (yg_of C B2)))"
			(proof (by congr)))
		(theorem F ex_codes ((P L C B S K class) (n set) (bound w set) (hb #"yg_set B") (hs #"yg_set S") (hk #"yg_set K"))
			#"yg_codes P L C n -> pr B (pr S K) e. P /\ pr B w e. L -> yg_code P L n S w (yg_of C B)"
			`(!! opsUse b (La1i hb) (!! opsUse s (La1i hs) (!! opsUse k (La1i hk) (mpbid (Lsyl ex_codesC (iand (iand ,(at 3 1) ,(at 3 2)) anr)) (Lsyl (!! ex_codesSets b s k w) ,(up 3)))))))
		(theorem F ex_inI ((L G class) (n w set)) #"yb_at G mz (yb_code mz) w /\ yg_code ex_prog L n mz w ex_any -> ex_in L n G"
			(named '(!! put v (bi2d (aneqd (Lsyl yg_atV (bi2i mSetEq)) (Lsyl yg_codeWC (bi2i mSetEq)))))))
		(theorem F ex_setC ((A B class)) #"A = B -> (yg_set A <-> yg_set B)" (proof (by congr)))
		(theorem F ex_okPass ((L Q class) (n g set))
			#"(finiteNat n /\ yg_env g) /\ (yb_layout ex_prog L /\ yg_codes ex_prog L (ex_rules L) n) -> yg_ok ex_prog L n Q g ex_pass"
			(lets
				((f (λ (d) `(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) ,(at d 1))) ,(sel (up d) 'anl 'anl)))) (env (λ (d) (sel (up d) 'anl 'anr)))
					(layout (λ (d) (sel (up d) 'anr 'anl))) (codes (λ (d) (sel (up d) 'anr 'anr))) (same (λ (d) `(Lsyl (bi1i mSetEq) ,(at d 1))))
					(value '(ax_mp yg_setS yg_prSet)) (args `(ax_mp ,(pS (n 0) (n 1)) yg_justSet)) (put `(iand ,(env 2) (La1i (iani ,(n 1) ,value)))))
				(named (steps `(Lmpd (!! iald w (exp
					# 3: the environment and the value of the name 1 in it, 4: the arguments, 5: what the value may be used for
					,(note `(iand (Lsyl yg_envPut ,put) (iand (La1i ,value) (Lsyl yb_atNew (La1i (iani ,(n 1) ,value)))))
						(note '(Lsyl ex_args anr)
							(note `(mpbird (Lsyl ex_codeN ,(same 4)) (sylc yg_codeLe (La1i ex_anyLe)
									(Lmpd (iand (La1i ex_inStop) ,(at 4 2)) (Lsyl (!! ex_codes w ,(n 2) ,(n 0) ex_setStop) ,(codes 4)))))
								`(Lmpd (!! iald j (!! iald h (exp (Lsyl ex_ruleIn (iand
										(mpbird (Lsyl ex_setC ,(at 6 4)) (La1i (ax_mp (ax_mp ,value yg_prSet) yg_justSet)))
										(Lsyl ex_inI (iand (mpbird (Lsyl ex_atG ,(at 6 4)) (La1i (ax_mp (ax_mp ,value yg_prSet) yg_justI)))
											(sylc (!! yg_codeLess m) (iand ,(f 6) ,(fst (at 6 6))) ,(at 6 5)))))))))
									(Lmpd (!! iald q (exp (mpbird (Lsyl ex_codeN ,(same 6))
											(Lmpd (iand (La1i ex_inCall) anr) (Lsyl (!! ex_codes q ,(n 1) ex_setTypes ex_setCall) ,(codes 6))))))
										(Lmpd (iand ,(layout 5) (iand (La1i ex_inCall) (iand (Lsyl ex_argsOk ,(at 5 3))
												(opsSym (mEqTrd (Lsyl yg_typesC ,(at 5 4)) (La1i (ex_types1 (ax_mp ,(n 0) yg_prSet))))))))
											(Lmpd (iand ,(fst (at 5 3)) (La1i (iani ,(n 1) (iani ex_setCall ,args))))
												(Lsyl (!! yg_okJump m q) ,(f 5)))))))))))
					(Lmpd (iand ,(layout 1) (La1i (iani ex_inStop (iani ,(n 2) (iani ,(n 0) ex_setStop)))))
						(Lmpd (iand ,(env 1) (La1i (iani ,(n 1) ex_setJump))) (Lsyl (!! yg_okAddr m w) ,(f 1)))))))))

		(theorem F ex_goalC ((P L C B K B2 K2 class) (n g set)) #"B = B2 /\ K = K2 -> (yg_ok P L n (yg_pre (yg_of C B) n g) g K <-> yg_ok P L n (yg_pre (yg_of C B2) n g) g K2)"
			(proof (by congr)))
		(theorem F ex_blocks ((L class)) #"yb_layout ex_prog L -> yg_blocks ex_prog L (ex_rules L)"
			(lets
				((fin-env (λ (d) `(iand ,(sel (at d 1) 'anl 'anl) ,(sel (at d 1) 'anr 'anl 'anl))))
					# the case of block B with the types S and the body K
					(block (λ (b s k ok) (note (inj V (pS V V) b (pS s k) 'anr)
						`(mpbird (Lsyl ex_goalC (iand ,(fst 'anr) ,(snd (inj V V s k (snd 'anr))))) ,ok)))))
				(named `(!! iald n (!! iald b (!! iald s (!! iald k (!! iald g (exp ,(split `(Lsyl ex_progE ,(sel (at 1 1) 'anl 'anr))
					(split 'anr
						(block (n 0) (n 0) 'ex_setPass `(Lsyl ex_okPass (iand ,(fin-env 4) (iand ,(up 4) ,(sel (at 4 1) 'anr 'anr)))))
						(block (n 1) 'ex_setTypes 'ex_setCall `(Lsyl (!! ex_okCall n g) ,(fin-env 4))))
					(block (n 2) (n 0) 'ex_setStop `(Lsyl ex_okStop ,(fin-env 3)))))))))))))
		(theorem F ex_opens ((L class) (n set)) #"yg_enters n sp_emp mz (yg_of (ex_rules L) mz)"
			(named `(!! ax_gen j (!! ax_gen h (a1i (mpbir (ax_mp ,(pS V (n 0) V) yg_ofAt) (ax_mp ,(pS V (n 0) V) (ex_free ,(n 0) ,(ne 0 1)))))))))
		(theorem F ex_startI ((P class) (s set) (bound k set)) #"E. k (pr mz (pr mz k) e. P /\ s = yb_state mz mz k) -> s ec. yb_start P"
			'(bi2i (!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F pub ex_progStarts ((bound s set)) #"E. s s ec. yb_start ex_prog"
			`(ax_mp ex_setPass (!! opsUse k Lid (!! opsUse t (La1i ,(pS (n 0) (n 0) V)) (!! put s (exp (mpbird (Lsyl yg_isC anl)
				(Lsyl (Lsyl (!! ex_startI k) (Lsyl (!! iex k) (iand (sylc yg_elL (Lsyl yg_prEq2 (Lsyl yg_prEq2 (opsSym anlr))) (La1i ex_inPass)) anr))) anr))))))))
		(theorem F pub ex_progOk ((L class) (s k t set)) #"yb_layout ex_prog L -> s ec. yb_start ex_prog -> foldVal s (yg_go ex_prog L) k t -> ~ run_ub (yb_step ex_prog L) t"
			'(Lmpd (La1i (!! ax_gen n (a1i ex_opens))) (Lsyl (!! yg_program n) (iand Lid ex_blocks))))
))
