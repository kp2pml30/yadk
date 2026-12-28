# An op of the program next to that of its ghost, both ways
(define-library (backend collector proof opsim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all sym any-set)
		(only (backend collector proof pure) apart elim-in)
		(prefix (only (backend collector proof raw) F) backend/collector/proof/raw:)
		(prefix (only (backend collector proof made) F) backend/collector/proof/made:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/opsim"))
		(import-unit F backend/collector/proof/raw:F)
		(import-unit F backend/collector/proof/made:F)
		(define Z (num 0))

		# --Values
		(theorem F pub cgf_valNone ((A V W class)) #"cgf_val A V W -> (V = mz <-> W = mz)"
			(let ((not-null (λ (is) `(exp (sylc absurd (mpbird (noteqd (Lsyl Teqeq1 ,(pth 'anl 'anr 'anr is))) (La1i (xPairNe ,any-set))) anr)))))
				`(Lmpd (!! cgf_valE x y) (eord ,(elim '(x y) `(ibid ,(not-null 'anl) ,(not-null 'anr))) (exp (Lsyl Teqeq1 ,(sym (snd 'anr))))))))
		(theorem F cgf_fitsAt ((G class) (bound y v n x set)) #"obl_fitsEnv G -> pr y v e. G -> v = pr (yb_bv n) x -> yb_bits n x"
			(named '(syl6 (Lsyl (!! eal x) (!! eal n)) (Lsyl (!! eal v) (!! eal y)))))
		(theorem F cgf_fitsOf ((A G T class)) #"cgf_env A G T /\ obl_fitsEnv T -> obl_fitsEnv G"
			(all '(y v) `(exp ,(all '(n x) `(exp (Lmpd ,(mps `(!! cgf_envTo w ,V ,V) (pth (up 2) 'anl) 'anlr) ,(elim '(w) `(Lmpd (Lsyl (!! cgf_valE z k) ,(fst 'anr)) (eord
				,(elim '(z k) `(sylc absurd (La1i (cgf_bvNe ,V)) ,(fst `(xInjD ,(pS Z V) ,V ,any-set ,V (mEqTrd ,(sym (at 3 1)) ,(pth 'anr 'anr 'anl))))))
				(exp ,(mps '(!! cgf_fitsAt y w n x) (pth (up 4) 'anr) (snd 'anlr) `(mEqTrd ,(snd 'anr) ,(at 3 1)))))))))))))

		# --The names of the store after an op
		(theorem F cgf_opE ((P F H M G V I N E class) (bound n x set))
			#"yo_op P F H M G V I N E -> (yo_valueOp P H F G V \/ E. n E. x (F = yb_const n x /\ (yb_bits n x /\ V = pr (yb_bv n) x)) \/ yb_int F G V) /\ (I = H /\ (N = M /\ E = mz)) \/ yo_objectOp H F G V I /\ (N = M /\ E = mz) \/ (mem_raw_op F G M V N /\ E = mz \/ (linux_amd64_op F G M V N E \/ wasip1_op F G M V N E)) /\ I = H"
			'Lid)
		(theorem F cgf_domSelf ((H I class)) #"I = H -> cgf_domIn I H" (all '(o) '(!! eximd e xElR)))
		(theorem F cgf_opDom ((P M N E class) (f h g v i set)) #"yo_op P f h M g v i N E -> cgf_domIn i h"
			(named `(Lmpd (!! cgf_opE n x) (eord (eord (La1i (Lsyl cgf_domSelf ,(fst 'anr))) (La1i (Lsyl ,(all '(o) '(!! cgf_objectDom e)) anl))) (La1i (Lsyl cgf_domSelf anr))))))
		(theorem F cgf_onlyDom ((A I class) (bound o v e set)) #"cgf_only A I -> E. e pr v e e. I -> E. o pr o v e. A"
			'(Lcom12 (!! eex e (Lcom12 (!! cgf_onlyAt o v e)))))
		(theorem F cgf_onlyKept ((A I J class)) #"cgf_domIn J I -> cgf_only A I -> cgf_only A J"
			`(exp ,(all '(v e) `(exp ,(mps '(!! cgf_onlyDom o v e) 'anlr (mps '(!! cgf_domAt v e) 'anll (ex '(e) 'anr)))))))

		# --What the turned map relates
		(theorem F cgf_nullBack ((A class)) #"pr mz mz e. cgf_turn A -> pr mz mz e. A"
			(of-names `((o ,Z) (v ,Z)) '(imp (wcel (pr v o) (cgf_turn A)) (wcel (pr o v) A)) '(bi1i cgf_turnAt)))
		(theorem F cgf_simBack ((A H I class)) #"cgf_sim (cgf_turn A) I H -> cgf_sim A H I"
			(let ((new (λ (p) `(Lsyl (bi2i cgf_turnAt) ,p))) (names (pth 'anl 'anl)))
				`(iand
					(iand
						(iand (Lsyl cgf_nullBack (Lsyl cgf_namesNull anll)) (iand
							,(all '(o v w) `(exp (exp ,(mps '(!! cgf_namesInj v w o) `(Lsyl anll ,(up 2)) (new 'anlr) (new 'anr)))))
							,(all '(o p v) `(exp (exp ,(mps '(!! cgf_namesFun v o p) `(Lsyl anll ,(up 2)) (new 'anlr) (new 'anr)))))))
						,(all '(o v) `(exp (Lsyl ancom ,(mps '(!! cgf_inAt v o e) '(Lsyl anlr anl) (new 'anr))))))
					(iand ,(all '(o v k r b s d) `(exp (syl6 (!! eximi t (anim1 (bi2i (bitr cgf_slotsTurn cgf_slotsTurn))))
							,(mps '(!! cgf_toAt o v k r b s d t) '(Lsyl anrr anl) '(Lsyl (bi2i (bitr cgf_turnAt cgf_turnAt)) anr)))))
						anrl))))

		# --Ops on memory and system calls: F is one for the ghost, so it is for the program
		(theorem F cgf_memToo ((F G2 M2 V2 N2 P H M G V I N E class)) #"mem_raw_op F G2 M2 V2 N2 -> yo_op P F H M G V I N E -> mem_raw_op F G M V N"
			(let ((case `(exp ,(fst (mps 'obp_opMemE (fst 'anr) (at 3 1))))))
				`(exp (Lmpd (Lsyl (!! cgf_memE a p k b x) anl) ,(elim '(a p k b x) `(Lmpd ,(snd 'anr) (eord (eord ,case ,case) ,case)))))))
		(theorem F cgf_sysToo ((F G2 M2 V2 N2 E2 P H M G V I N E class)) #"linux_amd64_op F G2 M2 V2 N2 E2 -> yo_op P F H M G V I N E -> linux_amd64_op F G M V N E"
			(let* ((case (λ (d is) (fst (mps 'obp_opSysE is (at d 1))))) (call `(exp ,(case 4 (fst 'anr)))))
				`(exp (Lmpd (Lsyl (!! cgf_sysE f a n1 j p c r k2 j2 y2) anl) ,(elim-in '(n1 c r) `(eord
					,(elim-in '(f a j p) `(eord (eord ,call ,call) (eord ,call ,(elim '(k2 j2 y2) (case 4 (pth 'anr 'anr 'anl))))))
					(exp ,(case 3 (fst 'anr)))))))))
		(theorem F cgf_fdToo ((F G2 M2 V2 N2 E2 P H M G V I N E class)) #"wasip1_op F G2 M2 V2 N2 E2 -> yo_op P F H M G V I N E -> wasip1_op F G M V N E"
			(let ((case `(exp ,(fst (mps 'obp_opFdE (fst 'anr) (at 3 1))))))
				`(exp (Lmpd (Lsyl (!! cgf_fdE f a n1 j p c r) anl) ,(elim '(f a n1 j p c r) `(Lmpd ,(snd 'anr) (eord ,case ,case)))))))

		# --The program and the ghost before an op
		(def F cgf_near ((A W H M G I N T class)) wff #"(cgf_heap A H I /\ cgf_bounded H) /\ (obl_split N M W /\ (cgf_env A G T /\ abp_ybMap G))")
		(define heap '(Lsyl anl (Lsyl anl anl)))
		(define bounded '(Lsyl anr (Lsyl anl anl)))
		(define split '(Lsyl anl (Lsyl anr anl)))
		(define env (pth 'anl 'anr 'anr 'anl))
		(define raw `(iand ,split (iand ,(pth 'anl 'anr 'anr 'anr) (Lsyl cgf_fitsOf (iand ,env anr)))))
		(define (in d p) `(Lsyl ,p ,(up d)))
		(define sim `(Lsyl cgf_simOf ,heap))
		(define turned `(iand (Lsyl cgf_simTurn ,sim) (Lsyl cgf_envTurn ,env)))
		(define near "cgf_near A W h m g i n t /\\ obl_fitsEnv t")

		(theorem F cgf_goOut ((P F V I N T W J Y D class) (bound w j y d set) (hW #"xSet W") (hJ #"xSet J") (hY #"xSet Y") (hD #"xSet D"))
			#"(V = mz <-> W = mz) /\ yo_op P F I N T W J Y D -> E. w E. j E. y E. d ((V = mz <-> w = mz) /\ yo_op P F I N T w j y d)"
			(put-names '() '((w hW) (j hJ) (y hY) (d hD)) (λ (lf eq)
				(lf '(and (iff (= V (mz)) (= w (mz))) (yo_op P F I N T w j y d)) 'Lid))))
		(define (go-out w-set j-set y-set d-set) `(!! cgf_goOut w j y d ,w-set ,j-set ,y-set ,d-set))
		(theorem F pub cgf_opGo ((A W P class) (f h m g i n t v o u e set) (bound w j y d set))
			(string-append near #" -> yo_op P f h m g v o u e -> E. w E. j E. y E. d ((v = mz <-> w = mz) /\ yo_op P f i n t w j y d)")
			(let* ((out (λ (j-set d-set none op) `(Lsyl ,(go-out V j-set V d-set) (iand ,none ,op))))
					(call (λ (go same-env to-op) `(exp (Lmpd ,(mps `(!! ,go a c q) (in 4 raw) 'anr) ,(apart (elim '(a c q)
						(out V V `(ibid (exp (sylc absurd ,(at 7 5) anr)) (exp (sylc absurd ,(pth 'anl 'anr 'anl) anr)))
							`(Lsyl ,to-op ,(mps same-env (in 6 env) (snd 'anr)))))))))))
				`(exp (Lmpd (Lsyl (!! cgf_opE k x) anr) (eord (eord
					(exp (Lmpd ,(mps '(!! cgf_pureSim k x a) (in 2 `(iand ,sim ,env)) (fst 'anr)) ,(elim '(a)
						(out V Z `(Lsyl cgf_valNone ,(fst 'anr)) (snd 'anr)))))
					(exp (Lmpd ,(mps '(!! cgf_objectSim a b) (in 2 `(iand ,sim ,env)) (fst 'anr)) ,(elim '(a b)
						(out V Z `(Lsyl cgf_valNone ,(pth 'anr 'anl 'anl)) (snd 'anr))))))
					(exp (Lmpd ,(fst 'anr) (eord
						(exp (Lmpd ,(mps '(!! cgf_memGo c) (in 3 raw) (fst 'anr)) ,(elim '(c)
							(out V Z '(La1i Lbiid) `(Lsyl obp_opMem ,(mps 'cgf_memEnv (in 4 env) 'anr))))))
						(exp (Lmpd anr (eord ,(call 'cgf_sysGo 'cgf_sysEnv 'obp_opSys) ,(call 'cgf_fdGo 'cgf_fdEnv 'obp_opFd))))))))))))

		(theorem F cgf_backOut ((A W P V O Z J Y D class) (f h m g w j y d set) (bound v o z set) (hV #"xSet V") (hO #"xSet O") (hZ #"xSet Z"))
			#"((yo_op P f h m g V O Z D /\ cgf_val A V w) /\ ((cgf_heap A O J /\ cgf_bounded O) /\ obl_split Y Z W)) /\ (j = J /\ (y = Y /\ d = D)) -> E. v E. o E. z ((yo_op P f h m g v o z d /\ cgf_val A v w) /\ ((cgf_heap A o j /\ cgf_bounded o) /\ obl_split y z W))"
			(put-names `((j . ,(fst 'anr)) (y . ,(pth 'anr 'anr 'anl)) (d . ,(pth 'anr 'anr 'anr))) '((v hV) (o hO) (z hZ)) (λ (lf eq)
				(lf '(and (and (yo_op P f h m g v o z d) (cgf_val A v w)) (and (and (cgf_heap A o j) (cgf_bounded o)) (obl_split y z W))) 'anl))))
		(theorem F pub cgf_opBack ((A W P class) (f h m g i n t p q u e w j y d set) (bound v o z set))
			(string-append "(" near #") /\ yo_op P f h m g p q u e -> yo_op P f i n t w j y d -> E. v E. o E. z ((yo_op P f h m g v o z d /\ cgf_val A v w) /\ ((cgf_heap A o j /\ cgf_bounded o) /\ obl_split y z W))")
			# facts: 1 the op of the program, 2 that of the ghost, 3 its kind
			(let* ((old (λ (d p) `(Lsyl ,p ,(up d)))) (out (λ (op val heap bounded split eqs) `(Lsyl (!! cgf_backOut v o z ,V ,V ,V) (iand (iand (iand ,op ,val) (iand (iand ,heap ,bounded) ,split)) ,eqs))))
					(own (λ (d) `(Lsyl cgf_envTurn ,(old d env)))) (kind (λ (d . path) (apply pth (cons (at d 3) path))))
					(raw-out (λ (d to-op to-val d-is) (out `(Lsyl ,to-op ,(fst 'anr)) `(Lsyl ,to-val ,(fst 'anr)) (old d heap) (old d bounded) (snd 'anr)
						`(iand ,(kind d 'anr) (iand ,same ,d-is)))))
					(call (λ (back too same-env to-op to-val)
						`(exp (Lmpd ,(mps `(!! ,back c) (old 5 raw) (mps too 'anr (at 5 1)) (mps same-env (own 5) 'anr)) ,(elim '(c) (raw-out 6 to-op to-val same)))))))
				`(exp (Lmpd (Lsyl (!! cgf_opE k x) anr) (eord (eord
					(exp (Lmpd ,(mps '(!! cgf_pureSim k x a) (old 3 turned) (fst 'anr)) ,(elim '(a)
						(out (snd 'anr) `(Lsyl (bi2i cgf_valTurn) ,(fst 'anr)) (old 4 heap) (old 4 bounded) (old 4 split) (kind 4 'anr)))))
					(exp (Lmpd ,(mps '(!! cgf_objectSim a b) (old 3 turned) (fst 'anr)) ,(elim '(a b)
						(out (snd 'anr) `(Lsyl (bi2i cgf_valTurn) ,(pth 'anr 'anl 'anl))
							`(Lsyl cgf_heapI (iand (Lsyl cgf_simBack ,(pth 'anr 'anl 'anr))
								,(mps 'cgf_onlyKept `(Lsyl cgf_opDom ,(at 4 2)) `(Lsyl cgf_onlyOf ,(old 4 heap)))))
							(mps 'cgf_boundedDom `(Lsyl cgf_opDom ,(snd 'anr)) (old 4 bounded)) (old 4 split) `(iand ,same ,(kind 4 'anr)))))))
					(exp (Lmpd ,(fst 'anr) (eord
						(exp (Lmpd ,(mps '(!! cgf_memBack c) (old 4 raw) (mps 'cgf_memToo (fst 'anr) (at 4 1)) (mps 'cgf_memEnv (own 4) (fst 'anr))) ,(elim '(c)
							(raw-out 5 'obp_opMem 'cgf_memVal (snd (at 5 4))))))
						(exp (Lmpd anr (eord ,(call 'cgf_sysBack 'cgf_sysToo 'cgf_sysEnv 'obp_opSys 'cgf_sysVal)
							,(call 'cgf_fdBack 'cgf_fdToo 'cgf_fdEnv 'obp_opFd 'cgf_fdVal))))))))))))))
