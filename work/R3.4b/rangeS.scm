# Transpiled once from R3.4b/rangeS.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b rangeS)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b rangeT) F) R3.4b/rangeT:))
	(export F rgEexs)
	(begin
		(define F (unit "R3.4b/rangeS"))
		(import-unit F R3.4b/rangeT:F)
		(define (rgEexs vs body) (if (mm1-null? vs) body (list '!! 'sem_eexd (car vs) (rgEexs (cdr vs) body))))
		# `d` applies a jump to configuration `c`: its target and argument list
		(def F rg_jmpAt ((d c set) (dummy b g j p q v w set)) wff
			#"E. p E. b E. g E. w E. q E. j E. v (ir_state p b g w q d /\ yT1 p /\ b = ir_pair cz (ir_kJmp j) /\ ir_look g j v /\ c = ir_pair v q)")
		# The only block outcome that is a jump is an applied jump
		(theorem F rg_termJ ((V P class) (d o c set)) #"ir_term V P d o -> yJc o c -> rg_jmpAt d c"
			(fresh
				(begin (define jc 'an3l)
					(define (cU vs)
						(list 'impd
							(list 'exp
								(rgEexs vs (list 'exp (list 'sylc 'absurd (list 'Lsyl 'yJcNotU jc) '(Lsyl anr anr)))))))
					(define build
						'(Lsyl iex
							(Lsyl iex
								(Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand (Lsyl anllr anl) (Lsyl anlr anl)) (Lsyl anll (Lsyl anr anl))) (Lsyl anlr (Lsyl anr anl))) (sylc ir_eqtr (Lsyl (bi2i mSetEq) (sylc yJcInj (Lsyl an3l anl) anrr)) (Lsyl (bi1i ir_pairOp) anrl)))))))))))
					(define cJ
						(list 'impd
							(list 'exp
								(list '!! 'sem_eexd 'i (list '!! 'sem_eexd 'v (list 'exp (list 'Lmpd '(Lsyl anr anr) (list '!! 'sem_eexd 'c2 (list 'exp build)))))))))
					(define (nx k) (list 'exp (list 'sylc 'absurd k '(Lsyl an3l anl))))
					(define cX
						(list 'impd
							(list 'exp
								(list '!! 'sem_eexd 'i (list '!! 'sem_eexd 'v (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'eord (nx '(Lsyl fek_xNotJ (Lsyl anr anr))) (nx '(Lsyl fek_xNotJ (Lsyl anr anr)))) (list 'exp (list 'sylc 'absurd (list 'Lsyl 'yJcNotU '(Lsyl an3l anl)) '(Lsyl anr anr)))))))))))
					(list 'Lcom12
						(list '!! 'sem_eexd 'p2
							(list '!! 'sem_eexd 'b2
								(list '!! 'sem_eexd 'g2 (list '!! 'sem_eexd 'w2 (list '!! 'sem_eexd 'q2 (list 'impd (list 'exp (list 'eord (list 'eord (list 'eord (list 'eord (cU '(f k)) (cU '(f k))) (cU '(i a k v))) cJ) cX))))))))))))
		# Every block entered at `a` is `rg_all` from its start
		(def F rgo_blk ((V P N B class) (a set) (dummy b e q s v set)) wff
			#"A. v A. e A. q A. b A. s (zOp v e a -> ir_block v q b e. P -> ir_start b e s -> rg_all V P N B s)")
		# A step from such a configuration keeps the windows
		(theorem F rg_stepWin ((V P N B class) (a c set))
			#"rgo_blk V P N B a -> yStep (ir_machine V P) a c -> rg_win B c"
			(fresh
				(begin (define BLK '(Lsyl anl an4l)) (define JC '(Lsyl anrr an4l))
					(define RG
						(list 'Lmpd '(Lsyl anr anl)
							(list 'Lmpd '(Lsyl anl (Lsyl anr anll))
								(list 'Lmpd '(Lsyl anr an3l) (list 'Lsyl '(!! eal s) (list 'Lsyl '(!! eal bb) (list 'Lsyl '(!! eal q) (list 'Lsyl '(!! eal e) (list 'Lsyl '(!! eal v) BLK)))))))))
					(define OKD (list 'Lmpd 'anrl (list 'Lsyl '(!! eal d) RG)))
					(define WIN
						(list 'Lsyl '(!! eal v3)
							(list 'Lsyl '(!! eal j3)
								(list 'Lsyl '(!! eal q3) (list 'Lsyl '(!! eal w3) (list 'Lsyl '(!! eal g3) (list 'Lsyl '(!! eal b3) (list 'Lsyl '(!! eal p3) (list 'Lsyl 'anr (list 'Lsyl OKD 'anl))))))))))
					(define W
						(list 'mpbird '(Lsyl rg_winEq (Lsyl anr anr))
							(list 'Lmpd '(Lsyl anlr anr)
								(list 'Lmpd '(Lsyl anllr anr) (list 'Lmpd '(Lsyl an3lr anr) (list 'Lmpd '(Lsyl an4l anr) WIN))))))
					(define RUN '(Lsyl (bi1i ir_denRun) (Lsyl anr (Lsyl (bi1i ir_machineRun) (Lsyl anl anr)))))
					(list '!! 'sem_eexd 'o
						(list 'exp
							(list 'Lmpd RUN
								(list '!! 'sem_eexd 'v (list '!! 'sem_eexd 'e (list 'impd (list 'exp (list '!! 'sem_eexd 'q (list '!! 'sem_eexd 'bb (list 'impd (list 'exp (list '!! 'sem_eexd 's (list 'impd (list 'exp (list '!! 'sem_eexd 'd (list 'exp (list 'Lmpd (list 'sylc 'rg_termJ 'anrr JC) (rgEexs '(p3 b3 g3 w3 q3 j3 v3) (list 'exp W))))))))))))))))))))))
		# The windows along a run: any reach-closed class `J` of configurations (the frontend simulation's tracking) under a
		# context `X`, with the obligation that each configuration of `J` whose windows hold is `rgo_blk`
		(def F rgg_obl ((V P N B J class) (X wff) (dummy a set)) wff
			#"A. a (a ec. J -> (X -> rg_win B a) -> X -> rgo_blk V P N B a)")
		(def F rgg_inv ((V P N B J class) (X wff) (dummy a set)) class
			#"{a | rgg_obl V P N B J X -> a ec. J /\ (X -> rg_win B a)}")
		(theorem F rgg_invAt ((V P N B J class) (X wff) (t set))
			#"t ec. rgg_inv V P N B J X <-> (rgg_obl V P N B J X -> t ec. J /\ (X -> rg_win B t))"
			(fresh '(!! clabE x @ imeq2d @ aneqd clCong @ imeq2d @ Lsyl rg_winEq (bi2i mSetEq))))
		(theorem F rgg_cl
			((V P N B J class) (X wff) (bound a b set)
				(hJ #"A. a A. b (a ec. J -> yStep (ir_machine V P) a b -> b ec. J)"))
			#"a ec. rgg_inv V P N B J X -> yStep (ir_machine V P) a b -> b ec. rgg_inv V P N B J X"
			(fresh
				(begin (define A '(Lmpd anr (Lsyl (bi1i rgg_invAt) anll)))
					(define blk
						(list 'Lmpd 'anr
							(list 'Lmpd (list 'Lsyl 'anr (list 'Lsyl A 'anl))
								(list 'Lmpd (list 'Lsyl 'anl (list 'Lsyl A 'anl)) '(Lsyl (!! eal a) (Lsyl anr anl))))))
					(list 'exp
						(list 'mpbird '(La1i rgg_invAt)
							(list 'exp
								(list 'iand (list 'Lmpd 'anlr (list 'Lmpd (list 'Lsyl 'anl A) '(Lsyl (!! eal b) (Lsyl (!! eal a) (La1i hJ))))) (list 'exp (list 'sylc 'rg_stepWin blk '(Lsyl anlr anl))))))))))
		(theorem F rgg_reach
			((V P N B J class) (X wff) (c d set) (bound a b set)
				(hJ #"A. a A. b (a ec. J -> yStep (ir_machine V P) a b -> b ec. J)"))
			#"c ec. rgg_inv V P N B J X -> yReach (ir_machine V P) c d -> d ec. rgg_inv V P N B J X"
			'(reachInd (rgg_cl hJ)))
		(theorem F rgg_base ((V P N B J class) (X wff) (c set))
			#"c ec. J -> (X -> rg_win B c) -> c ec. rgg_inv V P N B J X"
			'(exp @ Lsyl (bi2i rgg_invAt) @ a1d Lid))
		# `rgo_blk` at every configuration reachable from `c`, from the obligation
		(theorem F rgg_blk
			((V P N B J class) (X wff) (c set) (bound d a b set)
				(hJ #"A. a A. b (a ec. J -> yStep (ir_machine V P) a b -> b ec. J)"))
			#"c ec. J -> (X -> rg_win B c) -> X -> rgg_obl V P N B J X -> yReach (ir_machine V P) c d -> rgo_blk V P N B d"
			(fresh
				(begin (define INV '(sylc (rgg_reach hJ) (sylc rgg_base an4l an3lr) anr))
					(define Y (list 'Lmpd 'anlr (list 'Lsyl '(bi1i rgg_invAt) INV)))
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'exp (list 'Lmpd 'anllr (list 'Lmpd (list 'Lsyl 'anr Y) (list 'Lmpd (list 'Lsyl 'anl Y) '(Lsyl (!! eal d) anlr)))))))))))
		# `rgo_blk` at `a = <Cv, E>` from the walk of the one block `T` at `Cv` from its entry state
		(theorem F rgo_blkOf
			((bound s set) (V P N B Cv S T E class) (G wff) (a w set) (hb #"G -> fe_blk P Cv S T")
				(ha #"G -> a = ir_pair Cv E") (hCv #"G -> ir_isSet Cv") (hE #"G -> ir_isSet E")
				(hl #"G -> fer_last E w") (h #"G -> fer_c T E w s -> rg_all V P N B s"))
			#"G -> rgo_blk V P N B a"
			(fresh
				(begin (define PE '(sylc ir_eqtr3 (Lsyl (bi1i ir_pairOp) anllr) (Lsyl ha an3l)))
					(define VE (list 'Lmpd PE '(Lmpd (Lsyl hE an3l) (Lsyl ir_pairInjR (Lsyl hCv an3l)))))
					(define BT
						(list 'Lsyl 'anr
							(list 'mpbid '(Lsyl (!! eal b) (Lsyl (!! eal q) (Lsyl hb an3l)))
								(list 'mpbid (list 'Lsyl 'ir_elCong (list 'sylc 'ir_pairEq (list 'Lsyl 'anl VE) '(La1i mEqId))) 'anlr))))
					(define FC
						(list 'Lmpd 'anr
							(list 'Lmpd '(Lsyl hl an3l)
								(list 'Lmpd (list 'Lsyl 'anr VE) (list 'Lsyl 'fer_startC BT)))))
					(list '!! 'iald 'v
						(list '!! 'iald 'e
							(list '!! 'iald 'q
								(list '!! 'iald 'b (list '!! 'iald 's (list 'exp (list 'exp (list 'exp (list 'Lmpd FC '(Lsyl h an3l)))))))))))))))
