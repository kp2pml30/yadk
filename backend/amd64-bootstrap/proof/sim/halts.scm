# The end of runs over a backward simulation. A run of the target that goes on forever comes to related states again and again, and the
# source makes at least 1 step from each to the next
(define-library (backend amd64-bootstrap proof sim halts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (backend amd64-bootstrap proof sim refines) F) backend/amd64-bootstrap/proof/sim/refines:)
		(prefix (only (model yair link halts) F) model/yair/link/halts:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/halts"))
		(import-unit F backend/amd64-bootstrap/proof/sim/refines:F)
		(import-unit F model/yair/link/halts:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(define eq '(bi2i mSetEq))
		(define (hist h k) (str "(e = mz /\\ " k " = " h " \\/ ~ e = mz /\\ " k " = pr e " h ")"))
		(def F abp_simQuiet ((S X class) (dummy a c set)) class #"relationClass a c (~ a ec. X /\ pr a (pr mz c) e. S)")
		(def F abp_simLive ((S class) (c set) (dummy e d set)) wff #"~ run_ub S c /\ A. e A. d (pr c (pr e d) e. S -> e = mz)")
		(def F abp_simSure ((S X class) (a set) (dummy c set)) wff
			#"A. c (io_chain a (abp_simQuiet S X) c -> c ec. X \/ abp_simLive S c) /\ ~ run_endless (abp_simQuiet S X) a")
		(def F abp_simTo ((R class) (b set) (dummy a set)) class #"{a | pr a b e. R}")
		(def F abp_simAhead ((S1 S2 R class) (a b set) (dummy q set)) wff
			#"E. q (abp_simSilentRun S2 b q /\ (abp_simSure S1 (abp_simTo R q) a \/ run_ub S2 q))")

		# States that are sure to come to X
		(theorem F ahhQuietAt ((S X class) (a c set)) #"iterEdge a c (abp_simQuiet S X) <-> ~ a ec. X /\ pr a (pr mz c) e. S"
			(named `(!! relationAt x y (exp (aneqd (noteqd (Lsyl xClel anl)) (Lsyl ylElL ,(cong2 `(Lsyl ,eq anl) `(Lsyl xEq2 (Lsyl ,eq anr)))))))))
		(theorem F ahhSilentAt ((S class) (a c set)) #"iterEdge a c (abp_simSilent S) <-> pr a (pr mz c) e. S"
			(named `(!! relationAt x y (exp (Lsyl ylElL ,(cong2 `(Lsyl ,eq anl) `(Lsyl xEq2 (Lsyl ,eq anr))))))))
		(theorem F ahhToAt ((R class) (a b set)) #"a ec. abp_simTo R b <-> pr a b e. R" (named `(!! mBeta x (Lsyl ylElL (Lsyl xEq1 ,eq)))))
		(theorem F ahhLiveC ((S class) (a b set)) #"a =s b -> (abp_simLive S a <-> abp_simLive S b)"
			(named `(aneqd (noteqd (Lsyl ylUbC ,eq)) (!! aleqd e (!! aleqd d (imeq1d (Lsyl ylElL (Lsyl xEq1 ,eq))))))))
		(theorem F ahhLiveE ((S class) (c e d set)) #"abp_simLive S c /\ pr c (pr e d) e. S -> e = mz"
			(named `(imp (Lsyl (!! get d1 (bi1d (imeq1d (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq2 ,eq))))))
				(Lsyl (!! get e1 (bi1d (!! aleqd d1 (imeqd (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq1 ,eq))) (Lsyl Teqeq1 ,eq))))) anr)))))
		(theorem F ahhSureE ((S X class) (a c set)) #"abp_simSure S X a /\ io_chain a (abp_simQuiet S X) c -> c ec. X \/ abp_simLive S c"
			(named `(imp (Lsyl (!! get c1 (bi1d (imeqd ioRC (oreqd xClel ahhLiveC)))) anl))))
		(theorem F ahhNow ((S X class) (a set)) #"abp_simSure S X a -> a ec. X \/ abp_simLive S a" `(Lsyl ahhSureE (iand Lid (Lsyl ioR0 ,same))))
		(theorem F ahhNext ((S X class) (a d set)) #"(abp_simSure S X a /\ ~ a ec. X) /\ pr a (pr mz d) e. S -> abp_simSure S X d"
			(let ((edge `(Lsyl (bi2i ahhQuietAt) (iand ,(snd 'anl) anr))))
				(named `(iand
					(!! iald c1 (exp (Lsyl ahhSureE (iand ,(fst (fst (up 1))) (Lsyl ylCons (iand ,(list 'Lsyl edge 'anl) anr))))))
					(inotda (sylc absurd ,(snd (fst (fst (up 1)))) (Lsyl hlCons (iand ,(list 'Lsyl edge 'anl) anr))))))))
		(def F local ahhGoes ((S X class) (h u w set) (dummy d set)) wff #"E. d ((w = pr d h /\ abp_simSure S X d) /\ iterEdge u d (abp_simQuiet S X))")
		(theorem F ahhStep ((S X class) (v w u h set))
			#"((v = pr u h /\ abp_simSure S X u) /\ ~ u ec. X) /\ iterEdge v w (run_step S) -> ahhGoes S X h u w"
			(let ((live `(Lmpd (Lsyl ahhNow ,(snd (fst 'anl))) (eord (exp (sylc absurd ,(snd (fst 'anl)) anr)) (La1i Lid)))))
				(named (note live
					(uses '(e d k) `(Lsyl (!! ylRunE e d k) (iand (iand ,(fst 'anr) ,(fst (fst (fst (up 1))))) ,(snd (up 1))))
						(note `(Lsyl ahhLiveE (iand ,(at 2 1) ,(fst (snd 'anr))))
							(note `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 anr)) ,(fst (snd (at 3 2))))
								(ex '(d) `(iand
									(iand (mEqTrd ,(fst (at 4 2)) (Lsyl xEq2 ,(split (snd (snd (at 4 2))) (snd 'anr) `(sylc absurd ,(fst 'anr) ,(at 5 3)))))
										(Lsyl ahhNext (iand (iand ,(snd (fst (fst (up 4)))) ,(snd (fst (up 4)))) anr)))
									(Lsyl (bi2i ahhQuietAt) (iand ,(snd (fst (up 4))) anr)))))))))))

		# The same of states with their histories
		(def F local ahhIn ((X class) (dummy p u l set)) class #"{p | E. u E. l (p = pr u l /\ u ec. X)}")
		(theorem F ahhInAt ((X class) (p set) (bound u l set)) #"p ec. ahhIn X <-> E. u E. l (p = pr u l /\ u ec. X)" `(!! mBeta x (!! exeqd u (!! exeqd l (aneq1d (Lsyl Teqeq1 ,eq))))))
		(theorem F ahhInE ((X class) (p u h set)) #"p ec. ahhIn X /\ p = pr u h -> u ec. X"
			(named (uses '(u1 l1) '(Lsyl (bi1i (!! ahhInAt u1 l1)) anl)
				`(mpbid (Lsyl xClel ,(set-eq (fst (inj V V V V (tr2 (fst 'anr) (snd (up 1))))))) ,(snd 'anr)))))
		(theorem F ahhInI ((X class) (p u h set)) #"p = pr u h /\ u ec. X -> p ec. ahhIn X"
			(named `(Lsyl (bi2i (!! ahhInAt u1 l1)) ,(put-as 'u1 V (put-as 'l1 V
				`(iand (mEqTrd ,(fst (up 2)) ,(sym (cong2 (at 2 1) (at 2 2)))) (mpbird (Lsyl xClel ,(set-eq (at 2 1))) ,(snd (up 2)))))))))
		(def F local ahhSures ((S X class) (h set) (dummy p u set)) class #"{p | E. u (p = pr u h /\ abp_simSure S X u)}")
		(theorem F ahhSuresAt ((S X class) (h p set) (bound u set)) #"p ec. ahhSures S X h <-> E. u (p = pr u h /\ abp_simSure S X u)" `(!! mBeta x (!! exeqd u (aneq1d (Lsyl Teqeq1 ,eq)))))
		(define OFF "(yl_off (yl_held S H) (ahhIn X))")
		(define (off-edge p) (fst `(Lsyl (bi1i hlHeldAt) ,(fst `(Lsyl (bi1i ylOffAt) ,p)))))
		(define (off-not is p) `(inotda (sylc absurd ,(list 'Lsyl (snd `(Lsyl (bi1i ylOffAt) ,p)) 'anl) (Lsyl ahhInI (iand ,(list 'Lsyl is 'anl) anr)))))
		(theorem F ahhSuresS ((S X H class) (h set) (bound v w set)) (str "(T. /\\ v ec. ahhSures S X h) /\\ iterEdge v w " OFF " -> w ec. ahhSures S X h")
			(named (uses '(u) `(Lsyl (bi1i (!! ahhSuresAt u)) ,(snd 'anl))
				(uses '(d) `(Lsyl ahhStep (iand (iand anr ,(off-not (fst 'anr) (snd (up 1)))) ,(off-edge (snd (up 1)))))
					`(Lsyl (bi2i (!! ahhSuresAt d)) ,(ex '(d) (fst 'anr)))))))
		(def F local ahhLift ((S X class) (h set) (dummy a b set)) class #"relationClass a b (b = pr a h /\ abp_simSure S X a)")
		(theorem F ahhSureC ((S X class) (a b set)) #"a =s b -> (abp_simSure S X a <-> abp_simSure S X b)"
			(named '(aneqd (!! aleqd c (imeq1d ylChainL)) (noteqd hlEndC))))
		(theorem F ahhLiftAt ((S X class) (h a b set)) #"iterEdge a b (ahhLift S X h) <-> b = pr a h /\ abp_simSure S X a"
			(named `(!! relationAt x y (exp (aneqd (Teqeqd (Lsyl ,eq anr) (Lsyl xEq1 (Lsyl ,eq anl))) (Lsyl ahhSureC anl))))))
		(def F local ahhPair ((S X class) (h z v set) (dummy w t set)) wff #"E. w E. t ((t es. z /\ iterEdge v w (abp_simQuiet S X)) /\ iterEdge w t (ahhLift S X h))")
		(theorem F ahhEndStep ((S X H class) (h z v y set))
			(str "(T. /\\ run_on " OFF " z) /\\ (y es. z /\\ iterEdge v y (ahhLift S X h)) -> ahhPair S X h z v")
			(named (uses '(t) `(Lsyl (!! hlOnAt t) (iand ,(snd 'anl) ,(fst 'anr)))
				(note `(Lsyl (bi1i ahhLiftAt) ,(snd (snd (up 1))))
					(uses '(w) `(Lsyl ahhStep (iand (iand anr ,(off-not (fst 'anr) (snd (at 2 1)))) ,(off-edge (snd (at 2 1)))))
						(ex '(w t) `(iand (iand ,(fst (at 3 1)) ,(snd 'anr)) (Lsyl (bi2i ahhLiftAt) ,(fst 'anr)))))))))
		(theorem F ahhEnds ((S X H class) (y c h set)) (str "y = pr c h /\\ abp_simSure S X c -> ~ run_endless " OFF " y")
			(named `(inotda (sylc absurd ,(snd (snd 'anl)) (Lsyl (!! run_endlessSim z v y1 w t ahhEndStep) (iand (La1i tru) (iand anr (Lsyl (bi2i ahhLiftAt) anl))))))))
		(def F local ahhAtX ((X class) (z h set) (dummy p u set)) wff #"E. p E. u ((p es. z /\ p = pr u h) /\ u ec. X)")
		(theorem F ahhMeet ((S X H class) (z y c h set))
			#"(run_on (yl_held S H) z /\ y es. z) /\ (y = pr c h /\ abp_simSure S X c) -> ahhAtX X z h"
			(named (uses '(p) `(Lsyl hlReach (iand anl (Lsyl ahhEnds anr)))
				(uses '(u) `(Lsyl (bi1i (!! ahhSuresAt u)) (Lsyl (!! ioInd v1 w1 (!! ahhSuresS v1 w1))
							(iand (iand (La1i tru) (Lsyl (bi2i (!! ahhSuresAt u1)) ,(put-as 'u1 V
											`(iand (mEqTrd ,(fst (snd (up 2))) (Lsyl xEq1 ,(sym 'anr))) (mpbird (Lsyl ahhSureC ,(set-eq 'anr)) ,(snd (snd (up 2))))))))
								,(snd (fst 'anr)))))
					(ex '(p u) `(iand (iand ,(fst (fst (at 2 1))) ,(fst 'anr)) (Lsyl ahhInE (iand ,(snd (at 2 1)) ,(fst 'anr)))))))))

		# The run of the source from x, which is at q with the history h
		(def F local ahhAt ((T H class) (x q h set) (dummy v set)) wff #"E. v ((v = pr q h /\ h ec. H) /\ io_chain x (yl_held T H) v)")
		(theorem F ahhAtC ((T H class) (x q p h k set)) #"q = p /\ h = k -> (ahhAt T H x q h <-> ahhAt T H x p k)"
			(named `(!! exeqd v (aneq1d (aneqd (Lsyl Teqeq2 ,(cong2 'anl 'anr)) (Lsyl xClel ,(set-eq 'anr)))))))
		(theorem F ahhAtIn ((T H class) (x v q h set)) #"ahhAt T H x q h /\ v = pr q h -> h ec. H /\ io_chain x (yl_held T H) v"
			(named (uses '(v1) 'anl `(iand ,(snd (fst 'anr)) (mpbird (Lsyl ioRC ,(set-eq (to (snd (up 1)) (fst (fst 'anr))))) ,(snd 'anr))))))
		(theorem F ahhEdge ((T H class) (q e d h k v w set))
			(str "(pr q (pr e d) e. T /\\ " (hist "h" "k") ") /\\ ((v = pr q h /\\ w = pr d k) /\\ k ec. H) -> iterEdge v w (yl_held T H)")
			(named `(Lsyl (bi2i hlHeldAt) (iand (Lsyl ylRunI (iand anl ,(fst 'anr)))
				,(put-as 't1 V (put-as 'l1 V `(iand (mEqTrd ,(snd (fst (snd (up 2)))) ,(sym (cong2 (at 2 1) (at 2 2)))) (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(snd (snd (up 2)))))))))))
		(theorem F ahhAtStep ((T H class) (x q e d h k set))
			(str "ahhAt T H x q h /\\ ((pr q (pr e d) e. T /\\ " (hist "h" "k") ") /\\ k ec. H) -> ahhAt T H x d k")
			(named (wits `((v ,(vars 2)) (w ,(vars 2)))
				(put-as 'v1 (vars 2) `(iand (iand anr ,(snd (snd (up 3))))
					(Lsyl ioRS (iand ,(snd `(Lsyl ahhAtIn (iand ,(fst (up 3)) ,(at 3 1))))
							(Lsyl ahhEdge (iand ,(fst (snd (up 3))) (iand (iand ,(at 3 1) anr) ,(snd (snd (up 3)))))))))))))
		(theorem F ahhAtMz ((T H class) (x q d h set)) #"ahhAt T H x q h /\ pr q (pr mz d) e. T -> ahhAt T H x d h"
			(named (wits `((e ,nil-set) (v ,(vars 2)))
				`(Lsyl ahhAtStep (iand ,(fst (up 2)) (iand (iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym (at 2 1)))) ,(snd (up 2))) (orld (iand ,(at 2 1) ,same)))
						,(fst `(Lsyl ahhAtIn (iand ,(fst (up 2)) anr)))))))))
		(theorem F ahhMzEdge ((T H class) (q d h v w set)) #"(pr q (pr mz d) e. T /\ h ec. H) /\ (v = pr q h /\ w = pr d h) -> iterEdge v w (yl_held T H)"
			(named (wits `((e ,nil-set))
				`(Lsyl ahhEdge (iand (iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(sym 'anr))) ,(fst (fst (up 1)))) (orld (iand anr ,same))) (iand ,(snd (up 1)) ,(snd (fst (up 1)))))))))
		(def F local ahhAts ((T H class) (x h set) (dummy q set)) class #"{q | ahhAt T H x q h}")
		(theorem F ahhAtsAt ((T H class) (x h q set)) #"q ec. ahhAts T H x h <-> ahhAt T H x q h" (named `(!! mBeta q1 (Lsyl ahhAtC (iand ,eq ,same)))))
		(theorem F ahhAtsS ((T H class) (x h set) (bound v w set)) #"(T. /\ v ec. ahhAts T H x h) /\ iterEdge v w (abp_simSilent T) -> w ec. ahhAts T H x h"
			'(Lsyl (bi2i ahhAtsAt) (Lsyl ahhAtMz (iand (Lsyl (bi1i ahhAtsAt) (Lsyl anr anl)) (Lsyl (bi1i ahhSilentAt) anr)))))
		(theorem F ahhAtRun ((T H class) (x b q h set)) #"ahhAt T H x b h /\ abp_simSilentRun T b q -> ahhAt T H x q h"
			(named '(Lsyl (bi1i ahhAtsAt) (Lsyl (!! ioInd v w ahhAtsS) (iand (iand (La1i tru) (Lsyl (bi2i ahhAtsAt) anl)) anr)))))
		(def F local ahhOk ((T H class) (x set) (dummy q h set)) wff #"A. q A. h (ahhAt T H x q h -> ~ run_ub T q)")
		(theorem F ahhOkE ((T H class) (x q h set)) #"ahhOk T H x /\ ahhAt T H x q h -> ~ run_ub T q"
			(named `(imp (Lsyl (!! get h1 (bi1d (imeq1d (Lsyl ahhAtC (iand ,same ,eq)))))
				(!! get q1 (bi1d (!! aleqd h1 (imeqd (Lsyl ahhAtC (iand ,eq ,same)) (noteqd (Lsyl ylUbC ,eq)))))))))) 
		(theorem F ahhFine ((G wff) (I T H class) (a x set) (bound q h set) (halts #"G -> yl_halts I T H")) #"G /\ (a ec. I /\ x = pr a mz) -> ~ run_endless (yl_held T H) x /\ ahhOk T H x"
			(named (note `(Lmpd anr (Lsyl (!! get x1 (bi1d (imeqd (aneq2d (Lsyl Teqeq1 ,eq)) (aneqd (noteqd hlEndC) (!! aleqd y1 (!! aleqd s1 (!! aleqd l1 (imeq1d (aneq1d ylChainL)))))))))
					(Lsyl (!! get a1 (bi1d (!! aleqd x1 (imeq1d (aneqd xClel (Lsyl Teqeq2 (Lsyl xEq1 ,eq))))))) (Lsyl halts anl))))
				`(iand ,(fst 'anr) (!! iald q (!! iald h (exp ,(uses '(v1) 'anr
					`(Lmpd (iand ,(snd 'anr) ,(fst (fst 'anr))) (Lsyl (!! get l1 (bi1d (imeq1d (aneq2d (Lsyl Teqeq2 (Lsyl xEq2 ,eq))))))
						(Lsyl (!! get s1 (bi1d (!! aleqd l1 (imeqd (aneq2d (Lsyl Teqeq2 (Lsyl xEq1 ,eq))) (noteqd (Lsyl ylUbC ,eq))))))
							(Lsyl (!! get y1 (bi1d (!! aleqd s1 (!! aleqd l1 (imeq1d (aneqd ioRC (Lsyl Teqeq1 ,eq))))))) ,(snd (at 3 1))))))))))))))

		# The source is at v, and runs in silence to where the target, at y, is sure to come to a related state
		(def F local ahhJ ((S T R H class) (x v y set) (dummy b a h q set)) wff
			#"E. b E. a E. h E. q (((v = pr b h /\ y = pr a h) /\ ahhAt T H x b h) /\ (abp_simSilentRun T b q /\ abp_simSure S (abp_simTo R q) a))")
		(def F local ahhOn ((S T R H class) (x v w set) (dummy u set)) wff #"E. u (iterEdge v u (yl_held T H) /\ ahhJ S T R H x u w)")
		(theorem F ahhRelated ((G wff) (S1 S2 R H class) (x h set) (bound a b set) (hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b"))
			#"((G /\ ahhOk S2 H x) /\ ahhAt S2 H x b h) /\ a ec. abp_simTo R b -> (pr a b e. R /\ ~ run_ub S2 b) /\ ~ run_ub S1 a"
			(note `(iand (Lsyl (bi1i ahhToAt) anr) (Lsyl ahhOkE (iand ,(snd (fst 'anl)) ,(snd 'anl))))
				`(iand anr (Lmpd ,(snd 'anr) (Lsyl con3 (Lmpd ,(fst 'anr) (Lsyl hu ,(fst (fst (up 2))))))))))
		(theorem F ahhCross ((G wff) (S1 S2 R H class) (x h v y w set) (bound a b e c d set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. d (pr b (pr e d) e. S2 /\ abp_simAhead S1 S2 R c d) \/ run_ub S2 b"))
			#"(((G /\ ahhOk S2 H x) /\ ahhAt S2 H x b h) /\ a ec. abp_simTo R b) /\ ((v = pr b h /\ y = pr a h) /\ iterEdge y w (yl_held S1 H)) -> ahhOn S1 S2 R H x v w"
			(named (note `(Lsyl (!! ahhRelated a b hu) anl)
				(note `(Lsyl (bi1i hlHeldAt) ,(snd (snd (up 1))))
					(uses '(e c k) `(Lsyl (!! ylRunE e c k) (iand (iand ,(snd (at 2 1)) ,(snd (fst (snd (up 2))))) ,(fst 'anr)))
						(note `(Lsyl hlInE (iand ,(snd (at 3 2)) ,(fst 'anr)))
							(el `(Lmpd ,(fst (snd (at 4 3))) (Lmpd ,(fst (fst (at 4 1))) (Lsyl hs ,(fst (fst (fst (fst (up 4)))))))) (el-or
								(el-ex '(d) (leaf (uses '(q) (snd 'anr)
									(let ((k-in (at 6 4)) (step `(iand ,(fst (at 6 5)) ,(snd (snd (at 6 3))))))
										(note `(Lsyl ahhAtStep (iand ,(snd (fst (fst (up 6)))) (iand ,step ,k-in)))
											(el `,(snd (at 7 6)) (el-or
												(leaf (wits `((u ,(vars 2)))
													(ex '(u) `(iand (Lsyl ahhEdge (iand ,(list 'Lsyl step (up 3)) (iand (iand ,(fst (fst (snd (up 9)))) anr) ,(at 9 4))))
														,(ex '(d c k q) `(iand (iand (iand anr ,(fst (at 9 3))) ,(at 9 7)) (iand ,(fst (at 9 6)) ,(at 9 8))))))))
												(leaf `(sylc absurd (Lsyl ahhOkE (iand ,(snd (fst (fst (fst (up 8))))) (Lsyl ahhAtRun (iand ,(at 8 7) ,(fst (at 8 6)))))) anr)))))))))
								(leaf `(sylc absurd ,(snd (fst (at 5 1))) anr))))))))))
		(def F local ahhC ((S T R H class) (x set) (dummy v y set)) class #"relationClass v y (ahhJ S T R H x v y)")
		(theorem F ahhCAt ((S T R H class) (x v y set)) #"iterEdge v y (ahhC S T R H x) <-> ahhJ S T R H x v y"
			(named `(!! relationAt v1 y1 (exp (!! exeqd b (!! exeqd a (!! exeqd h (!! exeqd q (aneq1d (aneq1d (aneqd (Lsyl Teqeq1 (Lsyl ,eq anl)) (Lsyl Teqeq1 (Lsyl ,eq anr)))))))))))))
		# 1 step of the source, for as many of the target as it takes to come to a related state and 1 more
		(def F local ahhMove ((S T R H class) (x z v set) (dummy w t set)) wff #"E. w E. t ((t es. z /\ iterEdge v w (yl_held T H)) /\ iterEdge w t (ahhC S T R H x))")
		(theorem F ahhMoves ((G wff) (S1 S2 R H class) (x z v y set) (bound a b e c d set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. d (pr b (pr e d) e. S2 /\ abp_simAhead S1 S2 R c d) \/ run_ub S2 b"))
			#"((G /\ ahhOk S2 H x) /\ run_on (yl_held S1 H) z) /\ (y es. z /\ iterEdge v y (ahhC S1 S2 R H x)) -> ahhMove S1 S2 R H x z v"
			(named (uses '(b1 a1 h b) `(Lsyl (bi1i ahhCAt) ,(snd (snd 'Lid)))
				(let ((v-is (λ (d) (fst (fst (fst (at d 1)))))) (y-is (λ (d) (snd (fst (fst (at d 1)))))) (here (λ (d) (snd (fst (at d 1))))) (run (λ (d) (fst (snd (at d 1))))) (sure (λ (d) (snd (snd (at d 1))))))
					(el `(Lsyl (!! ylHead t1) ,(run 1)) (el-or
						(leaf (uses '(p a) `(Lsyl ahhMeet (iand (iand ,(snd (fst (up 2))) ,(fst (snd (up 2)))) (iand ,(y-is 2) ,(sure 2))))
							(uses '(t) `(Lsyl (!! hlOnAt t) (iand ,(snd (fst (up 3))) ,(fst (fst 'anr))))
								(uses '(w) `(Lsyl (!! ahhCross a b e c d hu hs) (iand
											(iand (iand ,(fst (fst (up 4))) (Lsyl ahhAtRun (iand ,(here 4) ,(run 4)))) ,(snd (at 4 3)))
											(iand (iand (mEqTrd ,(v-is 4) (Lsyl xEq1 ,(sym (at 4 2)))) ,(snd (fst (at 4 3)))) ,(snd (at 4 4)))))
									(ex '(w t) `(iand (iand ,(fst (at 5 4)) ,(fst 'anr)) (Lsyl (bi2i ahhCAt) ,(snd 'anr))))))))
						(el-ex '(t1) (leaf
							(let ((step `(Lsyl (bi1i ahhSilentAt) ,(fst (at 2 2)))))
								(put-as 'w (vars 2) (put-as 't V
									(let ((l (λ (p) (list 'Lsyl p (up 2)))))
										`(iand (iand (mpbird (Lsyl elemEq ,(set-eq 'anr)) ,(fst (snd (up 4))))
												(Lsyl ahhMzEdge (iand (iand ,(l step) ,(fst `(Lsyl ahhAtIn (iand ,(here 4) ,(v-is 4))))) (iand ,(v-is 4) ,(at 4 3)))))
											(Lsyl (bi2i ahhCAt) ,(ex '(t1 a1 h b)
												`(iand (iand (iand ,(at 4 3) (mEqTrd anr ,(y-is 4))) (Lsyl ahhAtMz (iand ,(here 4) ,(l step)))) (iand ,(snd (at 4 2)) ,(sure 4))))))))))))))))))
		# In each state of the target's run the source is somewhere
		(def F local ahhSome ((S T R H class) (x y set) (dummy v set)) wff #"E. v ahhJ S T R H x v y")
		(theorem F ahhSomeI ((S T R H class) (x v y set)) #"ahhJ S T R H x v y -> ahhSome S T R H x y"
			(named (put-as 'v1 V `(Lsyl (bi1i ahhCAt) (mpbird (Lsyl edgeL ,(set-eq 'anr)) (Lsyl (bi2i ahhCAt) anl))))))
		(theorem F ahhSomeS ((G wff) (S1 S2 R H class) (x y w set) (bound a b e c d set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. d (pr b (pr e d) e. S2 /\ abp_simAhead S1 S2 R c d) \/ run_ub S2 b"))
			#"((G /\ ahhOk S2 H x) /\ ahhSome S1 S2 R H x y) /\ iterEdge y w (yl_held S1 H) -> ahhSome S1 S2 R H x w"
			(named (uses '(v) (snd 'anl) (uses '(b1 a h b) 'anr
				(let ((v-is (λ (d) (fst (fst (fst (at d 2)))))) (y-is (λ (d) (snd (fst (fst (at d 2)))))) (here (λ (d) (snd (fst (at d 2))))) (run (λ (d) (fst (snd (at d 2))))) (sure (λ (d) (snd (snd (at d 2))))))
					(split '(La1i em)
						(wits `((v1 ,(vars 2)))
							(uses '(u) `(Lsyl (!! ahhCross a b e c d hu hs) (iand
										(iand (iand ,(fst (fst (up 4))) (Lsyl ahhAtRun (iand ,(here 4) ,(run 4)))) ,(at 4 3))
										(iand (iand anr ,(y-is 4)) ,(snd (up 4)))))
								(ex '(u) (snd 'anr))))
						(uses '(d1) `(Lsyl ahhStep (iand (iand (iand ,(y-is 3) ,(sure 3)) anr) ,(fst `(Lsyl (bi1i hlHeldAt) ,(snd (up 3))))))
							(let ((next (fst 'anr)))
								(ex '(v) (ex '(b1 d1 h b) `(iand (iand (iand ,(v-is 4) ,(fst next)) ,(here 4)) (iand ,(run 4) ,(snd next)))))))))))))
		(theorem F ahhSomeOk ((G wff) (S1 S2 R H class) (x y s l set) (bound a b set) (hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b"))
			#"((G /\ ahhOk S2 H x) /\ ahhSome S1 S2 R H x y) /\ y = pr s l -> ~ run_ub S1 s"
			(named (uses '(v) (snd 'anl) (uses '(b1 a h b) 'anr
				(let ((parts (at 2 2)))
					`(mpbird (noteqd (Lsyl ylUbC ,(fst (inj V V V V (tr2 (snd (up 2)) (snd (fst (fst parts))))))))
						,(split `(Lsyl ahhNow ,(snd (snd parts)))
							(snd `(Lsyl (!! ahhRelated a b hu) (iand (iand ,(fst (fst (up 3))) (Lsyl ahhAtRun (iand ,(snd (fst (at 3 2))) ,(fst (snd (at 3 2)))))) anr)))
							(fst 'anr))))))))
		(def F local ahhSomes ((S T R H class) (x set) (dummy y set)) class #"{y | ahhSome S T R H x y}")
		(theorem F ahhSomeC ((S T R H class) (x y w set)) #"y =s w -> (ahhSome S T R H x y <-> ahhSome S T R H x w)"
			(named `(!! exeqd v (!! exeqd b (!! exeqd a (!! exeqd h (!! exeqd q (aneq1d (aneq1d (aneq2d (Lsyl Teqeq1 ,eq)))))))))))
		(theorem F ahhSomesAt ((S T R H class) (x y set)) #"y ec. ahhSomes S T R H x <-> ahhSome S T R H x y" (named '(!! mBeta y1 ahhSomeC)))
		(theorem F ahhSomeAll ((G wff) (S1 S2 R H class) (x y w set) (bound a b e c d set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. d (pr b (pr e d) e. S2 /\ abp_simAhead S1 S2 R c d) \/ run_ub S2 b"))
			#"((G /\ ahhOk S2 H x) /\ ahhSome S1 S2 R H x y) /\ io_chain y (yl_held S1 H) w -> ahhSome S1 S2 R H x w"
			(named '(Lsyl (bi1i ahhSomesAt) (Lsyl (!! ioInd v1 w1 (Lsyl (bi2i ahhSomesAt) (Lsyl (!! ahhSomeS a b e c d hu hs) (iand (iand (Lsyl anl anl) (Lsyl (bi1i ahhSomesAt) (Lsyl anr anl))) anr))))
				(iand (iand (Lsyl anl anl) (Lsyl (bi2i ahhSomesAt) (Lsyl anr anl))) anr)))))
		(theorem F ahhStart ((G wff) (S1 S2 R H class) (x y set) (bound b0 a0 set) (nil #"mz e. H"))
			#"((G /\ ahhOk S2 H x) /\ (x = pr b0 mz /\ y = pr a0 mz)) /\ abp_simAhead S1 S2 R a0 b0 -> ahhJ S1 S2 R H x x y"
			(named (wits `((h1 ,nil-set))
				(let ((at-h (λ (p) `(mEqTrd ,p (Lsyl xEq2 ,(sym (at 2 1)))))))
					(note (put-as 'v (vars 2) `(iand (iand anr (Lsyl ylMem (iand ,(at 2 1) (La1i nil)))) (Lsyl ioR0 (mEqTrd anr ,(sym (at-h (fst (snd (fst (up 2))))))))))
						(uses '(q) (snd (up 2))
							(split (snd 'anr)
								(ex '(b0 a0 h1 q) `(iand
									(iand (iand (mEqTrd ,(fst (snd (fst (up 4)))) (Lsyl xEq2 ,(sym (at 4 1)))) (mEqTrd ,(snd (snd (fst (up 4)))) (Lsyl xEq2 ,(sym (at 4 1))))) ,(at 4 2))
									(iand ,(fst (at 4 3)) anr)))
								`(sylc absurd (Lsyl ahhOkE (iand ,(snd (fst (fst (up 4)))) (Lsyl ahhAtRun (iand ,(at 4 2) ,(fst (at 4 3)))))) anr))))))))
		(theorem F pub abp_simHalts ((G wff) (I1 S1 I2 S2 R H class) (bound a b c d e set) (nil #"mz e. H")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ abp_simAhead S1 S2 R a b)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. d (pr b (pr e d) e. S2 /\ abp_simAhead S1 S2 R c d) \/ run_ub S2 b")
				(halts #"G -> yl_halts I2 S2 H"))
			#"G -> yl_halts I1 S1 H"
			(named `(!! iald a (!! iald x (exp ,(uses '(b) `(Lmpd ,(fst 'anr) (Lsyl hi anl))
				(wits `((x0 ,(pS V nil-set)))
					(note `(Lsyl (!! ahhFine q h halts) (iand ,(fst (up 2)) (iand ,(fst (at 2 1)) anr)))
						(note `(Lsyl (!! ahhStart b a nil) (iand (iand (iand ,(fst (up 3)) ,(snd 'anr)) (iand ,(at 3 2) ,(snd (snd (up 3))))) ,(snd (at 3 1))))
							`(iand
								(inotda (sylc absurd ,(fst (at 5 3))
									(Lsyl (!! run_endlessSim z v y w t (!! ahhMoves a b e c d hu hs)) (iand (iand ,(fst (up 5)) ,(snd (at 5 3))) (iand anr (Lsyl (bi2i ahhCAt) ,(at 5 4)))))))
								(!! iald y (!! iald s (!! iald l (exp
									(Lsyl (!! ahhSomeOk a b hu) (iand
										(iand (iand ,(fst (up 5)) ,(snd (at 5 3))) (Lsyl (!! ahhSomeAll a b e c d hu hs) (iand (iand (iand ,(fst (up 5)) ,(snd (at 5 3))) (Lsyl ahhSomeI ,(at 5 4))) ,(fst 'anr))))
										,(snd 'anr)))))))))))))))))
))
