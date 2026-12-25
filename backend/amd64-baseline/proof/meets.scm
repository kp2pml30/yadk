# In all related states a step of the process is matched by the bottom's
(define-library (backend amd64-baseline proof meets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof calls) F) backend/amd64-baseline/proof/calls:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/meets"))
		(import-unit F backend/amd64-baseline/proof/calls:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define step "(yb_step (sxd_prog B) L)")
		(define elf "(elf_regStep (x_len V))")
		(define rel "(abl_rel (x_len V) V B L Ls)")
		(define next (s "E. y (pr b (pr e y) e. " step " /\\ abp_simAhead " elf " " step " " rel " c y)"))
		(define (outcome a) (s "(E. w pr " a " w e. " elf " /\\ (pr " a " (pr e c) e. " elf " -> " next "))"))
		(define base "((abl_bodiesOk V B L Ls /\\ ((sx_isLabels Ls /\\ abs_lb Ls) /\\ (pNat (x_len V) /\\ ~ paLT elf_codeEnd (pAdd u400000 (x_len V))))) /\\ xSet V)")
		(define bv-set (pS (num 0) (num 64)))

		# -- The relation, unfolded

		(define (related a b) (s "(" a " = mz /\\ " b " = mz \\/ E. p E. r E. k E. m E. g E. j (((" a " = elf_state p r k /\\ " b " = yb_state m g j) /\\ abl_mem N V m r k) /\\ "
			"(abl_atJump N V L Ls g j p r k \\/ (abp_cSys V p /\\ pNat p) /\\ (abl_atExit g j r \\/ abl_atCall V B Ls g j p r k))))"))
		(theorem F abj_relCg ((N V B L Ls class) (a b x y set) (bound p r k m g j set)) (s "x = a /\\ y = b -> (" (related "x" "y") " <-> " (related "a" "b") ")") '(:steps (by congr)))
		(theorem F abj_relE ((N V B L Ls class) (a b set) (bound p r k m g j set)) (s "pr a b e. abl_rel N V B L Ls -> " (related "a" "b"))
			`(Lsyl (!! eex x (!! eex y (mpbid (Lsyl (!! abj_relCg p r k m g j) anl) anr))) (!! xRelE x y xSetS xSetS)))
		(theorem F abj_relEnd ((N V B L Ls class) (a b set)) #"a = mz /\ b = mz -> pr a b e. abl_rel N V B L Ls"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (Lsyl (!! xRelI x y xSetS xSetS) (Lsyl (!! iex x) (Lsyl (!! iex y)
				(iand (iand anlr anr) (mpbird (Lsyl (!! abj_relCg p r k m g j) (iand anlr anr)) (orld ,(up 2))))))))))
		(theorem F abj_endAhead ((S T N V B L Ls class) (a b set)) #"a = mz /\ b = mz -> abp_simAhead S T (abl_rel N V B L Ls) a b"
			'(Lsyl abl_aheadHere (Lsyl abl_sureNow (Lsyl (bi2i ahhToAt) abj_relEnd))))

		# -- At the exit

		(theorem F abj_exitCg ((P L M G O W X Y Z U class))
			#"(X = M /\ Y = G) /\ (Z = O /\ U = W) -> ((yb_at Y Z (yb_bv u40) U -> pr (yb_state X Y (linux_amd64_exit Z)) (pr (linux_amd64_exitEvent U) mz) e. yb_step P L) <-> (yb_at G O (yb_bv u40) W -> pr (yb_state M G (linux_amd64_exit O)) (pr (linux_amd64_exitEvent W) mz) e. yb_step P L))"
			'(:steps (by congr)))
		(theorem F abj_exitEdge((P L class) (m g o w set)) #"yb_at g o (yb_bv u40) w -> pr (yb_state m g (linux_amd64_exit o)) (pr (linux_amd64_exitEvent w) mz) e. yb_step P L"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (!! opsUse z (La1i xSetS) (!! opsUse u (La1i xSetS)
				(Lmpd ,(up 4) (mpbid (Lsyl abj_exitCg (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (La1i (!! abp_ybExit x y z u)))))))))
		(theorem F abj_exitIs ((G J R class) (bound c w set))
			#"abl_atExit G J R <-> E. c E. w ((J = linux_amd64_exit c /\ yb_at G c (yb_bv u40) w) /\ (x_reg R x_rax = x_exitNr /\ x_reg R x_rdi = w))" 'biid)
		(theorem F abj_eventEq ((A B class)) #"A = B -> linux_amd64_exitEvent A = linux_amd64_exitEvent B" '(:steps (by congr)))
		(theorem F abj_edge3 ((A B E H C D S class)) #"(A = B /\ E = H) /\ C = D -> (pr A (pr E C) e. S <-> pr B (pr H D) e. S)" '(:steps (by congr)))
		(theorem F abj_exit ((V B L Ls class) (b e c p r k m g j set) (bound w y set))
			(s "((" base " /\\ (abl_mem (x_len V) V m r k /\\ (abp_cSys V p /\\ pNat p))) /\\ abl_atExit g j r) /\\ b = yb_state m g j -> " (outcome "(elf_state p r k)"))
			(let* ((known (pth 'anl 'anl 'anl 'anr))
					(call `(iand (Lsyl abj_sysI (iand (Lsyl anr ,known) (Lsyl anl (Lsyl abj_memE (Lsyl anl ,known))))) (iand ,(pth 'anr 'anr 'anl) (La1i abl_regSet))))
					(did `(Lmpd anr (Lsyl abl_exitStep (Lsyl ,call anl)))))
				`(Lmpd (Lsyl (bi1i (!! abj_exitIs o u)) ,(pth 'anl 'anr)) (!! opsElim o (!! opsElim u (exp
					(iand (Lsyl (!! abl_exitHas w) ,call) (exp (!! xPut y abp_mzSet (iand
						(mpbird (Lsyl abj_edge3 (iand (iand ,(tr (pth (up 3) 'anr) `(Lsyl abj_restCg ,(pth (up 2) 'anr 'anl 'anl)))
								,(tr `(Lsyl (Lsyl anl ,did) anl) `(Lsyl abj_eventEq ,(pth (up 2) 'anr 'anr 'anr)))) anr))
							(Lsyl abj_exitEdge ,(pth (up 2) 'anr 'anl 'anr)))
						(Lsyl abj_endAhead (iand (Lsyl (Lsyl anr ,did) anl) anr))))))))))))

		# -- In every case

		(theorem F abj_envIs ((S class) (bound m g k set)) #"abp_ybStateEnv S <-> A. m A. g A. k (S = yb_state m g k -> abp_ybEnv g)" 'biid)
		(theorem F abj_envCg ((G H class)) #"G = H -> (abp_ybEnv G <-> abp_ybEnv H)" '(:steps (by congr)))
		(theorem F abj_stateEq ((M G J X Y Z class)) #"(X = M /\ Y = G) /\ Z = J -> yb_state X Y Z = yb_state M G J" '(:steps (by congr)))
		(theorem F abj_envAt ((b m g j set)) #"abp_ybStateEnv b /\ b = yb_state m g j -> abp_ybEnv g"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (!! opsUse z (La1i xSetS) (mpbid (Lsyl abj_envCg ,(at 3 2))
				(Lmpd ,(tr (pth (up 3) 'anr) (sym `(Lsyl abj_stateEq (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))))
					(Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (bi1i (!! abj_envIs x y z)) ,(pth (up 3) 'anl)))))))))))
		(theorem F abj_eitherCg ((A Q V B L Ls class) (b e c set) (bound w y set))
			(s "A = Q -> ((" (outcome "A") " \\/ run_ub " step " b) <-> (" (outcome "Q") " \\/ run_ub " step " b))") '(:steps (by congr)))
		(theorem F pub abj_meets ((V B L Ls class) (a b e c set) (bound w y set))
			(s "((" base " /\\ (sx_isList sxt_BBlock B /\\ abl_placedOk V B L Ls)) /\\ abp_ybStateEnv b) /\\ pr a b e. " rel " -> a = mz \\/ (" (outcome "a") " \\/ run_ub " step " b)")
			(let* ((all (pth 'anl 'anl 'anl)) (base (fst all)) (at-a (pth 'anr 'anl 'anl 'anl)) (at-b (pth 'anr 'anl 'anl 'anr)) (mem (pth 'anr 'anl 'anr))
					(env `(Lsyl abj_envAt (iand ,(pth 'anl 'anl 'anr) ,at-b))) (more (λ (p) `(Lsyl ,p anl))) (more2 (λ (p) `(Lsyl ,p ,(up 2)))) (sys '(Lsyl (Lsyl anl anr) anl))
					(leap `(iand (iand ,(more env) (iand ,(more (snd all)) ,(more (pth base 'anl 'anl)))) (iand (iand ,(more mem) anr) ,(more at-b))))
					(jump `(casesd (exp (orrd anr)) (exp (orld (iand (Lsyl (!! abj_leapHas w) (Lsyl anr anl)) (exp
						(Lmpd (Lmpd anr (Lsyl (!! abj_leap y) (Lsyl ,leap ,(up 2)))) (eord (exp anr) (exp (sylc absurd ,(pth 'anl 'anl 'anr) anr)))))))))))
				`(Lmpd (Lsyl (!! abj_relE p r k m g j) anr) (eord (exp (orld (Lsyl anl anr))) (!! opsElim p (!! opsElim r (!! opsElim k (!! opsElim m (!! opsElim g (!! opsElim j (exp (orrd
					(mpbird (Lsyl (!! abj_eitherCg w y) ,at-a) (Lmpd (Lsyl anr anr) (eord
						(exp ,jump)
						(exp (Lmpd (Lsyl anr anr) (eord
							(exp (orld (Lsyl (!! abj_exit w y) (iand (iand (iand ,(more2 base) (iand ,(more2 mem) ,sys)) anr) ,(more2 at-b)))))
							(exp (Lsyl (!! abj_call w y) (iand (iand (iand ,(more2 base) (iand ,(more2 env) (iand ,(more2 mem) ,sys))) anr) ,(more2 at-b))))))))))))))))))))))
))
