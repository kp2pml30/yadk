# The end of runs of the output. `abp_simHalts` relates only the states where a body begins, to which the output is sure to come
(define-library (backend object proof halts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps)
		(only (backend object proof correct) size-is size-more size-less)
		(prefix (only (backend object proof correct) F) backend/object/proof/correct:)
		(prefix (only (backend amd64-baseline proof ahead) F) backend/amd64-baseline/proof/ahead:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/halts"))
		(import-unit F backend/object/proof/correct:F)
		(import-unit F backend/amd64-baseline/proof/ahead:F)
		(define str string-append)
		(define (sets p) `(Lsyl (bi1i mSetEq) ,p))

		# -- A state is as sure as the one to which it goes without a choice

		(theorem F obl_sureDet ((S X class) (v w set)) #"iterEdge v w (obl_det S) /\ abp_simSure S X w -> abp_simSure S X v"
			(let ((only '(Lsyl obl_detOnly (iand (Lsyl anl anl) anr))))
				(named `(!! abl_sureStep p e d
					(!! xPut p (xSetP (xSetN pZeroNat) xSetS) (Lmpd (Lsyl anl (Lsyl (bi1i (!! obl_detAt t)) (Lsyl anl anl))) (Lsyl xElL (Lsyl xEq2 (opsSym anr)))))
					(iand ,(fst only) (mpbird (Lsyl ahhSureC ,(sets (snd only))) (Lsyl anr anl)))))))
		(def F local obl_back ((S X class) (c set) (dummy v set)) class #"{v | abp_simSure S X v -> abp_simSure S X c}")
		(theorem F obl_backAt ((S X class) (b c set)) #"b ec. obl_back S X c <-> (abp_simSure S X b -> abp_simSure S X c)" '(!! mBeta x (imeq1d ahhSureC)))
		(theorem F obl_backStep ((G wff) (S X class) (c v w set))
			#"(G /\ v ec. obl_back S X c) /\ iterEdge v w (obl_det S) -> w ec. obl_back S X c"
			`(Lsyl (bi2i obl_backAt) (exp (Lmpd (Lsyl obl_sureDet (iand (Lsyl anr anl) anr)) (Lsyl (bi1i obl_backAt) ,(pth 'anl 'anl 'anr))))))
		(theorem F obl_runsSure ((S X class) (a c set)) #"obl_runs S c a /\ abp_simSure S X a -> abp_simSure S X c"
			(named '(Lmpd anr (!! opsUse n anl (Lsyl (bi1i obl_backAt) (Lsyl (!! xReach v w obl_backStep)
				(iand (iand (La1i tru) (La1i (ax_mp Lid (bi2i obl_backAt)))) anr)))))))
		(theorem F obl_expandSure ((S R class) (b c set)) #"pr c b e. obl_expand S R -> abp_simSure S (abp_simTo R b) c"
			'(Lsyl (!! eex a (Lsyl obl_runsSure (iand anl (Lsyl abl_sureNow (Lsyl (bi2i ahhToAt) anr))))) (bi1i (!! obl_expandAt a))))

		# -- The start block, where the output does steps and the program none

		(define given "(((obl_matched X /\\ P = sxd_cons U (sxd_prog (ol_blocks X))) /\\ yb_layout P D) /\\ (U = pr mz (obl_launch C) /\\ obl_hasFirst (yod_prog X)))")
		(define target "(yb_step P D)")
		(define source "(yo_step (yod_prog X))")
		(define bodies "(obl_rel (obl_words X D))")
		(define (sure a) (str "abp_simSure " target " (abp_simTo " bodies " b) " a))
		(define (ahead a b) (str "abp_simAhead " target " " source " " bodies " " a " " b))
		(define arena-set
			(let* ((Z (num 0)) (N1 (num 1)) (N2 (num 2))
					(cons-set (λ (x t) `(ax_mp ,t (ax_mp ,x sxd_consSet))))
					(jump-set (λ (y) (pS (num 8) `(obl_msSetC ,Z) `(ax_mp ,(cons-set N1 (cons-set y Z)) sxd_from1Set)))))
				(pS (num 5) N2 (pS N1 Z N1 Z) (pS (num 5) Z (pS N1 (num 3) N2 N1) (pS (num 7) Z (pS (num 5) N1 (pS Z Z (num 64) Z) (jump-set N1)) (jump-set N2))))))
		(theorem F obl_canGo ((S class) (a set) (bound p set)) #"~ a = mz /\ ~ run_ub S a -> E. p pr a p e. S"
			(named '(casesda anr (sylc absurd (Lsyl anr anl) (iand (Lsyl anl anl) anr)))))
		(theorem F obl_waitsNe ((C J class) (a set)) #"obl_waits C a J -> ~ a = mz"
			(named `(!! eex m (!! eex t (mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (xPairNe ,V)))))))
		(theorem F obl_waitsSure ((C X P U D class) (a b set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str given " /\\ (obl_waits C a obl_arena /\\ obl_begins (yod_prog X) b) -> " (sure "a"))
			(let ((waits '(Lsyl anl anr)))
				(named `(!! abl_sureStep p e d
					(Lsyl (!! obl_canGo p) (iand (Lsyl obl_waitsNe ,waits) (Lsyl (obl_waitsGo hC ,arena-set) ,waits)))
					(Lsyl (iand anl (Lsyl obl_expandSure anr))
						,(mps '(obl_launched hC hG hL) `(iand ,(pth 'anl 'anl 'anl) (Lsyl (bi2i obl_beginsAt) ,(pth 'anl 'anr 'anr))) (pth 'anl 'anr 'anl) 'anr))))))
		(theorem F obl_alsoSure ((C X P U D class) (a b set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str given " /\\ pr a b e. obl_also C (obl_words X D) (yod_prog X) -> " (sure "a"))
			(named '(Lmpd (Lsyl (!! obl_alsoE a1 b1) anr) (eord (exp (Lsyl abl_sureNow (Lsyl (bi2i ahhToAt) anr))) (exp (Lsyl (obl_waitsSure hC hG hL) (iand (Lsyl anl anl) anr)))))))
		(theorem F obl_beginsAhead ((C X P U D class) (bound a b set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			(str given " -> a ec. yb_start P -> E. b (b ec. yo_start (yod_prog X) /\\ " (ahead "a" "b") ")")
			(named `(exp (Lmpd (Lmpd anr (Lsyl (!! obl_beginsHere a b k k2 c hC hL) anl)) (!! eximd b (exp (iand (Lsyl anl anr) (Lsyl abl_aheadHere
				(!! abl_sureVia c1 (Lsyl obl_expandSure (Lsyl anr anr)) (Lsyl (obl_alsoSure hC hG hL) (iand ,(pth 'anl 'anl 'anl) (Lsyl (bi1i ahhToAt) anr))))))))))))

		# -- The bodies

		(theorem F obl_stuckAhead ((C X P U D class) (bound a b set) (hC #"pNat C")) (str given " -> pr a b e. " bodies " -> run_ub " target " a -> run_ub " source " b")
			(named '(exp (Lmpd (Lsyl (!! obl_alsoI a1 b1) (orld anr)) (Lsyl (!! obl_stuckHere a b hC) anl)))))
		(theorem F obl_stepAhead ((C X P U D class) (bound a b e c d set))
			(str given " -> pr a b e. " bodies " -> pr a (pr e c) e. " target " -> E. d (pr b (pr e d) e. " source " /\\ " (ahead "c" "d") ") \\/ run_ub " source " b")
			(let ((compiled `(iand (iand ,(pth (up 2) 'anl 'anl) (iand ,(pth (up 2) 'anl 'anr) ,same)) ,same)))
				(named `(exp (exp (Lmpd ,(mps '(!! obl_relMeets a b e1 s m t h n g v p q r) compiled (at 2 1)) (eord
					(exp (sylc absurd (Lsyl obl_stepNe ,(at 3 2)) (Lsyl anl anr)))
					(exp (Lmpd anr (eord (exp (orrd anr))
						(exp (orld (Lmpd ,(mps '(!! obl_metAt e c d) 'anr (at 4 2)) (La1i (!! eximi d (iand anl (Lsyl abl_aheadHere (Lsyl obl_expandSure anr))))))))))))))))))
		(theorem F obl_haltsAt ((C X P U D H class) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000") (nil #"mz e. H"))
			(str given " /\\ yl_halts (yo_start (yod_prog X)) " source " H -> yl_halts (yb_start P) " target " H")
			(named '(!! abp_simHalts a b c d e nil (Lsyl (!! obl_beginsAhead a b hC hG hL) anl) (Lsyl (!! obl_stuckAhead a b hC) anl) (Lsyl (!! obl_stepAhead a b e c d) anl) anr)))

		# -- For what the lowering gives

		(theorem F pub obl_haltsIn ((A P B H class) (bound l set) (hA #"sx_isNat A") (hG #"paLT u1000 (natv A)") (hL #"paLT (natv A) u1000000000000") (nil #"mz e. H"))
			#"(sx_isList sxt_OBlock P /\ ol_program_in A P = sx_Some B) /\ yl_halts (yo_start (yod_prog P)) (yo_step (yod_prog P)) H -> A. l (yb_layout (sxd_prog B) l -> yl_halts (yb_start (sxd_prog B)) (yb_step (sxd_prog B) l) H)"
			(let* ((lowered (up 2)) (typed (fst lowered)) (is `(Lsyl obl_programIs ,lowered)) (starts `(iand ,typed ,(fst (fst is)))))
				(named `(!! iald l (exp (Lsyl (obl_haltsAt (ax_mp hA natvNat) hG hL nil) (iand
					(iand
						(iand (iand (Lsyl obl_blocksMatched (iand ,typed ,(snd (fst is))))
								(mEqTrd (opsSym (Lsyl congr_sxd_prog ,(snd is))) (Lsyl (sylc sxd_progCons (La1i (ax_mp hA ol_startTy)) ol_blocksTy) ,typed)))
							anr)
						(iand (La1i (obl_startDecoded hA)) (Lsyl (!! obl_firstBlock k) ,starts)))
					(Lsyl anr anl))))))))
		(theorem F pub obl_halts ((P B H class) (bound l set) (nil #"mz e. H"))
			#"(sx_isList sxt_OBlock P /\ ol_program P = sx_Some B) /\ yl_halts (yo_start (yod_prog P)) (yo_step (yod_prog P)) H -> A. l (yb_layout (sxd_prog B) l -> yl_halts (yb_start (sxd_prog B)) (yb_step (sxd_prog B) l) H)"
			`(!! obl_haltsIn l ,size-is ,size-more ,size-less nil))
))
