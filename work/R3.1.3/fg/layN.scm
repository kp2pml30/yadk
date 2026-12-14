# Transpiled once from R3.1.3/fg/layN.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg layN)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-chain ws-cw)
		(only (R3.1.1 stage R2.2-zf.1b validation validation) ws-proj)
		(only (R3.1.3 stage R2.3.2b yair irData) ir_numNe))
	(export F fgl-n-exps fgl-n-p fgl-n-ne fgl-n-at)
	(begin
		(define F (unit "R3.1.3/fg/layN"))
		(import-unit F R3.1.3/fg/defs:F)
		(define (fgl-n-exps m p) (if (= m 1) p (list 'exp (fgl-n-exps (- m 1) p))))
		(define (fgl-n-p k n) (ws-proj k n))
		(define (fgl-n-ne g ks)
			(foldl (cdr ks) (list 'fek_ne1 (ir_numNe g (car ks)))
				(lambda (acc k) (list 'eori acc (list 'fek_ne1 (ir_numNe g k))))))
		# Order on naturals
		(theorem F fgl_nLeTr
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (h1 #"G -> ws_le A B")
				(h2 #"G -> ws_le B C"))
			#"G -> ws_le A C"
			'(Lmpd (sylc ordSuccBound nb h2) @ eord (exp @ mpbid (Lsyl ordLtCongR anr) (anwl h1))
				(exp @ Lmpd anr @ sylc ordTrans (anwl na) (anwl h1))))
		(theorem F fgl_nLtLe
			((G wff) (A B C class) (na #"G -> pNat A") (nc #"G -> pNat C") (h1 #"G -> paLT A B")
				(h2 #"G -> ws_le B C"))
			#"G -> paLT A C"
			'(mpbid (sylc ordSucc na nc) @ Lmpd (sylc ordSuccBound na h1) @ eord
				(exp @ mpbird (Lsyl word_ltCongL anr) (anwl h2))
				(exp @ Lmpd (anwl h2) @ sylc ordTrans (Lsyl pSuccNat (anwl na)) anr)))
		# As `fgl_nLtLe` from `pNat (ms A)` only
		(theorem F fgl_nLtLeS
			((G wff) (A B C class) (na #"G -> pNat (ms A)") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(h1 #"G -> paLT A B") (h2 #"G -> ws_le B C"))
			#"G -> paLT A C"
			(fresh
				'(!! opsUse d h1 @ !! opsUse k (anwl h2) @ word_ltI
					(sylc pAddNat (Lsyl indNatCv (Lsyl anrl anl)) (Lsyl indNatCv anrl)) @ mEqTrd
					(opsSym (Daddass (anwll na) (Lsyl indNatCv (Lsyl anrl anl)) (Lsyl indNatCv anrl))) @
					mEqTrd (Lsyl Taddeq1 (Lsyl anrr anl)) @ mpbid
					(sylc pPeano2 (sylc pAddNat (anwll nb) (Lsyl indNatCv anrl)) (anwll nc)) @ mEqTrd
					(opsSym (DaddS1 (anwll nb) (Lsyl indNatCv anrl))) anrr)))
		(theorem F fgl_nLeSucc ((G wff) (A B class) (na #"G -> pNat A") (h #"G -> ws_le A B"))
			#"G -> pNat (ms B)"
			(fresh
				'(!! opsUse d h @ mpbid (Lsyl bNatCong anrr)
					(sylc pAddNat (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl)))))
		(theorem F fgl_nLeAdd ((G wff) (A K class) (na #"G -> pNat A") (nk #"G -> pNat K"))
			#"G -> ws_le A (pAdd A K)"
			'(word_ltI nk (DaddS1 na nk)))
		(theorem F fgl_nLtAdd
			((G wff) (A X Y class) (na #"G -> pNat A") (nx #"G -> pNat X") (lt #"G -> paLT X Y"))
			#"G -> paLT (pAdd A X) (pAdd A Y)"
			(fresh
				'(!! opsUse d lt @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(DaddSass (sylc pAddNat (anwl na) (anwl nx)) (Lsyl indNatCv anrl)) @ mEqTrd
					(Daddass (anwl na) (anwl nx) (Lsyl pSuccNat (Lsyl indNatCv anrl))) @ Taddeq2d @ mEqTrd
					(opsSym (DaddSass (anwl nx) (Lsyl indNatCv anrl))) anrr)))
		# `i + 1 + j = N` puts `j` below `N`
		(theorem F fgl_nLtOfSum
			((G wff) (I J N class) (ni #"G -> pNat I") (nj #"G -> pNat J") (e #"G -> pAdd (ms I) J = N"))
			#"G -> paLT J N"
			'(word_ltI ni @ mEqTrd (DaddS1 nj ni) @ mEqTrd (Tsuceqd (Daddcom nj ni)) @ mEqTrd
				(opsSym (DaddS1 ni nj)) e))
		# Handles
		(theorem F fgl_nCtlCong ((A B class)) #"A = B -> (fg_ctl A <-> fg_ctl B)"
			(mm1-proof (tac-bind (ws-cw '(fg_ctl A) 'A) (lambda (%v1) (fresh %v1)))))
		(theorem F fgl_nCtlNe ((H class)) #"fg_ctl H -> ~ H = fe_hOS"
			(list 'Lsyl '(con3 ir_eqcom) (fgl-n-ne 0 '(1 2 3 4 5 6 7))))
		(theorem F fgl_nWvBT ((P H X class)) #"fe_wv P H X -> ~ H = fe_hBT"
			(list 'Lsyl '(con3 ir_eqcom)
				(list 'eori (list 'Lsyl (fgl-n-ne 8 '(0 1 2 3 4 5)) 'anl)
					(list 'Lsyl (fgl-n-ne 8 '(6 7)) 'anl))))
		# Cells read through an agreement
		(theorem F fgl_nClAgrS ((w e set) (I X Lo Hi Clo Chi class))
			#"fg_agr w e Lo Hi Clo Chi -> ws_le Lo I -> paLT I Hi -> fe_cl w fe_hOS I X -> fe_cl e fe_hOS I X"
			(fresh
				'(exp @ exp @ !! opsElim h @ !! opsElim i @ !! opsElim x @ exp @ Lsyl (!! iex h) @ Lsyl
					(!! iex i) @ Lsyl (!! iex x) @ iand (Lsyl anl anr) @ mpbid
					(Lmpd
						(orld @ iand
							(iand (Lsyl an3l anr)
								(mpbird (sylc ws_leCong (La1i mEqId) (Lsyl anllr anr)) (Lsyl anlr anl)))
							(mpbird (Lsyl word_ltCongL (Lsyl anllr anr)) (Lsyl anr anl)))
						(Lsyl (!! eal x) @ Lsyl (!! eal i) @ Lsyl (!! eal h) @ Lsyl anll anl)) (Lsyl anr anr))))
		(theorem F fgl_nClAgrC ((w e set) (H I X Lo Hi Clo Chi class))
			#"fg_agr w e Lo Hi Clo Chi -> fg_ctl H -> ws_le Clo I -> paLT I Chi -> fe_cl w H I X -> fe_cl e H I X"
			(fresh
				'(exp @ exp @ exp @ !! opsElim h @ !! opsElim i @ !! opsElim x @ exp @ Lsyl (!! iex h) @ Lsyl
					(!! iex i) @ Lsyl (!! iex x) @ iand (Lsyl anl anr) @ mpbid
					(Lmpd
						(orrd @ iand
							(iand (mpbird (Lsyl fgl_nCtlCong (Lsyl an3l anr)) (Lsyl anllr anl))
								(mpbird (sylc ws_leCong (La1i mEqId) (Lsyl anllr anr)) (Lsyl anlr anl)))
							(mpbird (Lsyl word_ltCongL (Lsyl anllr anr)) (Lsyl anr anl)))
						(Lsyl (!! eal x) @ Lsyl (!! eal i) @ Lsyl (!! eal h) @ Lsyl an3l anl)) (Lsyl anr anr))))
		(define (fgl-n-at k n d) (if (= d 0) (fgl-n-p k n) (list 'Lsyl (fgl-n-at k n (- d 1)) 'anl)))
		# Agreement of worlds on stack cells `[Lo, Hi)` and control cells `[Clo, Chi)`
		(theorem F fg_agrRefl ((w set) (Lo Hi Clo Chi class)) #"fg_agr w w Lo Hi Clo Chi"
			(fresh '(!! ax_gen h @ !! ax_gen i @ !! ax_gen x @ La1i Lbiid)))
		(theorem F fgl_nBiTr ((a b c d wff)) #"(a -> (b <-> c)) -> (a -> (c <-> d)) -> a -> (b <-> d)"
			'(exp @ exp @ bitrd (Lmpd anr anll) (Lmpd anr anlr)))
		(theorem F fg_agrTrans ((w e f set) (Lo Hi Clo Chi class))
			#"fg_agr w e Lo Hi Clo Chi -> fg_agr e f Lo Hi Clo Chi -> fg_agr w f Lo Hi Clo Chi"
			(fresh '(!! al2imi h @ !! al2imi i @ !! al2imi x fgl_nBiTr)))
		# A window inside a wider one
		(theorem F fgl_nWinSub ((i set) (Lo Hi Lo2 Hi2 class) (P wff))
			#"pNat Lo -> pNat Hi -> pNat Lo2 -> pNat Hi2 -> ws_le Lo Lo2 -> ws_le Hi2 Hi -> (P /\ ws_le Lo2 i) /\ paLT i Hi2 -> (P /\ ws_le Lo i) /\ paLT i Hi"
			(let* ((p (lambda (k) (fgl-n-p k 7))))
				(fgl-n-exps 7
					(list 'iand
						(list 'iand (list 'Lsyl 'anll (p 7))
							(list 'fgl_nLeTr (p 1) (p 3) (p 5) (list 'Lsyl 'anlr (p 7))))
						(list 'fgl_nLtLeS (list 'fgl_nLeSucc (p 3) (list 'Lsyl 'anlr (p 7))) (p 4) (p 2)
							(list 'Lsyl 'anr (p 7)) (p 6))))))
		(theorem F fg_agrSub ((w e set) (Lo Hi Clo Chi Lo2 Hi2 Clo2 Chi2 class))
			#"fg_agr w e Lo Hi Clo Chi -> pNat Lo -> pNat Hi -> pNat Clo -> pNat Chi -> pNat Lo2 -> pNat Hi2 -> pNat Clo2 -> pNat Chi2 -> ws_le Lo Lo2 -> ws_le Hi2 Hi -> ws_le Clo Clo2 -> ws_le Chi2 Chi -> fg_agr w e Lo2 Hi2 Clo2 Chi2"
			(mm1-proof
				(let*
					((q (lambda (k) (fgl-n-at k 13 2)))
						(c
							(lambda (a b c d e f)
								(list 'exp (list 'Lsyl 'orl (ws-chain 'fgl_nWinSub (list (q a) (q b) (q c) (q d) (q e) (q f) 'anr)))))))
					(fresh
						(fgl-n-exps 13
							(list 'Lmpd (fgl-n-p 1 13)
								(list '!! 'alimd 'h (list '!! 'alimd 'i (list '!! 'alimd 'x (list 'imim1d (list 'exp (list 'Lmpd 'anr (list 'eord (c 2 3 6 7 10 11) (list 'exp (list 'Lsyl 'orr (ws-chain 'fgl_nWinSub (list (q 4) (q 5) (q 8) (q 9) (q 12) (q 13) 'anr)))))))))))))))))
		# A write outside the windows
		(theorem F fgl_nHit ((i set) (I Lo Hi class))
			#"pNat I -> (paLT I Lo \/ ws_le Hi I) -> i = I -> ws_le Lo i -> paLT i Hi -> paLT I I"
			(let* ((p (lambda (k) (fgl-n-p k 5))))
				(let*
					((le (list 'mpbid (list 'sylc 'ws_leCong '(La1i mEqId) (p 3)) (p 4)))
						(lt (list 'mpbid (list 'Lsyl 'word_ltCongL (p 3)) (p 5))) (n (list 'anwl (p 1))))
					(fgl-n-exps 5
						(list 'Lmpd (p 2)
							(list 'eord (list 'exp (list 'fgl_nLtLe n n 'anr (list 'anwl le)))
								(list 'exp (list 'fgl_nLtLe n n (list 'anwl lt) 'anr))))))))
		(theorem F fgl_nUpCell ((w e h i x set) (H I X class))
			#"fe_up w H I X e -> ~ (h = H /\ i = I) -> (table_cell w h i x <-> table_cell e h i x)"
			(fresh
				'(!! eex h2 @ !! eex i2 @ !! eex x2 @ exp @ bicomd @ sylc fek_cellOff (Lsyl anr anl) @ mtd anr
					@ exp @ iand (mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl an3l anll))
					(mEqTrd (Lsyl (bi2i mSetEq) anrr) (Lsyl anllr anll)))))
		(theorem F fg_agrUp ((w e set) (H I X Lo Hi Clo Chi class))
			#"fe_up w H I X e -> pNat I -> pNat Lo -> pNat Hi -> pNat Clo -> pNat Chi -> (H = fe_hOS -> paLT I Lo \/ ws_le Hi I) -> (fg_ctl H -> paLT I Clo \/ ws_le Chi I) -> fg_agr w e Lo Hi Clo Chi"
			(mm1-proof
				(let* ((g (lambda (k) (fgl-n-at k 8 3))) (hH '(Lsyl anl (Lsyl anr anl))))
					(let*
						((c
								(lambda (k hd) (list 'exp (ws-chain 'fgl_nHit (list (g 2) (list 'Lmpd hd (g k)) '(Lsyl anr (Lsyl anr anl)) '(Lsyl anlr anr) '(Lsyl anr anr)))))))
						(fresh
							(fgl-n-exps 8
								(list '!! 'iald 'h (list '!! 'iald 'i (list '!! 'iald 'x (list 'exp (list 'sylc 'fgl_nUpCell (fgl-n-at 1 8 1) (list 'mtand (list 'Lsyl 'ordIrrefl (fgl-n-at 2 8 1)) (list 'Lmpd '(Lsyl anr anl) (list 'eord (c 7 (list 'sylc 'ir_eqtr3 hH '(Lsyl anll anr))) (c 8 (list 'mpbid (list 'Lsyl 'fgl_nCtlCong hH) '(Lsyl anll anr)))))))))))))))))
		# Stack cells of a window outside the range `[P, P + N)`
		(theorem F fgl_nWinOut ((i set) (P N Lo Hi class))
			#"pNat P -> pNat Lo -> (ws_le Hi P \/ ws_le (pAdd P N) Lo) -> ws_le Lo i -> paLT i Hi -> ~ seq_win P N i"
			(mm1-proof
				(let*
					((a (lambda (k) (fgl-n-at k 5 1))) (nj '(Lsyl indNatCv (Lsyl anll anr)))
						(eq '(Lsyl anr anr)) (ltj '(Lsyl anlr anr)))
					(let* ((ni (list 'mpbid (list 'Lsyl 'bNatCong eq) (list 'sylc 'pAddNat (a 1) nj))))
						(let* ((n2 (list 'anwl ni)) (w (lambda (x) (list 'anwl x))))
							(fresh
								(fgl-n-exps 5 (list '!! 'nexd 'j (list 'inotda (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl ni) (list 'Lmpd (a 3) (list 'eord (list 'exp (list 'fgl_nLtLe n2 n2 (list 'fgl_nLtLe n2 (w (a 1)) (w (a 5)) 'anr) (list 'mpbid (list 'sylc 'ws_leCong '(La1i mEqId) (w eq)) (list 'fgl_nLeAdd (w (a 1)) (w nj))))) (list 'exp (list 'fgl_nLtLe n2 n2 (list 'fgl_nLtLe n2 (w (a 2)) (list 'mpbid (list 'Lsyl 'word_ltCongL (w eq)) (list 'fgl_nLtAdd (w (a 1)) (w nj) (w ltj))) 'anr) (w (a 4))))))))))))))))
		(theorem F fg_agrSame ((w e set) (P N Lo Hi Clo Chi class))
			#"fg_same w e P N -> pNat P -> pNat N -> pNat Lo -> pNat Hi -> (ws_le Hi P \/ ws_le (pAdd P N) Lo) -> fg_agr w e Lo Hi Clo Chi"
			(fresh
				(fgl-n-exps 6
					(list '!! 'iald 'h
						(list '!! 'iald 'i
							(list '!! 'iald 'x
								(list 'exp (list 'Lmpd (list 'Lmpd 'anr (list 'eord (list 'exp (list 'Lsyl '(con3 anr) (ws-chain 'fgl_nWinOut (list (fgl-n-at 2 6 2) (fgl-n-at 4 6 2) (fgl-n-at 6 6 2) '(Lsyl anlr anr) '(Lsyl anr anr))))) '(exp (Lsyl (con3 anl) (Lsyl fgl_nCtlNe (Lsyl anll anr)))))) (list 'Lsyl '(!! eal x) (list 'Lsyl '(!! eal i) (list 'Lsyl '(!! eal h) (list 'Lsyl 'anl (fgl-n-at 1 6 1)))))))))))))
		# Transfer of operand segments and locals over a natural base
		(theorem F fgl_nSegAgr ((w e set) (A K Bs class))
			#"fg_seg w A K Bs -> pNat Bs -> fg_agr w e Bs (pAdd Bs (ws_len K)) mz mz -> fg_seg e A K Bs"
			(fresh
				'(exp @ exp @ iand (Lsyl anl anll) @ !! iald i @ !! iald j @ exp @ exp @ exp @ Lmpd
					(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl (!! eal j) @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl
						anll an3l) @ Lmpd
					(fgl_nLtAdd (Lsyl anlr an3l) (Lsyl indNatCv anlr)
						(fgl_nLtOfSum (Lsyl indNatCv anllr) (Lsyl indNatCv anlr) anr)) @ Lmpd
					(fgl_nLeAdd (Lsyl anlr an3l) (Lsyl indNatCv anlr)) @ Lsyl fgl_nClAgrS (Lsyl anr an3l))))
		(theorem F fgl_nLocsAgr ((w e set) (L V Fp class))
			#"fg_locs w L V Fp -> pNat Fp -> fg_agr w e Fp (pAdd Fp (ws_len V)) mz mz -> fg_locs e L V Fp"
			(fresh
				'(exp @ exp @ iand (Lsyl anl anll) @ !! iald i @ exp @ Lmpd
					(Lmpd anr @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anll anl) @ Lmpd
					(fgl_nLtAdd (Lsyl anlr anl) (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr)) @ Lmpd
					(fgl_nLeAdd (Lsyl anlr anl) (Lsyl indNatCv (Lsyl anl anr))) @ Lsyl fgl_nClAgrS
					(Lsyl anr anl))))
		# The instance world survives typed writes
		(theorem F fg_worldUp ((M B class) (w e set) (H I X class))
			#"fe_world word_V (fe_prog M) B w -> fe_up w H I X e -> ws_w64 I -> fe_wv (fe_prog M) H X -> fe_world word_V (fe_prog M) B e"
			'(exp @ exp @ exp @ iand (Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl fe_upFull (Lsyl anl an3l))
				(Lmpd (Lsyl fgl_nWvBT anr) @ Lmpd anllr @ Lsyl fe_upBudget (Lsyl anr an3l))))
		# The heap relation survives table writes and any change that keeps the memory bank
		(theorem F fg_hrMs ((M Mem class) (w e set)) #"fem_msame w e -> fg_hr M Mem w -> fg_hr M Mem e"
			(fresh
				'(exp @ iand (mpbird (Lsyl fem_msHeap anl) (Lsyl anl anr)) @ !! iald i @ exp @ mpbird
					(Lsyl fem_msHb anll) @ Lmpd anr @ Lsyl (!! eal i) @ Lsyl anr anlr)))
		(theorem F fg_hrUp ((M Mem class) (w e set) (H I X class))
			#"fe_up w H I X e -> fg_hr M Mem w -> fg_hr M Mem e"
			'(Lsyl fg_hrMs fem_upMs))
		# Numbers
		(theorem F fgl_nLeLt
			((G wff) (X B C class) (nx #"G -> pNat X") (nb #"G -> pNat B") (h1 #"G -> ws_le X B")
				(h2 #"G -> paLT B C"))
			#"G -> paLT X C"
			'(Lmpd (sylc ordSuccBound nx h1) @ eord
				(exp @ mpbird (Lsyl word_ltCongL (mpbid (sylc pPeano2 (anwl nx) (anwl nb)) anr)) (anwl h2))
				(exp @ Lmpd (anwl h2) @ sylc ordTrans (anwl nx) (mpbid (sylc ordSucc (anwl nx) (anwl nb)) anr))))
		(theorem F fgl_nLeMulS ((G wff) (B D class) (nb #"G -> pNat B") (nd #"G -> pNat D"))
			#"G -> ws_le B (pMul (ms D) B)"
			'(mpbid
				(sylc ws_leCong (La1i mEqId)
					(mEqTrd (Daddcom nb (sylc pMulNat nd nb)) (opsSym (DmulS1 nd nb))))
				(fgl_nLeAdd nb (sylc pMulNat nd nb))))
		(theorem F fgl_nLeMul
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(h #"G -> ws_le A B"))
			#"G -> ws_le (pMul C A) (pMul C B)"
			(fresh
				'(!! opsUse d h @ word_ltI (sylc pMulNat (anwl nc) (Lsyl indNatCv anrl)) @ mEqTrd
					(DaddS1 (sylc pMulNat (anwl nc) (anwl na)) (sylc pMulNat (anwl nc) (Lsyl indNatCv anrl)))
					@ Tsuceqd @ mEqTrd (opsSym (Dmuladd (anwl nc) (anwl na) (Lsyl indNatCv anrl))) @ Lsyl
					Tmuleq2 @ mpbid (sylc pPeano2 (sylc pAddNat (anwl na) (Lsyl indNatCv anrl)) (anwl nb)) @
					mEqTrd (opsSym (DaddS1 (anwl na) (Lsyl indNatCv anrl))) anrr)))
		(theorem F fgl_nRoomMul ((M B D class)) #"fg_room M B D -> paLT (pMul (ms D) B) word_mod64"
			(fresh '(Lsyl anr anl)))
		(theorem F fgl_nRoomB ((M B D class)) #"fg_room M B D -> pNat B"
			(fresh '(Lsyl anll anl)))
		(theorem F fgl_nRoomD ((M B D class)) #"fg_room M B D -> pNat D"
			(fresh '(Lsyl anlr anl)))
		(theorem F fg_roomW64 ((M B D X class)) #"fg_room M B D -> pNat X -> ws_le X B -> ws_w64 X"
			'(exp @ exp @ iand anlr @ fgl_nLeLt anlr (Lsyl fgl_nRoomB anll) anr @ fgl_nLeLt
				(Lsyl fgl_nRoomB anll)
				(sylc pMulNat (Lsyl pSuccNat (Lsyl fgl_nRoomD anll)) (Lsyl fgl_nRoomB anll))
				(fgl_nLeMulS (Lsyl fgl_nRoomB anll) (Lsyl fgl_nRoomD anll)) (Lsyl fgl_nRoomMul anll)))
		(theorem F fg_roomB64 ((M B D class)) #"fg_room M B D -> ws_w64 B"
			'(Lmpd (Lsyl ordLtSuccSelf fgl_nRoomB) (sylc fg_roomW64 Lid fgl_nRoomB)))
		(theorem F fg_roomCp ((M B D X U class))
			#"fg_room M B D -> pNat X -> pNat U -> ws_le X (pMul (ms D) U) -> ws_le U B -> ws_w64 X"
			(let* ((r (lambda (p) (list 'Lsyl p (fgl-n-p 1 5)))))
				(let* ((nsd (list 'Lsyl 'pSuccNat (r 'fgl_nRoomD))))
					(fgl-n-exps 5
						(list 'iand (fgl-n-p 2 5)
							(list 'fgl_nLeLt (fgl-n-p 2 5) (list 'sylc 'pMulNat nsd (fgl-n-p 3 5))
								(fgl-n-p 4 5)
								(list 'fgl_nLeLt (list 'sylc 'pMulNat nsd (fgl-n-p 3 5)) (list 'sylc 'pMulNat nsd (r 'fgl_nRoomB)) (list 'fgl_nLeMul (fgl-n-p 3 5) (r 'fgl_nRoomB) nsd (fgl-n-p 5 5)) (r 'fgl_nRoomMul))))))))
		(theorem F fgl_nIsSeqLen ((A class)) #"fg_isSeq A -> seq_of A (ws_len A) seq_univ"
			(fresh '(eex @ mpbird (Lsyl seq_lenCong ws_lenOf) Lid)))
		(theorem F fgl_nLenApp ((A B class))
			#"fg_isSeq A -> fg_isSeq B -> ws_len (ws_app A B) = pAdd (ws_len A) (ws_len B)"
			'(exp @ Lsyl ws_lenOf @ sylc ws_appSeq (Lsyl fgl_nIsSeqLen anl) (Lsyl fgl_nIsSeqLen anr)))
		(theorem F fgl_nTwoNat () #"pNat (ms (ms mz))"
			'(pSuccNat (pSuccNat pZeroNat)))
		(theorem F fg_tbCost ((Fn Fp class))
			#"pNat Fp -> fg_isSeq (ws_params Fn) -> fg_isSeq (ws_locals Fn) -> pNat (ws_peak Fn) -> pAdd (fg_tb Fn Fp) c2 = pAdd Fp (ws_cost Fn)"
			(let* ((p (lambda (k) (fgl-n-p k 4))))
				(let*
					((ns
							(list 'sylc 'pAddNat (list 'Lsyl 'seq_nat (list 'Lsyl 'fgl_nIsSeqLen (p 2)))
								(list 'Lsyl 'seq_nat (list 'Lsyl 'fgl_nIsSeqLen (p 3))))))
					(fgl-n-exps 4
						(list 'mEqTrd
							(list 'Taddeqd
								(list 'Lsyl 'Taddeq1 (list 'Taddeq2d (list 'sylc 'fgl_nLenApp (p 2) (p 3))))
								'(La1i fe_c2Ms))
							(list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Daddass (p 1) ns (p 4)))
								(list 'Daddass (p 1) (list 'sylc 'pAddNat ns (p 4)) '(La1i fgl_nTwoNat))))))))
		# A fold is defined only on naturals
		# Pairs whose first component is a natural
		(def F local fgl_nFinOp ((dummy a b q set)) class #"{q | E. a E. b (zOp a b q /\ finiteNat a)}")
		(theorem F fgl_nFinOpAt ((t set) (bound a b set))
			#"t ec. fgl_nFinOp <-> E. a E. b (zOp a b t /\ finiteNat a)"
			(fresh '(!! mBeta q @ !! exeqd a @ !! exeqd b @ aneq1d opCongP)))
		(theorem F fgl_nFinOpFin ((n v t set)) #"zOp n v t -> t ec. fgl_nFinOp -> finiteNat n"
			(fresh
				'(syl5 (bi1i fgl_nFinOpAt) @ Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ mpbird
					(Lsyl bFin (Lsyl anl (sylc opInject anl (Lsyl anl anr)))) (Lsyl anr anr))))
		(theorem F fgl_nFinOpIn ((n v t set)) #"zOp n v t -> finiteNat n -> t ec. fgl_nFinOp"
			(fresh
				'(exp @ Lsyl (bi2i fgl_nFinOpAt) @ ! put a n _ _ @ exp @ ! put b v _ _ @ exp @ iand
					(mpbird (bitrd (Lsyl opCongA (Lsyl anl anr)) (Lsyl opCongB anl)) (Lsyl anl (Lsyl anr anr)))
					(mpbird (Lsyl bFin (Lsyl anl anr)) (Lsyl anr (Lsyl anr anr))))))
		(theorem F fgl_nSepFin ((I C n v set) (bound z set))
			#"A. z (z es. I <-> z es. C /\ z ec. fgl_nFinOp) -> cell n v I -> finiteNat n"
			(fresh
				'(!! opsElim p @ exp @ sylc fgl_nFinOpFin (Lsyl anl anr) @ Lsyl anr @ mpbid (Lsyl sepAt anl)
					(Lsyl anr anr))))
		(theorem F fgl_nSepIn ((I C n v set) (bound z set))
			#"A. z (z es. I <-> z es. C /\ z ec. fgl_nFinOp) -> finiteNat n -> cell n v C -> cell n v I"
			(fresh
				'(exp @ !! opsElim p @ exp @ Lsyl (!! iex p) @ iand (Lsyl anl anr) @ mpbird
					(Lsyl sepAt (Lsyl anl anl)) @ iand (Lsyl anr anr) @ sylc fgl_nFinOpIn (Lsyl anl anr)
					(Lsyl anr anl))))
		(theorem F fgl_nFoldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			(fresh
				'(!! eex C @ mpi (! separate C I _ _) @ !! opsElim I @ exp @ sylc fgl_nSepFin anr @ Lmpd
					(iand (!! iald e @ exp @ Lmpd (Lsyl finiteZero anr) @ Lsyl fgl_nSepIn (Lsyl anr anl))
						(!! iald n2 @ !! iald m @ !! iald v2 @ !! iald w @ exp @ exp @ exp @ Lmpd
							(sylc finiteStep (sylc fgl_nSepFin (Lsyl anr an3l) (Lsyl anr anll)) anlr) @ Lsyl
							fgl_nSepIn (Lsyl anr an3l))) (Lsyl foldLeast anl))))
		# Sums with a natural left operand are naturals (`mz` when the right one is not)
		(theorem F fgl_nAddMz ((A B class)) #"~ pNat B -> pAdd A B = mz"
			(fresh
				'(!! iald i @ binthd
					(mtbird (La1i opsBit) @ !! nexd a @ !! nexd b @ !! nexd c @ mtand Lid @ Lsyl (!! iex b) @
						iand (Lsyl fgl_nFoldFin (Lsyl anlr anr)) (Lsyl anllr anr)) (La1i mNoBits))))
		(theorem F fgl_nAddNat ((A B class)) #"pNat A -> pNat (pAdd A B)"
			'(casesd (exp @ sylc pAddNat anl anr)
				(exp @ mpbird (Lsyl bNatCong (Lsyl fgl_nAddMz anr)) (La1i pZeroNat))))
		(theorem F fgl_nLenNat ((S class)) #"pNat (ws_len S)"
			(fresh
				'(cases (Lsyl seq_nat fgl_nIsSeqLen) @ mpbird
					(Lsyl bNatCong @ !! iald x @ binthd
						(mtbird (La1i ws_lenAt) @ !! nexd n @ mtand (con3 (!! iex n)) (Lsyl anl anr))
						(La1i mNoBits)) (La1i pZeroNat))))
		# Frame costs
		(theorem F fgl_nCostXNat ((F class))
			#"pNat (pAdd (pAdd (ws_len (ws_params F)) (ws_len (ws_locals F))) (ws_peak F))"
			'(fgl_nAddNat (pAddNat fgl_nLenNat fgl_nLenNat)))
		(theorem F fgl_nCostNat ((F class)) #"pNat (ws_cost F)"
			'(pAddNat fgl_nCostXNat fgl_nTwoNat))
		(theorem F fgl_nLeAddL ((G wff) (A K class) (na #"G -> pNat A") (nk #"G -> pNat K"))
			#"G -> ws_le K (pAdd A K)"
			'(mpbid (sylc ws_leCong (La1i mEqId) (Daddcom nk na)) (fgl_nLeAdd nk na)))
		(theorem F fgl_nLeAddR
			((G wff) (A B K class) (na #"G -> pNat A") (nb #"G -> pNat B") (nk #"G -> pNat K")
				(h #"G -> ws_le A B"))
			#"G -> ws_le (pAdd A K) (pAdd B K)"
			'(mpbid (sylc ws_leCong (Daddcom nk na) (Daddcom nk nb))
				(mpbid (Lsyl ordLtCongR (DaddS2 nk nb)) (fgl_nLtAdd nk na h))))
		(theorem F fgl_nRoomFn ((M B D F class))
			#"fg_room M B D -> fg_fnOf M F -> paLT (pAdd B (ws_cost F)) word_mod64"
			(fresh
				'(exp @ Lmpd anr @ !! opsElim i @ !! opsElim f @ exp @ mpbid
					(Lsyl word_ltCongL (Taddeq2d (Lsyl ws_costEq (Lsyl anr anr))))
					(Lmpd (Lsyl anl anr) (Lsyl (!! eal f) @ Lsyl (!! eal i) @ Lsyl anr (Lsyl anl anl))))))
		(theorem F fg_roomCost ((M B D U F class))
			#"fg_room M B D -> fg_fnOf M F -> pNat U -> ws_le U B -> ws_w64 (ws_cost F) /\ ws_w64 (pAdd U (ws_cost F))"
			(let* ((p (lambda (k) (fgl-n-p k 4))) (nC '(La1i fgl_nCostNat)))
				(let* ((nB (list 'Lsyl 'fgl_nRoomB (p 1))) (bc (list 'sylc 'fgl_nRoomFn (p 1) (p 2))))
					(fgl-n-exps 4
						(list 'iand
							(list 'iand nC
								(list 'fgl_nLeLt nC (list 'sylc 'pAddNat nB nC) (list 'fgl_nLeAddL nB nC) bc))
							(list 'iand (list 'sylc 'pAddNat (p 3) nC)
								(list 'fgl_nLeLt (list 'sylc 'pAddNat (p 3) nC) (list 'sylc 'pAddNat nB nC) (list 'fgl_nLeAddR (p 3) nB nC (p 4)) bc)))))))))
