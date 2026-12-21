(define-library (R3.1.3 top term)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top inv) F) R3.1.3/top/inv:)
		(prefix (only (R3.1.3 top cover) F) R3.1.3/top/cover:)
		(prefix (only (backend amd64 block sSrc) F) backend/amd64/block/sSrc:)
		(prefix (only (backend amd64 block dcell) F) backend/amd64/block/dcell:)
		(prefix (only (frontend wasm instr valid) F) frontend/wasm/instr/valid:)
		(prefix (only (frontend wasm module ty) F) frontend/wasm/module/ty:)
		(prefix (only (logic word order order) F) logic/word/order/order:)
		(only (logic zf logic) foldl)
		(only (frontend wasm instr valid) fev-by))
	(export F r34h-ms r34h-nat r34h-sucs r34h-addR r34h-addL r34h-leS r34h-h r34h-st r34h-lift r34h-cat r34h-exps r34h-app)
	(begin
		(define F (unit "R3.1.3/top/term"))
		(import-unit F R3.1.3/top/inv:F)
		(import-unit F R3.1.3/top/cover:F)
		(import-unit F backend/amd64/block/sSrc:F)
		(import-unit F backend/amd64/block/dcell:F)
		(import-unit F frontend/wasm/instr/valid:F)
		(import-unit F frontend/wasm/module/ty:F)
		(import-unit F logic/word/order/order:F)
		# Arithmetic on `word_le`
		(theorem F r34h_natSet ((A class)) #"pNat A -> ir_isSet A"
			'(!! eximi n anr))
		(theorem F r34h_leCong ((A B C D class)) #"A = C -> B = D -> (word_le A B <-> word_le C D)"
			'(exp @ !! exeqd k @ aneq2d @ Teqeqd (Lsyl Taddeq1 anl) anr))
		(theorem F r34h_leEq
			((G wff) (A B C D class) (h #"G -> word_le A B") (e1 #"G -> A = C") (e2 #"G -> B = D"))
			#"G -> word_le C D"
			'(mpbid (sylc r34h_leCong e1 e2) h))
		(theorem F r34h_leRefl ((G wff) (A class) (na #"G -> pNat A")) #"G -> word_le A A"
			'(word_leI (La1i pZeroNat) (Dadd02 na)))
		(theorem F r34h_leAdd ((G wff) (A B class) (nb #"G -> pNat B")) #"G -> word_le A (pAdd A B)"
			'(word_leI nb (La1i mEqId)))
		(theorem F r34h_leTr
			((G wff) (A B C class) (na #"G -> pNat A") (h1 #"G -> word_le A B") (h2 #"G -> word_le B C"))
			#"G -> word_le A C"
			'(!! opsUse k h1 @ !! opsUse l (anwl h2) @ word_leI
				(sylc pAddNat (anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl)) @ mEqTrd
				(opsSym @ Daddass (anwl (anwl na)) (anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl)) @
				mEqTrd (Lsyl Taddeq1 (anwl anrr)) anrr))
		(theorem F r34h_leS ((G wff) (A B class) (na #"G -> pNat A") (h #"G -> word_le A B"))
			#"G -> word_le (ms A) (ms B)"
			'(!! opsUse k h @ word_leI (Lsyl indNatCv anrl) @ mEqTrd
				(DaddS1 (anwl na) (Lsyl indNatCv anrl)) (Tsuceqd anrr)))
		(theorem F r34h_leUp ((G wff) (A B class) (na #"G -> pNat A") (h #"G -> word_le A B"))
			#"G -> word_le A (ms B)"
			'(!! opsUse k h @ word_leI (Lsyl pSuccNat (Lsyl indNatCv anrl)) @ mEqTrd
				(DaddS2 (anwl na) (Lsyl indNatCv anrl)) (Tsuceqd anrr)))
		(theorem F r34h_leAddL
			((G wff) (A B C class) (na #"G -> pNat A") (nc #"G -> pNat C") (h #"G -> word_le A B"))
			#"G -> word_le (pAdd C A) (pAdd C B)"
			'(!! opsUse k h @ word_leI (Lsyl indNatCv anrl) @ mEqTrd
				(Daddass (anwl nc) (anwl na) (Lsyl indNatCv anrl)) (Taddeq2d anrr)))
		(theorem F r34h_leAddR
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(h #"G -> word_le A B"))
			#"G -> word_le (pAdd A C) (pAdd B C)"
			'(r34h_leEq (r34h_leAddL na nc h) (Daddcom nc na) (Daddcom nc nb)))
		(theorem F r34h_leMul
			((G wff) (K A B class) (nk #"G -> pNat K") (na #"G -> pNat A") (h #"G -> word_le A B"))
			#"G -> word_le (pMul K A) (pMul K B)"
			'(!! opsUse k h @ word_leI (sylc pMulNat (anwl nk) (Lsyl indNatCv anrl)) @ mEqTrd
				(opsSym @ Dmuladd (anwl nk) (anwl na) (Lsyl indNatCv anrl)) (Tmuleq2d anrr)))
		(theorem F r34h_nlt
			((G wff) (X Y class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (h #"G -> ~ paLT X Y"))
			#"G -> word_le Y X"
			'(Lmpd (sylc word_compare nx ny) @ eord (exp anr) (exp @ sylc absurd (anwl h) anr)))
		(theorem F r34h_leNo ((A class)) #"pNat A -> ~ word_le (ms A) A"
			'(mtd ordIrrefl (Lmpd ordLtSuccSelf wrW_ltLe)))
		(theorem F r34h_ltLe ((A B class)) #"paLT A B -> word_le (ms A) B"
			'Lid)
		(define (r34h-ms n e) (if (= n 0) e (list 'ms (r34h-ms (- n 1) e))))
		(define (r34h-nat n x) (if (= n 0) x (list 'Lsyl 'pSuccNat (r34h-nat (- n 1) x))))
		(define (r34h-sucs n p) (if (= n 0) p (list 'Tsuceqd (r34h-sucs (- n 1) p))))
		(define (r34h-addR n nx ny)
			(if (= n 0) '(La1i mEqId)
				(list 'mEqTrd (list 'DaddS2 nx (r34h-nat (- n 1) ny))
					(list 'Tsuceqd (r34h-addR (- n 1) nx ny)))))
		(define (r34h-addL n nx ny)
			(if (= n 0) '(La1i mEqId)
				(list 'mEqTrd (list 'DaddS1 (r34h-nat (- n 1) nx) ny)
					(list 'Tsuceqd (r34h-addL (- n 1) nx ny)))))
		(define (r34h-leS n na h)
			(if (= n 0) h (list 'r34h_leS (r34h-nat (- n 1) na) (r34h-leS (- n 1) na h))))
		(define (r34h-h n k) (if (= k n) (if (= n 1) 'Lid 'anr) (list 'anwl (r34h-h (- n 1) k))))
		(def F r34h_k5 () class #"ms (ms (ms (ms (ms mz))))")
		(theorem F r34h_k5Nat () #"pNat r34h_k5"
			'(pSuccNat @ pSuccNat @ pSuccNat @ pSuccNat @ pSuccNat pZeroNat))
		# Lists
		(theorem F r34h_listCongL ((L K N class)) #"L = K -> (bk_list L N <-> bk_list K N)"
			'(aneq2d @ !! exeqd l @ aneq1d bkS_LdropCongL))
		(theorem F r34h_listCongN ((L N K class)) #"N = K -> (bk_list L N <-> bk_list L K)"
			'(aneqd bNatCong @ !! exeqd l @ aneq1d bkS_LdropCongJ))
		(theorem F r34h_list0 () #"bk_list cz mz"
			(mm1-proof
				(let* ((X '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl (bi1i ir_emptyCz) anr))))
					(refine
						`(iani pZeroNat
							(ax_mp emptySet
								(!! eex e (!! put l (exp (iand (mpbird (La1i bkS_dropZero) ,X) (Lsyl (bi2i ir_emptyCz) ,X)))))))))))
		(theorem F r34h_len0 () #"bk_len cz = mz"
			'(bkS_listLen r34h_list0))
		(theorem F r34h_listS ((x r l set) (Y class)) #"zOp x r l -> bk_list r Y -> bk_list l (ms Y)"
			(with-dummies (aux1 aux2)
				'(exp @ iand (Lsyl pSuccNat (Lsyl anl anr)) @ Lmpd (Lsyl anr anr) @ !! eximd a @ anim1d @ bi2d
					@ Lsyl bkS_LshGet (sylc bkS_LshInd anl (Lsyl anl anr)))))
		(theorem F r34h_consS ((a v set) (Y class)) #"bk_list v Y -> bk_list (ir_pair a v) (ms Y)"
			'(!! opsUse p (La1i ir_catPS) @ mpbid (Lsyl r34h_listCongL anr)
				(sylc r34h_listS (Lsyl (bi2i ir_pairOp) anr) anl)))
		(theorem F r34h_cons ((A V Y class))
			#"ir_isSet A -> ir_isSet V -> bk_list V Y -> bk_list (ir_pair A V) (ms Y)"
			'(!! eex a @ Lcom12 @ !! eex v @ exp @ exp @ mpbid
				(Lsyl r34h_listCongL (Lsyl (sylc ir_pairEq anr anl) anl))
				(Lsyl r34h_consS (mpbird (Lsyl r34h_listCongL (Lsyl anl anl)) anr))))
		(theorem F r34h_nth0 ((t r set)) #"bk_nth (ir_pair t r) mz t"
			'(ax_mp ir_catPS @ !! eex p @ mpbid (Lsyl bkS_LnthCongL Lid)
				(Lsyl bkS_nthZero (bi2i ir_pairOp))))
		(def F local r34h_decP ((w set) (dummy r t set)) wff #"E. t E. r (zOp t r w /\ bk_list r (bk_len r))")
		(def F local r34h_subP ((M W class) (dummy j x set)) wff
			#"A. j A. x (bk_nth W j x -> x ec. fe_sub M)")
		(def F local r34h_decQ ((W class) (dummy r t set)) wff
			#"E. t E. r (W = ir_pair t r /\ bk_list r (bk_len r))")
		(theorem F r34h_decS ((w set)) #"bk_list w (bk_len w) -> ~ w = cz -> r34h_decP w"
			(mm1-proof
				(let* ((lw '(mpbid (Lsyl r34h_listCongN anrr) (anwl anl))) (nk '(Lsyl indNatCv anrl)))
					(let*
						((lrk
								(list 'Lmpd (list 'anwll lw) (list 'Lmpd 'anr (list 'Lsyl 'bkS_slistS (list 'anwll nk))))))
						(let*
							((fin (list 'Lsyl '(!! iex t) (list 'Lsyl '(!! iex r) (list 'iand 'anr (list 'mpbird (list 'Lsyl 'r34h_listCongN (list 'Lsyl 'bkS_listLen lrk)) lrk)))))
								(ex (list 'Lmpd (list 'Lsyl 'bkS_NzLtS nk) (list 'Lmpd '(La1i pZeroNat) (list 'Lsyl 'bkS_listNth lw)))))
							(with-dummies (aux1)
								(list 'exp (list 'Lmpd '(Lsyl word_splitNat (Lsyl anl anl)) (list 'eord '(exp (sylc absurd (anwl anr) (Lsyl bkS_slist0 (mpbid (Lsyl r34h_listCongN anr) (anwl anl))))) (list '!! 'opsElim 'k (list 'exp (list '!! 'opsUse 't ex (list '!! 'opsUse 'r '(Lsyl bkS_snth0E anr) fin)))))))))))))
		(theorem F r34h_decC ((W class)) #"ir_isSet W -> bk_list W (bk_len W) -> ~ W = cz -> r34h_decQ W"
			(mm1-proof
				(let* ((eq '(Lsyl anl anl)))
					(refine
						`(!! eex w
							(exp
								(exp (Lmpd (sylc r34h_decS (mpbird (bitrd (Lsyl r34h_listCongL ,eq) (Lsyl r34h_listCongN (Lsyl bkLc_k_bk_len_0 ,eq))) (Lsyl anr anl)) (mpbird (noteqd (Teqeq1d ,eq)) anr)) (!! eximd t (!! eximd r (anim1d (exp (mEqTrd (Lsyl ir_eqcom (Lsyl anll anl)) (Lsyl (bi1i ir_pairOp) anr))))))))))))))
		(theorem F r34h_pairF ((W class) (t r set))
			#"W = ir_pair t r -> bk_list r (bk_len r) -> (ir_isSet (bk_fst W) /\ ir_isSet (bk_snd W)) /\ (bk_list (bk_snd W) (bk_len (bk_snd W)) /\ (bk_len W = ms (bk_len (bk_snd W)) /\ bk_nth W mz (bk_fst W)))"
			(mm1-proof
				(let*
					((eF '(mEqTrd (Lsyl bkS_ffstCong anl) (La1i (bkS_ffst ir_setIsSet ir_setIsSet))))
						(eS '(mEqTrd (Lsyl bkS_fsndCong anl) (La1i (bkS_fsnd ir_setIsSet ir_setIsSet)))))
					(refine
						`(exp
							(iand
								(iand (sylc fev_isEq (opsSym ,eF) (La1i ir_setIsSet)) (sylc fev_isEq (opsSym ,eS) (La1i ir_setIsSet)))
								(iand (mpbird (bitrd (Lsyl r34h_listCongL ,eS) (Lsyl r34h_listCongN (Lsyl bkLc_k_bk_len_0 ,eS))) anr) (iand (mEqTrd (Lsyl bkLc_k_bk_len_0 anl) (mEqTrd (Lsyl bkS_listLen (Lsyl r34h_consS anr)) (Tsuceqd (opsSym (Lsyl bkLc_k_bk_len_0 ,eS))))) (mpbird (bitrd (Lsyl bkS_LnthCongL anl) (Lsyl bkS_LnthCongX ,eF)) (La1i r34h_nth0))))))))))
		# A nonempty list of sets is its head consed on its tail
		(theorem F r34h_dec ((W class))
			#"ir_isSet W -> bk_list W (bk_len W) -> ~ W = cz -> (ir_isSet (bk_fst W) /\ ir_isSet (bk_snd W)) /\ (bk_list (bk_snd W) (bk_len (bk_snd W)) /\ (bk_len W = ms (bk_len (bk_snd W)) /\ bk_nth W mz (bk_fst W)))"
			'(syl6 (imim2i (!! eex t @ !! eex r @ imp r34h_pairF)) r34h_decC))
		# Traversal states
		(theorem F r34h_z0S () #"ir_isSet r34_z0"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34h_S0S () #"ir_isSet fe_S0"
			(mm1-proof (fev-by '(ir_pairIsSet _ _))))
		(theorem F r34h_tmplS ((M C class)) #"ir_isSet (fe_tmpl M C)"
			(mm1-proof (fev-by '(fev_ifS _ _))))
		(theorem F r34h_blkS ((M C class)) #"ir_isSet C -> ir_isSet (r34_blk M C)"
			'(ax_mp (ax_mp r34h_tmplS (ax_mp r34h_S0S ir_pairIsSet)) (Lcom12 ir_pairIsSet)))
		(theorem F r34h_s1S ((C class)) #"ir_isSet (r34_s1 C)"
			'fev_setS)
		(theorem F r34h_s2S ((C class)) #"ir_isSet (r34_s2 C)"
			'(fev_ifS fev_setS r34h_s1S))
		(theorem F r34h_s3S ((C class)) #"ir_isSet (r34_s3 C)"
			'(fev_ifS fev_setS r34h_s1S))
		(theorem F r34h_s4S ((C class)) #"ir_isSet (r34_s4 C)"
			'(fev_ifS fev_setS r34h_s1S))
		(theorem F r34h_push ((C S R class))
			#"ir_isSet S -> bk_list S R -> ir_isSet (r34_push C S) /\ bk_list (r34_push C S) (ms (ms (ms (ms R))))"
			(mm1-proof
				(let*
					((st (lambda (i s) (list 'Lsyl (list 'ax_mp i 'ir_pairIsSet) s)))
						(ls (lambda (i s l) (list 'sylc (list 'ax_mp i 'r34h_cons) s l))))
					(let* ((s1 (st 'r34h_s4S 'anl)) (l1 (ls 'r34h_s4S 'anl 'anr)))
						(let* ((s2 (st 'r34h_s3S s1)) (l2 (ls 'r34h_s3S s1 l1)))
							(let* ((s3 (st 'r34h_s2S s2)) (l3 (ls 'r34h_s2S s2 l2)))
								(refine (list 'exp (list 'iand (st 'r34h_s1S s3) (ls 'r34h_s1S s3 l3))))))))))
		(theorem F r34h_okB ((M U class)) #"r34_ok M U -> ir_isSet (r34_B U)"
			(with-dummies (aux1 aux2) '(Lsyl anrl anl)))
		(theorem F r34h_okW ((M U class)) #"r34_ok M U -> ir_isSet (r34_W U)"
			(with-dummies (aux1 aux2) '(Lsyl anrr anl)))
		(theorem F r34h_okWl ((M U class)) #"r34_ok M U -> bk_list (r34_W U) (bk_len (r34_W U))"
			(with-dummies (aux1 aux2) '(Lsyl anlr anr)))
		(theorem F r34h_okI ((M U class)) #"r34_ok M U -> pNat (r34_I U)"
			(with-dummies (aux1 aux2) '(Lsyl anll (Lsyl anr anr))))
		(theorem F r34h_okIF ((M U class)) #"r34_ok M U -> ~ paLT (ws_len (ws_funcs M)) (r34_I U)"
			(with-dummies (aux1 aux2) '(Lsyl anlr (Lsyl anr anr))))
		(theorem F r34h_okSub ((M U class)) #"r34_ok M U -> r34h_subP M (r34_W U)"
			(with-dummies (aux1 aux2) '(Lsyl anr (Lsyl anr anr))))
		(theorem F r34h_eB ((U B W I class))
			#"U = r34_st B W I -> ir_isSet B -> ir_isSet W -> ir_isSet I -> r34_B U = B"
			'(exp @ exp @ exp @ mEqTrd (Lsyl bkS_ffstCong (anw3l Lid))
				(Lmpd anr @ Lmpd (anwl anr) @ Lsyl r34_stB (anwll anr))))
		(theorem F r34h_eW ((U B W I class))
			#"U = r34_st B W I -> ir_isSet B -> ir_isSet W -> ir_isSet I -> r34_W U = W"
			'(exp @ exp @ exp @ mEqTrd (Lsyl bkS_ffstCong (Lsyl bkS_fsndCong (anw3l Lid)))
				(Lmpd anr @ Lmpd (anwl anr) @ Lsyl r34_stW (anwll anr))))
		(theorem F r34h_eI ((U B W I class))
			#"U = r34_st B W I -> ir_isSet B -> ir_isSet W -> ir_isSet I -> r34_I U = I"
			'(exp @ exp @ exp @ mEqTrd (Lsyl bkS_fsndCong (Lsyl bkS_fsndCong (anw3l Lid)))
				(Lmpd anr @ Lmpd (anwl anr) @ Lsyl r34_stI (anwll anr))))
		(theorem F r34h_seenCong ((B B2 C class)) #"B = B2 -> (r34_seen B C <-> r34_seen B2 C)"
			'(!! exeqd j @ !! exeqd s @ !! exeqd t bkS_LnthCongL))
		(theorem F r34h_doneCong ((M U V class)) #"U = V -> (r34_done M U <-> r34_done M V)"
			'(aneqd (Teqeq1d @ Lsyl bkS_ffstCong bkS_fsndCong)
				(noteqd @ Lsyl word_ltCongL @ Lsyl bkS_fsndCong bkS_fsndCong)))
		(theorem F r34h_seenInc ((G wff) (B B2 class) (bound c set) (e #"G -> B2 = B"))
			#"G -> A. c (r34_seen B c -> r34_seen B2 c)"
			'(!! iald c @ bi2d @ Lsyl r34h_seenCong e))
		(theorem F r34h_cntLe
			((G wff) (M D T B B2 class) (bound c set) (hf #"G -> r34_fam M D T")
				(h #"G -> A. c (r34_seen B c -> r34_seen B2 c)"))
			#"G -> word_le (r34_cnt M D T B) (r34_cnt M D T B2)"
			'(r34h_nlt (La1i r34_cntNat) (La1i r34_cntNat) (sylc r34_cntMono hf h)))
		(theorem F r34h_k5cNat ((M D T B class)) #"pNat (pMul r34h_k5 (r34_cnt M D T B))"
			'(ax_mp r34_cntNat (ax_mp r34h_k5Nat pMulNat)))
		# Potential
		(def F r34h_T ((N U class)) class #"pAdd N (bk_len (r34_W U))")
		(def F r34h_pot ((M D T C U class)) class
			#"pAdd (pAdd C (pMul r34h_k5 (r34_cnt M D T (r34_B U)))) (pAdd (r34_I U) (r34_I U))")
		(def F local r34h_inv ((M D T C N U class)) wff
			#"r34_done M U \/ word_le (r34h_T N U) (r34h_pot M D T C U)")
		(theorem F r34h_potLe
			((G wff) (M D T C X J V class) (hc #"G -> pNat C") (hx #"G -> pNat X") (hj #"G -> pNat J")
				(hle #"G -> word_le X (r34_cnt M D T (r34_B V))") (hI #"G -> r34_I V = J"))
			#"G -> word_le (pAdd (pAdd C (pMul r34h_k5 X)) (pAdd J J)) (r34h_pot M D T C V)"
			(let* ((nx '(sylc pMulNat (La1i r34h_k5Nat) hx)))
				`(r34h_leEq
					(r34h_leAddR (sylc pAddNat hc ,nx) (sylc pAddNat hc (La1i r34h_k5cNat))
						(sylc pAddNat hj hj) (r34h_leAddL ,nx hc (r34h_leMul (La1i r34h_k5Nat) hx hle)))
					(La1i mEqId) (Taddeq2d (Taddeqd (opsSym hI) (opsSym hI))))))
		(theorem F r34h_potNat ((M D T C U class)) #"pNat C -> pNat (r34_I U) -> pNat (r34h_pot M D T C U)"
			'(exp @ sylc pAddNat (Lsyl (Lcom12 pAddNat r34h_k5cNat) anl) (sylc pAddNat anr anr)))
		(theorem F r34h_lenNat ((L class)) #"pNat (bk_len L)"
			(with-dummies (aux1 aux2) 'pTheNat))
		(theorem F r34h_subTop ((M W C class))
			#"r34h_subP M W -> ir_isSet C -> bk_nth W mz C -> C e. fe_sub M"
			(mm1-proof
				(let* ((jz '(mEqTrd (Lsyl (bi2i mSetEq) (anwll anl)) (Lsyl mZeroBridge (anwl anr)))))
					(let*
						((hg
								(list 'exp (list 'exp (list 'exp (list 'Lmpd (list 'mpbird (list 'Lsyl 'bkS_LnthCongJ jz) 'anr) '(Lsyl (!! eal x) (anwll anr))))))))
						(refine
							(list 'exp
								(list 'exp (list '!! 'opsUseZero 'e (list '!! 'opsUse 'x '(anwll anr) (list 'Lsyl '(!! iex x) (list 'iand 'anr (list 'Lmpd '(mpbird (Lsyl bkS_LnthCongX anr) (anwll anr)) (list 'Lmpd '(anwl anr) (list 'Lsyl (list '!! 'get 'j hg) '(anw3l anl)))))))))))))))
		(define (r34h-st lem e sb sw si) (list 'Lmpd si (list 'Lmpd sw (list 'Lmpd sb (list 'Lsyl lem e)))))
		# Steps that pop a seen code keep the potential and the sum `n + |W|`
		(theorem F r34h_caseD
			((G wff) (M D T C N U V class) (hc #"G -> pNat C") (hn #"G -> pNat N") (hok #"G -> r34_ok M U")
				(hV #"G -> V = r34_next M U") (hf #"G -> r34_fam M D T")
				(hle #"G -> word_le (r34h_T N U) (r34h_pot M D T C U)") (hne #"G -> ~ r34_W U = cz")
				(hs #"G -> r34_seen (r34_B U) (bk_fst (r34_W U))"))
			#"G -> word_le (r34h_T (ms N) V) (r34h_pot M D T C V)"
			(mm1-proof
				(let* ((dF '(Lmpd hne (sylc r34h_dec (Lsyl r34h_okW hok) (Lsyl r34h_okWl hok)))))
					(let*
						((sS (list 'Lsyl 'anlr dF)) (lE (list 'Lsyl 'anl (list 'Lsyl 'anrr dF)))
							(nR (list 'Lsyl 'anl (list 'Lsyl 'anrl dF)))
							(eV '(mEqTrd hV (sylc r34_nextD hne hs))) (hB '(Lsyl r34h_okB hok))
							(hI '(Lsyl r34h_okI hok)))
						(let* ((sI (list 'Lsyl 'r34h_natSet hI)))
							(let*
								((eB (r34h-st 'r34h_eB eV hB sS sI)) (eW (r34h-st 'r34h_eW eV hB sS sI)) (eI (r34h-st 'r34h_eI eV hB sS sI)))
								(let* ((eT (list 'mEqTrd (list 'Taddeq2d lE) (list 'mEqTrd (list 'DaddS2 'hn nR) (list 'mEqTrd (list 'opsSym (list 'DaddS1 'hn nR)) (list 'Taddeq2d (list 'Lsyl 'bkLc_k_bk_len_0 (list 'opsSym eW)))))))) (with-dummies (aux1 aux2 aux3) (list 'r34h_leTr '(sylc pAddNat (Lsyl pSuccNat hn) (La1i r34h_lenNat)) (list 'r34h_leEq 'hle eT '(La1i mEqId)) (list 'r34h_potLe 'hc '(La1i r34_cntNat) hI (list 'r34h_cntLe 'hf (list 'r34h_seenInc eB)) eI))))))))))
		# Taking the next function body adds 2 to both sides
		(theorem F r34h_caseP
			((G wff) (M D T C N U V class) (hc #"G -> pNat C") (hn #"G -> pNat N") (hok #"G -> r34_ok M U")
				(hV #"G -> V = r34_next M U") (hf #"G -> r34_fam M D T")
				(hle #"G -> word_le (r34h_T N U) (r34h_pot M D T C U)") (hW #"G -> r34_W U = cz")
				(hlt #"G -> paLT (r34_I U) (ws_len (ws_funcs M))"))
			#"G -> word_le (r34h_T (ms N) V) (r34h_pot M D T C V)"
			(mm1-proof
				(let*
					((eV '(mEqTrd hV (sylc r34_nextP hW hlt))) (hB '(Lsyl r34h_okB hok))
						(hI '(Lsyl r34h_okI hok)) (sW '(La1i (ir_pairIsSet fev_setS ir_czIsSet)))
						(nn '(Lsyl pSuccNat hn)))
					(let*
						((sI (list 'Lsyl 'r34h_natSet (list 'Lsyl 'pSuccNat hI)))
							(nQ '(sylc pAddNat hc (La1i r34h_k5cNat))) (nZ (list 'sylc 'pAddNat hI hI)))
						(let*
							((eB (r34h-st 'r34h_eB eV hB sW sI)) (eW (r34h-st 'r34h_eW eV hB sW sI))
								(eI (r34h-st 'r34h_eI eV hB sW sI)))
							(let*
								((lW (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_len_0 eW) '(La1i (bkS_listLen (r34h_cons fev_setS ir_czIsSet r34h_list0))))) (eZ (list 'mEqTrd (list 'DaddS2 (list 'Lsyl 'pSuccNat hI) hI) (list 'Tsuceqd (list 'DaddS1 hI hI)))))
								(let* ((eT1 '(mEqTrd (Taddeq2d (mEqTrd (Lsyl bkLc_k_bk_len_0 hW) (La1i r34h_len0))) (Dadd02 hn))) (eT2 (list 'mEqTrd (list 'Taddeq2d lW) (list 'mEqTrd (list 'DaddS2 nn '(La1i pZeroNat)) (list 'Tsuceqd (list 'Dadd02 nn))))) (eL (list 'mEqTrd (list 'Taddeq2d eZ) (r34h-addR 2 nQ nZ)))) (refine (list 'r34h_leTr '(sylc pAddNat (Lsyl pSuccNat hn) (La1i r34h_lenNat)) (list 'r34h_leEq (r34h-leS 2 'hn (list 'r34h_leEq 'hle eT1 '(La1i mEqId))) (list 'opsSym eT2) (list 'opsSym eL)) (list 'r34h_potLe 'hc '(La1i r34_cntNat) (list 'Lsyl 'pSuccNat hI) (list '!! 'r34h_cntLe 'aux1 'hf (list 'r34h_seenInc eB)) eI))))))))))
		# Emitting a block adds 3 to `n + |W|` and at least 5 to the potential
		(theorem F r34h_caseA
			((G wff) (M D T C N U V class) (hc #"G -> pNat C") (hn #"G -> pNat N") (hok #"G -> r34_ok M U")
				(hV #"G -> V = r34_next M U") (hf #"G -> r34_fam M D T")
				(hle #"G -> word_le (r34h_T N U) (r34h_pot M D T C U)") (hv #"G -> ws_valid M")
				(hd #"G -> fg_deep M D") (hne #"G -> ~ r34_W U = cz")
				(hns #"G -> ~ r34_seen (r34_B U) (bk_fst (r34_W U))"))
			#"G -> word_le (r34h_T (ms N) V) (r34h_pot M D T C V)"
			(mm1-proof
				(let*
					((dF '(Lmpd hne (sylc r34h_dec (Lsyl r34h_okW hok) (Lsyl r34h_okWl hok))))
						(eV '(mEqTrd hV (sylc r34_nextA hne hns))) (hB '(Lsyl r34h_okB hok))
						(hI '(Lsyl r34h_okI hok)) (nQ '(sylc pAddNat hc (La1i r34h_k5cNat)))
						(nKc '(La1i r34h_k5cNat)))
					(let*
						((sF (list 'Lsyl 'anll dF)) (sS (list 'Lsyl 'anlr dF)) (lS (list 'Lsyl 'anrl dF))
							(lE (list 'Lsyl 'anl (list 'Lsyl 'anrr dF)))
							(nth (list 'Lsyl 'anr (list 'Lsyl 'anrr dF))) (sI (list 'Lsyl 'r34h_natSet hI))
							(nZ (list 'sylc 'pAddNat hI hI)))
						(let*
							((sBlk (list 'Lsyl 'r34h_blkS sF)) (pP (list 'sylc 'r34h_push sS lS))
								(nR (list 'Lsyl 'anl lS)))
							(let* ((sB (list 'sylc 'ir_pairIsSet sBlk hB)) (sW (list 'Lsyl 'anl pP)))
								(let* ((eB (r34h-st 'r34h_eB eV sB sW sI)) (eW (r34h-st 'r34h_eW eV sB sW sI)) (eI (r34h-st 'r34h_eI eV sB sW sI)) (nT0 (list 'Lsyl 'pSuccNat (list 'sylc 'pAddNat 'hn nR)))) (let* ((lW (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_len_0 eW) (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anr pP)))) (eT1 (list 'mEqTrd (list 'Taddeq2d lE) (list 'DaddS2 'hn nR))) (e1 (list 'mEqTrd '(DmulS2 (La1i r34h_k5Nat) (La1i r34_cntNat)) (list 'mEqTrd (r34h-addR 5 nKc '(La1i pZeroNat)) (r34h-sucs 5 (list 'Dadd02 nKc)))))) (let* ((eT2 (list 'mEqTrd (list 'Taddeq2d lW) (list 'mEqTrd (r34h-addR 4 '(Lsyl pSuccNat hn) nR) (r34h-sucs 4 (list 'DaddS1 'hn nR))))) (eL (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'mEqTrd (list 'Taddeq2d e1) (r34h-addR 5 'hc nKc))) (r34h-addL 5 nQ nZ))) (inc (list '!! 'iald 'c (list 'exp (list 'mpbird (list 'Lsyl 'r34h_seenCong (list 'anwl eB)) (list 'Lmpd 'anr (list 'Lmpd (list 'anwl hB) (list 'Lsyl 'r34_seenMono (list 'anwl sBlk)))))))) (sub (list 'Lmpd nth (list 'Lmpd sF (list 'Lsyl 'r34h_subTop '(Lsyl r34h_okSub hok))))) (new (list 'mpbird (list 'Lsyl 'r34h_seenCong eB) (list 'sylc 'r34_seenNew sF hB)))) (let* ((lt (list 'Lmpd 'hns (list 'Lmpd new (list 'Lmpd sub (list 'Lmpd inc '(Lmpd hf (Lmpd hd (Lsyl r34_cntInc hv))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (list 'r34h_leTr '(sylc pAddNat (Lsyl pSuccNat hn) (La1i r34h_lenNat)) (list 'r34h_leEq (list 'r34h_leUp (r34h-nat 4 nT0) (r34h-leS 4 nT0 (list 'r34h_leEq 'hle eT1 '(La1i mEqId)))) (list 'opsSym eT2) (list 'opsSym eL)) (list 'r34h_potLe 'hc '(La1i (pSuccNat r34_cntNat)) hI (list 'Lsyl 'r34h_ltLe lt) eI)))))))))))))
		(define (r34h-lift n p) (if (= n 0) p (list 'anwl (r34h-lift (- n 1) p))))
		(define (r34h-cat a b) (if (mm1-null? a) b (cons (car a) (r34h-cat (cdr a) b))))
		(define (r34h-exps n p) (if (= n 0) p (list 'exp (r34h-exps (- n 1) p))))
		(define (r34h-app lem hs)
			(foldl (cdr hs) (list 'Lsyl lem (car hs)) (lambda (acc h) (list 'Lmpd h acc))))
		# One step keeps the invariant
		(theorem F r34h_step ((M D T C N U V class))
			#"ws_valid M -> fg_deep M D -> r34_fam M D T -> pNat C -> pNat N -> r34_ok M U -> V = r34_next M U -> r34h_inv M D T C N U -> r34h_inv M D T C (ms N) V"
			(mm1-proof
				(let* ((h (lambda (k) (r34h-h 8 k))))
					(let*
						((hle '(Lmpd (anwl anr) (eord (exp (sylc absurd (anwl anr) anr)) idd)))
							(c (lambda (n) (map (lambda (k) (r34h-lift n (h k))) '(4 5 6 7 3)))))
						(let*
							((pb (cons 'r34h_caseP (r34h-cat (c 2) (list (r34h-lift 1 hle) 'anr '(Lmpd (anwl anr) (con1d (exp (iand (anwl anr) anr))))))))
								(db (cons 'r34h_caseD (r34h-cat (c 3) (list (r34h-lift 2 hle) '(anwl anr) 'anr))))
								(ab (cons 'r34h_caseA (r34h-cat (c 3) (list (r34h-lift 2 hle) (r34h-lift 3 (h 1)) (r34h-lift 3 (h 2)) '(anwl anr) 'anr)))))
							(refine
								(r34h-exps 7 (list 'casesda (list 'orld (list 'mpbird (list 'Lsyl 'r34h_doneCong (list 'mEqTrd (list 'anwl (h 7)) '(Lsyl r34_nextS anr))) 'anr)) (list 'orrd (list 'casesda pb (list 'casesda db ab)))))))))))
		(theorem F r34h_invCong ((M D T C A B U class))
			#"A = B -> (r34h_inv M D T C A U <-> r34h_inv M D T C B U)"
			'(oreqd biidd (sylc r34h_leCong Taddeq1 (La1i mEqId))))
		(def F local r34h_P ((M D T C class) (z set) (A class) (dummy n s set)) wff
			#"E. n E. s ((n = A /\ foldVal z (r34_R M) n s) /\ r34h_inv M D T C A s)")
		(theorem F r34h_Pcong ((M D T C A B class) (z set))
			#"A = B -> (r34h_P M D T C z A <-> r34h_P M D T C z B)"
			'(!! exeqd n @ !! exeqd s @ aneqd (aneq1d Teqeq2) r34h_invCong))
		(theorem F r34h_cmaxNat ((M D T class)) #"r34_fam M D T -> pNat (r34_cmax M D T)"
			'(Lsyl anl (! r34_cntLe M D T cz)))
		(theorem F r34h_base ((M D T class) (z set) (bound n set) (s set))
			#"z = r34_z0 -> zEmpty n -> s =s z -> (n = mz /\ foldVal z (r34_R M) n s) /\ r34h_inv M D T (bk_len (r34_W z)) mz s"
			(mm1-proof
				(let* ((fvb '(mpbird (Lsyl foldR anr) (Lsyl foldZero anlr))))
					(let*
						((hIs (list 'Lsyl 'r34h_okI (list 'sylc '(! r34_runOk M z n s) 'anll fvb)))
							(eWs '(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong (Lsyl (bi2i mSetEq) anr)))))
						(let*
							((eT (list 'opsSym (list 'mEqTrd '(Dadd01 (La1i r34h_lenNat)) (list 'Lsyl 'bkLc_k_bk_len_0 eWs)))))
							(refine
								(list 'exp (list 'exp (list 'iand (list 'iand '(Lsyl mZeroBridge anlr) fvb) (list 'orrd (list 'r34h_leEq (list 'r34h_leTr '(La1i r34h_lenNat) '(r34h_leAdd (La1i (! r34h_k5cNat M D T (r34_B s)))) (list 'r34h_leAdd (list 'sylc 'pAddNat hIs hIs))) eT '(La1i mEqId))))))))))))
		# The invariant holds after every number of steps
		(theorem F r34h_ind ((M D T A class) (z set))
			#"((z = r34_z0 /\ ws_valid M) /\ fg_deep M D) /\ r34_fam M D T -> pNat A -> r34h_P M D T (bk_len (r34_W z)) z A"
			(mm1-proof
				(let* ((zz '(anwll anl)) (hv '(anwll anr)) (hd 'anlr) (hf 'anr))
					(let*
						((base
								(list '!! 'opsUseZero 'n (list '!! 'opsUse 's '(La1i bkS_Lcp) (list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex s) (r34h-app 'r34h_base (list (r34h-lift 2 zz) '(anwl anr) 'anr)))))))
							(X0 (r34h-lift 2 'anl)))
						(let*
							((gt (lambda (p) (list 'Lsyl p (list 'Lsyl 'anl X0)))) (py (list 'Lsyl 'anr X0))
								(ph '(anwll anr)) (zS '(anwl anr)) (E 'anr))
							(let*
								((fv0 (list 'Lsyl 'anlr ph)) (n0y (list 'Lsyl 'anll ph)) (inv0 (list 'Lsyl 'anr ph)))
								(let* ((nEq (list 'mEqTrd (list 'Lsyl 'mSuccBridge zS) (list 'Tsuceqd n0y))) (fv1 (list 'Lmpd E (list 'Lmpd zS (list 'Lsyl 'foldSucc fv0)))) (inv1 (r34h-app 'r34h_step (list (gt hv) (gt hd) (gt hf) '(La1i r34h_lenNat) py (list 'sylc 'r34_runOk (gt zz) fv0) (list 'Lsyl '(bi1i r34_RAt) E) inv0)))) (let* ((step (list '!! 'opsElim 'n0 (list '!! 'opsElim 's0 (list 'exp (list '!! 'opsUse 'n '(La1i successorExists) (list '!! 'opsUse 's '(La1i (!! eal s0 r34_Rtot)) (list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex s) (list 'iand (list 'iand nEq fv1) inv1)))))))))) (refine (list '!! 'interpIndD 'x 'y 'r34h_Pcong 'r34h_Pcong 'r34h_Pcong 'r34h_Pcong base step))))))))))
		(theorem F pub r34_halt ((M D class)) #"ws_valid M -> fg_deep M D -> r34_halts M"
			(mm1-proof
				(let*
					((zz 'anr) (hv '(anwll anl)) (hd '(anwll anr)) (hf '(anwl anr)) (nF '(La1i fgt_lenNat))
						(nC '(La1i r34h_lenNat)))
					(let* ((nm (list 'Lsyl 'r34h_cmaxNat hf)))
						(let*
							((nP (list 'sylc 'pAddNat (list 'sylc 'pAddNat nC (list 'sylc 'pMulNat '(La1i r34h_k5Nat) nm)) (list 'sylc 'pAddNat nF nF)))
								(gi (list 'iand (list 'iand (list 'iand zz hv) hd) hf)))
							(let*
								((pk (list 'Lmpd (list 'Lsyl 'pSuccNat nP) (list 'Lsyl 'r34h_ind gi))) (l (lambda (p) (r34h-lift 2 p))) (fv '(anwl (Lsyl anlr anr))))
								(let* ((ok (list 'sylc 'r34_runOk (l zz) fv))) (let* ((hI (list 'Lsyl 'r34h_okI ok))) (let* ((hIF (list 'r34h_nlt (l nF) hI (list 'Lsyl 'r34h_okIF ok))) (hcm (list 'r34h_nlt (l nm) '(La1i r34_cntNat) (list 'Lsyl 'anr (list 'Lsyl 'r34_cntLe (l hf))))) (nII (list 'sylc 'pAddNat hI hI)) (nCc (list 'sylc 'pAddNat (l nC) '(La1i r34h_k5cNat))) (nCm (list 'sylc 'pAddNat (l nC) (list 'sylc 'pMulNat '(La1i r34h_k5Nat) (l nm))))) (let* ((c (list 'r34h_leAddR nCc nCm nII (list 'r34h_leAddL '(La1i r34h_k5cNat) (l nC) (list 'r34h_leMul '(La1i r34h_k5Nat) '(La1i r34_cntNat) hcm)))) (d (list 'r34h_leTr nII (list 'r34h_leAddL hI hI hIF) (list 'r34h_leAddR hI (l nF) (l nF) hIF)))) (let* ((l3 (list 'r34h_leTr (list 'sylc 'r34h_potNat (l nC) hI) c (list 'r34h_leAddL nII nCm d))) (nK (list 'Lsyl 'pSuccNat (l nP)))) (let* ((chain (list 'r34h_leTr nK '(r34h_leAdd (La1i r34h_lenNat)) (list 'r34h_leTr (list 'sylc 'pAddNat nK '(La1i r34h_lenNat)) 'anr l3)))) (refine (list 'exp (list '!! 'opsUse 't '(sylc r34_famEx anl anr) (list '!! 'opsUse 'z '(La1i r34h_z0S) (list 'Lmpd pk (list '!! 'opsElim 'n (list '!! 'opsElim 's1 (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (list 'Lsyl '(!! iex z) (list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex s1) (list 'iand (list 'iand (list 'anwll zz) fv) 'anr))))) (list 'exp (list 'sylc 'absurd (list 'Lsyl 'r34h_leNo (l nP)) chain))))))))))))))))))))))))))
