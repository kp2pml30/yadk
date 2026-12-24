# The ops without a result: a store and a forget
(define-library (backend amd64-baseline proof doops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx lib context) mp*)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx-compiler decode bridge) sxb-natv)
		(only (backend amd64-baseline proof letops) word-type)
		(prefix (only (backend amd64-bootstrap proof valforget) F) backend/amd64-bootstrap/proof/valforget:)
		(prefix (only (backend amd64-baseline proof letops) F) backend/amd64-baseline/proof/letops:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/doops"))
		(import-unit F backend/amd64-bootstrap/proof/valforget:F)
		(import-unit F backend/amd64-baseline/proof/letops:F)

		(def F abl_atDo ((N V Ls S Z D H M F R K class)) wff
			#"(abl_regsOk S /\ abl_now N V Ls (sx_arg1 S) H M R K) /\ ((sx_isList sxt_Bind D /\ abl_widths D H) /\ ab_fits_op F Z D = sx_True)")
		(theorem F abl_cellsEqIs ((K M class) (bound y v set))
			#"abp_cellsEq K M <-> A. y A. v ((pNat y /\ paLT y u1000) -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel M (abp_cell y) u8 v)" 'biid)
		(theorem F abl_cellsEqOf ((K M A B U W class))
			(string-append #"A = B /\ U = W -> (((pNat A /\ paLT A u1000) -> mem_raw_loadRel K (abp_cell A) u8 U -> mem_raw_loadRel M (abp_cell A) u8 U) <-> "
				#"((pNat B /\ paLT B u1000) -> mem_raw_loadRel K (abp_cell B) u8 W -> mem_raw_loadRel M (abp_cell B) u8 W))") '(:steps (by congr)))
		(theorem F abl_cellsEqAt ((K M Y U class) (bound y v set))
			#"abp_cellsEq K M /\ ((pNat Y /\ paLT Y u1000) /\ xSet U) -> mem_raw_loadRel K (abp_cell Y) u8 U -> mem_raw_loadRel M (abp_cell Y) u8 U"
			`(!! opsUse y (Lsyl abpD_natSet ,(pth 'anr 'anl 'anl)) (!! opsUse v (Lsyl ,(pth 'anr 'anr) anl)
				(Lmpd (Lsyl ,(pth 'anr 'anl) ,(up 2)) (mpbid (Lsyl abl_cellsEqOf (iand ,(at 2 1) ,(at 2 2)))
					(Lsyl (!! eal v) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_cellsEqIs y v)) (Lsyl anl ,(up 2))))))))))
		(theorem F pub abl_knownRax ((Ls E R S K M H class)) #"(abl_known Ls E R K H /\ abl_spare x_rax R S) /\ abp_cellsEq K M -> abl_known Ls E S M H"
			(let ((held (pth 'anr 'anr 'anr 'anr)))
				`(!! abl_knownTo n t v (Lsyl anl anl) (Lsyl abl_heldMem (iand
					(a1d (Lsyl (!! abl_cellsEqAt c d) (iand (Lsyl anr anl) (iand (iand (Lsyl natvNat ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)) (La1i xSetS)))))
					(Lsyl abl_spareHeld (iand (iand ,(pth 'anl 'anl 'anr) (Lsyl abl_heldNotRax ,held)) ,held)))))))
		(theorem F pub abl_wordsRax ((E R S class)) #"abl_words E R /\ abl_spare x_rax R S -> abl_words E S"
			(let ((old `(Lsyl abl_wordsAt (iand (Lsyl anl anl) (iand (iand (Lsyl anl anr) (La1i ws_setSet)) (Lsyl anr anr))))))
				`(!! abl_wordsI y z (iand ,(fst old) (mpbird (Lsyl abl_wordIs (Lsyl abl_spareReg (iand (Lsyl anr anl) (iand ,(pth old 'anl 'anl) ,(pth old 'anl 'anl 'anr 'anl 'anl))))) ,(snd old))))))

		# -- The store

		(theorem F abl_sizeOf ((K P A B U M class)) #"A = B -> (mem_raw_storeRel K P A U M <-> mem_raw_storeRel K P B U M)" '(:steps (by congr)))
		(theorem F abl_storeKeeps ((N C P K M U H O class))
			(string-append #"((C = sx_B1 sx_Z \/ C = sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) /\ (pNat P /\ abp_mem N K M)) /\ "
				#"(mem_raw_storeRel M P (natv C) U O /\ mem_raw_storeRel K P (natv C) U H) -> abp_mem N H O /\ abp_cellsEq K H")
			(let* ((g 'anl) (nP (pth g 'anl 'anr 'anl)) (mem (pth g 'anl 'anr 'anr))
					(size (λ (k) `(mEqTrd (Lsyl natvEq anr) ,(sxb-natv k)))) (as (λ (k side) `(mpbid (Lsyl abl_sizeOf ,(size k)) ,(pth g 'anr side))))
					(case (λ (k keeps cells . store) `(exp (iand ,(mp* `(!! ,keeps i o p j a1 a2 a3 c1) nP mem (as k 'anl) (as k 'anr)) ,(apply mp* (append (list `(!! ,cells y v w i j k o) nP mem) store (list (as k 'anr)))))))))
				`(Lmpd ,(pth 'anl 'anl) (eord ,(case 1 'abp_memStore1 'abp_storeCells1 (as 1 'anl)) ,(case 8 'abp_storeMem 'abp_storeCells (pth (as 8 'anl) 'anl 'anr))))))
		(theorem F pub abl_runStore ((N X V E Ls T S Z D H M P L W O J Y C B class) (r k set))
			(string-append #"((sx_isNat Y /\ (sx_isNat C /\ sx_isNat B)) /\ abl_atDo N V Ls S Z D H M (sx_bStore Y C B) r k) /\ "
				#"(yb_op P L (sxd_op (sx_bStore Y C B)) H M W O J /\ abl_cont N X V E Ls T (sx_arg1 S) H O) -> abl_does N X V E Ls T (bl_op S (sx_bStore Y C B)) r k")
			(let* ((type (λ path (apply pth (append '(anl anl) path)))) (now (λ path (apply pth (append '(anl anr anl anr) path)))) (nY (type 'anl)) (nC (type 'anr 'anl)) (nB (type 'anr 'anr)) (num (λ (p) `(Lsyl natvNat ,p)))
					(inv `(Lsyl (!! abl_invStore a b) (iand (iand (iand ,(num nY) ,(num nC)) ,(num nB)) (mpbid (Lsyl abl_opOf (La1i sxd_opStore)) ,(pth 'anr 'anl)))))
					(octets (mp* 'abs_octetsT nC (fst (mp* 'abs_boolT `(Lsyl ab_octetsTy ,nC) `(mEqTrd (opsSym (La1i abs_fopStore)) ,(pth 'anl 'anr 'anr 'anr))))))
					# in the context with the step's a and b
					(has (λ (type set at) `(Lsyl anr (Lsyl abl_knownAt (iand (Lsyl ,(now 'anl 'anl) anl) (iand (iand (Lsyl ,type anl) (iand ,set (La1i xSetS))) ,at))))))
					(has-p (has nY `(La1i ,word-type) (pth 'anr 'anl))) (store (pth 'anr 'anr 'anr))
					(has-v (has nB `(Lsyl (!! abpD_prSetS c d e) (iand (La1i (xSetN pZeroNat)) (Lsyl abpD_natSet (sylc pMulNat (La1i ,(nat 8)) (Lsyl ,(num nC) anl))))) (pth 'anr 'anr 'anl)))
					# and behind the store: the image is that of the code itself
					(g (up 3)) (spare (pth 'anl 'anr 'anl))
					(keeps `(Lsyl abl_storeKeeps (iand (iand (Lsyl ,octets ,g) (iand (Lsyl ,(pth has-p 'anl 'anl) ,(up 2)) (Lsyl ,(now 'anr 'anl 'anr) ,g))) (iand (Lsyl ,store ,(up 2)) ,(pth 'anl 'anr 'anr))))))
				`(Lmpd ,(snd inv) (!! opsElim a (!! opsElim b (exp (!! abl_opStore s m
					(iand (iand ,has-p ,has-v) (Lsyl ,octets anl))
					(iand (Lsyl ,(now 'anr 'anl 'anr) anl) ,store)
					(abl_doesAsk (Lsyl (!! abl_contAt p q) (iand (Lsyl ,(pth 'anr 'anr) ,g)
						(iand (iand (Lsyl abl_knownRax (iand (iand (Lsyl ,(now 'anl 'anl) ,g) ,spare) ,(snd keeps))) (Lsyl abl_wordsRax (iand (Lsyl ,(now 'anl 'anr) ,g) ,spare)))
							(iand (iand ,(pth 'anr 'anl 'anl) ,(fst keeps)) (Lmpd (Lsyl ,(now 'anr 'anr) ,g) (Lsyl abl_spareRax ,spare))))))))))))))

		# -- Forgetting

		(def F abl_less ((M O class) (dummy i o set)) wff "A. i A. o (bytes_at O i o -> bytes_at M i o)")
		(theorem F abl_lessIs ((M O class) (bound i o set)) "abl_less M O <-> A. i A. o (bytes_at O i o -> bytes_at M i o)" 'biid)
		(theorem F abl_lessOf ((M A B class)) "A = B -> (abl_less M A <-> abl_less M B)" '(:steps (by congr)))
		(theorem F abl_lessCut ((M A X class) (bound i o j m set)) "abl_less M (seq_write M A (bytes_slice M A X) X)"
			'(ax_mp tru (Lsyl (bi2i (!! abl_lessIs i o)) (!! iald i (!! iald o (La1i (!! abp_fgSub j m)))))))
		(theorem F pub abl_forgetSame ((M A X class) (bound n w j b i o m set) (hm "xSet M"))
			#"pNat A /\ mem_raw_writable M A X -> E. n (mem_raw_forgetRel M A X n /\ abl_less M n)"
			(let ((octets '(iand (mpbird (Lsyl abp_fgSeqC anr) (Lsyl anr (Lsyl anl anl))) (mEqTrd (Lsyl anr anl) (opsSym (Lsyl abp_fgWrC anr))))))
				`(Lmpd (sylc (!! abp_writeSet j b hm) anl (Lsyl (!! abp_fgFin j b w) anr)) (!! eximd n (exp (iand
					(iand (Lsyl anr anl) (Lmpd (Lsyl bytes_materialize (Lsyl anr anl)) (!! eximd w (exp ,octets))))
					(mpbird (Lsyl abl_lessOf anr) (La1i (!! abl_lessCut i o j m)))))))))
		(theorem F abl_memLess ((N K M O class) (bound i o set)) #"abp_mem N K M /\ abl_less M O -> abp_mem N K O"
			(with-dummies (p q) '(iand (Lsyl anl anl) (!! iald i (!! iald o (exp (Lmpd
				(Lmpd anr (Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl (bi1i (!! abl_lessIs i o)) (Lsyl anr anl)))))
				(Lsyl (!! eal o) (Lsyl (!! eal i) (Lsyl anr (Lsyl anl anl)))))))))))
		(theorem F pub abl_runForget ((N X V E Ls T S H M O Y C class) (r k set))
			#"(abl_now N V Ls (sx_arg1 S) H M r k /\ abl_less M O) /\ abl_cont N X V E Ls T (sx_arg1 S) H O -> abl_does N X V E Ls T (bl_op S (sx_bForget Y C)) r k"
			(let ((mem (pth 'anl 'anl 'anr)))
				`(mpbird (Lsyl abl_letOf (La1i abl_opForget)) (Lsyl (!! abl_contAt p q) (iand anr
					(iand ,(pth 'anl 'anl 'anl) (iand (iand ,(pth mem 'anl 'anl) (Lsyl (!! abl_memLess i o) (iand ,(pth mem 'anl 'anr) (Lsyl anr anl)))) ,(pth mem 'anr))))))))
))
