# The memory of the ELF within the code of an op: the slot of a push, the cells, and what stores there keep
(define-library (backend amd64-bootstrap proof mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(prefix (only (backend amd64-bootstrap proof rel) F) backend/amd64-bootstrap/proof/rel:)
		(prefix (only (backend amd64-bootstrap proof frame) F) backend/amd64-bootstrap/proof/frame:)
		(prefix (only (backend amd64-bootstrap proof addr) F) backend/amd64-bootstrap/proof/addr:)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/mem"))
		(import-unit F backend/amd64-bootstrap/proof/rel:F)
		(import-unit F backend/amd64-bootstrap/proof/frame:F)
		(import-unit F backend/amd64-bootstrap/proof/addr:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define n8 (n 8))
		(define nC (n elf-cells))
		(define nM '(La1i word_mod64Nat))
		(define nS `(sylc pAddNat ,nC ,(n #xFFF8)))
		(define (cell-nat y) `(sylc pAddNat ,nC (sylc pMulNat ,n8 ,y)))
		# `abp_slot + 8` and the top of the stack are both elf_cells + 0x10000
		(define top-eq `(Teqcom ,(bkM-add elf-cells #x10000)))
		(define slot-lit `(Teqtr (Taddeq1 ,(bkM-add elf-cells #xFFF8)) ,(bkM-add (+ elf-cells #xFFF8) 8)))
		(define slot-eq `(Teqtr ,slot-lit ,top-eq))
		(theorem F pub abp_loadUniq ((M A K X Y class))
			#"mem_raw_loadRel M A K X -> mem_raw_loadRel M A K Y -> X = Y"
			'(exp @ Lmpd (mEqTrd (opsSym (Lsyl anr (Lsyl anr anl))) (Lsyl anr (Lsyl anr anr))) @
				Lmpd (Lsyl anl (Lsyl anr anr)) @ Lmpd (Lsyl anl (Lsyl anr anl)) @
				Lsyl abpD_leInj (Lsyl abpD_sizeNat (Lsyl anl (Lsyl anl anl)))))
		(def F abp_slot () class
			#"pAdd elf_cells (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))))))")
		(theorem F abp_ltAsym ((G wff) (A B class) (na #"G -> pNat A") (lt #"G -> paLT A B")) #"G -> ~ paLT B A"
			'(mtd (Lsyl ordIrrefl na) (exp @ Lmpd anr @ Lmpd (anwl lt) @ Lsyl ordTrans (anwl na))))
		(theorem F abp_ltLe
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C") (ab #"G -> paLT A B")
				(cb #"G -> ~ paLT C B"))
			#"G -> paLT A C"
			'(Lmpd (sylc word_compare nb nc) @ eord
				(exp @ Lmpd (bytes_leCases (anwl nc) anr) @ eord (exp @ mpbird (Lsyl ordLtCongR anr) (anwll ab))
					(exp @ sylc absurd (anwll cb) anr))
				(exp @ Lmpd anr @ Lmpd (anwl ab) @ Lsyl ordTrans (anwl na))))
		# a wrap of `T + 8` past 2^64 is `K`, so `K` above 8 is absurd
		(theorem F abp_wrapHi
			((G H wff) (T K class) (nt #"G -> pNat T") (lt #"G -> paLT T word_mod64") (nk #"G -> pNat K")
				(e #"G -> pAdd word_mod64 K = pAdd T u8") (l #"G -> paLT u8 K"))
			#"G -> H"
			(let* ((nT8 `(sylc pAddNat nt ,n8))
					(l1 `(mpbird (Lsyl word_ltCongL (Daddcom nt ,n8))
						(mpbird (Lsyl ordLtCongR (Daddcom ,nM ,n8)) (Lmpd lt (sylc ordAddL nt ,n8)))))
					(l2 `(Lmpd l (sylc ordAddL ,n8 ,nM)))
					(l3 `(Lmpd ,l2 (Lmpd ,l1 (Lsyl ordTrans ,nT8)))))
				`(sylc absurd (Lsyl ordIrrefl ,nT8) (mpbid (Lsyl ordLtCongR e) ,l3))))
		(theorem F pub abp_slotIs ((T class))
			#"x_word T -> a64_wrap (pAdd T u8) = pAdd elf_cells u10000 -> T = abp_slot"
			(let* ((nT (λ (d) `(Lsyl anl ,(up d)))) (ltT (λ (d) `(Lsyl anr ,(up d))))
					(nT8 (λ (d) `(sylc pAddNat ,(nT d) ,n8)))
					(eP `(La1i (Teqcom ,top-eq)))
					(lo `(exp @ Lmpd (mEqTrd (Daddcom ,n8 ,(nT 2)) @ mEqTrd (mEqTrd (opsSym (sylc bkM_wrapId ,(nT8 2) anr)) ,(at 2 1)) @
							mEqTrd (La1i (Teqcom ,slot-eq)) (Daddcom ,nS ,n8)) @
						Lmpd ,n8 @ sylc word_cancel ,(nT 2) ,nS))
					# in the 4-deep context of `M + k = T + 8`
					(nk '(Lsyl indNatCv anrl))
					(nk5 '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))
					(l8M `(La1i ,(bkM-lt 8 (expt 2 64))))
					(sc1 `(exp @ Lmpd (bytes_leCases ,nM anr) @ eord (exp @ mpbid (Lsyl ordLtCongR anr) ,l8M)
						(exp @ Lmpd anr @ Lmpd ,l8M @ Lsyl ordTrans ,n8)))
					(sc2 `(exp @ mpbird (Lsyl ordLtCongR (mEqTrd (opsSym (mEqTrd (Lsyl bkM_wrapCong
								(mEqTrd (opsSym (Lsyl anrr anl)) (Daddcom ,nM ,nk5))) (sylc abp_wrapM ,nk5 anr)))
							(mEqTrd ,(at 4 1) ,eP)))
						(La1i ,(bkM-lt 8 (+ elf-cells #x10000)))))
					(hi `(!! opsUse k anr @ abp_wrapHi ,(nT 3) ,(ltT 3) ,nk anrr
						(Lmpd (sylc word_compare ,nk ,nM) @ eord ,sc1 ,sc2))))
				`(exp @ Lmpd (sylc word_compare ,(nT8 1) ,nM) @ eord (exp ,hi) ,lo)))
		(theorem F pub abp_slotUp () #"a64_wrap (pAdd abp_slot u8) = pAdd elf_cells u10000"
			`(Teqtr (bkM_wrapCong ,slot-lit) (Teqtr (bkM_wrapId ,(bkM-nat (+ elf-cells #x10000)) ,(bkM-lt (+ elf-cells #x10000) (expt 2 64))) ,top-eq)))
		(theorem F abp_pushC ((K X K2 R S A B class))
			#"A = B -> (mem_raw_storeRel K A u8 X K2 /\ x_movEffect R S cpu_rsp A <-> mem_raw_storeRel K B u8 X K2 /\ x_movEffect R S cpu_rsp B)"
			(proof (by congr)))
		(theorem F pub abp_pushTop ((K R X K2 S class))
			#"x_reg R cpu_rsp = pAdd elf_cells u10000 -> cpu_push K R X K2 S -> mem_raw_storeRel K abp_slot u8 X K2 /\ x_movEffect R S cpu_rsp abp_slot"
			'(exp @ !! opsUse t anr @ mpbid
				(Lsyl abp_pushC @ Lmpd (mEqTrd (Lsyl anr (Lsyl anl anr)) (Lsyl anl anl)) @ Lsyl abp_slotIs (Lsyl anl (Lsyl anl anr)))
				(Lsyl anr anr)))
		(theorem F pub abp_slotIn () #"~ paLT abp_slot elf_cells /\ ~ paLT (pAdd elf_cells u10000) (pAdd abp_slot u8)"
			`(iani (ordAddNot ,(bkM-nat elf-cells) ,(bkM-nat #xFFF8))
				(mtbir (ordLtCongR ,slot-eq) (ordIrrefl (pAddNat ,(bkM-nat elf-cells) ,(bkM-nat #x10000))))))
		# the end of a cell is below the slot
		(theorem F abp_cellLo ((G wff) (Y class) (ny #"G -> pNat Y") (lt #"G -> paLT Y u1000"))
			#"G -> paLT (pAdd (abp_cell Y) u8) abp_slot"
			(let* ((nY2 '(sylc pAddNat ny ny)) (nY4 `(sylc pAddNat ,nY2 ,nY2)) (nB `(sylc pMulNat ,n8 ny))
					(l3 `(Lmpd (Lmpd (Lmpd lt (sylc ordDouble ny ,(n #x1000))) (sylc ordDouble ,nY2 ,(n #x2000)))
						(sylc ordDouble ,nY4 ,(n #x4000))))
					(lt8 `(mpbird (Lsyl word_ltCongL (Lsyl abp_mul8 ny)) ,l3))
					(a `(Lmpd ,lt8 (sylc ordAddL ,nB ,n8)))
					(b `(mpbird (Lsyl word_ltCongL (Daddcom ,nB ,n8))
						(Lmpd (La1i ,(bkM-lt #x8008 #xFFF8)) (Lmpd (mpbid (Lsyl ordLtCongR (La1i ,(bkM-add 8 #x8000))) ,a)
							(Lsyl ordTrans (sylc pAddNat ,n8 ,nB))))))
					(c `(Lmpd ,b (sylc ordAddL (sylc pAddNat ,nB ,n8) ,nC))))
				`(mpbird (Lsyl word_ltCongL (Daddass ,nC ,nB ,n8)) ,c)))
		(define slot-top `(La1i (ordAddL ,(bkM-nat #xFFF8) ,(bkM-nat elf-cells) ,(bkM-lt #xFFF8 #x10000))))
		(theorem F pub abp_cellIn ((Y class))
			#"pNat Y -> paLT Y u1000 -> ~ paLT (abp_cell Y) elf_cells /\ ~ paLT (pAdd elf_cells u10000) (pAdd (abp_cell Y) u8)"
			(let ((nc8 `(sylc pAddNat ,(cell-nat 'anl) ,n8)))
				`(exp @ iand (sylc ordAddNot ,nC (sylc pMulNat ,n8 anl))
					(abp_ltAsym ,nc8 (Lmpd ,slot-top (Lmpd (abp_cellLo anl anr) (Lsyl ordTrans ,nc8)))))))
		(theorem F pub abp_slotCell ((Y class)) #"pNat Y -> paLT Y u1000 -> ~ paLT abp_slot (pAdd (abp_cell Y) u8)"
			`(exp @ abp_ltAsym (sylc pAddNat ,(cell-nat 'anl) ,n8) (abp_cellLo anl anr)))
		# `Y < X`: the cell of `X` is the cell of `Y`, 8 octets, then `8 d`
		(theorem F abp_cellLt ((G wff) (X Y class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (lt #"G -> paLT Y X"))
			#"G -> ~ paLT (abp_cell X) (pAdd (abp_cell Y) u8)"
			(let* ((nY '(anwl ny)) (nd '(Lsyl indNatCv anrl)) (nB `(sylc pMulNat ,n8 ,nY)) (n8d `(sylc pMulNat ,n8 ,nd))
					(nB8 `(sylc pAddNat ,nB ,n8)) (nC8 `(sylc pAddNat ,(cell-nat nY) ,n8))
					(e1 `(mEqTrd (Tmuleq2d (opsSym anrr)) (mEqTrd (Dmuladd ,n8 (Lsyl pSuccNat ,nY) ,nd)
						(Lsyl Taddeq1 (DmulS2 ,n8 ,nY)))))
					(e2 `(mEqTrd (Taddeq2d ,e1) (mEqTrd (opsSym (Daddass ,nC ,nB8 ,n8d))
						(Lsyl Taddeq1 (opsSym (Daddass ,nC ,nB ,n8)))))))
				`(!! opsUse d lt @ mpbird (noteqd (Lsyl word_ltCongL ,e2)) (sylc ordAddNot ,nC8 ,n8d))))
		(theorem F pub abp_cellCell ((X Y class))
			#"(pNat X /\ paLT X u1000) /\ (pNat Y /\ paLT Y u1000) -> ~ Y = X -> ~ paLT (abp_cell Y) (pAdd (abp_cell X) u8) \/ ~ paLT (abp_cell X) (pAdd (abp_cell Y) u8)"
			(let ((nX '(Lsyl anl (Lsyl anl anl))) (nY '(Lsyl anl (Lsyl anr anl))))
				`(exp @ Lmpd (sylc word_compare ,nY ,nX) @ eord
					(exp @ Lmpd (bytes_leCases (anwl ,nX) anr) @ eord
						(exp @ sylc absurd (Lsyl anr (Lsyl anl anl)) (opsSym anr))
						(exp @ orld @ abp_cellLt (anwll ,nY) (anwll ,nX) anr))
					(exp @ orrd @ abp_cellLt (anwl ,nX) (anwl ,nY) anr))))
		# an octet of the bottom's memory is outside the window, which is in the second segment
		(theorem F abp_octKeep ((N A K X K2 M class) (bound i o set))
			#"(pNat A /\ (~ paLT A elf_cells /\ ~ paLT (pAdd elf_cells u10000) (pAdd A u8))) /\ mem_raw_storeRel K A u8 X K2 -> A. i A. o (bytes_at M i o -> bytes_at K i o /\ ~ abp_frame N i) -> A. i A. o (bytes_at M i o -> bytes_at K2 i o /\ ~ abp_frame N i)"
			(let* ((c '(Lmpd anr (Lsyl anr anl)))
					(h (λ (d) `(Lsyl anl ,(up d)))) (nA (λ (d) `(Lsyl anl ,(h d)))) (win (λ (d) `(Lsyl anr ,(h d))))
					(st `(Lsyl anr ,(up 2)))
					(nj '(Lsyl indNatCv (Lsyl anl anrl))) (e 'anrr)
					(lo `(mtd (Lsyl anl ,(win 4)) (exp @ abp_leLt (anwl ,(nA 4)) (anwl ,nj) (anwl ,e) anr)))
					(ni `(mpbird (Lsyl bNatCong (opsSym ,e)) (sylc pAddNat ,(nA 4) ,nj)))
					(li `(mpbird (Lsyl word_ltCongL (opsSym ,e)) (Lmpd (Lsyl anr anrl) (sylc ordAddL ,nj ,(nA 4)))))
					(hi `(abp_ltLe ,ni (sylc pAddNat ,(nA 4) ,n8) (sylc pAddNat ,nC (La1i ,(bkM-nat #x10000))) ,li
						(Lsyl anr ,(win 4))))
					(nw `(mtd (Lsyl anr ,c) (exp @ !! opsUse j anr @ orrd @ iand ,lo ,hi))))
				`(!! alimd i @ !! alimd o @ exp @ exp @ iand (mpbird (sylc abp_atKeep ,nw ,st) (Lsyl anl ,c)) (Lsyl anr ,c))))
		(theorem F pub abp_memStore ((N K M A X K2 class))
			#"pNat A -> ~ paLT A elf_cells /\ ~ paLT (pAdd elf_cells u10000) (pAdd A u8) -> abp_mem N K M -> mem_raw_storeRel K A u8 X K2 -> abp_mem N K2 M"
			(let ((nA (up 3)) (mem (at 3 2)))
				`(exp @ exp @ exp @ Lmpd ,mem @ animd
					(animd (sylc abp_readKeep ,nA anr) (exp @ Lmpd (anwl anr) @ Lmpd anr @ Lsyl (!! abp_funKeep i o p) (anwl ,nA)))
					(Lsyl (!! abp_octKeep i o) (iand (iand ,nA ,(at 3 1)) anr)))))
		(def F abp_cellsEq ((K K2 class) (dummy y v set)) wff
			#"A. y A. v ((pNat y /\ paLT y u1000) -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel K2 (abp_cell y) u8 v)")
		(def F abp_cellsBut ((K K2 X class) (dummy y v set)) wff
			#"A. y A. v ((pNat y /\ paLT y u1000) -> ~ y = X -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel K2 (abp_cell y) u8 v)")
		(theorem F pub abp_cellsId ((K class)) #"abp_cellsEq K K" '(!! ax_gen y @ !! ax_gen v idd))
		(theorem F pub abp_cellsSlot ((K X K2 class)) #"mem_raw_storeRel K abp_slot u8 X K2 -> abp_cellsEq K K2"
			(let ((ny '(Lsyl anl (Lsyl anr anl))) (ly '(Lsyl anr (Lsyl anr anl))))
				`(!! iald y @ !! iald v @ exp @ exp @ Lmpd anr @ Lmpd ,(up 2) @ Lmpd (orrd (sylc abp_slotCell ,ny ,ly)) @
					sylc abp_loadKeep ,nS ,(cell-nat ny))))
		(theorem F abp_chain ((a b c d wff)) #"(c -> a -> b) -> (c -> b -> d) -> c -> a -> d"
			(let ((b `(Lmpd anr (Lmpd ,(at 3 2) ,(up 3)))))
				`(exp @ exp @ exp @ Lmpd ,b (Lmpd ,(at 3 2) ,(at 3 1)))))
		(theorem F pub abp_cellsTr ((K K2 K3 class)) #"abp_cellsEq K K2 -> abp_cellsEq K2 K3 -> abp_cellsEq K K3"
			'(!! al2imi y @ !! al2imi v abp_chain))
		(theorem F abp_butStore ((k K X V K2 class) (bound y v set))
			#"(pNat X /\ paLT X u1000) /\ mem_raw_storeRel K (abp_cell X) u8 V K2 -> abp_cellsEq k K -> abp_cellsBut k K2 X"
			(let* ((hX `(Lsyl anl ,(up 4))) (st `(Lsyl anr ,(up 4)))
					(lk `(Lmpd anr (Lmpd ,(at 4 2) ,(at 4 1))))
					(dj `(Lmpd ,(at 4 3) (Lsyl abp_cellCell (iand ,hX ,(at 4 2))))))
				`(!! alimd y @ !! alimd v @ exp @ exp @ exp @ exp @ Lmpd ,lk @ Lmpd ,st @ Lmpd ,dj @
					sylc abp_loadKeep ,(cell-nat `(Lsyl anl ,hX)) ,(cell-nat `(Lsyl anl ,(at 4 2))))))
		(theorem F pub abp_cellsPut ((k K X V K2 class))
			#"pNat X /\ paLT X u1000 -> abp_cellsEq k K -> mem_raw_storeRel K (abp_cell X) u8 V K2 -> abp_cellsBut k K2 X /\ mem_raw_loadRel K2 (abp_cell X) u8 V"
			`(exp @ exp @ iand (Lmpd ,(at 2 1) (Lsyl (!! abp_butStore y v) (iand ,(up 2) anr)))
				(sylc mem_raw_storeLoad ,(cell-nat `(Lsyl anl ,(up 2))) anr)))))
