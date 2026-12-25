# The 2 banks of 4096 cells
(define-library (backend amd64-baseline proof cells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-nat bkM-mul bkM-add bkM-lt)
		(only (bootstrap sx lib context) mp* tr)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (backend amd64-bootstrap proof prog) in-seg)
		(prefix (only (backend amd64-bootstrap proof prog) F) backend/amd64-bootstrap/proof/prog:)
		(prefix (only (backend amd64-baseline proof cellop) F) backend/amd64-baseline/proof/cellop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/cells"))
		(import-unit F backend/amd64-bootstrap/proof/prog:F)
		(import-unit F backend/amd64-baseline/proof/cellop:F)
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (cell-nat y) `(sylc pAddNat ,(n elf-cells) (sylc pMulNat ,(n 8) ,y)))

		(theorem F pub abl_cellIn ((Y class))
			#"pNat Y /\ paLT Y u2000 -> ~ paLT (abp_cell Y) elf_cells /\ ~ paLT (pAdd elf_cells u10000) (pAdd (abp_cell Y) u8)"
			`(iand (sylc ordAddNot ,(n elf-cells) (sylc pMulNat ,(n 8) anl))
				(mpbid (noteqd (Lsyl word_ltCongL (La1i (Taddeq2 ,(bkM-mul 8 #x2000))))) (abp_cellLt ,(n #x2000) anl anr))))
		(theorem F pub abl_cellLow ((Y class)) #"pNat Y /\ paLT Y u2000 -> paLT (abp_cell Y) u80000000"
			(let* ((nC (cell-nat 'anl)) (nE `(sylc pAddNat ,nC ,(n 8))) (nT `(sylc pAddNat ,(n elf-cells) ,(n #x10000))))
				`(Lmpd (La1i ,(bkM-lt (+ elf-cells #x10000) #x80000000)) (Lmpd (mpbid (Lsyl ordLtCongR (La1i ,(bkM-add elf-cells #x10000)))
						(abp_ltLe ,nC ,nE ,nT (mpbid (Lsyl word_ltCongL (Dadd02 ,nC)) (Lmpd (La1i ,(bkM-lt 0 8)) (sylc ordAddL (La1i pZeroNat) ,nC))) (Lsyl anr abl_cellIn)))
					(Lsyl ordTrans ,nC)))))
		(theorem F pub abl_cellApart ((X Y class))
			#"(pNat X /\ pNat Y) /\ ~ X = Y -> ~ paLT (abp_cell X) (pAdd (abp_cell Y) u8) \/ ~ paLT (abp_cell Y) (pAdd (abp_cell X) u8)"
			(let ((nX (pth 'anl 'anl)) (nY (pth 'anl 'anr)))
				`(Lmpd (sylc word_compare ,nX ,nY) (eord
					(exp (Lmpd (bytes_leCases (Lsyl ,nY anl) anr) (eord
						(exp (sylc absurd (Lsyl anr (Lsyl anl anl)) (opsSym anr)))
						(exp (orld (abp_cellLt (Lsyl ,nX ,(up 2)) (Lsyl ,nY ,(up 2)) anr))))))
					(exp (orrd (abp_cellLt (Lsyl ,nY anl) (Lsyl ,nX anl) anr)))))))
		(theorem F pub abl_cellGet ((K Y X M class))
			#"pNat Y /\ mem_raw_storeRel K (abp_cell Y) u8 X M -> mem_raw_loadRel M (abp_cell Y) u8 X"
			`(sylc mem_raw_storeLoad ,(cell-nat 'anl) anr))
		(theorem F pub abl_cellKeep ((K Y X M Z U class))
			#"((pNat Y /\ pNat Z) /\ ~ Z = Y) /\ mem_raw_storeRel K (abp_cell Y) u8 X M -> mem_raw_loadRel K (abp_cell Z) u8 U -> mem_raw_loadRel M (abp_cell Z) u8 U"
			(let ((nY (pth 'anl 'anl 'anl)) (nZ (pth 'anl 'anl 'anr)))
				(mp* 'abp_loadKeep (cell-nat nY) (cell-nat nZ) `(Lsyl abl_cellApart (iand (iand ,nZ ,nY) ,(pth 'anl 'anr))) 'anr)))
		(theorem F pub abl_cellPut ((N Y X class) (k set) (bound m set))
			#"((pNat Y /\ paLT Y u2000) /\ x_word X) /\ (mem_raw_readable k elf_cells u10000 /\ (pNat N /\ ~ paLT elf_codeEnd (pAdd u400000 N))) -> E. m mem_raw_storeRel (elf_data k N) (abp_cell Y) u8 X m"
			(let* ((nC (cell-nat (pth 'anl 'anl 'anl))) (in `(Lsyl abl_cellIn ,(pth 'anl 'anl))))
				`(Lmpd ,(mp* '(!! abp_winStore l) (pth 'anr 'anl) nC in `(Lsyl abp_wordBits ,(pth 'anl 'anr)))
					(Lsyl (!! abl_dataStores ii l m) (iand ,(in-seg (pth 'anr 'anr) nC (snd in)) ,nC)))))))
