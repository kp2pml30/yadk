# The memory of read and write: a window that the bottom has is apart from the frame, so a write there keeps it
(define-library (backend amd64-bootstrap proof scmem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(prefix (only (backend amd64-bootstrap proof mem) F) backend/amd64-bootstrap/proof/mem:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/scmem"))
		(import-unit F backend/amd64-bootstrap/proof/mem:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		(define (n k) `(La1i ,(bkM-nat k)))
		(define nC (n elf-cells))
		(define nTop `(sylc pAddNat ,nC ,(n #x10000)))
		(define (cell-nat y) `(sylc pAddNat ,nC (sylc pMulNat ,(n 8) ,y)))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		(theorem F pub abp_scOut ((N K M A L class) (bound i set))
			#"mem_raw_readable M A L -> abp_mem N K M -> seq_win A L i -> ~ abp_frame N i"
			(let* ((sl '(mpbid (Lsyl bytes_sliceIndex (Lsyl anrr anl)) anr))
					(mf '(Lsyl (!! eal b) @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anlr anl)))
				(with-dummies (p)
					`(exp @ Lcom12 @ !! eex j @ Lcom12 @ exp @
						!! opsUse b (sylc (!! seq_total b) (Lsyl (bi1i seq_bytes) anll) anrl) @
						Lsyl anr @ Lmpd (Lsyl anr ,sl) ,mf))))
		(theorem F pub abp_scKeep ((N K M A L W class) (o set) (bound i set))
			#"mem_raw_readable M A L -> abp_mem N K M -> abp_frame N i -> (bytes_at (seq_write K A W L) i o <-> bytes_at K i o)"
			'(exp @ exp @ Lsyl seq_writeOut @ mt2d anr (sylc abp_scOut anll anlr)))
		# a write to such a window keeps a window `B`, `J` of the frame
		(theorem F abp_scSliceG ((G wff) (N K M A L W B J class) (bound i j set) (rd #"G -> mem_raw_readable M A L")
				(mm #"G -> abp_mem N K M") (nb #"G -> pNat B") (hw #"G -> word_below J i -> pAdd B i = j -> abp_frame N j"))
			#"G -> bytes_slice (seq_write K A W L) B J = bytes_slice K B J"
			(let* ((g '(Lsyl anl anl))
					(fr `(Lmpd (opsSym anrr) (Lmpd anlr (Lsyl hw ,g))))
					(keep `(Lmpd ,fr (sylc abp_scKeep (Lsyl rd ,g) (Lsyl mm ,g))))
					(x `(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q)))
						(exp @ !! opsUseNat j (sylc pAddNat (anwl nb) (word_belowNat anr)) @
							bitrd (abp_ix anlr (opsSym anrr)) @ bitrd ,keep (Lsyl bicom (abp_ix anlr (opsSym anrr)))))))
				`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @
					bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd ,x (La1i (!! bytes_sliceAt j)))))
		(theorem F pub abp_scWin2 ((N B J class) (bound i j set))
			#"pNat B -> pNat J -> ~ paLT B elf_cells -> ~ paLT (pAdd elf_cells u10000) (pAdd B J) -> A. i A. j (word_below J i -> pAdd B i = j -> abp_frame N j)"
			(let* ((g '(Lsyl anl anl))
					(nB `(Lsyl anll (Lsyl anl ,g))) (nJ `(Lsyl anlr (Lsyl anl ,g)))
					(lo `(Lsyl anr (Lsyl anl ,g))) (hi `(Lsyl anr ,g))
					(ni '(word_belowNat anlr))
					(lt1 `(Lmpd (Lsyl anr anlr) (sylc ordAddL ,ni ,nB)))
					(hiP `(abp_ltLe (sylc pAddNat ,nB ,ni) (sylc pAddNat ,nB ,nJ) ,nTop ,lt1 ,hi))
					(HI `(mpbid (Lsyl word_ltCongL anr) ,hiP))
					(LO `(mtd ,lo (exp @ abp_leLt (anwl ,nB) (anwl ,ni) (anwl anr) anr))))
				`(exp @ exp @ exp @ !! iald i @ !! iald j @ exp @ exp @ orrd @ iand ,LO ,HI)))
		(theorem F pub abp_scSeg ((N class) (bound i j set))
			#"A. i A. j (word_below u10000 i -> pAdd elf_cells i = j -> abp_frame N j)"
			(let ((c (bkM-nat elf-cells)) (t `(ax_mp ,(bkM-nat #x10000) (ax_mp ,(bkM-nat elf-cells) pAddNat))))
				`(ax_mp (ax_mp ,t ordIrrefl) (ax_mp (ax_mp ,c ordIrrefl) (ax_mp ,(bkM-nat #x10000) (ax_mp ,c (!! abp_scWin2 i j)))))))
		(theorem F pub abp_scCellW ((N Y class) (bound i j set))
			#"pNat Y -> paLT Y u1000 -> A. i A. j (word_below u8 i -> pAdd (abp_cell Y) i = j -> abp_frame N j)"
			(let ((ci '(sylc abp_cellIn anl anr)))
				`(exp @ Lmpd (Lsyl anr ,ci) @ Lmpd (Lsyl anl ,ci) @ Lmpd ,(n 8) @ Lsyl (!! abp_scWin2 i j) ,(cell-nat 'anl))))
		(theorem F pub abp_scImgW ((N class) (bound i j set))
			#"A. i A. j (word_below N i -> pAdd u400000 i = j -> abp_frame N j)"
			(let* ((n4 (n #x400000)) (ni '(word_belowNat anl))
					(LO `(mpbid (noteqd (Lsyl word_ltCongL anr)) (sylc ordAddNot ,n4 ,ni)))
					(HI `(mpbid (Lsyl word_ltCongL anr) (Lmpd (Lsyl anr anl) (sylc ordAddL ,ni ,n4)))))
				`(!! ax_gen i @ !! ax_gen j @ exp @ orld @ iand ,LO ,HI)))
		(theorem F pub abp_scCells ((N K M A L W class))
			#"mem_raw_readable M A L -> abp_mem N K M -> abp_cellsEq K (seq_write K A W L)"
			(let* ((hy '(Lsyl anr anl)) (ny `(Lsyl anl ,hy)) (ly `(Lsyl anr ,hy))
					(hw `(Lsyl (!! eal j) @ Lsyl (!! eal i) @ sylc (!! abp_scCellW i j) ,ny ,ly))
					(e `(!! abp_scSliceG i j (Lsyl anll anl) (Lsyl anlr anl) ,(cell-nat ny) ,hw))
					(ld 'anr))
				`(exp @ !! iald y @ !! iald v @ exp @ exp @
					iand (iand (Lsyl anll ,ld) (mpbird (Lsyl xSeqC ,e) (Lsyl anlr ,ld))) (iand (Lsyl anrl ,ld) (mEqTrd ,e (Lsyl anrr ,ld))))))
		(theorem F pub abp_scMem ((N K M A L W class))
			#"pNat A -> bytes_seq W L -> mem_raw_readable M A L -> abp_mem N K M -> abp_mem N (seq_write K A W L) (seq_write M A W L)"
			(let* (
					# on the hypotheses G0 = ((pNat A /\ W) /\ readable) /\ mem
					(nA '(Lsyl anll anl)) (ws '(Lsyl anlr anl)) (rd '(Lsyl anr anl)) (mem 'anr)
					(on (λ (g p) `(Lsyl ,p ,g)))
					(eseg `(!! abp_scSliceG i j ,rd ,mem ,nC (Lsyl (!! eal j) @ Lsyl (!! eal i) @ La1i (!! abp_scSeg i j))))
					(RD `(mpbird (Lsyl xSeqC ,eseg) (Lsyl anl (Lsyl anl ,mem))))
					# uniqueness, in ((G0 /\ o) /\ p) /\ (j below /\ A + j = i) and in ((G0 /\ o) /\ p) /\ ~ win
					(wi (λ (g) `(Lmpd anrr (Lmpd anrl (Lsyl seq_writeIn ,(on g nA))))))
					(win `(Lsyl (bi2i mSetEq) (Lmpd (mpbid ,(wi '(Lsyl anll anl)) (Lsyl anr anl))
						(sylc bytes_unique ,(on '(Lsyl anll anl) ws) (mpbid ,(wi '(Lsyl anll anl)) (Lsyl anlr anl))))))
					(kuq `(Lsyl (!! eal p) @ Lsyl (!! eal o) @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anl ,(on '(Lsyl anll anl) mem)))
					(nwin `(Lmpd (mpbid (Lsyl seq_writeOut anr) (Lsyl anr anl)) (Lmpd (mpbid (Lsyl seq_writeOut anr) (Lsyl anlr anl)) ,kuq)))
					(UQ `(!! iald i @ !! iald o @ !! iald p @ exp @ exp @ casesd ,(cases '(j) win) (exp ,nwin)))
					# the bottom's octets, in (G0 /\ o) /\ (j below /\ A + j = i) and in (G0 /\ o) /\ ~ win
					(kin `(mpbird ,(wi '(Lsyl anl anl)) (mpbid ,(wi '(Lsyl anl anl)) (Lsyl anr anl))))
					(bin `(exp @ iand (Lmpd anr (anwl ,(cases '(j) kin))) (Lmpd anr (sylc abp_scOut ,(on '(Lsyl anl anl) rd) ,(on '(Lsyl anl anl) mem)))))
					(got `(Lmpd (mpbid (Lsyl seq_writeOut anr) (Lsyl anr anl)) (Lsyl (!! eal o) @ Lsyl (!! eal i) @ Lsyl anr ,(on '(Lsyl anl anl) mem))))
					(bout `(exp @ iand (mpbird (Lsyl seq_writeOut anr) (Lsyl anl ,got)) (Lsyl anr ,got)))
					(BY `(!! iald i @ !! iald o @ exp @ casesd ,bin ,bout)))
				(with-dummies (d1 d2 d3 d4 d5) `(exp @ exp @ exp @ iand (iand ,RD ,UQ) ,BY))))
		(theorem F abp_scSetC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F pub abp_scSliceSet ((M A L class))
			#"bytes_seq (bytes_slice M A L) L -> xSet (bytes_slice M A L)"
			(let* ((ki '(mEqTrd (opsSym (Dadd01 (word_belowNat anll))) anlr))
					(a1 `(!! eex k @ iand (Lsyl lit_fin (mpbid (Lsyl bNatCong ,ki) (word_belowNat anll)))
						(mpbid (Lsyl word_ltCongL ,ki) (Lsyl anr anll))))
					(a2 '(Lsyl (sylc absurd (La1i bytes_emptyAt) Lid) anr))
					(hq `(La1i @ Lsyl (eori ,a1 ,a2) (bi1i (!! seq_writeAt k))))
					(pq '(exp @ Lsyl bicom @ Lmpd (Dadd01 (word_belowNat anr)) @ Lmpd anr @ Lsyl seq_writeIn (La1i pZeroNat)))
					(x `(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) ,hq ,pq))
					(eq `(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @
						bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd ,x (La1i (!! seq_writeAt j))))
					(fin '(!! iald j @ !! iald b @ exp @ Lsyl anl @ Lsyl (bi1i seq_octetsAt) @ Lsyl anr @
						sylc seq_bound (Lsyl (bi1i seq_bytes) anl) anr))
					(xs `(Lmpd ,fin (Lsyl (abp_writeSet (xSetN pZeroNat)) (La1i pZeroNat)))))
				`(mpbird (Lsyl abp_scSetC ,eq) ,xs)))))
