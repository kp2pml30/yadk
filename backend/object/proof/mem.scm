# The memory of the output is that of the program and the arena: what 1 of them does leaves the other as it is
(define-library (backend object proof mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas congr-name)
		(backend object proof tac)
		(prefix (only (backend amd64-bootstrap proof frame) F) backend/amd64-bootstrap/proof/frame:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/mem"))
		(import-unit F backend/amd64-bootstrap/proof/frame:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		(def F obl_split ((N M W class) (dummy i b set)) wff
			#"A. i (A. b (bytes_at N i b <-> bytes_at M i b \/ bytes_at W i b) /\ ~ (E. b bytes_at M i b /\ E. b bytes_at W i b))")
		(def F obl_apart ((W A K class) (dummy i b set)) wff #"A. i (seq_win A K i -> ~ E. b bytes_at W i b)")
		(def F obl_free ((N A K class) (dummy i b set)) wff #"A. i A. b (bytes_at N i b -> ~ seq_win A K i)")
		(define F (congr-lemmas F '((obl_split 3 #t) (linux_amd64_readEvent 4 #f) (linux_amd64_writeEvent 3 #f))))
		(theorem F obl_apartAt ((W A K class) (bound i b set)) #"obl_apart W A K -> seq_win A K i -> ~ E. b bytes_at W i b"
			'(!! eal i))
		(theorem F obl_freeAt ((N A K class) (bound i b set)) #"obl_free N A K -> bytes_at N i b -> ~ seq_win A K i"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F obl_at ((N M W class) (bound i b set))
			#"obl_split N M W -> (bytes_at N i b <-> bytes_at M i b \/ bytes_at W i b) /\ ~ (E. b bytes_at M i b /\ E. b bytes_at W i b)"
			'(Lsyl (iand (Lsyl (!! eal b) anl) anr) (!! eal i)))
		(theorem F pub obl_splitSym ((N M W class)) #"obl_split N M W -> obl_split N W M"
			'(!! iald i @ iand
				(!! iald b @ bitrd (Lsyl anl obl_at) (La1i orcomb))
				(mtd (Lsyl anr (!! obl_at i b)) (La1i ancom))))
		# where `M` has an octet
		(theorem F obl_only ((N M W class) (bound i b set))
			#"obl_split N M W /\ E. b bytes_at M i b -> (bytes_at N i b <-> bytes_at M i b)"
			'(bitrd (Lsyl anl (Lsyl obl_at anl)) @ ibid
				(eord idd (exp @ sylc absurd (Lsyl anr (Lsyl obl_at anll)) (iand anlr (Lsyl (!! iex b) anr)))) (La1i orl)))
		(theorem F obl_has ((M A K class) (bound i j b set))
			#"(pNat A /\ bytes_seq (bytes_slice M A K) K) /\ (word_below K i /\ pAdd A i = j) -> E. b bytes_at M j b"
			'(Lmpd (sylc (!! seq_total b) (Lsyl (bi1i seq_bytes) anlr) anrl) @ !! eximd b @ bi1d (abp_ix anrl anrr)))
		(theorem F pub obl_sliceIn ((N M W A K class))
			#"obl_split N M W /\ pNat A -> bytes_seq (bytes_slice M A K) K -> bytes_slice N A K = bytes_slice M A K"
			'(exp @ !! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @
				bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt j))) (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt j)))
					(exp @ !! opsUseNat j (sylc pAddNat (Lsyl anlr anl) (word_belowNat anr)) @
						bitrd (abp_ix anlr (opsSym anrr)) @ bitrd
						(Lsyl obl_only @ iand (Lsyl anll anll)
							(Lsyl (!! obl_has i) @ iand (iand (Lsyl anlr anll) (Lsyl anr anll)) (iand anlr (opsSym anrr))))
						(Lsyl bicom (abp_ix anlr (opsSym anrr)))))
				(La1i (!! bytes_sliceAt j))))
		# In the 2nd context `W` has an octet at i, so i is out of the window
		(define wr '(!! seq_writeAt j))
		(define out '(Lsyl Lcon2 (Lsyl (!! obl_apartAt i b) anr)))
		(theorem F obl_outAt ((M A V K class) (i set) (bound b set))
			#"~ seq_win A K i -> E. b bytes_at (seq_write M A V K) i b -> E. b bytes_at M i b"
			`(!! eximd b @ exp @ Lmpd (Lsyl (bi1i ,wr) anr) @
				eord (exp @ sylc absurd anll (Lsyl (!! eximi j anl) anr)) (La1i anr)))
		(theorem F pub obl_writeIn ((N M W A V K class))
			#"obl_split N M W -> obl_apart W A K -> obl_split (seq_write N A V K) (seq_write M A V K) W"
			`(exp @ !! iald i @ iand
				(!! iald b @ bitrd (La1i ,wr) @ syl6bbr (oreq1i ,wr) @ ibid
					(eord (La1i (Lsyl orl orl))
						(exp @ Lmpd (mpbid (Lsyl anl (Lsyl obl_at anll)) anrr) @ eord (exp @ orld @ orrd @ iand (Lsyl anl anlr) anr) (La1i orr)))
					(eord
						(orim2d (exp @ iand anrl (mpbird (Lsyl anl (Lsyl obl_at anll)) (orld anrr))))
						(exp @ orrd @ iand (Lmpd (Lsyl (!! iex b) anr) (Lsyl ,out anl)) (mpbird (Lsyl anl (Lsyl obl_at anll)) (orrd anr)))))
				(mtd (Lsyl anr (Lsyl (!! obl_at i b) anl))
					(exp @ iand (sylc obl_outAt (Lmpd anrr (Lsyl ,out anl)) anrl) anrr))))
		(theorem F pub obl_winIn ((N M W A K class))
			#"obl_split N M W /\ pNat A -> bytes_seq (bytes_slice M A K) K -> obl_apart W A K"
			`(exp @ !! iald i @ exp @ mtd (Lsyl anr (Lsyl (!! obl_at i b) (Lsyl anll anl))) @ exp @ iand
				(Lmpd anlr @ !! opsElim j @ exp @ Lsyl (!! obl_has j i b)
					(iand (iand ,(pth 'Lid 'anl 'anl 'anl 'anl 'anr) ,(pth 'Lid 'anl 'anl 'anl 'anr)) anr)) anr))
		(theorem F pub obl_winFree ((N M W A K class)) #"obl_split N M W -> obl_free N A K -> obl_apart W A K"
			'(exp @ !! iald i @ exp @ !! nexd b @ mtd (Lsyl notnot1 anr) @ exp @
				Lmpd (mpbird (Lsyl anl (Lsyl obl_at (Lsyl anll anl))) (orrd anr)) (Lsyl (!! obl_freeAt i b) (Lsyl anlr anl))))
		(theorem F obl_freeIn ((N M W A K class)) #"obl_split N M W -> obl_free N A K -> obl_free M A K"
			'(exp @ !! iald i @ !! iald b @ exp @
				Lmpd (mpbird (Lsyl anl (Lsyl obl_at anll)) (orld anr)) (Lsyl (!! obl_freeAt i b) anlr)))

		# The ops of the program. The context is that its memory is split and that it has the window
		(define same-window '(imp obl_sliceIn))
		(define same-seq `(Lsyl xSeqC ,same-window))
		(theorem F pub obl_readable ((N M W A K class)) #"obl_split N M W /\ pNat A -> mem_raw_readable M A K -> mem_raw_readable N A K"
			`(exp @ mpbird ,same-seq anr))
		(theorem F pub obl_loadIn ((N M W A K X class))
			#"obl_split N M W /\ pNat A -> mem_raw_readable M A K -> (mem_raw_loadRel N A K X <-> mem_raw_loadRel M A K X)"
			`(exp @ aneqd (aneq2d ,same-seq) (aneq2d (Lsyl Teqeq1 ,same-window))))
		(theorem F obl_wrote ((N M W A K V N2 class))
			#"((obl_split N M W /\ pNat A) /\ mem_raw_readable M A K) /\ N2 = seq_write N A V K -> obl_split N2 (seq_write M A V K) W"
			`(mpbird (Lsyl congr_obl_split (iand anr (iand ,same ,same)))
				(sylc obl_writeIn (Lsyl anll anl) (Lsyl (imp obl_winIn) anl))))
		(theorem F pub obl_storeIn ((N M W A K X N2 class))
			#"obl_split N M W /\ pNat A -> mem_raw_writable M A K -> mem_raw_storeRel N A K X N2 -> mem_raw_storeRel M A K X (seq_write M A (mem_raw_le K X) K) /\ obl_split N2 (seq_write M A (mem_raw_le K X) K) W"
			`(exp @ exp @ iand (iand (iand (Lsyl anll anr) anlr) (iand (Lsyl anrl anr) ,same))
				(Lsyl obl_wrote (iand anl (Lsyl anrr anr)))))
		(theorem F pub obl_forgetIn ((N M W A K N2 class) (bound w set))
			#"obl_split N M W /\ pNat A -> mem_raw_writable M A K -> mem_raw_forgetRel N A K N2 -> E. w (mem_raw_forgetRel M A K (seq_write M A w K) /\ obl_split N2 (seq_write M A w K) W)"
			(named
				`(exp @ exp @ Lmpd (Lsyl anr anr) @ !! eximd w @ exp @ iand
					(iand (Lsyl anlr anl)
						(!! xPut v xSetS @ iand (mpbird (Lsyl xSeqC anr) (Lsyl anrl anl)) (Lsyl congr_seq_write
							(iand ,same (iand ,same (iand (opsSym anr) ,same))))))
					(Lsyl obl_wrote (iand anll anrr)))))
		(theorem F pub obl_readIn ((N M W F A K R N2 E class) (bound w set))
			#"obl_split N M W /\ pNat A -> mem_raw_writable M A K -> linux_amd64_readRel N F A K R N2 E -> E. w (linux_amd64_readRel M F A K R (seq_write M A w K) E /\ obl_split N2 (seq_write M A w K) W)"
			(named
				`(exp @ exp @ Lmpd (Lsyl anr anr) @ !! eximd w @ !! opsElim d @ exp @ iand
					(iand (Lsyl anlr anl)
						(!! xPut v xSetS @ !! xPut e xSetS @ iand
							(iand (mpbird (Lsyl xSeqC anlr) (Lsyl anll ,(at 3 1)))
								(Lsyl congr_seq_write (iand ,same (iand ,same (iand (opsSym anlr) ,same)))))
							(iand
								(mEqTrd (Lsyl anrl ,(at 3 1))
									(Lsyl congr_linux_amd64_readEvent (iand ,same (iand ,same (iand ,same (opsSym anr))))))
								(mpbird
									(oreqd (aneq2d (bitrd (Lsyl Teqeq1 anr)
											(Lsyl Teqeq2 (Lsyl congr_bytes_slice (iand anlr (iand ,same ,same))))))
										(aneq2d (Lsyl Teqeq1 anr)))
									(Lsyl anrr ,(at 3 1))))))
					(Lsyl obl_wrote (iand anll (Lsyl anlr anr))))))
		(theorem F pub obl_writeOut ((N M W F A K R E class))
			#"obl_split N M W /\ pNat A -> mem_raw_readable M A K -> (linux_amd64_writeRel N F A K R E <-> linux_amd64_writeRel M F A K R E)"
			`(exp @ aneqd ,same-seq (aneq1d (Lsyl Teqeq2 (Lsyl congr_linux_amd64_writeEvent (iand ,same (iand ,same-window ,same)))))))
		(theorem F pub obl_mmapIn ((N M W K R N2 class))
			#"obl_split N M W -> linux_amd64_mmapRel N K R N2 -> linux_amd64_mmapRel M K R M /\ obl_split N2 M W \/ linux_amd64_mmapRel M K R (seq_write M R (seq_rep mz K) K) /\ obl_split N2 (seq_write M R (seq_rep mz K) K) W"
			(named
				`(orimd
					(exp @ iand (orld (iand anrl ,same)) (mpbird (Lsyl congr_obl_split (iand anrr (iand ,same ,same))) anl))
					(exp @ iand
						(orrd (iand anrl (iand (sylc obl_freeIn anl (Lsyl anl anrr)) ,same)))
						(mpbird (Lsyl congr_obl_split (iand (Lsyl anr anrr) (iand ,same ,same)))
							(sylc obl_writeIn anl (sylc obl_winFree anl (Lsyl anl anrr))))))))))
