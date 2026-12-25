# The ELF's start: its memory and registers in the relation of the simulation
(define-library (backend amd64-bootstrap proof start)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof rel) F) backend/amd64-bootstrap/proof/rel:)
		(prefix (only (backend amd64-bootstrap proof frame) F) backend/amd64-bootstrap/proof/frame:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:)
		(prefix (only (logic word arith sum) F) logic/word/arith/sum:)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/start"))
		(import-unit F backend/amd64-bootstrap/proof/rel:F)
		(import-unit F backend/amd64-bootstrap/proof/frame:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		(import-unit F logic/word/arith/sum:F)
		(define n-img (bkM-nat 4194304))
		(define n-seg (bkM-nat elf-cells))
		(define n-len (bkM-nat 65536))
		(define word-mod 18446744073709551616)
		(theorem F abp_stNoEdge ((i b set)) #"~ bytes_at mz i b"
			'(!! nexi t @ mt anr mNoBits))
		(theorem F abp_stFunZ ((bound i o p set)) #"A. i A. o A. p (bytes_at mz i o -> bytes_at mz i p -> o = p)"
			'(!! ax_gen i @ !! ax_gen o @ !! ax_gen p @ absurd abp_stNoEdge))
		(theorem F abp_stRepC ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @
				ibid (exp @ mEqTrd anr anl) (exp @ mEqTrd anr (opsSym anl))))
		(theorem F abp_stRep () #"seq_of (seq_rep mz u10000) u10000 seq_octets"
			`(ax_mp ,n-len @ !! opsUse z (La1i emptySet) @ mpbid (Lsyl seq_ofCong (Lsyl abp_stRepC (Lsyl mZeroBridge anr)))
				(sylc seq_repSeq anl @ Lsyl (bi2i seq_octetsAt) @ iand (Lsyl finiteZero anr)
					(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i ,(bkM-lt 0 256))))))
		(theorem F abp_stSlice ((G wff))
			#"G -> bytes_slice (seq_write mz elf_cells (seq_rep mz u10000) u10000) elf_cells u10000 = seq_rep mz u10000"
			`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(seq_writeSliceAt (La1i abp_stRep) (La1i ,n-seg)) (La1i seq_repAt)))
		(theorem F abp_stFin ((W K class) (bound j b set))
			#"seq_of W K seq_octets -> A. j A. b (bytes_at W j b -> finiteNat b)"
			'(!! iald j @ !! iald b @ exp @ Lsyl anl @ Lsyl (bi1i seq_octetsAt) @ Lsyl anr @ sylc seq_bound anl anr))
		(theorem F abp_stFunW ((S A W K V class) (bound i o p set))
			#"pNat A /\ seq_of W K V -> A. i A. o A. p (bytes_at S i o -> bytes_at S i p -> o = p) -> A. i A. o A. p (bytes_at (seq_write S A W K) i o -> bytes_at (seq_write S A W K) i p -> o = p)"
			(let* ((h (λ (s) `(Lsyl ,s @ Lsyl anl anll)))
					(win (λ (at) `(mpbid (Lmpd anrr @ sylc seq_writeIn (anwl ,(h 'anl)) anrl) (anwl ,at)))))
				`(!! alimd i @ !! alimd o @ !! alimd p @ exp @ exp @ exp @ casesd
					(!! opsElim k @ exp @ Lsyl (bi2i mSetEq) @ Lmpd ,(win 'anr) @ sylc seq_unique (anwl ,(h 'anr))
						,(win 'anlr))
					(exp @ Lmpd (mpbid (Lsyl seq_writeOut anr) (anwl anr)) @
						Lmpd (mpbid (Lsyl seq_writeOut anr) (anwl anlr)) (Lsyl anr @ Lsyl anll anl)))))
		(define xs-oct '(Lsyl (bi1i seq_bytes) anll))
		(define top (+ elf-cells 65536))
		# ~ paLT u400000 (pAdd elf_cells u10000)
		(define top-low `(mtbir (ordLtCongR ,(bkM-add elf-cells 65536)) (mtbir (word_ltCongL (Teqcom ,(bkM-add top (- 4194304 top))))
			(ordAddNot ,(bkM-nat top) ,(bkM-nat (- 4194304 top))))))
		(theorem F pub abp_startMem ((X class))
			#"elf_file X -> abp_mem (x_len X) (elf_memory X) mz"
			(let* ((keep `(Lmpd (Lsyl orr (La1i ,top-low)) (sylc abp_sliceKeep (La1i ,n-img) (La1i ,n-seg))))
					(read `(Lsyl (bi2i seq_bytes) @ mpbird (Lsyl seq_ofCong (mEqTrd ,keep abp_stSlice)) (La1i abp_stRep)))
					(fun0 `(ax_mp abp_stFunZ @ ax_mp (iani ,n-seg abp_stRep) abp_stFunW))
					(fun `(Lmpd (La1i ,fun0) @ Lsyl (!! abp_stFunW i o p) (iand (La1i ,n-img) ,xs-oct))))
				`(iand (iand ,read ,fun) (La1i @ !! ax_gen i @ !! ax_gen o @ absurd abp_stNoEdge))))
		(theorem F abp_stWordC ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F abp_stEmptyReg ((J class)) #"x_reg mz J = mz"
			'(!! ax_gen k @ ibii
				(Lsyl (!! eex i @ !! eex b @ Lsyl (absurd abp_stNoEdge) anlr) (bi1i (!! xAtBit i b)))
				(absurd mNoBits)))
		(theorem F abp_stEntry () #"x_word elf_entry"
			`(mpbir (abp_stWordC @ Teqtr (Taddeq2 @ Teqtr (Taddeq2 ,(bkM-add 32 16)) ,(bkM-add 128 48)) ,(bkM-add 4194304 176))
				(iani ,(bkM-nat 4194480) ,(bkM-lt 4194480 word-mod))))
		(theorem F pub abp_startState ((X class))
			#"elf_file X -> x_state X elf_entry mz"
			`(iand (iand anll (La1i abp_stEntry))
				(La1i @ !! ax_gen j @ La1i @ mpbir (abp_stWordC abp_stEmptyReg) (iani pZeroNat ,(bkM-lt 0 word-mod)))))
		(theorem F pub abp_startSet ((X class))
			#"elf_file X -> xSet (elf_memory X)"
			`(Lmpd (Lsyl (!! abp_stFin j b) ,xs-oct) @ Lsyl (!! abp_writeSet j b @ ax_mp (ax_mp abp_stRep abp_stFin) @
				ax_mp ,n-seg (!! abp_writeSet j b (xSetN pZeroNat))) (La1i ,n-img)))))
