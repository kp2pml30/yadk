# The memory after mmap: the fresh octets are apart from the octets mapped before, so from the frame and the bottom's memory
(define-library (backend amd64-bootstrap proof mmmem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64-bootstrap proof layout) elf-cells)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(prefix (only (backend amd64-bootstrap proof mem) F) backend/amd64-bootstrap/proof/mem:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/mmmem"))
		(import-unit F backend/amd64-bootstrap/proof/mem:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define nM '(La1i word_mod64Nat))
		(def F abp_mmFresh ((K R C class) (dummy y z set)) wff #"A. y A. z (bytes_at K y z -> ~ seq_win R C y)")
		(theorem F abp_mmNatFin ((y set)) #"pNat y -> finiteNat y" '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F abp_mmErrWord ((V class)) #"linux_amd64_error V -> x_word V"
			(with-dummies (e1 e2 e3) '(!! opsUse e anr @ iand (Lsyl anl anl)
				(mpbid (Lsyl ordLtCongR (Lsyl anr anr)) (mpbid (Lsyl word_ltCongL (Lsyl pAdd0 (Lsyl anl anl)))
					(bytes_shiftLt (Lsyl anl anl) (La1i pZeroNat) (Lsyl anr (Lsyl anl anr))))))))
		(theorem F abp_mmLoWord ((V C class)) #"pNat V -> pNat C -> ~ paLT u800000000000 (pAdd V C) -> paLT V word_mod64"
			(let* ((eqV (snd (at 4 4))) (nK `(Lsyl indNatCv ,(fst (at 4 4))))
					(eq `(mEqTrd (Lsyl Taddeq1 (opsSym ,eqV)) (Daddass ,nM ,nK ,(at 4 1))))
					(notlt `(mpbird (noteqd (Lsyl word_ltCongL ,eq)) (sylc ordAddNot ,nM (sylc pAddNat ,nK ,(at 4 1)))))
					(big `(abp_ltLe ,(nat #x800000000000) ,nM (sylc pAddNat ,(up 4) ,(at 4 1)) (La1i ,(bkM-lt #x800000000000 (expt 2 64))) ,notlt)))
				(exps 2 `(Lmpd (sylc word_compare ,(up 2) ,nM) (eord (exp (!! opsUse k anr (sylc absurd ,(at 4 2) ,big))) (exp anr))))))
		(theorem F pub abp_mmWord ((K C V K2 class)) #"pNat C -> linux_amd64_mmapRel K C V K2 -> x_word V"
			(let ((nV '(Lsyl anl (Lsyl anl anr))) (lt '(Lsyl anr (Lsyl anl anr))))
				(with-dummies (i1 b1) `(exp @ Lmpd anr @ eord (exp @ Lsyl abp_mmErrWord (Lsyl anl anr))
					(exp (iand ,nV (Lmpd ,lt (Lmpd anll (Lsyl abp_mmLoWord ,nV)))))))))
		# an index of a window of a memory whose octets are all apart from that of a write reads the same after it
		(theorem F abp_mmSliceAt ((G wff) (S A W K B L class) (i b set)
				(nb #"G -> pNat B") (rd #"G -> mem_raw_readable S B L") (fr #"G -> abp_mmFresh S A K"))
			#"G -> (bytes_at (bytes_slice (seq_write S A W K) B L) i b <-> bytes_at (bytes_slice S B L) i b)"
			'(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q)))
				(exp @ !! opsUseNat y (sylc pAddNat (anwl nb) (word_belowNat anr)) @
					bitrd (abp_ix anlr (opsSym anrr)) @ bitrd
					(Lsyl seq_writeOut @ !! opsUse z (sylc (!! seq_total z) (Lsyl (bi1i seq_bytes) (anwll rd)) anlr) @
						Lmpd (mpbid (abp_ix (Lsyl anlr anl) (opsSym (Lsyl anrr anl))) anr)
							(Lsyl (!! eal z) @ Lsyl (!! eal y) @ Lsyl (anwll fr) anl))
					(Lsyl bicom (abp_ix anlr (opsSym anrr))))))
		(theorem F abp_mmSliceEq ((G wff) (S A W K B L class)
				(nb #"G -> pNat B") (rd #"G -> mem_raw_readable S B L") (fr #"G -> abp_mmFresh S A K"))
			#"G -> bytes_slice (seq_write S A W K) B L = bytes_slice S B L"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt q))) @ bitrd
				(abp_mmSliceAt nb rd fr) (La1i (!! bytes_sliceAt q))))
		# an index in the window of 0s written there reads 0
		(theorem F abp_mmWinRep ((G wff) (K R C class) (i o set) (nr #"G -> pNat R") (w #"G -> seq_win R C i"))
			#"G -> (bytes_at (seq_write K R (seq_rep mz C) C) i o <-> o = mz)"
			'(!! opsUse j w @ bitrd (Lmpd anrr (sylc seq_writeIn (anwl nr) anrl)) @ bitrd (La1i seq_repAt) (Lsyl bian1 anrl)))
		(theorem F abp_mmWinNat ((R C class) (y set)) #"pNat R -> seq_win R C y -> pNat y"
			'(exp @ !! opsUse j anr @ mpbid (Lsyl bNatCong anrr) (sylc pAddNat anll (Lsyl indNatCv (Lsyl anl anrl)))))
		# no context of `alimd` may hold the quantified hypothesis
		(theorem F abp_mmFun ((G wff) (K R C class) (bound i o p set) (nr #"G -> pNat R"))
			#"G -> A. i A. o A. p (bytes_at K i o -> bytes_at K i p -> o = p) -> A. i A. o A. p (bytes_at (seq_write K R (seq_rep mz C) C) i o -> bytes_at (seq_write K R (seq_rep mz C) C) i p -> o = p)"
			(let* ((rep (λ (h) `(mpbid (abp_mmWinRep (Lsyl nr ,(up 4)) ,(at 4 4)) ,h)))
					(win `(exp (mEqTrd ,(rep (at 4 2)) (opsSym ,(rep (at 4 3))))))
					(old (λ (h) `(mpbid (Lsyl seq_writeOut ,(at 4 4)) ,h)))
					(out `(exp (Lmpd ,(old (at 4 3)) (Lmpd ,(old (at 4 2)) ,(at 4 1))))))
				`(!! alimd i @ !! alimd o @ !! alimd p @ exp @ exp @ exp @ casesd ,win ,out)))
		(theorem F abp_mmMemRF ((G wff) (N K M R C class) (bound i o p set)
				(nr #"G -> pNat R") (mem #"G -> abp_mem N K M") (fr #"G -> abp_mmFresh K R C"))
			#"G -> mem_raw_readable (seq_write K R (seq_rep mz C) C) elf_cells u10000 /\ A. i A. o A. p (bytes_at (seq_write K R (seq_rep mz C) C) i o -> bytes_at (seq_write K R (seq_rep mz C) C) i p -> o = p)"
			(let ((rd (fst (fst 'mem))))
				(with-dummies (i1 o1 p1 i2 o2 p2) `(iand (mpbird (Lsyl xSeqC (abp_mmSliceEq ,(nat elf-cells) ,rd fr)) ,rd)
					(Lmpd ,(snd (fst 'mem)) (abp_mmFun nr))))))
		(theorem F abp_mmMemKeep ((N K M R C class))
			#"pNat R -> abp_mem N K M -> abp_mmFresh K R C -> abp_mem N (seq_write K R (seq_rep mz C) C) M"
			(let* ((pk `(Lmpd ,(at 4 4) ,(at 4 3)))
					(nw `(Lmpd ,(fst pk) (Lsyl (!! eal z) (Lsyl (!! eal y) ,(at 4 2))))))
				(with-dummies (p1 p2) (exps 2 `(iand (abp_mmMemRF ,(up 2) ,(at 2 1) ,(at 2 2))
					(Lmpd ,(snd (at 2 1)) (!! alimd y @ !! alimd z @ exp @ exp
						(iand (mpbird (Lsyl seq_writeOut ,nw) ,(fst pk)) ,(snd pk)))))))))
		# `y` is `B + j` for `j` below `L`
		(theorem F abp_mmSub ((G wff) (B L class) (y set) (bound j set) (nb #"G -> pNat B") (nl #"G -> pNat L")
				(ny #"G -> pNat y") (lo #"G -> ~ paLT y B") (hi #"G -> paLT y (pAdd B L)"))
			#"G -> E. j (word_below L j /\ pAdd B j = y)"
			(let* ((l4 (λ (h) `(Lsyl ,h ,(up 4))))
					(nbl `(sylc pAddNat ,(l4 'nb) ,(l4 'nl)))
					(nk '(Lsyl indNatCv anrl))
					(eq `(mEqTrd (Daddass ,(l4 'nb) ,(l4 'nl) ,nk) (mEqTrd (Taddeq2d anrr) ,(snd (at 4 2)))))
					(con `(!! opsUse k anr (sylc absurd (Lsyl ordIrrefl ,nbl) (abp_leLt ,nbl ,nk ,eq ,(l4 'hi)))))
					(kl `(Lmpd (sylc word_compare (Lsyl indNatCv anrl) (anwll nl)) (eord (exp ,con) (exp anr))))
					(le `(Lmpd anr (!! eximd j (exp (iand (iand anrl ,kl) anrr))))))
				`(Lmpd (sylc word_compare ny nb) (eord (exp ,le) (exp (sylc absurd (anwl lo) anr))))))
		# an octet of the fresh window is not in the frame: the second segment is mapped, the image kept
		(theorem F abp_mmOff ((bound y z set) (G (wff y z)) (N K M R C class) (nr #"G -> pNat R") (nn #"G -> pNat N")
				(mem #"G -> abp_mem N K M") (fr #"G -> abp_mmFresh K R C")
				(img #"G -> elf_image (seq_write K R (seq_rep mz C) C) N = elf_image K N") (w #"G -> seq_win R C y")
				(at #"G -> bytes_at (seq_write K R (seq_rep mz C) C) y z"))
			#"G -> ~ abp_frame N y"
			(let* ((ny '(sylc abp_mmWinNat nr w))
					(l (λ (h n) `(Lsyl ,h ,(up n))))
					(off (λ (n d kyz) `(Lmpd ,kyz (Lsyl (!! eal ,n) (Lsyl (!! eal y) ,(l 'fr d))))))
					(sub (λ (b len) `(abp_mmSub ,b ,len ,(l ny 2) (Lsyl anl anr) (Lsyl anr anr))))
					(s2 `(mpbird (abp_ix anrl anrr) ,(l 'at 3)))
					(sk `(mpbid (Lsyl xEdgeC ,(l 'img 3)) ,s2))
					(im `(exp (!! opsUse j ,(sub (nat #x400000) (l 'nn 2))
						,(off 'z 3 `(mpbid (abp_ix anrl anrr) ,sk)))))
					(rd `(Lsyl anl (Lsyl anl ,(l 'mem 3))))
					(sg `(exp (!! opsUse j ,(sub (nat elf-cells) (nat #x10000))
						(!! opsUse o (sylc (!! seq_total o) (Lsyl (bi1i seq_bytes) ,rd) anrl)
							,(off 'o 4 `(mpbid (abp_ix (Lsyl anrl anl) (Lsyl anrr anl)) anr))))))
					(fw `(exp (Lmpd anr (eord ,im ,sg)))))
				(with-dummies (i1 o1 p1) `(mtd (Lsyl (bi1i notnot) w) ,fw))))
		(theorem F abp_mmMemNew ((N K M R C class))
			#"pNat N -> pNat R -> abp_mem N K M -> abp_mmFresh K R C -> elf_image (seq_write K R (seq_rep mz C) C) N = elf_image K N -> abp_mem N (seq_write K R (seq_rep mz C) C) (seq_write M R (seq_rep mz C) C)"
			(let* ((h (λ (i) (at 7 i)))
					(z0 `(mpbid (abp_mmWinRep ,(h 1) ,(h 7)) ,(h 6)))
					(k2 `(mpbird (abp_mmWinRep ,(h 1) ,(h 7)) ,z0))
					(win `(exp (iand ,k2 (abp_mmOff ,(h 1) ,(up 7) ,(h 2) ,(h 3) ,(h 4) ,(h 7) ,k2))))
					(pk `(Lmpd (mpbid (Lsyl seq_writeOut ,(h 7)) ,(h 6)) ,(h 5)))
					(out `(exp (iand (mpbird (Lsyl seq_writeOut ,(h 7)) ,(fst pk)) ,(snd pk)))))
				(with-dummies (p1 p2) (exps 4 `(iand (abp_mmMemRF ,(at 4 1) ,(at 4 2) ,(at 4 3))
					(Lmpd ,(snd (at 4 2)) (!! alimd y @ !! alimd z @ exp @ exp (casesd ,win ,out))))))))
		(define (cell-nat y) `(sylc pAddNat ,(nat elf-cells) (sylc pMulNat ,(nat 8) ,y)))
		(theorem F abp_mmLoad ((K R C W A L X class))
			#"pNat A -> abp_mmFresh K R C -> mem_raw_loadRel K A L X -> mem_raw_loadRel (seq_write K R W C) A L X"
			(let ((e '(abp_mmSliceEq anll (Lsyl anlr anr) anlr)))
				`(exp @ exp @ iand (iand (Lsyl anll anr) (mpbird (Lsyl xSeqC ,e) (Lsyl anlr anr)))
					(iand (Lsyl anrl anr) (mEqTrd ,e (Lsyl anrr anr))))))
		(theorem F abp_mmCells ((K R C W class)) #"abp_mmFresh K R C -> abp_cellsEq K (seq_write K R W C)"
			`(!! iald y @ !! iald v @ exp @ exp @ Lmpd anr @ Lmpd anll @ Lsyl abp_mmLoad ,(cell-nat '(Lsyl anl anlr))))
		(theorem F abp_mmMemC ((N K K2 M M2 class)) #"K = K2 /\ M = M2 -> (abp_mem N K M <-> abp_mem N K2 M2)" (proof (by congr)))
		(theorem F abp_mmCellsC ((K K2 K3 class)) #"K2 = K3 -> (abp_cellsEq K K2 <-> abp_cellsEq K K3)" (proof (by congr)))
		(define same '(La1i mEqId))
		(theorem F pub abp_mmKeep ((N K M C V K2 class))
			#"abp_mem N K M -> linux_amd64_mmapRel K C V K2 -> abp_mem N K2 M /\ abp_cellsEq K K2"
			(let* ((eqK '(Lsyl anr (Lsyl anr anr))) (fr '(Lsyl anl (Lsyl anr anr))) (nV '(Lsyl anl (Lsyl anl anr)))
					(err `(exp (iand (mpbird (Lsyl abp_mmMemC (iand (Lsyl anr anr) ,same)) anll)
						(mpbird (Lsyl abp_mmCellsC (Lsyl anr anr)) (La1i abp_cellsId)))))
					(new `(exp (iand (mpbird (Lsyl abp_mmMemC (iand ,eqK ,same)) (Lmpd ,fr (Lmpd anll (Lsyl abp_mmMemKeep ,nV))))
						(mpbird (Lsyl abp_mmCellsC ,eqK) (Lsyl abp_mmCells ,fr))))))
				(with-dummies (i1 b1) `(exp @ Lmpd anr @ eord ,err ,new))))
		(theorem F abp_mmFreshSub ((N K M R C class)) #"abp_mem N K M -> abp_mmFresh K R C -> abp_mmFresh M R C"
			(let ((kyz '(Lsyl anl (Lmpd anr (Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl anr anll)))))))
				(with-dummies (p1) `(exp @ !! iald y @ !! iald z @ exp @ Lmpd ,kyz (Lsyl (!! eal z) (Lsyl (!! eal y) anlr))))))
		(theorem F abp_mmRepFin ((C class) (bound j b set)) #"A. j A. b (bytes_at (seq_rep mz C) j b -> finiteNat b)"
			'(!! ax_gen j @ !! ax_gen b @ Lsyl abp_mmNatFin @ Lsyl (mpbird (Lsyl bNatCong Lid) (La1i pZeroNat)) @
				Lsyl anr (bi1i seq_repAt)))
		(theorem F abp_mmOutC ((M C V N K2 X Y class))
			#"X = Y -> (linux_amd64_mmapRel M C V X /\ abp_mem N K2 X <-> linux_amd64_mmapRel M C V Y /\ abp_mem N K2 Y)"
			(proof (by congr)))
		(theorem F pub abp_mmBot ((N K C V K2 class) (m set) (bound m2 set))
			#"pNat N -> abp_mem N K m -> elf_image K2 N = elf_image K N -> linux_amd64_mmapRel K C V K2 -> E. m2 (linux_amd64_mmapRel m C V m2 /\ abp_mem N K2 m2)"
			(let* ((h (λ (i) (at 4 i)))
					(put (λ (xs body) `(Lmpd ,xs (!! eximd m2 (exp (mpbird (Lsyl abp_mmOutC anr) (anwl ,body)))))))
					(err `(exp ,(put '(La1i (! xSetS m)) `(iand (orld (iand ,(fst (h 4)) ,same))
						(mpbird (Lsyl abp_mmMemC (iand ,(snd (h 4)) ,same)) ,(h 1))))))
					(eqK (snd (snd (h 4)))) (fr (fst (snd (h 4)))) (nV (fst (fst (h 4)))) (lt (snd (fst (h 4))))
					(img `(mEqTrd (Lsyl xSliceC (opsSym ,eqK)) ,(h 2)))
					(xs `(Lmpd (La1i (!! abp_mmRepFin j b)) (Lsyl (abp_writeSet (! xSetS m)) ,nV)))
					(mem `(mpbird (Lsyl abp_mmMemC (iand ,eqK ,same))
						(Lmpd ,img (Lmpd ,fr (Lmpd ,(h 1) (Lmpd ,nV (Lsyl abp_mmMemNew ,(up 4))))))))
					(new `(exp ,(put xs `(iand (orrd (iand (iand ,nV ,lt) (iand (Lmpd ,fr (Lsyl abp_mmFreshSub ,(h 1))) ,same))) ,mem)))))
				(with-dummies (i1 b1 i2 b2 i3 b3) (exps 3 `(Lmpd ,(at 3 3) (eord ,err ,new))))))
	))
