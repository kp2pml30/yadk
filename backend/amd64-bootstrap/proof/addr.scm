# The addresses of the cells: a sign-extended displacement from rbx, wrapped to 64 bits
(define-library (backend amd64-bootstrap proof addr)
	(import (owl toplevel)
		(core file)
		(prefix (only (model amd64 ins) F) model/amd64/ins:)
		(prefix (only (model amd64 mem sem) F) model/amd64/mem/sem:)
		(prefix (only (logic word arith sum) F) logic/word/arith/sum:)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/addr"))
		(import-unit F model/amd64/ins:F)
		(import-unit F model/amd64/mem/sem:F)
		(import-unit F logic/word/arith/sum:F)
		(import-unit F logic/nat/peano/ops/summand:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define nM '(La1i word_mod64Nat))
		(theorem F pub abp_wrapM ((Y class)) #"pNat Y -> paLT Y word_mod64 -> a64_wrap (pAdd Y word_mod64) = Y"
			`(exp @ Lsyl bkM_wrapEq @ iand anl @ iand anr @ word_quoI (La1i (pSuccNat pZeroNat))
				(mEqTrd (Lsyl Taddeq1 (La1i (Tmul11 word_mod64Nat))) (Daddcom ,nM anl))))
		(theorem F pub abp_sxPos ((B H D class)) #"paLT B H -> cpu_sx B H D -> D = B"
			'(exp @ Lmpd anr @ eord (exp anrr) (exp @ sylc absurd (Lsyl anl anr) anll)))
		(theorem F pub abp_sxNeg ((H X D class))
			#"pNat H -> pNat X -> paLT X H -> cpu_sx (pAdd H X) H D -> pNat D /\ pAdd D H = pAdd X word_mod64"
			(let* ((nH (up 3)) (nX (at 3 1)) (G '(Lsyl anl anr)) (E '(Lsyl anr anr))
					(nH* `(Lsyl ,nH anl)) (nX* `(Lsyl ,nX anl)) (nHX `(sylc pAddNat ,nH* ,nX*))
					(lt0 `(Lmpd (La1i word_m64Positive) (sylc ordAddL (La1i pZeroNat) ,nHX)))
					(nz `(mtd (Lsyl ordZeroLeast (sylc pAddNat ,nHX (La1i pZeroNat)))
						(exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl ,lt0 anl))))
					(nD `(Lmpd (mpbird (Lsyl bNatCong ,E) (sylc pAddNat ,nHX ,nM)) @ Lmpd (sylc pAddNat ,nH* ,nH*) @
						Lsyl pAddNatL (mpbird (noteqd (Lsyl Teqeq1 ,E)) ,nz)))
					(e `(mEqTrd (Daddlass ,nH* ,nD ,nH*) @ mEqTrd ,E (Daddass ,nH* ,nX* ,nM)))
					(eq `(Lmpd ,e @ Lmpd ,nH* @ sylc word_cancel (sylc pAddNat ,nD ,nH*) (sylc pAddNat ,nX* ,nM))))
				`(exp @ exp @ exp @ Lmpd anr @ eord
					(exp @ sylc absurd (sylc ordAddNot ,nH* ,nX*) (Lsyl anl anr))
					(exp (iand ,nD ,eq)))))
		(theorem F pub abp_cellNeg ((C H X D class))
			#"pNat C -> pNat H -> pNat X -> paLT X H -> paLT (pAdd C X) word_mod64 -> cpu_sx (pAdd H X) H D -> a64_wrap (pAdd (pAdd C H) D) = pAdd C X"
			(let* ((nC (up 5)) (nH (at 5 1)) (nX (at 5 2)) (sx `(Lmpd ,(at 5 5) @ Lmpd ,(at 5 3) @ sylc abp_sxNeg ,nH ,nX))
					(nD `(Lsyl anl ,sx)))
				`(exp @ exp @ exp @ exp @ exp @ mEqTrd
					(Lsyl bkM_wrapCong @ mEqTrd (Daddass ,nC ,nH ,nD) @ mEqTrd (Taddeq2d (Daddcom ,nH ,nD)) @
						mEqTrd (Taddeq2d (Lsyl anr ,sx)) (opsSym (Daddass ,nC ,nX ,nM)))
					(sylc abp_wrapM (sylc pAddNat ,nC ,nX) ,(at 5 4)))))
		(theorem F pub abp_cellPos ((R B H D class))
			#"pNat R -> pNat B -> paLT B H -> paLT (pAdd R B) word_mod64 -> cpu_sx B H D -> a64_wrap (pAdd R D) = pAdd R B"
			`(exp @ exp @ exp @ exp @ mEqTrd
				(Lsyl bkM_wrapCong @ Taddeq2d @ sylc abp_sxPos ,(at 4 2) ,(at 4 4))
				(sylc bkM_wrapId (sylc pAddNat ,(up 4) ,(at 4 1)) ,(at 4 3))))))
