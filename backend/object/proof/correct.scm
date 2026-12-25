# The lowering of programs with objects is correct
(define-library (backend object proof correct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-suc bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend object proof text) decoder numeral)
		(prefix (only (backend object proof heads) F) backend/object/proof/heads:)
		(prefix (only (backend object proof runs) F) backend/object/proof/runs:))
	(export F size-is size-more size-less)
	(begin
		(define F (unit "backend/object/proof/correct"))
		(import-unit F backend/object/proof/heads:F)
		(import-unit F backend/object/proof/runs:F)
		(define str string-append)

		# --The start block
		(define launch-tree
			'(yb_let (mz) CONST (yb_let (u1) MMAP (yb_let (u2) ADD (yb_let (mz) LTU
				(yb_branch (mz) (yb_let (u1) NONE (yb_jump k A)) (yb_jump k B)))))))
		(define launch-code
			"(yb_let mz (yb_const u40 C) (yb_let u1 (linux_amd64_mmap mz) (yb_let u2 (yb_add u1 mz) (yb_let mz (yb_ltu u2 u1) (yb_branch mz (yb_let u1 (yb_const u40 mz) (yb_jump k (obl_front u1 u1 mz))) (yb_jump k (obl_front u1 u2 mz)))))))")
		(theorem F obl_launchIs ((C class) (k set)) (str "k = ms mz -> " launch-code " = obl_launch C")
			`(opsSym ,(put-names '((k . Lid)) '() (λ (lf eq) (eq #f launch-tree)))))
		(define n0 '(sx_Z))
		(define n1 (numeral 1))
		(define n2 (numeral 2))
		(define n64 (numeral 64))
		(define (jump-to q) `(sx_bJump ,n1 (sx_Cons ,n1 (sx_Cons ,q (sx_Nil)))))
		(define start-code
			`(sx_bLet ,n0 (sx_bConst ,n64 A) (sx_bLet ,n1 (sx_bMmap ,n0) (sx_bLet ,n2 (sx_bAdd ,n64 ,n1 ,n0) (sx_bLet ,n0 (sx_bLtu ,n2 ,n1)
				(sx_bBranch ,n0 (sx_bLet ,n1 (sx_bConst ,n64 ,n0) ,(jump-to n1)) ,(jump-to n2)))))))
		(define start-type '(ax_mp hA ol_startTy))
		(theorem F obl_startDecoded ((A class) (hA #"sx_isNat A")) #"sxd_block (ol_start A) = pr mz (obl_launch (natv A))"
			`(Teqtr sxd_blockBlock (ax_mp tru (sylc xPairEq (La1i (Teqtr (ax_mp sxd_tyNil sxd_from1Eq) sxd_from1Z))
				(mEqTrd ,(cdr ((decoder '((A La1i hA))) start-code)) (La1i (ax_mp (ax_mp ,(bkM-suc 0) Teqcom)
					,(of-names `((k ,(num 1))) `(imp (= k (ms (mz))) (= ,launch-tree LAUNCH)) 'obl_launchIs))))))))

		# --What the lowering gives
		(theorem F obl_programIs ((A P B class))
			#"sx_isList sxt_OBlock P /\ ol_program_in A P = sx_Some B -> (ol_starts P = sx_True /\ ol_fits_all P = sx_True) /\ sx_Cons (ol_start A) (ol_blocks P) = B"
			`(casesd
				(exp (iand (Lsyl obl_andTrue (iand (Lsyl ol_startsTy anll) anr)) (Lsyl sx_Some_inj1 (mEqTrd (opsSym (Lsyl ws_ifT anr)) anlr))))
				(exp (sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) (mEqTrd (opsSym (La1i sx_headNode)) (mEqTrd (Lsyl sx_headEq (mEqTrd (opsSym (Lsyl ws_ifF anr)) anlr)) (La1i sx_headNode)))))))
		(define taken "sx_isList sxt_OBlock P /\\ (ol_starts P = sx_True /\\ ol_fits_all P = sx_True)")
		(define out "(sx_Cons (ol_start A) (ol_blocks P))")
		(define prog (str "(sxd_prog " out ")"))
		(theorem F obl_outTy ((A P class) (hA #"sx_isNat A")) (str "sx_isList sxt_OBlock P -> sx_isList sxt_BBlock " out)
			`(sylc sx_isList_Cons (La1i (ax_mp ,start-type sx_isBBlock_el)) ol_blocksTy))
		(define starts '(iand anl anrl))
		(theorem F obl_outLayout ((A P class) (bound l set) (hA #"sx_isNat A")) (str taken " -> E. l yb_layout " prog " l")
			`(Lsyl (!! obl_hasLayout l) (iand (Lsyl (obl_outTy hA) anl) (sylc obl_outSized ,starts (La1i ,start-type)))))
		(theorem F obl_runsOf ((A P class) (l set) (bound k set) (hA #"sx_isNat A") (hG #"paLT u1000 (natv A)") (hL #"paLT (natv A) u1000000000000"))
			(str "(" taken ") /\\ yb_layout " prog " l -> refines (traces (yb_start " prog ") (yb_step " prog " l)) (yo_traces (yod_prog P))")
			`(Lsyl (obl_refinesAt (ax_mp hA natvNat) hG hL) (iand
				(iand (iand (Lsyl (Lsyl obl_blocksMatched (iand anl anrr)) anl) (Lsyl (sylc sxd_progCons (La1i ,start-type) ol_blocksTy) anll)) anr)
				(iand (La1i (obl_startDecoded hA)) (Lsyl (Lsyl (!! obl_firstBlock k) ,starts) anl)))))
		(theorem F obl_lowerOut ((A P class) (bound x l h k set) (hA #"sx_isNat A") (hG #"paLT u1000 (natv A)") (hL #"paLT (natv A) u1000000000000"))
			(str taken " -> refines (yb_traces " prog ") (yo_traces (yod_prog P))")
			(named '(iand
				(exp (Lmpd (Lsyl (!! obl_outLayout l hA) anl) (!! opsElim l (exp
					(Lmpd (Lmpd anlr (Lsyl anl (Lsyl (!! obl_runsOf k hA hG hL) (iand anll anr))))
						(Lcom12 (Lsyl (!! eex x (Lcom12 (exp (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anrl
							(Lsyl (bi2i (!! xProgramAt l)) (Lsyl (!! iex l) (iand anlr anrr)))))))))
							(bi1i (!! df_clel x)))))))))
				(!! iald h (exp (Lmpd (Lsyl (bi1i (!! xProgramAt l)) anr) (!! opsElim l (exp
					(Lmpd anrr (Lsyl (!! eal h) (Lsyl anr (Lsyl (!! obl_runsOf k hA hG hL) (iand anll anrl)))))))))))))
		(define F (congr-lemmas F '((yb_traces 1 #f) (refines 2 #t))))
		(theorem F pub obl_lowerIn ((A P B class) (hA #"sx_isNat A") (hG #"paLT u1000 (natv A)") (hL #"paLT (natv A) u1000000000000"))
			#"sx_isList sxt_OBlock P -> ol_program_in A P = sx_Some B -> sx_isList sxt_BBlock B /\ refines (yb_traces (sxd_prog B)) (yo_traces (yod_prog P))"
			(let ((is '(Lsyl anr obl_programIs)))
				(named `(exp (mpbid (aneqd (Lsyl sx_indCong ,is) ,(congr 'congr_refines `(Lsyl congr_yb_traces (Lsyl congr_sxd_prog ,is)) same))
					(iand (Lsyl (obl_outTy hA) anl) (Lsyl (obl_lowerOut hA hG hL) (iand anl (Lsyl anl obl_programIs)))))))))

		# --The arena of `ol_program`: its size is a number, more than 2^12 and less than 2^48
		(define size (expt 2 40))
		(define size-is (sxb-isnat size))
		(define size-more `(ax_mp tru (mpbird (Lsyl ordLtCongR ,(sxb-natv size)) (La1i ,(bkM-lt (expt 2 12) size)))))
		(define size-less `(ax_mp tru (mpbird ,(congr 'congr_paLT (sxb-natv size) same) (La1i ,(bkM-lt size (expt 2 48))))))
		(theorem F pub obl_lower ((P B class))
			#"sx_isList sxt_OBlock P -> ol_program P = sx_Some B -> sx_isList sxt_BBlock B /\ refines (yb_traces (sxd_prog B)) (yo_traces (yod_prog P))"
			`(obl_lowerIn ,size-is ,size-more ,size-less))
		))
