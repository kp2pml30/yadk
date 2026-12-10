# Transpiled from R2.5.1/source/fullReturn.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source fullReturn)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source errnoBounds) F) R2.5.1/source/errnoBounds:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/fullReturn.mm1"))
		(import-unit F R2.5.1/source/errnoBounds:F)
		(theorem F out_addLt
			((G wff) (A B E class) (n #"G -> pNat A") (e #"G -> pNat E") (l #"G -> paLT A B"))
			#"G -> paLT (pAdd A E) (pAdd B E)"
			(fresh
				'(!! opsUse k l @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(Lsyl Taddeq1 (opsSym (DaddS1 (anwl n) (anwl e)))) @ mEqTrd
					(Daddrass (Lsyl pSuccNat (anwl n)) (anwl e) (Lsyl indNatCv anrl)) (Lsyl Taddeq1 anrr))))
		(theorem F out_ltNeD ((G wff) (A B class) (n #"G -> pNat A") (l #"G -> paLT A B")) #"G -> ~ A = B"
			'(mtd (Lsyl ordIrrefl n) @ exp @ mpbird (Lsyl ordLtCongR anr) (anwl l)))
		(theorem F out_notAdd ((R E class) (e #"pNat E") (b #"paLT (pAdd (ms sys_linuxMax) E) word_mod64"))
			#"sys_fits R -> ~ pAdd R E = word_mod64"
			'(out_ltNeD (sylc pAddNat anl (La1i e)) @ Lmpd (La1i b) @ sylc ordTrans
				(sylc pAddNat anl (La1i e)) (out_addLt anl (La1i e) anr)))
		(theorem F out_noOr ((G P Q wff) (p #"G -> ~ P") (q #"G -> ~ Q")) #"G -> ~ (P \/ Q)"
			'(Lsyl (bi2i notor) (iand p q)))
		(theorem F pub out_fitsNotErrno ((R class)) #"sys_fits R -> ~ sys_errno R"
			'(mtd
				(out_noOr
					(out_noOr
						(out_noOr
							(out_noOr (out_notAdd imgLit_nat4 out_boundErr4)
								(out_notAdd imgNat5 out_boundErr5)) (out_notAdd (gd1 imgNat5) out_boundErr11))
						(out_notAdd imgLit_nat28 out_boundErr28)) (out_notAdd imgLit_nat32 out_boundErr32))
				(La1i anr)))
		(theorem F pub out_countNotErrno ((N R class)) #"sys_fits N -> sys_count N R -> ~ sys_errno R"
			'(exp @ Lsyl out_fitsNotErrno @ iand (anwr anll) @ Lmpd anrr @ eord
				(exp @ mpbird (Lsyl word_ltCongL anr) anllr)
				(exp @ Lmpd anllr (sylc ordTrans (anwl (anwr anll)) anr))))
		(theorem F pub out_fullReturn ((B N D class)) #"sys_response B N N D -> D = B"
			'(Lmpd anr @ eord (exp @ mEqTrd anrr (opsSym (sylc sys_fullEq an3l anllr)))
				(exp @ sylc absurd (Lsyl out_fitsNotErrno anllr) anrl)))
		(theorem F out_responseLen ((B M N R D class))
			#"M = N -> (sys_response B M R D <-> sys_response B N R D)"
			'(aneqd (aneqd out_seqCong (aneqd bNatCong word_ltCongL))
				(oreq1d @ aneq1d @ aneq2d @ oreqd bEq2 ordLtCongR)))
		(theorem F out_fullAt ((B M N D class)) #"M = N -> sys_response B M N D -> D = B"
			'(exp @ Lsyl out_fullReturn @ mpbid (Lsyl out_responseLen anl) anr))
		(theorem F pub out_helloFullReturn ((n set) (D class))
			#"n = img_12 -> sys_response img_hello n img_12 D -> D = img_hello"
			'out_fullAt)
		(theorem F pub out_headFullReturn ((n set) (D class))
			#"n = img_5 -> sys_response img_head n img_5 D -> D = img_head"
			'out_fullAt)
		(theorem F pub out_tailFullReturn ((n set) (D class))
			#"n = img_5 -> sys_response img_tail n img_5 D -> D = img_tail"
			'out_fullAt)))
