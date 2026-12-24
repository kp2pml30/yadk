# A text and an ELF that the compiler relates, from the runs of its passes
(define-library (frontend lisp compiler example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler amd64) F) frontend/lisp/compiler/amd64:)
		(prefix (only (frontend lisp compiler written) F) frontend/lisp/compiler/written:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/example"))
		(import-unit F frontend/lisp/compiler/amd64:F)
		(import-unit F frontend/lisp/compiler/written:F)

		# -- What the passes give is typed
		(theorem F lceSome ((T A W class)) #"sx_isOption (sxt_List T) A /\ A = sx_Some W -> sx_isList T W"
			`(mpbid (Lsyl sx_indCong ,(tr '(Lsyl sx_arg1Eq anr) '(La1i sx_arg1Node)))
				(Lsyl lcqSomeTy (iand anl ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode))))))
		(define (typed type run) `(ax_mp (iani ,type ,run) lceSome))
		(theorem F lceQTy () #"sx_isList sxt_LBlock lceQ" (typed '(ax_mp (ax_mp lceOctets (Lsyl anl abs_octSeq)) lps_textTy) 'lcePushed))
		(theorem F lcePTy () #"sx_isList sxt_OBlock lceP" (typed '(ax_mp lceQTy (ax_mp s_lz_runTy s_lz_lowerTy)) 'lceLowered))
		(theorem F lceBTy () #"sx_isList sxt_BBlock lceB" (typed '(ax_mp lcePTy ol_programTy) 'lceEmitted))
		(theorem F lceOTy () #"sx_isList sxt_Nat lceO" (typed '(ax_mp lceBTy bl_imageTy) 'lceImage))
		(theorem F lceSet ((T X class)) #"sx_isList T X -> xSet X" '(Lsyl sxx_elSet sx_isList_el))

		# -- The line of the compiler
		(define (set type) `(ax_mp ,type lceSet))
		# G -> CALL a = sx_Some b, from RUN of the values, A: a is its value, B: b is
		(define (runs cong a run b) (tr `(Lsyl ,cong ,a) `(mEqTrd (La1i ,run) ,(sym `(Lsyl sx_Some_eq ,b)))))
		(define (list-of type a) `(mpbird (Lsyl sx_indCong ,a) (La1i ,type)))
		(theorem F lceLowers ((q p set)) #"q = lceQ /\ p = lceP -> pr q p e. lcc_lowerLinux"
			`(Lsyl (bi2i lccLowerAt) (iand ,(list-of 'lceQTy 'anl) ,(runs '(ax_mp mEqId s_lz_lowerEq) 'anl 'lceLowered 'anr))))
		(theorem F lceBlocks ((p o set) (bound b set)) #"p = lceP /\ o = lceO -> E. b (ol_program p = sx_Some b /\ bl_image b = sx_Some o)"
			`(!! xPut b ,(set 'lceBTy) (iand ,(runs 'ol_programEq '(Lsyl anl anl) 'lceEmitted 'anr) ,(runs 'bl_imageEq 'anr 'lceImage '(Lsyl anr anl)))))
		(theorem F lceMakes ((p o set)) #"p = lceP /\ o = lceO -> pr p o e. lcc_arenaElf"
			(with-dummies (b) `(Lsyl (bi2i lccArenaAt) (iand ,(list-of 'lcePTy 'anl) (!! lceBlocks b)))))
		(theorem F lceLine ((bound i q p o set))
			#"T. -> E. i E. q E. p E. o ((sxd_bytes lce_text = sxd_bytes i /\ sxd_bytes lceO = sxd_bytes o) /\ ((sx_isList abs_byte i /\ lps_text i = sx_Some q) /\ (pr q p e. lcc_lowerLinux /\ pr p o e. lcc_arenaElf)))"
			`(!! xPut i ,(set 'lceOctets) (!! xPut q ,(set 'lceQTy) (!! xPut p ,(set 'lcePTy) (!! xPut o ,(set 'lceOTy)
				(iand (iand ,(sym `(Lsyl sxd_bytesEq ,(at 4 1))) ,(sym `(Lsyl sxd_bytesEq ,(at 4 4))))
					(iand (iand ,(list-of 'lceOctets (at 4 1)) ,(runs 'lps_textEq (at 4 1) 'lcePushed (at 4 2)))
						(iand (Lsyl lceLowers (iand ,(at 4 2) ,(at 4 3))) (Lsyl lceMakes (iand ,(at 4 3) ,(at 4 4)))))))))))
		(theorem F lceLineC ((L B X Y V W class)) #"X = V /\ Y = W -> (lccLine L B X Y <-> lccLine L B V W)" (proof (by congr)))
		(theorem F lceRelated ((x o set)) #"x = sxd_bytes lce_text /\ o = sxd_bytes lceO -> pr x o e. lcc_amd64"
			(with-dummies (i q p v) '(Lsyl (bi2i lccCompilerAt) (mpbird lceLineC (La1i (ax_mp tru (!! lceLine i q p v)))))))
		(theorem F pub lcc_example ((bound o set)) #"E. o pr (sxd_bytes lce_text) o e. lcc_amd64"
			(with-dummies (x)
				`(ax_mp tru (!! opsUse x (La1i sxd_spSet) (!! xPut o sxd_spSet
					(Lmpd (Lsyl lceRelated (iand ,(at 2 1) ,(at 2 2))) (Lsyl xElL (sylc xPairEq ,(at 2 1) ,refl))))))))))
