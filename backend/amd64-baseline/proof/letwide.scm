# The ops of 32 and 64 bits: where the bottom does its step, the code of the op does it too
(define-library (backend amd64-baseline proof letwide)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth up num)
		(only (bootstrap sx lib context) tr mp*)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (backend amd64-baseline proof letops) op-proof has clear next both nat-at op-at fits-at now-at bv g in-code step)
		(prefix (only (backend amd64-baseline proof letops) F) backend/amd64-baseline/proof/letops:)
		(prefix (only (backend amd64-baseline proof after) F) backend/amd64-baseline/proof/after:)
		(prefix (only (backend amd64-baseline proof bitalu) F) backend/amd64-baseline/proof/bitalu:)
		(prefix (only (backend amd64-baseline proof signop) F) backend/amd64-baseline/proof/signop:)
		(prefix (only (backend amd64-baseline proof signdiv) F) backend/amd64-baseline/proof/signdiv:)
		(prefix (only (backend amd64-baseline proof shifts) F) backend/amd64-baseline/proof/shifts:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/letwide"))
		(import-unit F backend/amd64-baseline/proof/letops:F)
		(import-unit F backend/amd64-baseline/proof/after:F)
		(import-unit F backend/amd64-baseline/proof/bitalu:F)
		(import-unit F backend/amd64-baseline/proof/signop:F)
		(import-unit F backend/amd64-baseline/proof/signdiv:F)
		(import-unit F backend/amd64-baseline/proof/shifts:F)
		(define same '(La1i mEqId))

		# -- The operands are words of the op's width

		(theorem F abl_narrowOf ((G Y T class) (a set) (bound y b t v set)) #"(abl_typed G /\ xSet T) /\ (xSet Y /\ yb_at G Y T a) -> abp_narrow (pr T a)"
			`(!! opsUse y ,(pth 'anr 'anl) (!! opsUse b (Lsyl (!! abpD_prSetS c d e) (iand ,(pth 'anl 'anl 'anr) (La1i xSetS))) (mpbid (Lsyl abp_narrowCg anr) (Lsyl anr (Lsyl (!! abj_typedAt y b t v)
				(iand ,(pth (up 2) 'anl 'anl) (mpbird (Lsyl abj_edge (iand anlr anr)) ,(pth (up 2) 'anr 'anr)))))))))
		(theorem F abl_wideIs ((W class)) #"yb_wide W -> W = u20 \/ W = u40" 'Lid)
		(theorem F abl_wideOf ((A B class)) "A = B -> (yb_wide A <-> yb_wide B)" '(:steps (by congr)))
		(theorem F pub abl_operand ((D H Y class) (w a set) (bound y b t v n set))
			#"(abl_widths D H /\ yb_wide w) /\ (yb_at H (natv Y) (yb_bv w) a /\ x_word a) -> yb_bits w a"
			`(Lmpd (Lsyl abl_wideIs ,(pth 'anl 'anr)) (eorda
				(mpbird (Lsyl abl_bitsOf anr) (Lsyl abp_narrowAt (iand
					(iand (Lsyl (!! abl_narrowOf y b t v) (iand (iand (Lsyl anr (Lsyl (bi1i (!! abj_widthsIs y t v n)) ,(pth 'anl 'anl 'anl))) (La1i (xSetP ,(num 0) xSetS)))
						(iand (La1i sxd_natvSet) ,(pth 'anl 'anr 'anl)))) (La1i xSetS))
					(Lsyl abj_pairCg (iand (Lsyl abj_bvCg anr) ,same)))))
				(mpbird (Lsyl abl_bitsOf anr) (Lsyl abl_wordBits ,(pth 'anl 'anr 'anr))))))

		# -- The ops. In the context (G /\ BODY) /\ (`abl_ready` /\ _) as in letops.scm, where BODY is that of the op's inversion

		(define binds (pth (op-at 'anl) 'anr 'anl))
		# the operand of type TYPE at the PATH of BODY is a word of the width that is WIDE there
		(define (operand type . path)
			`(Lsyl (!! abl_operand y c t v n) (iand (iand ,(in-code (snd binds)) ,(in-code (pth 'anr 'anr 'anr 'anl)))
				(iand ,(in-code (apply pth (cons 'anr path))) (Lsyl anl ,(has type (apply pth path)))))))
		(define its-bits (pth 'anr 'anr 'anl 'anl))
		(define word `(Lsyl (!! abl_bitsWord d) ,its-bits))
		(define rel (pth 'anr 'anr 'anr 'anr))
		# the op of the width I has the operand Y at AT of that width, by FOP
		(define (width-is fop nI nY at)
			(let ((as (fst (mp* 'abs_boolT (mp* 'ab_asTy nI (fst binds) nY) (tr `(opsSym (La1i ,fop)) (fits-at 'anl))))))
				`(Lsyl abl_widthIs (iand (iand (iand ,nI ,nY) ,binds) (iand ,as ,at)))))
		(define nI (pth 'anl 'anl 'anl))
		(define nI-code (g 'anl))
		(define (at-width width p) `(mpbid (Lsyl abl_bitsOf ,(in-code width)) ,p))
		(define (wide-at width) `(iand ,nI-code (mpbid (Lsyl abl_wideOf ,(in-code width)) ,(in-code (pth 'anr 'anr 'anr 'anl)))))
		(define (rel-at cong width) (in-code `(mpbid (Lsyl ,cong (iand ,width (iand ,same (iand ,same ,same)))) ,rel)))
		(define (sym name) (λ (base) (string->symbol (string-append base name))))

		(define (stmt types vars name)
			(let ((f (string-append "(sx_b" name " " vars ")")))
				(string-append types #" /\ abl_atStep N X V E Ls T S A Z D H M " f " r k P L W O J -> abl_does N X V E Ls T (bl_op S " f ") r k")))
		(define of-2 #"(sx_isNat Y /\ sx_isNat C)")
		(define of-3 #"(sx_isNat I /\ (sx_isNat Y /\ sx_isNat C))")

		(define (bitwise name up-to-64)
			(let ((of (sym name)) (a (operand (g 'anl) 'anr 'anl 'anr 'anl)) (b (operand (g 'anr) 'anr 'anl 'anr 'anr)))
				(op-proof (of "abl_inv") (of "sxd_op") '(w a b s) both (pth 'anr 'anl) (λ (cont)
					(step (of "abl_op") (of "abl_after") (bv 'xSetS) word cont
						`(!! ,(of "abl_to") v (iand (iand ,clear (iand ,(has (g 'anl) (pth 'anr 'anl 'anr 'anl)) ,(has (g 'anr) (pth 'anr 'anl 'anr 'anr)))) (iand ,(g 'anr) ,(in-code word)))
							(Lsyl ,up-to-64 (iand (iand (iand ,a ,b) ,(in-code its-bits)) ,(in-code rel))) ,next))))))
		(theorem F pub abl_letAnd ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set)) (stmt of-2 "Y C" "And") (bitwise "And" 'abl_andWide))
		(theorem F pub abl_letOr ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set)) (stmt of-2 "Y C" "Or") (bitwise "Or" 'abl_orWide))
		(theorem F pub abl_letXor ((N X V E Ls T S A Z D H M P L W O J Y C class) (r k set)) (stmt of-2 "Y C" "Xor") (bitwise "Xor" 'abl_xorWide))

		(define last-two `(iand ,(nat-at 'Lid 'anr 'anl) ,(nat-at 'Lid 'anr 'anr)))
		# what all ops of a width I and 2 operands Y and C at the paths AT-Y and AT-C of BODY ask for; NUM is sx_isNat of an operand
		(define (two-of width at-y at-c num)
			(let ((nY (g 'anr 'anl)) (nC (g 'anr 'anr)))
				`(iand (iand (iand ,clear (iand ,(has nY (apply pth at-y)) ,(has nC (apply pth at-c)))) ,num)
					(iand ,(wide-at width) (iand ,(at-width width (apply operand (cons nY at-y))) ,(at-width width (apply operand (cons nC at-c))))))))
		(define (sized name cong)
			(let* ((of (sym name)) (width (width-is (of "abs_fop") nI (pth 'anl 'anl 'anr 'anl) (pth 'anr 'anr 'anl 'anr 'anl))))
				(op-proof (of "abl_inv") (of "sxd_op") '(w a b s) last-two (pth 'anr 'anl) (λ (cont)
					(step (of "abl_op") (of "abl_after") (bv 'xSetS) word cont
						`(!! ,(of "abl_to") v (iand ,(two-of width '(anr anl anr anl) '(anr anl anr anr) (g 'anr 'anl)) ,(at-width width (in-code its-bits)))
							,(rel-at cong width) ,next))))))
		(theorem F pub abl_letShlBy ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set)) (stmt of-3 "I Y C" "ShlBy") (sized "ShlBy" 'congr_abp_isShl))
		(theorem F pub abl_letLshrBy ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set)) (stmt of-3 "I Y C" "LshrBy") (sized "LshrBy" 'congr_abp_isLshr))
		(theorem F pub abl_letAshrBy ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set)) (stmt of-3 "I Y C" "AshrBy") (sized "AshrBy" 'congr_abp_isAshr))
		(theorem F pub abl_letDivs ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set)) (stmt of-3 "I Y C" "Divs") (sized "Divs" 'congr_abp_isDivs))
		(theorem F pub abl_letRems ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set)) (stmt of-3 "I Y C" "Rems") (sized "Rems" 'congr_abp_isRems))
		(theorem F pub abl_letAshr ((N X V E Ls T S A Z D H M P L W O J I C Y class) (r k set))
			(stmt #"(sx_isNat I /\ (sx_isNat C /\ sx_isNat Y))" "I C Y" "Ashr")
			(let ((width (width-is 'abs_fopAshr nI (pth 'anl 'anl 'anr 'anr) (pth 'anr 'anr 'anl 'anr))) (nY (g 'anr 'anr)))
				(op-proof 'abl_invAshr 'sxd_opAshr '(w a s) last-two (pth 'anr 'anl) (λ (cont)
					(step 'abl_opAshr 'abl_afterAshr (bv 'xSetS) word cont
						`(!! abl_toAshr v (iand (iand (iand ,clear ,(has nY (pth 'anr 'anl 'anr))) (iand ,(wide-at width) ,(at-width width (operand nY 'anr 'anl 'anr))))
								(iand ,(at-width width (in-code its-bits)) ,(g 'anr 'anl)))
							,(rel-at 'congr_yb_sar width) ,next))))))
		(theorem F pub abl_letLts ((N X V E Ls T S A Z D H M P L W O J I Y C class) (r k set)) (stmt of-3 "I Y C" "Lts")
			(let ((width (width-is 'abs_fopLts nI (pth 'anl 'anl 'anr 'anl) (pth 'anr 'anr 'anl 'anl))))
				(op-proof 'abl_invLts 'sxd_opLts '(w a b s) last-two (pth 'anr 'anl) (λ (cont)
					(step 'abl_opLts 'abl_afterLts (bv `(xSetN ,(nat 1))) `(Lsyl abl_flagWord ,rel) cont
						`(!! abl_toLts v ,(two-of width '(anr anl anl) '(anr anl anr) (g 'anr 'anr)) ,(rel-at 'congr_abp_isLts width) ,next))))))
		(theorem F pub abl_letSext ((N X V E Ls T S A Z D H M P L W O J I Y class) (r k set)) (stmt #"(sx_isNat I /\ sx_isNat Y)" "I Y" "Sext")
			(op-proof 'abl_invSext 'sxd_opSext '(w a s) both (pth 'anr 'anl) (λ (cont)
				(let ((from (pth rel 'anl 'anl)) (to (pth rel 'anl 'anr)))
					(step 'abl_opSext 'abl_afterSext (bv 'sxd_natvSet) word cont
						`(!! abl_toSext v (iand (iand ,clear ,(has (g 'anr) (pth 'anr 'anl 'anr)))
								(iand (mpbid (Lsyl abl_bitsOf ,(in-code from)) ,(operand (g 'anr) 'anr 'anl 'anr)) ,(in-code (pth its-bits 'anr 'anl))))
							,(in-code `(mpbid (Lsyl congr_abp_isSext (iand ,from (iand ,to (iand ,same ,same)))) ,rel)) ,next))))))
))
