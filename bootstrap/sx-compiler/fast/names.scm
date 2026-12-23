# The instructions of ./ops, each with the selection theorem of backend/amd64-bootstrap/proof/sx/sel that lists them,
# and the options by which the SX evaluator (bootstrap sx eval eval) takes the equations of ./code and ./ops
(define-library (bootstrap sx-compiler fast names)
	(import (owl toplevel))
	(export sxf-ops sxf-name sxf-octets sxf-options)
	(begin
		(define sxf-ops
			'(Const Addr Add AddN Sub SubN Eq Ltu Zext Word Code Trunc TruncN Shl ShlN ShlOut Lshr LshrOut
				Load0 Load1 Load8 Store0 Store1 Store8 Forget Read Write Mmap Branch Exit))
		(define (sxf-name prefix op) (string->symbol (string-append prefix (symbol->string op))))
		# the theorems of ./text, by octet
		(define sxf-octets (map (λ (n) (string->symbol (string-append "sxf_oct" (number->string n 10)))) (iota 0 1 256)))
		(define sxf-options
			(list
				(cons 'rules
					(append
						(map (λ (o) (sxf-name "sxf_p" o)) (append sxf-ops '(MovesNil Moves PushE Pop Go Ret)))
						(map (λ (o) (sxf-name "sxf_n" o)) (append sxf-ops '(Push Go Ret)))
						'(sxf_quadPut sxf_codeLet sxf_codeDo sxf_codeBranch sxf_codeJump sxf_codeJumpInd sxf_codeExit
							sxf_sizeLet sxf_sizeDo sxf_sizeBranch sxf_sizeJump sxf_sizeJumpInd sxf_sizeExit sxf_blocksCons sxf_layCons)))
				# else 1 theorem holds the layout of all blocks, more than mm0-c's heap for a large program
				'(by-value ab_lay)
				'(intros sx_isBTerm_bLet sx_isBTerm_bDo sx_isBTerm_bBranch sx_isBTerm_bJump sx_isBTerm_bJumpInd sx_isBTerm_bExit
					sx_isBOp_bConst sx_isBOp_bAddr sx_isBOp_bAdd sx_isBOp_bSub sx_isBOp_bEq sx_isBOp_bLtu sx_isBOp_bZext sx_isBOp_bTrunc
					sx_isBOp_bShl sx_isBOp_bLshr sx_isBOp_bWord sx_isBOp_bCode sx_isBOp_bLoad sx_isBOp_bStore sx_isBOp_bForget
					sx_isBOp_bRead sx_isBOp_bWrite sx_isBOp_bMmap sx_isBBlock_bBlock sx_isBTy_bBv sx_isBTy_bCodeOf sx_isList__BTy_Nil
					sx_isList__BTy_Cons sx_isLabels_noLabel sx_isLabels_label sx_isQuad_quad sx_isIns_iRaw sx_isIns_iQuad sx_isIns_iLab
					sxf_codeSet sxf_sizeTy sxf_blocksSet sxf_putsSet sxf_goTy ab_movesTy ab_popTy ab_pushTy ab_retTy nat_incTy)))))
