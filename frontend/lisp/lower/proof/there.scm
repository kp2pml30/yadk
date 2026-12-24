# The runtime that the pass puts before a program has the blocks that the proofs about them name
(define-library (frontend lisp lower proof there)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(only (frontend sx baseline proof sim-steps) add)
		(only (frontend sx baseline proof tac) num pS)
		(only (frontend sx baseline proof exec) type-set set-of-body)
		(only (frontend lisp lower proof blocks) block-of types number-text shared-blocks platform-blocks)
		(only (frontend lisp lower proof code) runtime-code)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (frontend sx baseline proof exec) F) frontend/sx/baseline/proof/exec:)
		(prefix (only (frontend lisp lower proof append) F) frontend/lisp/lower/proof/append:)
		(prefix (only (frontend lisp lower export lower) F) frontend/lisp/lower/export/lower:)
		(prefix (only (frontend lisp lower export run) F) frontend/lisp/lower/export/run:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/there"))
		(import-unit F frontend/lisp/lower/proof/append:F)
		(import-unit F frontend/lisp/lower/export/lower:F)
		(import-unit F frontend/lisp/lower/export/run:F)
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F frontend/sx/baseline/proof/exec:F)

		# -- What the decoded blocks are, by the evaluator

		(theorem F lztPrEq ((A B C D class)) #"A = C -> B = D -> pr A B = pr C D" 'xPairEq)
		(theorem F lztProgEq ((A B class)) #"A = B -> yod_prog A = yod_prog B" 'sxb_spEq)
		(theorem F lztNatsEq ((A B class)) #"A = B -> sxd_nats A = sxd_nats B" 'sxb_spEq)
		(theorem F lztArgsEq ((A B class)) #"A = B -> yod_args A = yod_args B" '(Lsyl sxd_from1Eq sxb_spEq))
		(theorem F lztTermEq ((A B class)) #"A = B -> yod_term A = yod_term B" 'sxb_trEq)
		(theorem F lztTyEq ((A B class)) #"A = B -> yod_ty A = yod_ty B" 'sxb_trEq)
		(define (name . parts) (string->symbol (apply str parts)))
		(define (names pre xs) (map (λ (x) (name pre x)) xs))
		(define ops '(oB oAddr oToAny oCast oGet oSet oLoad oStore))
		(define words '(bConst bAdd bSub bMul bDivu bRemu bEq bLtu bZext bTrunc bShl bLshr bLoad bStore bRead bWrite bMmap))
		(define terms '(oLet oDo oBranch oJump oJumpInd oExit oNew))
		# the terms of the model that a value has
		(define model
			'(sxd_from1 sxd_cons yb_bv yb_code yo_any yb_const yb_eq yb_ltu yb_zext yb_trunc yb_shl yb_lshr yb_add yb_sub yb_mul yb_divu yb_remu mem_raw_load mem_raw_store
				linux_amd64_read linux_amd64_write linux_amd64_mmap yb_addr yo_toAny yo_cast yo_readSlot yo_writeSlot yo_readOctets yo_writeOctets
				yb_let yb_do yb_branch yb_jump yb_jumpInd linux_amd64_exit yo_new pr Tb0 Tb1))
		(define functions '(s_lz_but_last list_len nat_inc))
		(define (for-functions suffix) (map (λ (f) (name f suffix)) functions))
		(define options
			(list
				(append '(intros ws_prSet sx_Nil_set sx_Cons_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isOTy_el sx_isOBlock_el sx_isOBlock_oBlock
						sx_isList_Nil sx_isList_Cons sx_isList__OTy_Nil sx_isList__OTy_Cons sx_isOTy_oBv sx_isOTy_oCodeOf sx_isOTy_oAny)
					(names "sx_isOOp_" ops) (names "sx_isBOp_" words) (names "sx_isOTerm_" terms) (for-functions "__rc_set") (for-functions "__rc_stepSet"))
				(append '(rules ws_fstPr ws_sndPr yod_progNil yod_progCons yod_blockBlock yod_tyNil yod_tyCons yod_tyBv yod_tyAny yod_tyCodeOf yod_opB yod_opAddr
						yod_opToAny yod_opCast yod_opGet yod_opSetSlot yod_opLoad yod_opStore sxd_natsNil sxd_natsCons natv_Z natv_B0 natv_B1
						yod_termLet yod_termDo yod_termBranch yod_termJump yod_termJumpInd yod_termExit yod_termNew
						sxd_opConst sxd_opAdd sxd_opSub sxd_opEq sxd_opLtu sxd_opZext sxd_opTrunc sxd_opShl sxd_opLshr sxd_opLoad sxd_opStore sxd_opRead sxd_opWrite sxd_opMmap)
					(for-functions "__rc_app"))
				(append '(congs sx_indCong rec_appEqA lztPrEq Tb0eq Tb1eq lztProgEq lztNatsEq lztTermEq lztTyEq lztArgsEq yod_blockEq yod_opCong sxd_opCong natvEq)
					(for-functions "__rcEq"))
				'(by-value yod_prog yod_block yod_term yod_op yod_ty sxd_op sxd_nats natv)
				(append '(ctors ws_pr) model)))
		(generate F (λ (env mutation)
			(map (λ (d) (cons 'local (cdr d)))
				(sx-eval-goals env 'lztv
					'((lztProg (yod_prog (s_lz_but_last (s_lz_run))))
						(lztLen (list_len (s_lz_but_last (s_lz_run))) (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_Z)))))))))) options))))

		# -- Block N of them

		(theorem F lztNext ((G N M V W class) (e #"ms N = M") (h #"skv_is G N V")) #"skv_is (sxd_cons W G) M V"
			'(ax_mp (ax_mp h skv_consS) (ax_mp (iani (iani mEqId e) mEqId) skv_isEq)))
		(define (set-of-types ts)
			(let ((one (λ (t) (if (and (pair? t) (eq? (car t) 'oCodeOf)) (pS (num 1) (set-of-types (cadr t))) (type-set t)))))
				`(skxFromSet ,(foldr (λ (t r) `(skxConsSet ,(one t) ,r)) (num 0) ts))))
		(define (at-block n)
			(foldr (λ (k p) `(lztNext ,(name "lztMs" k) ,p)) `(ax_mp ,(pS (set-of-types (car (block-of n))) (set-of-body (cadr (block-of n)))) skv_cons0)
				(reverse (iota 1 1 (+ n 1)))))
		(define count (length runtime-code))
		(define F
			(fold
				(λ (F n)
					(add (if (= n 0) F (add F (name "lztMs" n) '() (str "ms " (number-text (- n 1)) " = " (number-text n)) '(:steps (by lia))))
						(name "lztBlock" n) '() (str "skv_is (yod_prog (s_lz_lower_kept s_lz_run)) " (number-text n) " (pr " (types n) " lzb_" n ")")
						`(ax_mp ,(at-block n) (ax_mp (iani (iani (ax_mp lztProg Teqcom) mEqId) mEqId) skv_isEq))))
				F (iota 0 1 count)))
		(define (all-of ns) (foldr (λ (n q) (if q `(iani ,(name "lztBlock" n) ,q) (name "lztBlock" n))) #false ns))
		(theorem F pub lz_runKept () #"lz_hasRuntime (yod_prog (s_lz_lower_kept s_lz_run))" (all-of (shared-blocks count)))
		(theorem F pub lz_runLinux () #"lz_hasLinux (yod_prog (s_lz_lower_kept s_lz_run))" (all-of platform-blocks))
		(theorem F pub lz_runLen () #"list_len (s_lz_lower_kept s_lz_run) = sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))" 'lztLen)
))
