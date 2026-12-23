# The first blocks of a compiled program are those that the proofs about them name
(define-library (frontend sx baseline proof fixed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof sim-steps) add)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of types number-text)
		(only (frontend sx baseline proof starts) CODE)
		(prefix (only (frontend sx baseline proof leave) F) frontend/sx/baseline/proof/leave:)
		(prefix (only (frontend sx baseline proof placed) F) frontend/sx/baseline/proof/placed:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/fixed"))
		(import-unit F frontend/sx/baseline/proof/leave:F)
		(import-unit F frontend/sx/baseline/proof/placed:F)

		# -- What `yod_prog sk_io` is, by the evaluator

		(theorem F skfPrEq ((A B C D class)) #"A = C -> B = D -> pr A B = pr C D" 'xPairEq)
		(theorem F skfProgEq ((A B class)) #"A = B -> yod_prog A = yod_prog B" 'sxb_spEq)
		(theorem F skfNatsEq ((A B class)) #"A = B -> sxd_nats A = sxd_nats B" 'sxb_spEq)
		(theorem F skfArgsEq ((A B class)) #"A = B -> yod_args A = yod_args B" '(Lsyl sxd_from1Eq sxb_spEq))
		(theorem F skfTermEq ((A B class)) #"A = B -> yod_term A = yod_term B" 'sxb_trEq)
		(theorem F skfTyEq ((A B class)) #"A = B -> yod_ty A = yod_ty B" 'sxb_trEq)
		(define (name . parts) (string->symbol (apply str parts)))
		(define (names pre xs) (map (λ (x) (name pre x)) xs))
		(define ops '(oB oAddr oToAny oCast oGet oSet oLoad oStore))
		(define words '(bConst bAdd bSub bEq bLtu bZext bTrunc bShl bLshr bLoad bStore bRead bWrite bMmap))
		(define terms '(oLet oDo oBranch oJump oJumpInd oExit oNew))
		# the terms of the model that a value has
		(define model
			'(sxd_from1 sxd_cons yb_bv yb_code yo_any yb_const yb_eq yb_ltu yb_zext yb_trunc yb_shl yb_lshr yb_add yb_sub mem_raw_load mem_raw_store
				linux_amd64_read linux_amd64_write linux_amd64_mmap yb_addr yo_toAny yo_cast yo_readSlot yo_writeSlot yo_readOctets yo_writeOctets
				yb_let yb_do yb_branch yb_jump yb_jumpInd linux_amd64_exit yo_new pr Tb0 Tb1))
		(define functions '(list_append list_rep nat_pred nat_inc))
		(define options
			(list
				(append '(intros ws_prSet sx_Nil_set sx_Cons_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isOTy_el sx_isOBlock_el sx_isOBlock_oBlock
						sx_isList_Nil sx_isList_Cons sx_isList__OTy_Nil sx_isList__OTy_Cons sx_isOTy_oBv sx_isOTy_oCodeOf sx_isOTy_oAny)
					(names "sx_isOOp_" ops) (names "sx_isBOp_" words) (names "sx_isOTerm_" terms)
					(map (λ (f) (name f "__rc_set")) functions) (map (λ (f) (name f "__rc_stepSet")) functions))
				(append '(rules ws_fstPr ws_sndPr yod_progNil yod_progCons yod_blockBlock yod_tyNil yod_tyCons yod_tyBv yod_tyAny yod_tyCodeOf yod_opB yod_opAddr
						yod_opToAny yod_opCast yod_opGet yod_opSetSlot yod_opLoad yod_opStore sxd_natsNil sxd_natsCons natv_Z natv_B0 natv_B1
						yod_termLet yod_termDo yod_termBranch yod_termJump yod_termJumpInd yod_termExit yod_termNew
						sxd_opConst sxd_opAdd sxd_opSub sxd_opEq sxd_opLtu sxd_opZext sxd_opTrunc sxd_opShl sxd_opLshr sxd_opLoad sxd_opStore sxd_opRead sxd_opWrite sxd_opMmap)
					(map (λ (f) (name f "__rc_app")) functions))
				(append '(congs sx_indCong rec_appEqA skfPrEq Tb0eq Tb1eq skfProgEq skfNatsEq skfTermEq skfTyEq skfArgsEq yod_blockEq yod_opCong sxd_opCong natvEq) (map (λ (f) (name f "__rcEq")) functions))
				'(by-value yod_prog yod_block yod_term yod_op yod_ty sxd_op sxd_nats natv)
				(append '(ctors ws_pr) model)))
		(generate F (λ (env mutation) (map (λ (d) (cons 'local (cdr d))) (sx-eval-goals env 'skfv '((skfProg (yod_prog (sk_io)))) options))))

		# -- Block N of it

		(theorem F skfNext ((G N M V W class) (e #"ms N = M") (h #"skv_is G N V")) #"skv_is (sxd_cons W G) M V"
			'(ax_mp (ax_mp h skv_consS) (ax_mp (iani (iani mEqId e) mEqId) skv_isEq)))
		(define (block-set n)
			(let ((b (block-of n)))
				(pS `(skxFromSet ,(foldr (λ (t r) `(skxConsSet ,(if (and (pair? t) (eq? (car t) 'oCodeOf)) CODE (type-set t)) ,r)) (num 0) (car b))) (set-of-body (cadr b)))))
		(define (at-block n)
			(foldr (λ (k p) `(skfNext ,(name "skfMs" k) ,p)) `(ax_mp ,(block-set n) skv_cons0) (reverse (iota 1 1 (+ n 1)))))
		(define FIXED 29)
		(define F
			(fold
				(λ (F n)
					(add (if (= n 0) F (add F (name "skfMs" n) '() (str "ms " (number-text (- n 1)) " = " (number-text n)) '(:steps (by lia))))
						(name "skfBlock" n) '() (str "skv_is (yod_prog sk_io) " (number-text n) " (pr " (types n) " skb_" n ")")
						`(ax_mp ,(at-block n) (ax_mp (iani (iani (ax_mp skfProg Teqcom) mEqId) mEqId) skv_isEq))))
				F (iota 0 1 FIXED)))

		# -- It is the only one with its number in a compiled program

		(define compiled #"(sx_isList sxt_SFun X /\ sk_compile X = sx_Some Q)")
		(theorem F skfOnly ((X Q class) (n p w set)) (str "(" compiled #" /\ pNat n) /\ pr n p e. yod_prog sk_io -> (pr n w e. yod_prog Q <-> w = p)")
			(note '(Lsyl skq_routines (iand (Lsyl anl anl) anr))
				`(ibid (exp (Lsyl skqSameBlock (iand (iand (Lsyl skq_typed (Lsyl (Lsyl anl anl) ,(up 2))) (Lsyl (Lsyl anr anl) ,(up 2))) (iand anr ,(at 2 1)))))
					(exp (sylc xElL (sylc xPairEq ,refl (opsSym anr)) ,(at 2 1))))))
		(theorem F skfThere1 ((X Q N V class) (bound w set) (hn #"pNat N") (hv #"xSet V") (h #"skv_is (yod_prog sk_io) N V")) (str compiled " -> skv_is (yod_prog Q) N V")
			(named (with-sets '((q1 (La1i (ax_mp hn abpD_natSet))) (q2 (La1i hv))) (λ (d lf rl eq)
				(lf '(skv_is (yod_prog Q) q1 q2)
					`(iand (La1i (iani xSetS xSetS)) (!! iald w (Lsyl skfOnly (iand (iand ,(up d) ,(rl '(pNat q1) '(La1i hn)))
						(Lsyl skv_val ,(rl '(skv_is (yod_prog (sk_io)) q1 q2) '(La1i h))))))))))))
		(theorem F skf_there ((X Q N V class) (hn #"pNat N") (hv #"xSet V") (h #"skv_is (yod_prog sk_io) N V")) (str compiled " -> skv_is (yod_prog Q) N V")
			(named '(skfThere1 hn hv h)))
		# the conjunction for the blocks from I to J
		(define (blocks i j)
			(let ((p `(skf_there ,(bkM-nat i) ,(block-set i) ,(name "skfBlock" i)))) (if (= i j) p `(iand ,p ,(blocks (+ i 1) j)))))
		(theorem F pub skf_blocks ((X Q class)) (str compiled " -> skl_blocks (yod_prog Q) /\\ skd_blocks (yod_prog Q)")
			`(iand ,(blocks 0 14) ,(blocks 15 28)))
))
