# What the lowering gives: its tests, how many blocks there are and where they are
(define-library (backend collector proof output)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V mps)
		(prefix (only (backend collector proof export lower) F) backend/collector/proof/export/lower:)
		(prefix (only (backend object proof heads) F) backend/object/proof/heads:)
		(prefix (only (backend object proof newfits) F) backend/object/proof/newfits:))
	(export F by-list number tr sym both)
	(begin
		(define F (unit "backend/collector/proof/output"))
		(import-unit F backend/collector/proof/export/lower:F)
		(import-unit F backend/object/proof/heads:F)
		(import-unit F backend/object/proof/newfits:F)
		(define str string-append)
		(define cons-set '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))))
		(define blocks-sized '(La1i obl_blocksSized))
		(define nil-sized '(La1i (ax_mp sx_isList_Nil (ax_mp obl_blocksSized sx_isListSized))))
		(define (tr . ps) (let ((r (reverse ps))) (fold (λ (t p) `(mEqTrd ,p ,t)) (car r) (cdr r))))
		(define (sym p) `(opsSym ,p))
		(define (len-of eq) `(Lsyl natvEq (Lsyl list_lenEq ,eq)))
		(define-values (nil-eqs cons-eqs flat-eqs) (values
			'((cgp_appNil (Y) ((sx_isList (sxt_BBlock) Y) (sx_sized (sx_Nil))) (list_append (sx_Nil) Y))
				(cgp_blocksNil (Q) ((ws_isSet Q) (sx_sized (sx_Nil))) (cg_blocks Q (sx_Nil)))
				(cgp_triplesNil (I G) ((ws_isSet I) (ws_isSet G) (sx_sized (sx_Nil))) (cg_triples (sx_Nil) I G)))
			'((cgp_appCons (H L Y) ((sx_isList (sxt_BBlock) (sx_Cons H L)) (sx_isList (sxt_BBlock) Y)) (list_append (sx_Cons H L) Y))
				(cgp_blocksCons (Q S T R) ((ws_isSet Q) (sx_isList (sxt_OBlock) (sx_Cons (sx_oBlock S T) R))) (cg_blocks Q (sx_Cons (sx_oBlock S T) R)))
				(cgp_triplesCons (P R I G) ((sx_isList (sxt_Pair) (sx_Cons P R)) (sx_isNat I) (sx_isNat G)) (cg_triples (sx_Cons P R) I G)))
			'((cgp_collectorIs (R N) () (cg_collector R N)) (cgp_numberedIs (R G) () (cg_numbered R G)))))
		(generate F (λ (env mutation) (map (λ (r)
			(equation env r 'cg_term 'cg_save 'cg_reload 'nat_add 'nat_lt 'cg_begin 'cg_slots 'cg_octets 'cg_scan 'cg_clear 'cg_end 'cg_make)) (append nil-eqs (append cons-eqs flat-eqs)))))
		# P of a list, by the congruence CG of P, NIL and STEP from ((the type of h /\ that of l) /\ P l)
		(define (by-list cg nil elem step)
			`(Lsyl (!! sx_abE u v ,cg) (!! sx_isListInd h l (ax_mp ,nil (ax_mp sx_Nil_set (!! sx_abI u v ,cg)))
				(exp (exp (sylc (!! sx_abI u v ,cg) ,cons-set (Lsyl ,step (iand (iand (Lsyl ,elem (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE u v ,cg) (Lsyl sx_elOf anr))))))))))

		# -- Two lists of blocks

		(theorem F cgp_zeroL ((N S class)) "pNat N -> S = mz -> pAdd S N = N" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_sucL ((A B L N S class)) #"pNat L /\ pNat N -> (A = ms B /\ B = pAdd L N) /\ S = ms L -> A = pAdd S N" (proof (by lia :cert ((2 -1) (1 1) (0 1)))))
		(theorem F cgp_sucAt ((S L I K class)) #"pNat L /\ pNat I -> S = ms L /\ K = pAdd L I -> pAdd S I = ms K" (proof (by lia :cert ((1 -1) (0 1)))))
		(def F local cgp_app ((Y X class) (dummy i v set)) wff (str
			#"sx_isList sxt_BBlock Y -> natv (list_len (list_append X Y)) = pAdd (natv (list_len X)) (natv (list_len Y)) /\ "
			#"(A. i A. v (pr i v e. sxd_prog X -> pr i v e. sxd_prog (list_append X Y)) /\ "
				"A. i A. v (pr i v e. sxd_prog Y -> pr (pAdd (natv (list_len X)) i) v e. sxd_prog (list_append X Y)))"))
		(theorem F cgp_appCg ((Y A B class)) "A = B -> (cgp_app Y A <-> cgp_app Y B)" '(:steps (by congr)))
		# the number I1 of a block of the list with the type TY, by IN
		(define (number ty in) (fst `(Lmpd ,in (Lsyl (!! eal v1) (Lsyl (!! eal i1) ,(pth `(Lsyl obl_layAll ,ty) 'anl 'anl))))))
		(theorem F cgp_appBase ((Y class)) "cgp_app Y sx_Nil"
			(let ((zero (λ (nat) (mps 'cgp_zeroL nat '(La1i obl_lenNil)))))
				(named `(iand ,(tr (len-of `(sylc cgp_appNil Lid ,nil-sized)) (sym (zero 'obl_lenNat))) (iand
					(!! iald i1 (!! iald v1 (exp (Lsyl xNone (iand (La1i sxd_progNil) anr)))))
					(!! iald i1 (!! iald v1 (exp (mpbird (Lsyl obl_elR (Lsyl congr_sxd_prog (sylc cgp_appNil anl ,nil-sized)))
						(sylc xElL (Lsyl xEq1 ,(sym (zero (number 'anl 'anr)))) anr))))))))))
		(theorem F cgp_appStep ((Y class) (h l set)) #"(sx_isBBlock h /\ sx_isList sxt_BBlock l) /\ cgp_app Y l -> cgp_app Y (sx_Cons h l)"
			(let* ((h-ty (λ (d) (pth (up d) 'anl 'anl 'anl))) (l-ty (λ (d) (pth (up d) 'anl 'anl 'anr))) (y-ty (λ (d) (pth (up d) 'anr))) (old (λ (d) `(Lsyl (Lmpd anr anlr) ,(up d))))
					(is (λ (d) `(sylc cgp_appCons (sylc sx_isList_Cons (Lsyl sx_isBBlock_el ,(h-ty d)) ,(l-ty d)) ,(y-ty d))))
					(app-ty (λ (d) (mps 'list_appendTy (l-ty d) (y-ty d) blocks-sized))) (len (λ (d) `(Lsyl obl_lenCons (iand ,(h-ty d) ,(l-ty d))))) (nat (λ (ty) `(Lsyl obl_lenNat ,ty)))
					(source (mps 'sxd_progCons (h-ty 1) (l-ty 1))) (target (λ (d) (tr `(Lsyl congr_sxd_prog ,(is d)) (mps 'sxd_progCons (h-ty d) (app-ty d)))))
					(there (λ (d p) `(mpbird (Lsyl obl_elR ,(target d)) ,p))) (kept (λ (d i . path) `(Lsyl (!! eal v1) (Lsyl (!! eal ,i) ,(apply pth (cons (old d) path))))))
					(i-nat (number (y-ty 1) 'anr)))
				(named `(exp (iand
					,(mps 'cgp_sucL `(iand ,(nat (l-ty 0)) ,(nat (y-ty 0))) `(iand (iand ,(tr (len-of (is 0)) `(Lsyl obl_lenCons (iand ,(h-ty 0) ,(app-ty 0)))) ,(fst (old 0))) ,(len 0)))
					(iand
						(!! iald i1 (!! iald v1 (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j1)) (mpbid (Lsyl obl_elR ,source) anr)) (eord
							(exp ,(there 2 `(mpbird (Lsyl (obl_consZeroC ,V) anrl) anrr)))
							(!! opsElim j1 (exp ,(there 2 `(mpbird (Lsyl (obl_consUpC ,V) anrl) (Lmpd anrr ,(kept 2 'j1 'anr 'anl)))))))))))
						(!! iald i1 (!! iald v1 (exp (!! opsUseNat k1 (sylc pAddNat ,(nat (l-ty 1)) ,i-nat)
							(sylc xElL (Lsyl xEq1 ,(sym (mps 'cgp_sucAt `(Lsyl (iand ,(nat (l-ty 1)) ,i-nat) anl) `(iand ,(len 2) anrr))))
								,(there 2 `(Lsyl (obl_consAfter ,V) (sylc xElL (Lsyl xEq1 (opsSym anrr)) (Lmpd anlr ,(kept 2 'i1 'anr 'anr))))))))))))))))
		(theorem F cgp_appAll1 ((X Y class) (bound h l u v set)) "sx_isList sxt_BBlock X -> cgp_app Y X" (by-list 'cgp_appCg 'cgp_appBase 'sx_isBBlock_elE 'cgp_appStep))
		(theorem F cgp_appAll ((X Y class)) #"sx_isList sxt_BBlock X /\ sx_isList sxt_BBlock Y -> cgp_app Y X" (named '(Lsyl cgp_appAll1 anl)))

		# -- How many blocks there are

		(def F local cgp_lenB ((Q X class)) wff "sx_isProgram Q -> natv (list_len (cg_blocks Q X)) = natv (list_len X)")
		(theorem F cgp_lenBCg ((Q A B class)) "A = B -> (cgp_lenB Q A <-> cgp_lenB Q B)" '(:steps (by congr)))
		(theorem F cgp_lenBBase ((Q class)) "cgp_lenB Q sx_Nil" (len-of `(sylc cgp_blocksNil sx_indSet ,nil-sized)))
		(theorem F cgp_lenBAt ((Q S T L class))
			#"((sx_isList__OTy S /\ sx_isOTerm T) /\ sx_isList sxt_OBlock L) /\ cgp_lenB Q L -> cgp_lenB Q (sx_Cons (sx_oBlock S T) L)"
			(let* ((s-ty `(Lsyl sx_isList__OTyInst ,(pth 'anl 'anl 'anl 'anl))) (t-ty (pth 'anl 'anl 'anl 'anr)) (l-ty (pth 'anl 'anl 'anr)) (ty64 '(La1i obl_isTy64))
					(sig `(sylc sx_isList_Cons (Lsyl sx_isBTy_el ,ty64) (sylc sx_isList_Cons (Lsyl sx_isBTy_el ,ty64) (Lsyl ol_typesTy ,s-ty))))
					(body (mps 'cg_termTy 'anr t-ty `(sylc ol_paramsTy ,s-ty (La1i ,(sxb-isnat 1))))) (block `(sylc sx_isOBlock_oBlock ,s-ty ,t-ty)))
				`(exp ,(tr (len-of `(sylc cgp_blocksCons (Lsyl sx_indSet anr) (sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,block) ,l-ty)))
					`(Lsyl obl_lenCons (iand (sylc sx_isBBlock_bBlock ,sig ,body) (sylc cg_blocksTy anr ,l-ty)))
					`(Lsyl Tsuceq (Lmpd anr anlr)) (sym `(Lsyl obl_lenOCons (iand ,block ,l-ty)))))))
		(theorem F cgp_lenBStep ((Q class) (h l set) (bound s t set)) #"(sx_isOBlock h /\ sx_isList sxt_OBlock l) /\ cgp_lenB Q l -> cgp_lenB Q (sx_Cons h l)"
			`(Lmpd (Lsyl (!! obl_blockForm s t) anll) (!! opsElim s (!! opsElim t (exp (mpbird (Lsyl cgp_lenBCg (sylc sx_Cons_eq anrr ,same))
				(Lsyl cgp_lenBAt (iand (iand anrl ,(pth (up 1) 'anl 'anr)) ,(pth (up 1) 'anr)))))))))
		(theorem F cgp_lenBAll ((Q X class) (bound h l u v s t set)) "sx_isList sxt_OBlock X -> cgp_lenB Q X"
			(by-list 'cgp_lenBCg 'cgp_lenBBase 'sx_isOBlock_elE '(!! cgp_lenBStep s t)))
		(theorem F cgp_lenBlocks ((Q X class)) #"sx_isProgram Q /\ sx_isList sxt_OBlock X -> natv (list_len (cg_blocks Q X)) = natv (list_len X)"
			(named '(Lmpd anl (Lsyl cgp_lenBAll anr))))

		(define three "(Tb1 u1)")
		(def F local cgp_lenT ((G X class) (dummy i set)) wff (str #"sx_isNat G -> A. i (sx_isNat i -> natv (list_len (cg_triples X i G)) = pMul " three " (natv (list_len X)))"))
		(theorem F cgp_lenTCg ((G A B class)) "A = B -> (cgp_lenT G A <-> cgp_lenT G B)" '(:steps (by congr)))
		(theorem F cgp_threeNone ((L class)) (str "L = mz -> pMul " three " L = mz") (proof (by lia :cert ((0 3)))))
		(theorem F cgp_threeMore ((A B C D L M class)) (str #"pNat L -> ((A = ms B /\ B = ms C) /\ (C = ms D /\ D = pMul " three #" L)) /\ M = ms L -> A = pMul " three " M") (proof (by lia :cert ((4 -3) (0 1) (3 1) (1 1) (2 1)))))
		(theorem F cgp_lenTBase ((G class)) "cgp_lenT G sx_Nil"
			(named `(!! iald i1 (exp ,(tr (len-of (mps 'cgp_triplesNil '(Lsyl sx_indSet anr) '(Lsyl sx_indSet anl) nil-sized)) '(La1i obl_lenNil)
				(sym '(La1i (ax_mp obl_lenNil cgp_threeNone))))))))
		(theorem F cgp_lenPNat ((L class)) "sx_isList sxt_Pair L -> sx_isNat (list_len L)" '(sylc list_lenTy Lid (La1i sxt_PairSized)))
		(theorem F cgp_lenPCons ((H L class)) #"sx_isPair H /\ sx_isList sxt_Pair L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			(tr `(Lsyl natvEq ,(mps 'sxa_lenC '(Lsyl sx_indSet anl) '(Lsyl sx_indSet anr) '(sylc sx_isListSized (La1i sxt_PairSized) (sylc sx_isList_Cons (Lsyl sx_isPair_el anl) anr))))
				'(Lsyl sxa_incV (Lsyl cgp_lenPNat anr))))
		(define next-i `(sylc nat_addTy anr (La1i ,(sxb-isnat 3))))
		(theorem F cgp_lenTStep ((G class) (h l set)) #"(sx_isPair h /\ sx_isList sxt_Pair l) /\ cgp_lenT G l -> cgp_lenT G (sx_Cons h l)"
			(let* ((h-ty (pth (up 2) 'anl 'anl)) (l-ty (pth (up 2) 'anl 'anr)) (g-ty 'anlr) (sig (λ (which) (pth `(Lsyl sx_isPairInv ,h-ty) 'anr which)))
					(rest-ty (mps 'cg_triplesTy l-ty next-i g-ty)) (one (λ (which) `(Lsyl cg_reloadTy ,(sig which)))) (cons-ty (λ (b r) `(sylc sx_isList_Cons (Lsyl sx_isBBlock_el ,b) ,r)))
					(more (λ (b r) `(Lsyl obl_lenCons (iand ,b ,r)))) (r1 (cons-ty (one 'anr) rest-ty)) (r2 (cons-ty (one 'anl) r1)))
				(named `(exp (!! iald i1 (exp ,(mps 'cgp_threeMore `(Lsyl natvNat (Lsyl cgp_lenPNat ,l-ty))
					`(iand (iand
						(iand ,(tr (len-of (mps 'cgp_triplesCons `(sylc sx_isList_Cons (Lsyl sx_isPair_el ,h-ty) ,l-ty) 'anr g-ty))
								(more (mps 'cg_saveTy 'anr g-ty (sig 'anl) (sig 'anr)) r2)) ,(more (one 'anl) r1))
						(iand ,(more (one 'anr) rest-ty) (!! opsUse k1 (Lsyl sx_indSet ,next-i)
							,(tr (len-of (mps 'cg_triplesEq same '(opsSym anr) same))
								`(Lmpd (mpbird (Lsyl sx_indCong anr) (Lsyl ,next-i anl)) (Lsyl (!! eal k1) (Lmpd (Lsyl anlr anl) ,(pth (up 3) 'anr))))))))
						(Lsyl cgp_lenPCons (iand ,h-ty ,l-ty))))))))))
		(theorem F cgp_lenTAll ((G X class) (bound h l u v set)) "sx_isList sxt_Pair X -> cgp_lenT G X" (by-list 'cgp_lenTCg 'cgp_lenTBase 'sx_isPair_elE 'cgp_lenTStep))
		(theorem F cgp_lenTriples ((X I G class)) (str #"sx_isList sxt_Pair X /\ (sx_isNat I /\ sx_isNat G) -> natv (list_len (cg_triples X I G)) = pMul " three " (natv (list_len X))")
			(named `(!! opsUse i1 (Lsyl sx_indSet ,(pth 'anr 'anl)) ,(tr (len-of (mps 'cg_triplesEq same '(opsSym anr) same))
				`(Lmpd (mpbird (Lsyl sx_indCong anr) ,(pth 'anl 'anr 'anl)) (Lsyl (!! eal i1) (Lmpd ,(pth 'anl 'anr 'anr) (Lsyl (Lsyl cgp_lenTAll anl) anl))))))))

		(define seven (fold (λ (t _) (str "(ms " t ")")) "mz" (iota 0 1 7)))
		(theorem F cgp_lenCollector ((R N class)) (str #"sx_isRoom R /\ sx_isNat N -> natv (list_len (cg_collector R N)) = " seven)
			(let* ((room (λ path (apply pth (cons '(Lsyl sx_isRoomInv anl) (cons 'anr path)))))
					(blocks (list (mps 'cg_beginTy (room 'anr 'anl) 'anr) (mps 'cg_slotsTy (room 'anl) 'anr) '(Lsyl cg_octetsTy anr) '(Lsyl cg_scanTy anr) '(Lsyl cg_clearTy anr)
						(mps 'cg_endTy (room 'anr 'anl) (room 'anr 'anr 'anl) (room 'anr 'anr 'anr) 'anr) '(La1i cg_makeTy)))
					# the type and the length of the list, from the last block on
					(all (foldr (λ (b r) (cons `(sylc sx_isList_Cons (Lsyl sx_isBBlock_el ,b) ,(car r)) (tr `(Lsyl obl_lenCons (iand ,b ,(car r))) `(Lsyl Tsuceq ,(cdr r)))))
						'((La1i sx_isList_Nil) . (La1i obl_lenNil)) blocks)))
				(tr (len-of '(La1i cgp_collectorIs)) (cdr all))))

		# -- What is taken, and the types of it all

		(def F local cgp_input ((R P class)) wff #"sx_isRoom R /\ sx_isList sxt_OBlock P")
		(def F cgp_tests ((R P class)) wff (str #"(cg_sane R = sx_True /\ cg_numbered R (cg_program_g P) = sx_True) /\ "
			#"((ol_starts P = sx_True /\ ol_fits_all P = sx_True) /\ cg_fits_all (cg_program_ss P) P = sx_True)"))
		(def F cgp_info ((P class)) class "sx_program (cg_program_n P) (cg_program_ss P) (cg_program_ps P)")
		(define mine "(cg_blocks (cgp_info P) P)")
		(define triples "(cg_triples (cg_program_ps P) (cg_program_i P) (cg_program_g P))")
		(define collector "(cg_collector R (cg_program_g P))")
		(def F cgp_out ((R P class)) class (str "sx_Cons (cg_start R) (list_append " mine " (list_append " triples " " collector "))"))
		(theorem F cgp_ssTy ((P class)) "sx_isList sxt_OBlock P -> sx_isSigs (cg_program_ss P)" (mps 'cg_sigsTy 'Lid '(La1i sx_isNat_Z) '(La1i sx_isSigs_sNone)))
		(theorem F cgp_psTy ((P class)) "sx_isList sxt_OBlock P -> sx_isList sxt_Pair (cg_program_ps P)" (mps 'cg_all_pairsTy 'cgp_ssTy 'Lid '(La1i sx_isList_Nil)))
		(theorem F cgp_iTy ((P class)) "sx_isList sxt_OBlock P -> sx_isNat (cg_program_i P)" '(Lsyl nat_incTy obl_lenOTy))
		(define lenPs '(Lsyl cgp_lenPNat cgp_psTy))
		(theorem F cgp_gTy ((P class)) "sx_isList sxt_OBlock P -> sx_isNat (cg_program_g P)" `(sylc nat_addTy cgp_iTy (sylc nat_mulTy (La1i ,(sxb-isnat 3)) ,lenPs)))
		(theorem F cgp_infoIs ((P class)) "sx_isList sxt_OBlock P -> sx_isProgram (cgp_info P)" (mps 'sx_isProgram_program 'obl_lenOTy 'cgp_ssTy 'cgp_psTy))
		(theorem F cgp_mineTy ((P class)) (str "sx_isList sxt_OBlock P -> sx_isList sxt_BBlock " mine) '(sylc cg_blocksTy cgp_infoIs Lid))
		(theorem F cgp_triplesTy ((P class)) (str "sx_isList sxt_OBlock P -> sx_isList sxt_BBlock " triples) (mps 'cg_triplesTy 'cgp_psTy 'cgp_iTy 'cgp_gTy))
		(theorem F cgp_collectorTy ((R P class)) (str "cgp_input R P -> sx_isList sxt_BBlock " collector) '(sylc cg_collectorTy anl (Lsyl cgp_gTy anr)))
		(define tail-ty (mps 'list_appendTy '(Lsyl cgp_triplesTy anr) 'cgp_collectorTy blocks-sized))
		(define rest-ty (mps 'list_appendTy '(Lsyl cgp_mineTy anr) tail-ty blocks-sized))

		(define (both ty h) `(Lsyl obl_andTrue (iand ,ty ,h)))
		(theorem F cgp_takesAt ((R P B class)) #"cgp_input R P /\ cg_program R P = sx_Some B -> cgp_tests R P /\ B = cgp_out R P"
			(let* ((r (pth (up 1) 'anl 'anl)) (p (pth (up 1) 'anl 'anr)) (sane `(Lsyl cg_saneTy ,r)) (starts `(Lsyl ol_startsTy ,p))
					(starts-fits `(sylc bool_andTy ,starts (Lsyl ol_fits_allTy ,p)))
					(all (both `(sylc bool_andTy ,sane (sylc cg_numberedTy ,r (Lsyl cgp_gTy ,p))) 'anr)) (second (both starts-fits (snd all))))
				`(casesd
					(exp (iand (iand ,(both sane (fst all)) (iand ,(both starts (fst second)) ,(snd second))) (Lsyl sx_Some_inj1 (mEqTrd (opsSym anlr) (Lsyl ws_ifT anr)))))
					(exp (sylc absurd (La1i ,(sx-sym-ne 'None 'Some)) (mEqTrd (opsSym (La1i sx_headNode)) (mEqTrd (Lsyl sx_headEq (mEqTrd (opsSym (Lsyl ws_ifF anr)) anlr)) (La1i sx_headNode))))))))
		(theorem F pub cgp_takes ((R P B class)) #"sx_isRoom R /\ sx_isList sxt_OBlock P -> cg_program R P = sx_Some B -> cgp_tests R P /\ B = cgp_out R P" '(exp cgp_takesAt))
		(theorem F pub cgp_infoTy ((P class)) #"sx_isList sxt_OBlock P -> sx_isProgram (cgp_info P) /\ sx_isNat (cg_program_g P)" '(iand cgp_infoIs cgp_gTy))
		(theorem F pub cgp_outTy ((R P class)) #"sx_isRoom R /\ sx_isList sxt_OBlock P -> sx_isList sxt_BBlock (cgp_out R P)"
			`(sylc sx_isList_Cons (Lsyl sx_isBBlock_el (Lsyl cg_startTy anl)) ,rest-ty))

		# -- The numbers

		(theorem F cgp_iIs ((P class)) "sx_isList sxt_OBlock P -> natv (cg_program_i P) = ms (natv (list_len P))" '(Lsyl sxa_incV obl_lenOTy))
		(theorem F cgp_gIs ((P class)) (str "sx_isList sxt_OBlock P -> natv (cg_program_g P) = pAdd (natv (cg_program_i P)) (pMul " three " (natv (list_len (cg_program_ps P))))")
			(tr `(sylc sxa_addV cgp_iTy (sylc nat_mulTy (La1i ,(sxb-isnat 3)) ,lenPs))
				`(sylc pAddEq ,same ,(tr `(sylc sxa_mulV (La1i ,(sxb-isnat 3)) ,lenPs) `(sylc pMulEq ,(sxb-natv 3) ,same)))))
		(theorem F cgp_tailIs ((R P class)) (str "cgp_input R P -> natv (list_len (list_append " triples " " collector ")) = pAdd (pMul " three " (natv (list_len (cg_program_ps P)))) " seven)
			(let ((g '(Lsyl cgp_gTy anr)))
				(named (tr (fst `(Lmpd cgp_collectorTy (Lsyl cgp_appAll (iand (Lsyl cgp_triplesTy anr) cgp_collectorTy))))
					`(sylc pAddEq (Lsyl cgp_lenTriples (iand (Lsyl cgp_psTy anr) (iand (Lsyl cgp_iTy anr) ,g))) (Lsyl cgp_lenCollector (iand anl ,g)))))))
		(theorem F cgp_count ((A T G I B D N C class)) (str #"(pNat A /\ pNat T) /\ pNat C -> (((N = ms B /\ B = pAdd A D) /\ D = pAdd T " seven #") /\ (I = ms A /\ G = pAdd I T)) /\ paLT (pAdd G u10) C -> paLT N C")
			(proof (by lia :cert ((0 1) (1 1) (2 1) (3 -1) (4 -1) (5 1)))))
		(theorem F pub cgp_fewer ((R P class))
			#"(sx_isRoom R /\ sx_isList sxt_OBlock P) /\ cg_numbered R (cg_program_g P) = sx_True -> paLT (natv (list_len (cgp_out R P))) (natv (sx_arg1 R))"
			(let* ((r-ty (pth '(Lsyl sx_isRoomInv anll) 'anr 'anl)) (p (λ (l) `(Lsyl ,l anlr))) (in (λ (l) `(Lsyl ,l anl))) (nat (λ (l) `(Lsyl natvNat ,l))) (sixteen (sxb-isnat 16)))
				(named (mps 'cgp_count
					`(iand (iand ,(nat (p 'obl_lenOTy)) (sylc pMulNat (La1i ,(bkM-nat 3)) ,(nat (p lenPs)))) ,(nat r-ty))
					`(iand (iand (iand (iand
								(Lsyl obl_lenCons (iand (Lsyl cg_startTy anll) ,(in rest-ty)))
								,(tr (fst `(Lmpd ,(in tail-ty) (Lsyl cgp_appAll (iand ,(p 'cgp_mineTy) ,(in tail-ty))))) `(sylc pAddEq (Lsyl cgp_lenBlocks (iand ,(p 'cgp_infoIs) anlr)) ,same)))
							,(in 'cgp_tailIs)) (iand ,(p 'cgp_iIs) ,(p 'cgp_gIs)))
						(mpbid (Lsyl obl_layLt ,(tr `(sylc sxa_addV ,(p 'cgp_gTy) (La1i ,sixteen)) `(sylc pAddEq ,same ,(sxb-natv 16))))
							(mpbid (sylc sxa_ltV (sylc nat_addTy ,(p 'cgp_gTy) (La1i ,sixteen)) ,r-ty) (mEqTrd (opsSym (La1i cgp_numberedIs)) anr))))))))

		# -- The places

		(def F cgp_from ((X N Y class) (dummy i v set)) wff "A. i A. v (pr i v e. sxd_prog Y -> pr (pAdd N i) v e. sxd_prog X)")
		(theorem F pub cgp_fromAt ((X N Y class) (bound i v set)) "cgp_from X N Y -> pr i v e. sxd_prog Y -> pr (pAdd N i) v e. sxd_prog X" '(Lsyl (!! eal v) (!! eal i)))
		(theorem F cgp_fromTo ((X N M Y class)) "N = M -> (cgp_from X N Y <-> cgp_from X M Y)" '(:steps (by congr)))
		(theorem F cgp_oneMore ((I N class)) #"pNat I -> N = ms mz -> pAdd N I = ms I" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_assoc ((N L I K class)) #"(pNat N /\ pNat L) /\ pNat I -> K = pAdd L I -> pAdd N K = pAdd (pAdd N L) I" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_fromCons ((H L class)) #"sx_isBBlock H /\ sx_isList sxt_BBlock L -> cgp_from (sx_Cons H L) (ms mz) L"
			(named `(!! iald i1 (!! iald v1 (exp (sylc xElL (Lsyl xEq1 ,(sym (mps 'cgp_oneMore (number (pth (up 1) 'anr) 'anr) same)))
				(mpbird (Lsyl obl_elR (Lsyl ,(mps 'sxd_progCons 'anl 'anr) anl)) (Lsyl (obl_consAfter ,V) anr))))))))
		(theorem F cgp_fromApp ((X N Y Z class))
			#"((sx_isList sxt_BBlock Y /\ sx_isList sxt_BBlock Z) /\ pNat N) /\ cgp_from X N (list_append Y Z) -> cgp_from X N Y /\ cgp_from X (pAdd N (natv (list_len Y))) Z"
			(let* ((app (λ (d) `(Lmpd ,(pth (up d) 'anl 'anl 'anr) (Lsyl cgp_appAll ,(pth (up d) 'anl 'anl))))) (at-i (λ (p) `(Lsyl (!! eal v1) (Lsyl (!! eal i1) ,p))))
					(i-nat (number (pth (up 1) 'anl 'anl 'anr) 'anr)) (len `(Lsyl obl_lenNat ,(pth (up 1) 'anl 'anl 'anl))))
				(named `(iand
					(!! iald i1 (!! iald v1 (exp (Lmpd (Lmpd anr ,(at-i (pth (app 1) 'anr 'anl))) ,(at-i (pth (up 1) 'anr))))))
					(!! iald i1 (!! iald v1 (exp (!! opsUseNat k1 (sylc pAddNat ,len ,i-nat)
						(sylc xElL (Lsyl xEq1 ,(mps 'cgp_assoc `(iand (iand ,(pth (up 2) 'anl 'anr) (Lsyl ,len anl)) (Lsyl ,i-nat anl)) 'anrr))
							(Lmpd (sylc xElL (Lsyl xEq1 (opsSym anrr)) (Lmpd anlr ,(at-i (pth (app 2) 'anr 'anr)))) (Lsyl (!! eal v1) (Lsyl (!! eal k1) ,(pth (up 2) 'anr)))))))))))))
		(theorem F cgp_first ((H L class)) #"sx_isBBlock H /\ sx_isList sxt_BBlock L -> pr mz (sxd_block H) e. sxd_prog (sx_Cons H L)"
			`(!! opsUse z1 (La1i ,(num 0)) (sylc xElL (Lsyl xEq1 anr) (mpbird (Lsyl obl_elR (Lsyl ,(mps 'sxd_progCons 'anl 'anr) anl)) (mpbird (Lsyl (obl_consZeroC sxd_blockSet) anr) ,same)))))
		(theorem F pub cgp_places ((R P class)) (str #"sx_isRoom R /\ sx_isList sxt_OBlock P -> "
				#"(pr mz (sxd_block (cg_start R)) e. sxd_prog (cgp_out R P) /\ cgp_from (cgp_out R P) (ms mz) " mine #") /\ "
				"(cgp_from (cgp_out R P) (natv (cg_program_i P)) " triples #" /\ cgp_from (cgp_out R P) (natv (cg_program_g P)) " collector ")")
			(let* ((typed `(iand (Lsyl cg_startTy anl) ,rest-ty)) (one '(La1i (ax_mp pZeroNat pSuccNat)))
					(mine-tail `(Lsyl cgp_fromApp (iand (iand (iand (Lsyl cgp_mineTy anr) ,tail-ty) ,one) (Lsyl cgp_fromCons ,typed))))
					(at-i (tr `(sylc pAddEq ,same (Lsyl cgp_lenBlocks (iand (Lsyl cgp_infoIs anr) anr))) (mps 'cgp_oneMore '(Lsyl natvNat (Lsyl obl_lenOTy anr)) same) (sym '(Lsyl cgp_iIs anr))))
					(i-nat '(Lsyl natvNat (Lsyl cgp_iTy anr)))
					(two `(Lsyl cgp_fromApp (iand (iand (iand (Lsyl cgp_triplesTy anr) cgp_collectorTy) ,i-nat) (mpbid (Lsyl cgp_fromTo ,at-i) ,(snd mine-tail)))))
					(at-g (tr `(sylc pAddEq ,same (Lsyl cgp_lenTriples (iand (Lsyl cgp_psTy anr) (iand (Lsyl cgp_iTy anr) (Lsyl cgp_gTy anr))))) (sym '(Lsyl cgp_gIs anr)))))
				`(iand (iand (Lsyl cgp_first ,typed) ,(fst mine-tail)) (iand ,(fst two) (mpbid (Lsyl cgp_fromTo ,at-g) ,(snd two))))))
		))
