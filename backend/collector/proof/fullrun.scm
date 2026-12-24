# The code of a `ref_new` without room, up to the block that saves the roots or to the 2nd target
(define-library (backend collector proof fullrun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof text) decoder numeral)
		(only (backend object proof simtac) V nat mps congr)
		(only (backend collector proof kept) all)
		(only (backend collector proof walktac) small bv64)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:)
		(prefix (only (backend collector proof export lower) F) backend/collector/proof/export/lower:)
		(prefix (only (backend object proof values) F) backend/object/proof/values:)
		(prefix (only (backend object proof envs) F) backend/object/proof/envs:))
	(export F show tb)
	(begin
		(define F (unit "backend/collector/proof/fullrun"))
		(import-unit F backend/collector/proof/walk:F)
		(import-unit F backend/collector/proof/export/lower:F)
		(import-unit F backend/object/proof/values:F)
		(import-unit F backend/object/proof/envs:F)
		(define str string-append)
		(define Z (num 0))
		(define tr 'sxd_trSet)
		# a term as text
		(define (show t)
			(cond ((symbol? t) (symbol->string t)) ((null? (cdr t)) (symbol->string (car t)))
				(else (str "(" (symbol->string (car t)) (string-concatenate (map (λ (a) (str " " (show a))) (cdr t))) ")"))))
		(define (tb n) (cond ((= n 0) '(mz)) ((= n 1) '(u1)) ((= 1 (remainder n 2)) `(Tb1 ,(tb (quotient n 2)))) (else `(Tb0 ,(tb (quotient n 2))))))
		(define (sx n) (show (numeral n)))
		(define (n k) (show (tb k)))

		(def F cgx_typed ((X A B N E O F class)) wff
			#"(sx_isProgram X /\ (sx_isNat A /\ sx_isNat B)) /\ ((sx_isNat N /\ sx_isList sxt_Nat E) /\ (sx_isNat O /\ sx_isList sxt_Nat F))")
		(def F cgx_index ((X N O class)) class "cg_index (sx_pair (cg_types (sx_arg2 X) N) (cg_types (sx_arg2 X) O)) (sx_arg3 X) sx_Z")
		(def F cgx_names ((A B E F class)) class (str "sx_Cons " (sx 1) " (sx_Cons " (sx 2) " (sx_Cons A (list_append (ol_xs E) (list_append (ol_xs F) "
			"(sx_Cons B (sx_Cons " (sx 4082) " (sx_Cons " (sx 4083) " sx_Nil)))))))"))
		(def F cgx_block ((X I class)) class (str "nat_add (nat_inc (sx_arg1 X)) (nat_mul " (sx 3) " I)"))
		(def F cgx_kept ((G H class) (dummy i v set)) wff
			(str #"A. i A. v (~ i = mz /\ (~ i = " (n 4082) #" /\ ~ i = " (n 4083) ") -> (pr i v e. G <-> pr i v e. H))"))
		(def F cgx_fails ((P D R M L V G Y Q K C class) (dummy u set)) wff "A. u (obl_env L V G u Y Q -> cgr_goes P D R M u K C)")
		(define (targets g) (str "(pr " (n 4082) " (pr (yb_code S1) W1) e. " g #" /\ pr " (n 4083) " (pr (yb_code S2) W2) e. " g ")"))
		(def F cgx_saves ((P D R M T S1 W1 S2 W2 J A C class) (dummy u set)) wff
			(str #"A. u ((abp_ybEnv u /\ cgx_kept T u) /\ " (targets "u") #" -> yb_argsOk u A /\ cgr_ok P D R J M (yb_args u A) C)"))
		(define F (congr-lemmas F '((cgx_kept 2 #t))))
		(theorem F cgx_failsAt ((P D R M L A G Y Q K C class) (g set) (bound z set)) "cgx_fails P D R M L A G Y Q K C -> obl_env L A G g Y Q -> cgr_goes P D R M g K C"
			(named (of-names `((z ,V)) '(imp (cgx_fails P D R M L A G Y Q K C) (imp (obl_env L A G z Y Q) (cgr_goes P D R M z K C))) '(!! eal z))))
		(theorem F cgx_savesAt ((P D R M T S1 W1 S2 W2 J A C class) (g set) (bound z set))
			(str "cgx_saves P D R M T S1 W1 S2 W2 J A C -> (abp_ybEnv g /\\ cgx_kept T g) /\\ " (targets "g") #" -> yb_argsOk g A /\ cgr_ok P D R J M (yb_args g A) C")
			(named (of-names `((z ,V))
				`(imp (cgx_saves P D R M T S1 W1 S2 W2 J A C)
					(imp (and (and (abp_ybEnv z) (cgx_kept T z)) (and (wcel (pr ,(tb 4082) (pr (yb_code S1) W1)) z) (wcel (pr ,(tb 4083) (pr (yb_code S2) W2)) z)))
						(and (yb_argsOk z A) (cgr_ok P D R J M (yb_args z A) C))))
				'(!! eal z))))

		# -- The text

		(define call "(cg_full X A B N E O F)")
		(define none "sx_head (cgx_index X N O) = sym_None")
		(define block '(cgx_block X (sx_arg1 (cgx_index X N O))))
		(define body
			`(sx_bLet (sx_Z) (sx_bConst ,(numeral 64) (sx_Z)) (sx_bLet (sx_Z) (sx_bEq ,(numeral 2) (sx_Z)) (sx_bBranch (sx_Z) (ol_fail O F)
				(sx_bLet ,(numeral 4082) (sx_bAddr (nat_inc N)) (sx_bLet ,(numeral 4083) (sx_bAddr (nat_inc O)) (sx_bJump ,block (cgx_names A B E F))))))))
		(define text
			`(yb_let (mz) (yb_const ,(tb 64) (mz)) (yb_let (mz) (yb_eq ,(tb 2) (mz)) (yb_branch (mz) (sxd_term (ol_fail O F))
				(yb_let ,(tb 4082) (yb_addr (ms (natv N))) (yb_let ,(tb 4083) (yb_addr (ms (natv O)))
					(yb_jump (natv ,block) (sxd_from1 (sxd_nats (cgx_names A B E F))))))))))
		(theorem F cgx_openNone ((X A B N E O F class)) (str none " -> " call " = ol_fail O F") 'ws_ifT)
		(theorem F cgx_openSome ((X A B N E O F class)) (str "~ " none " -> " call " = " (show body)) 'ws_ifF)
		# the types of its parts, in the context `cgx_typed`
		(define x-ty 'anll)
		(define (a-ty which) (pth 'anlr which))
		(define (target which part) (pth 'anr which part))
		(define (program . path) (apply pth (append (list `(Lsyl sx_isProgramInv ,x-ty) 'anr) path)))
		(define (nat-cons x l) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,x) ,l))
		(define (lit k) `(La1i ,(sxb-isnat k)))
		(define (app a b) (mps 'list_appendTy a b '(La1i sxt_NatSized)))
		(theorem F cgx_namesTy ((X A B N E O F class)) "cgx_typed X A B N E O F -> sx_isList sxt_Nat (cgx_names A B E F)"
			(nat-cons (lit 1) (nat-cons (lit 2) (nat-cons (a-ty 'anl) (app `(Lsyl ol_xsTy ,(target 'anl 'anr)) (app `(Lsyl ol_xsTy ,(target 'anr 'anr))
				(nat-cons (a-ty 'anr) (nat-cons (lit 4082) (nat-cons (lit 4083) '(La1i sx_isList_Nil))))))))))
		(theorem F cgx_indexTy ((X A B N E O F class)) "cgx_typed X A B N E O F -> sx_isOption sxt_Nat (cgx_index X N O)"
			(let ((types (λ (which) `(sylc cg_typesTy ,(program 'anr 'anl) ,(target which 'anl)))))
				(mps 'cg_indexTy `(sylc sx_isPair_pair ,(types 'anl) ,(types 'anr)) (program 'anr 'anr) '(La1i sx_isNat_Z))))
		(theorem F cgx_blockTy ((X A B N E O F class)) (str #"cgx_typed X A B N E O F /\ ~ " none " -> sx_isNat " (show block))
			`(sylc nat_addTy (Lsyl nat_incTy (Lsyl ,(program 'anl) anl)) (sylc nat_mulTy ,(lit 3) (Lsyl sx_isNat_elE
				(Lmpd (Lsyl sx_isOptionInv (Lsyl cgx_indexTy anl)) (eord
					(exp (sylc absurd anlr (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
					(exp anrr)))))))
		(theorem F cgx_text ((X A B N E O F class)) (str #"cgx_typed X A B N E O F /\ ~ " none " -> sxd_term " call " = " (show text))
			(let ((target (λ (which part) `(Lsyl ,(target which part) anl))))
				`(mEqTrd (Lsyl congr_sxd_term (Lsyl cgx_openSome anr)) ,(cdr ((decoder
					(list (cons '(ol_fail O F) `(sylc ol_failTy ,(target 'anr 'anl) ,(target 'anr 'anr))) (cons 'N (target 'anl 'anl)) (cons 'O (target 'anr 'anl))
						(cons block 'cgx_blockTy) (cons '(cgx_names A B E F) '(Lsyl cgx_namesTy anl)))
					(list (cons '(nat_inc N) `(Lsyl sxa_incV ,(target 'anl 'anl))) (cons '(nat_inc O) `(Lsyl sxa_incV ,(target 'anr 'anl)))))
					body)))))

		# -- The run, a name for each environment

		(theorem F cgx_letTo ((P L R M X F J U Y class) (g h b set) (hM #"xSet M") (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"h = yb_set g X (pr U Y) /\ (yb_layout P L /\ obl_does P L F g M U Y) -> cgr_goes P L R M h J b -> cgr_goes P L R M g (yb_let X F J) b"
			`(exp ,(mps `(cgr_let hM ,V hX hF hJ hU hY) 'anlr `(mpbid ,(congr 'congr_cgr_goes same same same same 'anll same same) anr))))
		(define word0 (pS bv64 Z))
		(define (bit k) (pS (pS Z (num 1)) (num k)))
		(define suc `(obl_msSetC ,nat))
		(define (code s) (pS (num 1) s))
		(define args-set '(ax_mp sxd_spSet sxd_from1Set))
		(define addr-op (pS Z (num 1) suc))
		(define const-op (pS Z Z (num 64) Z))
		(define eq-op (pS (num 1) (num 2) (num 2) Z))
		(define jump-set (pS (num 8) nat args-set))
		(define let4 (pS (num 5) (num 4083) addr-op jump-set))
		(define let3 (pS (num 5) (num 4082) addr-op let4))
		(define branch (pS (num 7) Z tr let3))
		(define let2 (pS (num 5) Z eq-op branch))
		(define (set-of name val) `(abp_setSet ,V (xSetP ,(num name) ,val)))
		(define (here name val eq) `(Lsyl (obl_setHere ,(num name) ,val) ,eq))
		(define (by-text p) `(mpbird ,(congr 'congr_cgr_goes same same same same same (car p) same) ,(cadr p)))
		(define does0 `(La1i (ax_mp ,(small 0) (obl_doesConst ,(num 64) ,Z))))

		(theorem F cgx_noMemory ((P D R L X A B N E O F class) (m t g v p q c set))
			(str #"((cgx_typed X A B N E O F /\ ~ " none #") /\ ((yb_layout P D /\ obl_env L v g t p q) /\ q = mz)) /\ cgx_fails P D R m L v g p q (sxd_term (ol_fail O F)) c -> "
				"cgr_goes P D R m t (sxd_term " call ") c")
			(let* ((lay (pth (up 2) 'anl 'anr 'anl 'anl)) (is0 (pth (up 2) 'anl 'anr 'anr))
					(tmp (λ (t x env eq) (mps `(obl_envTmp ,t ,(num x) ,V ,V) env `(iand ,eq (La1i ,(bkM-nat x))))))
					(env1 (tmp bv64 0 (pth (up 2) 'anl 'anr 'anl 'anr) (at 2 1)))
					(env2 (tmp (pS Z (num 1)) 1 (fst env1) 'anr)))
				(by-text (list `(Lsyl cgx_text ,(pth 'anl 'anl))
					`(!! opsUse u1 (La1i ,(set-of 0 word0)) (!! opsUse u2 (La1i ,(set-of 0 (bit 1)))
						,(mps `(cgx_letTo ,V ,Z ,const-op ,let2 ,bv64 ,Z) `(iand ,(at 2 1) (iand ,lay ,does0))
							(mps `(cgx_letTo ,V ,Z ,eq-op ,branch ,(pS Z (num 1)) ,(num 1))
								`(iand anr (iand ,lay ,(mps `(obl_doesEq ,(num 2) ,Z ,V ,Z ,(num 1)) `(iand ,(pth env1 'anl 'anr 'anr) ,(snd env1)) `(orld (iand ,is0 ,same)))))
								(mps `(cgr_yes ,V ,V ,Z ,tr ,let3) `(iand ,lay ,(snd env2))
									(mps '(!! cgx_failsAt z1) (pth (up 2) 'anr) (fst env2)))))))))))
		(theorem F pub cgx_fullFails ((P D R L X A B N E O F class) (m t g v p q c set))
			(str #"(cgx_typed X A B N E O F /\ (yb_layout P D /\ obl_env L v g t p q)) /\ (q = mz \/ cgx_index X N O = sx_None) -> "
				"cgx_fails P D R m L v g p q (sxd_term (ol_fail O F)) c -> cgr_goes P D R m t (sxd_term " call ") c")
			(let ((none (λ (head) (by-text (list `(Lsyl congr_sxd_term (Lsyl cgx_openNone ,head)) (mps '(!! cgx_failsAt z1) 'anlr (pth 'anll 'anl 'anr 'anr)))))))
				`(exp (casesd
					(exp ,(none 'anr))
					(exp (Lmpd ,(pth 'anll 'anr) (eord
						(exp (Lsyl cgx_noMemory (iand (iand (iand ,(pth (up 2) 'anl 'anl 'anl) ,(at 2 1)) (iand ,(pth (up 2) 'anl 'anl 'anr) anr)) ,(pth (up 2) 'anr))))
						(exp (sylc absurd anlr (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))))))))))

		# a run may take its environment for one
		(theorem F cgx_goesIn ((P L R M G K B class) (Q wff) (h #"Q /\ abp_ybEnv G -> cgr_goes P L R M G K B")) "Q -> cgr_goes P L R M G K B" '(exp (Lmpd anr h)))
		(theorem F pub cgx_fullSaves ((P D R X A B N E O F I S1 K1 S2 K2 class) (m t q w1 w2 c set)
				(h1 #"xSet S1") (k1 #"xSet K1") (h2 #"xSet S2") (k2 #"xSet K2"))
			(str #"((cgx_typed X A B N E O F /\ (yb_layout P D /\ yb_at t u2 (yb_bv u40) q)) /\ (~ q = mz /\ cgx_index X N O = sx_Some I)) /\ "
				#"(((pr (ms (natv N)) (pr S1 K1) e. P /\ pr (ms (natv N)) w1 e. D) /\ pNat w1) /\ ((pr (ms (natv O)) (pr S2 K2) e. P /\ pr (ms (natv O)) w2 e. D) /\ pNat w2)) -> "
				"cgx_saves P D R m t S1 w1 S2 w2 (natv (cgx_block X I)) (sxd_from1 (sxd_nats (cgx_names A B E F))) c -> cgr_goes P D R m t (sxd_term " call ") c")
			(let* ((sides (λ path (apply pth (append (list (up 4) 'anl 'anl) path)))) (lay (sides 'anl 'anr 'anl))
					(index (pth 'anll 'anr 'anr)) (some `(mpbird (noteqd (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq ,index) (La1i sx_headNode)))) (La1i ,(sx-sym-ne 'Some 'None))))
					(block-of (λ (which . path) (apply pth (append (list (up 4) 'anl 'anr which) path))))
					(val1 (pS (code 'h1) V)) (val2 (pS (code 'h2) V))
					(sets (list (list 0 word0 (at 4 1)) (list 0 (bit 0) (at 4 2)) (list 4082 val1 (at 4 3)) (list 4083 val2 (at 4 4))))
					# an entry stays, if its name is not the one that is set, by NE
					(there (λ (s a w ne) (mps `(obl_setThere ,(num (car s)) ,(cadr s) ,a ,w) (caddr s) ne)))
					(kept (all '(i v) `(exp ,(foldr (λ (s rest) (let ((step `(bicomd ,(there (list (car s) (cadr s) `(Lsyl ,(caddr s) anl)) V V
							(cdr (assv (car s) `((0 . anrl) (4082 . ,(pth 'anrr 'anl)) (4083 . ,(pth 'anrr 'anr)))))))))
						(if rest `(bitrd ,step ,rest) step))) #f sets))))
					(does-addr (λ (h k which) (mps `(obl_doesAddr ,suc ,h ,k) (block-of which 'anl) (block-of which 'anr))))
					(saved (mps '(!! cgx_savesAt z1) (pth 'anl (up 4) 'anr) `(iand (iand anr (Lsyl ,kept anl))
						(Lsyl (iand (mpbird ,(there (cadddr sets) (num 4082) val1 `(La1i ,(ne 4082 4083))) ,(here 4082 val1 (at 4 3))) ,(here 4083 val2 'anr)) anl)))))
				(named `(exp ,(by-text (list `(Lsyl cgx_text (iand ,(pth 'anll 'anl 'anl) ,some))
					`(!! opsUse u1 (La1i ,(set-of 0 word0)) (!! opsUse u2 (La1i ,(set-of 0 (bit 0)))
						(!! opsUse u3 (La1i ,(set-of 4082 val1)) (!! opsUse u4 (La1i ,(set-of 4083 val2))
							,(mps `(cgx_letTo ,V ,Z ,const-op ,let2 ,bv64 ,Z) `(iand ,(at 4 1) (iand ,lay ,does0))
								(mps `(cgx_letTo ,V ,Z ,eq-op ,branch ,(pS Z (num 1)) ,Z)
									`(iand ,(at 4 2) (iand ,lay ,(mps `(obl_doesEq ,(num 2) ,Z ,V ,Z ,Z)
										`(iand (mpbird ,(there (car sets) (num 2) (pS bv64 V) `(La1i ,(ne 2 0))) ,(sides 'anl 'anr 'anr)) ,(here 0 word0 (at 4 1)))
										`(orrd (iand ,(sides 'anr 'anl) ,same)))))
									(mps `(cgr_no ,V ,V ,Z ,tr ,let3) `(iand ,lay ,(here 0 (bit 0) (at 4 2)))
										(mps `(cgx_letTo ,V ,(num 4082) ,addr-op ,let4 ,(code 'h1) ,V) `(iand ,(at 4 3) (iand ,lay ,(does-addr 'h1 'k1 'anl)))
											(mps `(cgx_letTo ,V ,(num 4083) ,addr-op ,jump-set ,(code 'h2) ,V) `(iand anr (iand ,lay ,(does-addr 'h2 'k2 'anr)))
												`(cgx_goesIn ,(mps `(cgr_jump ,V ,V ,nat ,args-set) `(iand (Lsyl ,lay anl) (exp (Lsyl (iand ,(fst saved) ,same) anl)))
													`(mpbid (Lsyl ,(congr 'congr_cgr_ok same same same
															`(Lsyl natvEq (sylc nat_addEq ,same (sylc nat_mulEq ,same
																(opsSym (Lsyl (mEqTrd (Lsyl sxx_arg1Eq ,index) (La1i sx_arg1Node)) ,(up 4))))))
															same same same) anl)
														,(snd saved)))))))))))))))))))
		))
