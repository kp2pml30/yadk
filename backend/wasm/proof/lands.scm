# A tail call at a jump goes to the block that the bottom goes to
(define-library (backend wasm proof lands)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic word lia)
		(only (backend object proof tac) at up pth pS ne named)
		(only (bootstrap sx lib context) tr sym mp*)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof ends) F) backend/wasm/proof/ends:)
		(prefix (only (backend wasm proof domains) F) backend/wasm/proof/domains:)
		(prefix (only (backend wasm proof layout) F) backend/wasm/proof/layout:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/lands"))
		(import-unit F backend/wasm/proof/ends:F)
		(import-unit F backend/wasm/proof/domains:F)
		(import-unit F backend/wasm/proof/layout:F)
		(define N2 (set-of 'u2))
		(define (s . l) (apply string-append l))

		# -- A step that the bottom makes too

		(define ahead "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F)")
		(theorem F bwd_stepTo ((M P F T class) (a b t d set) (bound e c z set))
			(s #"(bwd_only (bwd_module M F) a T /\ t = T) /\ (pr b (pr mz d) e. bwd_bottom P /\ " ahead " t d) -> bwd_stepOk M P F a b")
			(let ((is `(Lmpd (Lsyl bwd_stepsE anr) (Lsyl (Lsyl (!! eal c) (!! eal e)) ,(pth 'anl 'anl 'anl 'anr)))))
				(named `(iand (Lsyl (bwd_notStuck ,Z) ,(pth 'anl 'anl 'anl))
					(!! iald e (!! iald c (exp (orld (orrd (!! xPut z ,V (iand
						(mpbird (Lsyl bwd_stepBy (iand ,same (iand (Lsyl (Lsyl anl ,is) anl) anr))) ,(pth (up 2) 'anr 'anl))
						(mpbird (Lsyl abl_aheadC (iand ,(tr `(Lsyl (Lsyl anr ,is) anl) (sym (pth (up 2) 'anl 'anr))) anr)) ,(pth (up 2) 'anr 'anr)))))))))))))
		(theorem F bwd_stuckOk ((M P F class) (a b set)) "run_ub (bwd_bottom P) b -> bwd_stepOk M P F a b"
			(named '(iand (exp anl) (!! iald e (!! iald c (exp (orrd anl)))))))

		# -- The state at a tail call

		(theorem F bwd_isSetC ((A B class)) "A = B -> (ws_isSet A <-> ws_isSet B)" (proof (by congr)))
		(theorem F bwd_runXC ((F I U class) (k x v l r set)) #"x = I /\ v = U -> bwd_run F k (seq_cons x mz) v l r = bwd_run F k (seq_cons I mz) U l r" (proof (by congr)))
		(theorem F bwd_runOn ((M F I U class) (a k x v l r set))
			#"bwv_small M F /\ (a = bwd_run F k (seq_cons x mz) v l r /\ (x = I /\ v = U)) -> bwd_on a I mz (w32_store k (bwd_table F) mz) U l r w32_afterRequest"
			(let ((is-set (λ (p) `(mpbid (Lsyl bwd_isSetC ,p) (La1i ,V)))))
				`(iand ,(tr first `(Lsyl bwd_runXC ,rest)) (iand
					(iand (iand ,(is-set (pth 'anr 'anr 'anl)) (La1i bwd_vecNil)) (iand (Lsyl bwd_storeSet (iand (La1i ,V) (iand (Lsyl bwd_smallTable anl) (La1i ,Z)))) ,(is-set (pth 'anr 'anr 'anr))))
					(iand (iand (La1i ,V) (La1i ,V)) (La1i ,(pS N2 Z)))))))

		# -- The block with the types of the arguments

		(define there #"((bwd_ofImage M P F /\ bwd_bodiesOk M P F) /\ ((bwd_mem k m /\ bwd_labels r) /\ bwd_args u g s))")
		(define types "(yb_types (yb_args g s))")
		(define at-block (s #"((yb_argsOk g s /\ (pNat i /\ pr i h e. sxd_elems P)) /\ (" types #" = sxd_from1 (sxd_ty (sx_arg1 h)) /\ t = sxd_term (sx_arg2 h)))"))
		(define target (s "(" there #" /\ " at-block ")"))
		(define of-image (pth 'anl 'anl 'anl))
		(define args (pth 'anl 'anr 'anr))
		(define block `(iand ,of-image ,(pth 'anr 'anl 'anr)))
		(define goal "(bwd_run F k (bwd_code (bw_body (sx_arg2 h))) mz (bwd_frame u h) (bytes_one (w32_funcLabel mz)))")
		(define next "(yb_state m (yb_args g s) t)")
		(theorem F bwd_argsWidth ((U H A class)) "bwd_args U H A -> w32_typed U (seq_rep u40 (w32_len U))" (named (pth 'anl 'anl 'anl)))
		(theorem F bwd_targetArgs ((M P F class) (m g s k u r i t h set))
			(s target #" -> (bwd_ofImage M P F /\ (pNat i /\ pr i h e. sxd_elems P)) /\ (w32_typed u (seq_rep u40 (w32_len u)) /\ w32_len u = ms (natv (list_len (sx_arg1 h))))")
			`(iand ,block (iand (Lsyl bwd_argsWidth ,args) (Lsyl bwd_countArgs (iand (iand ,args ,(pth 'anr 'anl 'anl))
				(iand (Lsyl ,(pth 'bwd_blockAt 'anl 'anl 'sx_isBBlockInv 'anr 'anl) (iand ,of-image ,(pth 'anr 'anl 'anr 'anr))) ,(pth 'anr 'anr 'anl)))))))
		(theorem F bwd_landed ((M P F class) (m g s k u r i t h c d set))
			(s "(" target #" /\ c = " goal #") /\ d = " next " -> " ahead " c d")
			(let ((g (up 2)))
				`(Lmpd (iand (iand ,(pth g 'anl 'anl 'anr) (La1i abj_argsSet)) ,(tr 'anr `(Lsyl abj_restCg ,(pth g 'anr 'anr 'anr))))
					(Lsyl bwd_land (iand (iand (Lsyl ,block ,g) (iand ,(pth g 'anr 'anr 'anl) (Lsyl bwd_argsTyped (Lsyl ,args ,g))))
						(iand (iand ,(pth g 'anl 'anr 'anl 'anl) (Lsyl bwd_blockLocals (Lsyl (iand bwd_targetArgs ,args) ,g))) ,(at 2 1)))))))
		(theorem F bwd_takes ((M P F class) (a b m g s k u r i t h set) (bound c d e x z set))
			(s "(" target #" /\ pr b (pr mz " next #") e. bwd_bottom P) /\ bwd_only (bwd_module M F) a " goal " -> bwd_stepOk M P F a b")
			`(!! opsUse c (Lsyl bwd_goalSet anr) (!! opsUse d (La1i (xSetP ,V (xSetP abj_argsSet ,V)))
				(Lsyl (!! bwd_stepTo e x z) (iand (iand ,(pth (up 2) 'anr) ,(at 2 1)) (iand
					(mpbird (Lsyl bwd_stepBy (iand ,same (iand ,same ,(at 2 2)))) ,(pth (up 2) 'anl 'anr))
					(Lsyl bwd_landed (iand (iand ,(pth (up 2) 'anl 'anl) ,(at 2 1)) ,(at 2 2)))))))))
		(theorem F bwd_posNat ((P class) (i p set) (bound j q set)) #"sx_isList sxt_BBlock P /\ pr i p e. sxd_prog P -> pNat i"
			`(!! opsUse j (La1i ,V) (!! opsUse q (La1i ,V) (mpbid (Lsyl abj_natCg ,(at 2 1)) (Lsyl anl
				(Lmpd (mpbird (Lsyl bwd_inPair (iand ,(at 2 1) ,(at 2 2))) ,(pth (up 2) 'anr)) (Lsyl (!! bwd_posOf j q) (Lsyl obl_layAll ,(pth (up 2) 'anl)))))))))
		(define types-set '(ax_mp abj_argsSet abj_typesSet))
		(theorem F bwd_targetOf ((M P F class) (m g s k u r i t set) (bound h p j q set))
			(s there #" /\ (yb_argsOk g s /\ pr i (pr " types " t) e. sxd_prog P) -> E. h " at-block)
			(let ((blocks (pth 'anl 'anl 'anl 'bwd_imageTyped 'anr 'anl)))
				`(!! opsUse p (La1i (xSetP ,types-set ,V)) (Lmpd
					(sylc (!! abs_progEl h) (Lsyl ,blocks anl) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(pth 'anl 'anr 'anr)))
					(!! eximd h (exp
						,(let ((parts `(xInjD ,types-set ,V (ax_mp (ax_mp sxd_trSet sxd_from1Set) Lid) (ax_mp sxd_trSet Lid) (mEqTrd (opsSym anlr) (Lsyl anr anr)))))
							`(iand (iand ,(pth (up 2) 'anr 'anl) (iand (Lsyl (!! bwd_posNat j q) (iand (Lsyl ,blocks ,(up 2)) (mpbird (Lsyl bwd_inPair (iand ,same anlr)) ,(pth (up 2) 'anr 'anr)))) (Lsyl anl anr)))
								(iand (Lsyl anl ,parts) (Lsyl anr ,parts))))))))))

		# -- The jump to a block

		(define run "a = bwd_run F k (seq_cons x mz) v l r")
		(define small `(Lsyl bwd_imageSmall ,of-image))
		(theorem F bwd_jumpOnly ((M P F class) (a m g s k u l r x v i t h set))
			(s target #" /\ (" run #" /\ (x = w32_returnCall (pAdd wb_5 i) /\ v = u)) -> bwd_only (bwd_module M F) a " goal)
			`(Lsyl bwd_onlyTail (iand (Lsyl bwd_runOn (iand (Lsyl ,small anl) anr)) (iand (Lsyl (Lsyl bwd_blockEnters bwd_targetArgs) anl) ,(pth 'anl 'anl 'anr 'anl 'anr)))))
		# from a jump that the bottom can make
		(define (hop is k) `(Lsyl (eori Lid bwd_stuckOk) (!! abj_orStuck w (Lsyl abj_someState ,is) (Lmpd anr (Lsyl (!! opsElim w (exp ,k)) anl)))))
		(define (to-block of-there parts only)
			`(Lmpd (Lsyl (!! bwd_targetOf h p j q) (iand ,of-there ,parts)) (!! opsElim h (exp
				(Lsyl (!! bwd_takes c1 d e y z) (iand (iand (iand (Lsyl ,of-there anl) anr) ,(car only)) ,(cdr only)))))))
		(theorem F bwd_fromDirect ((M P F class) (a b m g s k u l r x v i set) (bound w t h p j q c1 d e y z set))
			(s there #" /\ ((b = yb_state m g (yb_jump i s) /\ " run #") /\ (x = w32_returnCall (pAdd wb_5 i) /\ v = u)) -> bwd_stepOk M P F a b")
			(let* ((is (pth 'anr 'anl 'anl)) (step (λ (d) `(mpbid (Lsyl bwd_inPair (iand ,same ,(pth (up d) 'anr 'anl))) ,(pth (up d) 'anl 'anr)))))
				(hop is `(Lmpd (Lsyl (!! abj_stepJump t) (mpbid (Lsyl abj_posCg (Lsyl ,is anl)) anr)) (!! opsElim t (exp
					,(to-block (pth (up 2) 'anl) rest (cons (step 1)
						`(Lsyl bwd_jumpOnly (iand (iand ,(pth (up 3) 'anl) anr) (iand ,(pth (up 3) 'anr 'anl 'anr) ,(pth (up 3) 'anr 'anr))))))))))))

		# -- The jump to a code value

		(define low-word #"(pNat w /\ paLT w u100000)")
		(theorem F bwd_wordNarrow ((W class)) #"pNat W /\ paLT W u100000 -> paLT W u80000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_wordWide ((W class)) #"pNat W /\ paLT W u100000 -> paLT W u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_wordFits((W class)) #"pNat W /\ paLT W u100000 -> yb_bits u20 W" '(Lsyl bwv_fits31 (iand anl bwd_wordNarrow)))
		(theorem F bwd_wordBitsC ((A B class)) "A = B -> (yb_bits u20 A <-> yb_bits u20 B)" (proof (by congr)))
		(theorem F bwd_remOfC ((T M class) (x c set)) "x = c -> (paRem T M x <-> paRem T M c)" (proof (by congr)))
		(theorem F bwd_restNat ((T M class) (c set) (bound x d n i set)) #"(pNat M /\ ~ M = mz) /\ paRem T M c -> pNat c"
			`(!! opsUse x (La1i ,V) (mpbid (Lsyl abj_natCg anr) ,(mp* '(!! abp_remNat x d n i) (pth (up 1) 'anl 'anl) (pth (up 1) 'anl 'anr)
				`(mpbird (Lsyl bwd_remOfC anr) ,(pth (up 1) 'anr))))))
		(theorem F bwd_lowRem ((w c set)) (s low-word #" /\ paRem w u100000000 c -> c = w")
			(let ((nat `(La1i ,(lia-nat 4294967296))) (w (pth 'anl 'anl)))
				(named (mp* 'word_remUnique nat `(Lsyl bwd_restNat (iand (iand ,nat (La1i ,(ne 4294967296 0))) anr)) w 'anr
					(mp* 'word_remSmall nat w '(Lsyl bwd_wordWide anl))))))
		(theorem F bwd_wordLow ((M P F class) (bound i w k1 set)) (s #"bwd_ofImage M P F /\ pr i w e. bwd_words P -> w = pAdd wb_3 i /\ " low-word)
			(let ((is `(Lsyl (!! bwd_blockWord i w k1) (iand (Lsyl ,(pth 'bwd_imageTyped 'anr 'anl) anl) anr))))
				(named `(iand (Lsyl anl ,is) (iand (mpbird (Lsyl abj_natCg (Lsyl anl ,is)) (sylc pAddNat (La1i bwv_3nat) (Lsyl (Lsyl anl anr) ,is)))
					(Lsyl anr (Lmpd anr (Lsyl (!! eal w) (Lsyl (!! eal i) (Lsyl ,(pth 'anl 'anr) (Lsyl bwd_layout anl)))))))))))
		(theorem F bwd_oneAtC ((G S T class) (n v w set)) #"S = T /\ v = w -> (yb_at G n S v <-> yb_at G n T w)" (proof (by congr)))
		(theorem F bwd_oneAt ((G T class) (n v w set) (bound t y set) (ht "xSet T")) #"A. t A. y (yb_at G n t y -> y = w) /\ yb_at G n T v -> v = w"
			`(Lmpd anr (sylc (!! bwv_spec y (imeqd (Lsyl bwd_oneAtC (iand ,same Lid)) Teqeq1)) (La1i ,V)
				(sylc (!! bwv_spec t (!! aleqd y (imeqd (Lsyl bwd_oneAtC (iand Lid ,same)) biidd))) (La1i ht) anl))))
		(theorem F bwd_entryC ((M G N X Y I J class)) #"X = Y /\ I = J -> (bwd_entry M G N X I <-> bwd_entry M G N Y J)" (proof (by congr)))
		(theorem F bwd_typesAtC ((M A B Y class)) "A = B -> (w32_hasAt (bwd_types M) (pAdd u2 A) Y <-> w32_hasAt (bwd_types M) (pAdd u2 B) Y)" (proof (by congr)))
		(theorem F bwd_threeOn ((I class)) "pNat I -> pAdd wb_3 I = ms (ms (ms I))" (proof (by lia)))
		(define ind #"(x = w32_returnCallIndirect (pAdd u2 (w32_len u)) /\ v = seq_cons (w32_val u20 c) u)")
		(theorem F bwd_blockEntry ((M P F class) (m g s k u r i t h set))
			(s target " -> bwd_entry (bwd_module M F) (w32_store k (bwd_table F) mz) (pAdd u2 (w32_len u)) (pAdd wb_3 i) (pAdd wb_5 i)")
			(lets ((nat (pth 'anr 'anl 'anr 'anl)) (fn `(Lsyl bwd_fnPlace (Lsyl bwd_blockIs ,block))) (args (pth 'bwd_targetArgs 'anr 'anr))
					(count `(Lsyl bwd_fnCount (Lsyl ,(pth 'bwd_blockAt 'anl 'anl) (iand ,of-image ,(pth 'anr 'anl 'anr 'anr))))))
				`(mpbird (Lsyl bwd_entryC (iand (Lsyl bwd_threeOn ,nat) (opsSym (Lsyl bwd_nextFive ,nat))))
					(Lsyl bwd_moduleEntry (iand ,fn (iand (mpbird (Lsyl bwd_typesAtC (mEqTrd ,args (opsSym ,count))) (Lsyl ,rest ,fn)) (iand (La1i ,V) (La1i ,Z))))))))
		(theorem F bwd_jumpIndOnly ((M P F class) (a m g s k u l r x v i t h c set))
			(s "(" target #" /\ (" run #" /\ " ind #")) /\ (c = pAdd wb_3 i /\ yb_bits u20 c) -> bwd_only (bwd_module M F) a " goal)
			(let ((t '(Lsyl anl anl)))
				`(Lsyl bwd_onlyTailInd (iand
					(iand (Lsyl bwd_runOn (iand (Lsyl ,small ,t) anlr)) (iand (Lsyl (Lsyl bwd_blockEnters bwd_targetArgs) ,t) ,(pth t 'anl 'anr 'anl 'anr)))
					(iand (iand (Lsyl bwd_argsVec (Lsyl ,args ,t)) (Lsyl anr anr)) (mpbird (Lsyl bwd_entryC (iand (Lsyl anl anr) ,same)) (Lsyl bwd_blockEntry ,t)))))))
		(theorem F bwd_codeSet ((T class) (ht "xSet T")) "xSet (yb_code T)" `(xSetP ,(set-of 'u1) ht))
		(theorem F bwd_fromIndirect ((M P F class) (a b m g s k u l r x v n f c set) (bound w o t h p j q i i1 c1 d e y z k1 t1 y1 set))
			(s there #" /\ (((b = yb_state m g (yb_jumpInd n s) /\ " run #") /\ (yb_at g n (yb_code f) o /\ A. t1 A. y1 (yb_at g n t1 y1 -> y1 = o))) /\ (paRem o u100000000 c /\ "
				ind ")) -> bwd_stepOk M P F a b")
			(let* ((is (pth 'anr 'anl 'anl 'anl)) (parts '(Lsyl anr anlr)) (word `(Lsyl (!! bwd_oneAt t1 y1 (bwd_codeSet ,types-set)) (iand ,(pth (up 3) 'anr 'anl 'anr 'anr) ,(pth parts 'anr 'anl))))
					(low `(Lsyl (!! bwd_wordLow i o k1) (iand ,(pth (up 3) 'anl 'anl 'anl) (mpbid (Lsyl bwd_inPair (iand ,same ,word)) ,first))))
					(c-is `(Lsyl bwd_lowRem (iand (Lsyl anr ,low) ,(pth (up 3) 'anr 'anr 'anl)))))
				(hop is `(Lmpd (Lsyl (!! abj_stepJumpInd t i1) (mpbid (Lsyl abj_posCg (Lsyl ,is anl)) anr)) (!! opsElim t (!! opsElim i1 (exp
					(Lmpd ,(pth 'anr 'anr 'anr 'anr) (!! opsElim i (exp
						,(to-block (pth (up 3) 'anl) `(iand ,(pth parts 'anl) ,rest) (cons
							`(mpbid (Lsyl bwd_inPair (iand ,same ,(pth (up 2) 'anr 'anl))) ,(pth (up 3) 'anr))
							`(Lsyl bwd_jumpIndOnly (iand (iand (iand ,(pth (up 4) 'anl) anr) (iand ,(pth (up 4) 'anr 'anl 'anl 'anr) ,(pth (up 4) 'anr 'anr 'anr)))
								(Lsyl (iand (mEqTrd ,c-is (Lsyl anl ,low)) (mpbird (Lsyl bwd_wordBitsC ,c-is) (Lsyl bwd_wordFits (Lsyl anr ,low)))) anl)))))))))))))))

		(define (slot c) (s "(paRem w u100000000 " c #" /\ v = seq_cons (w32_val u20 " c ") u)"))
		(theorem F bwd_slotC ((v u w c d set)) (s "d = c -> (" (slot "d") " <-> " (slot "c") ")") (proof (by congr)))
		(theorem F bwd_slotAs ((v u w set) (bound c d set)) (s "E. c " (slot "c") " -> E. d " (slot "d")) `(!! eex c (!! xPut d ,V (mpbird (Lsyl bwd_slotC anr) anl))))
		(define arms (s #"(j = yb_jump o s /\ (x = w32_returnCall (pAdd wb_5 o) /\ v = u) \/ E. n E. f (j = yb_jumpInd n s /\ (yb_at g n (yb_code f) o /\ A. t A. y (yb_at g n t y -> y = o))) /\ "
			#"(x = w32_returnCallIndirect (pAdd u2 (w32_len u)) /\ E. n (paRem o u100000000 n /\ v = seq_cons (w32_val u20 n) u)))"))
		(theorem F bwd_jumpIs ((F class) (a b set) (bound m g j s o k v u l r x n f t y set))
			(s "bwd_atJump F a b <-> E. m E. g E. j E. s E. o E. k E. v E. u E. l E. r E. x (((b = yb_state m g j /\\ " run #") /\ ((bwd_mem k m /\ bwd_labels r) /\ bwd_args u g s)) /\ " arms ")") 'biid)
		(theorem F pub bwd_fromJump ((M P F class) (a b set)) #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_atJump F a b -> bwd_stepOk M P F a b"
			(named `(syl5 (bi1i (!! bwd_jumpIs m1 g1 j1 a1 w1 k1 v1 u1 l1 r1 x1 n1 s1 t3 y3)) (exp ,(ex '(m1 g1 j1 a1 w1 k1 v1 u1 l1 r1 x1) `(Lsyl
				,(alts
					`(Lsyl (!! bwd_fromDirect w2 t2 h2 p2 j2 q2 c2 d2 e2 y2 z2) (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anr)) (iand (iand
						,(tr (pth 'anl 'anr 'anl 'anl) `(Lsyl abj_restCg ,first)) ,(pth 'anl 'anr 'anl 'anr)) ,rest)))
					`(Lsyl ,(ex '(n1 s1) `(Lsyl ,(ex '(c1) `(Lsyl (!! bwd_fromIndirect w2 w1 t2 h2 p2 j2 q2 i2 i3 c2 d2 e2 y2 z2 k2 t3 y3)
							(iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anr)) (iand
								(iand (iand ,(tr (pth 'anl 'anl 'anr 'anl 'anl) `(Lsyl abj_restCg ,(pth 'anl 'anr 'anl 'anl))) ,(pth 'anl 'anl 'anr 'anl 'anr)) ,(pth 'anl 'anr 'anl 'anr))
								(iand ,first (iand ,(pth 'anl 'anr 'anr) ,rest))))))
						(iand (iand ,(pth 'anl 'anl) (iand anr ,(pth 'anl 'anr 'anl))) ,(pth 'anl 'anr 'anr))))
						(iand (iand anl (iand ,(pth 'anr 'anr 'anl) (Lsyl (!! bwd_slotAs n1 c1) ,(pth 'anr 'anr 'anr)))) ,first)))
				(iand (iand anl ,first) ,rest)))))))
	))
