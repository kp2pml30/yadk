# The length of the code of a body's end is the same for all labels and all addresses of the end
(define-library (backend amd64-baseline proof like)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(mm0 env)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(only (backend amd64-bootstrap proof sx lits) suc nat)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(backend amd64-baseline proof tac)
		(backend amd64-baseline proof every)
		(prefix (only (backend amd64-bootstrap proof sx cat) F) backend/amd64-bootstrap/proof/sx/cat:)
		(prefix (only (backend amd64-bootstrap proof sx len) F) backend/amd64-bootstrap/proof/sx/len:)
		(prefix (only (backend amd64-baseline proof movelist) F) backend/amd64-baseline/proof/movelist:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/like"))
		(import-unit F backend/amd64-bootstrap/proof/sx/cat:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/len:F)
		(import-unit F backend/amd64-baseline/proof/movelist:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define lab '(La1i sx_isLabels_noLabel))
		(define nat-sized '(La1i sxt_NatSized))
		(define (nats l) `(sx_isList (sxt_Nat) ,l))
		(define full '(sx_Cons X R))
		(define goals
			`((abg_putsCons (X R L B) ((sx_isList (sxt_Ins) ,full) (ws_isSet L) (ws_isSet B)) (ab_puts ,full L B))
				(abg_putsNil (L B) ((sx_isList (sxt_Ins) (sx_Nil)) (ws_isSet L) (ws_isSet B)) (ab_puts (sx_Nil) L B))
				(abg_encQuad (N L B) () (ab_enc (sx_iQuad N) L B))
				(abg_viaStep (X R K J) ((sx_isList (sxt_Move) ,full) (ws_isSet K) (ws_isSet J)) (bl_via ,full K J))
				(abg_loadsNil (E D J) (,(nats '(sx_Nil)) (ws_isSet E) (ws_isSet D) (ws_isSet J)) (bl_loads E (sx_Nil) D J))
				(abg_loadsCons (E X R D J) (,(nats full) (ws_isSet E) (ws_isSet D) (ws_isSet J)) (bl_loads E ,full D J))
				(abg_outNil (E K J) (,(nats '(sx_Nil)) (ws_isSet E) (ws_isSet K) (ws_isSet J)) (bl_out E (sx_Nil) K J))
				(abg_outCons (E X R K J) (,(nats full) (ws_isSet E) (ws_isSet K) (ws_isSet J)) (bl_out E ,full K J))
				(abg_backNil (E K J) (,(nats '(sx_Nil)) (ws_isSet E) (ws_isSet K) (ws_isSet J)) (bl_back E (sx_Nil) K J))
				(abg_backCons (E X R K J) (,(nats full) (ws_isSet E) (ws_isSet K) (ws_isSet J)) (bl_back E ,full K J))
				(abg_quadPut (Q) () (ab_quad_put Q (sx_Nil)))
				(abg_encRaw (C L B) () (ab_enc (sx_iRaw C) L B))
				(abg_natCons (X R) (,(nats full)) (list_len ,full))
				(abg_natNil () (,(nats '(sx_Nil))) (list_len (sx_Nil)))))
		(define shut '(list_append list_len ab_enc ab_puts ab_quad ab_quad_put bl_rr bl_rc bl_keep bl_fetch bl_via bl_load bl_loads bl_out bl_back bl_stays bl_reg nat_add nat_inc))
		(generate F (λ (env mutation)
			(map (λ (r) (apply equation (append (list env r) (remove (λ (f) (eq? f (car (cadddr r)))) shut)))) goals)))

		# -- Lengths

		(define (len ty) `(sylc list_lenTy ,ty ,nat-sized))
		(define (num n) `(Lsyl natvNat ,n))
		(theorem F abg_ltL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)" '(:steps (by congr)))
		(theorem F abg_someL ((A B class)) #"(pNat A /\ pNat B) /\ ~ A = mz -> ~ pAdd A B = mz"
			`(mtd (Lsyl (imp ordAddNot) anl) (exp (mpbird (Lsyl abg_ltL anr) (Lsyl (sylc ordNonzero ,(pth 'anl 'anl) anr) anl)))))
		(theorem F abg_someR ((A B class)) #"(pNat A /\ pNat B) /\ ~ B = mz -> ~ pAdd A B = mz"
			`(mtbird (Lsyl Teqeq1 (Daddcom ,(pth 'anl 'anl) ,(pth 'anl 'anr))) (Lsyl abg_someL (iand (iand ,(pth 'anl 'anr) ,(pth 'anl 'anl)) anr))))
		(theorem F abg_lenCons ((X R class)) #"sx_isNat X /\ sx_isList sxt_Nat R -> sx_isList sxt_Nat (sx_Cons X R) /\ natv (list_len (sx_Cons X R)) = ms (natv (list_len R))"
			(let ((ty '(sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr)))
				`(iand ,ty ,(tr `(Lsyl natvEq (Lsyl abg_natCons ,ty)) `(Lsyl sxa_incV ,(len 'anr))))))
		(theorem F abg_lenNil () #"natv (list_len sx_Nil) = mz" '(mEqTr (ax_mp (ax_mp sx_isList_Nil abg_natNil) natvEq) natv_Z))
		(theorem F abg_lenSome ((X R class)) #"sx_isNat X /\ sx_isList sxt_Nat R -> sx_isList sxt_Nat (sx_Cons X R) /\ ~ natv (list_len (sx_Cons X R)) = mz"
			`(iand ,(fst 'abg_lenCons) (mtbird (Lsyl Teqeq1 ,(snd 'abg_lenCons)) (Lsyl pPeano1 ,(num (len 'anr))))))
		(theorem F abg_quadLen ((Q class)) #"sx_isQuad Q -> sx_isList sxt_Nat (ab_quad_put Q sx_Nil) /\ natv (list_len (ab_quad_put Q sx_Nil)) = u4"
			(let* ((parts '(Lsyl anr sx_isQuadInv)) (arg (λ (k) (cond ((= k 4) `(Lsyl anr (Lsyl anr (Lsyl anr ,parts)))) (else (fst (let loop ((k k) (p parts)) (if (= k 1) p (loop (- k 1) (snd p)))))))))
					(cell (λ (k rest) `(Lsyl abg_lenCons (iand ,(arg k) ,rest)))) (c4 (cell 4 nil-t)) (c3 (cell 3 (fst c4))) (c2 (cell 2 (fst c3))) (c1 (cell 1 (fst c2)))
					(up1 (λ (c k rest) (tr (snd c) `(Lsyl Tsuceq ,rest) `(La1i ,(suc k))))))
				`(iand (sylc ab_quad_putTy Lid ,nil-t) ,(tr '(Lsyl natvEq (Lsyl list_lenEq (La1i abg_quadPut))) (up1 c1 3 (up1 c2 2 (up1 c3 1 (up1 c4 0 '(La1i abg_lenNil)))))))))

		# -- Lists of instructions whose code is equally long, and not empty

		(def F abg_like ((I J class)) wff
			#"sx_isList sxt_Ins I /\ sx_isList sxt_Ins J -> list_len (ab_puts I sx_noLabel sx_Nil) = list_len (ab_puts J sx_noLabel sx_Nil) /\ ~ natv (list_len (ab_puts I sx_noLabel sx_Nil)) = mz")
		(theorem F abg_likeEq ((A B C D class)) #"A = B /\ C = D -> (abg_like A C <-> abg_like B D)" '(:steps (by congr)))
		(define (as eq1 eq2 p) `(mpbird (Lsyl abg_likeEq (iand ,eq1 ,eq2)) ,p))
		(theorem F abg_encLen ((X A B class))
			#"X e. sxt_Ins /\ ((sx_isList sxt_Nat A /\ sx_isList sxt_Nat B) /\ (list_len A = list_len B /\ ~ natv (list_len A) = mz)) -> list_len (ab_enc X sx_noLabel A) = list_len (ab_enc X sx_noLabel B) /\ ~ natv (list_len (ab_enc X sx_noLabel A)) = mz"
			(let* ((x '(Lsyl sx_isIns_elE anl)) (own `(sxn_syl3 ab_encTy ,x ,lab ,nil-t))
					(value (λ (t) (tr `(Lsyl natvEq (Lsyl list_lenEq (sxn_syl3 abs_encApp ,x ,lab (Lsyl sx_indSet ,t)))) `(sylc abs_lenAppV ,own ,t))))
					(ty (λ (t) `(sylc list_lenTy (sxn_syl3 ab_encTy ,x ,lab ,t) ,nat-sized))) (a (pth 'anr 'anl 'anl)) (b (pth 'anr 'anl 'anr)))
				`(iand (sxn_syl3 natvInj ,(ty a) ,(ty b) ,(tr (value a) `(sylc pAddEq ,same (Lsyl natvEq ,(pth 'anr 'anr 'anl))) (sym (value b))))
					(mtbird (Lsyl Teqeq1 ,(value a)) (Lsyl abg_someR (iand (iand ,(num (len own)) ,(num (len a))) ,(pth 'anr 'anr 'anr)))))))
		(theorem F abg_likeCons ((X I J class)) #"abg_like I J -> abg_like (sx_Cons X I) (sx_Cons X J)"
			(let* ((parts (λ (side) `(Lsyl abl_listCons ,(pth 'anr side)))) (code (λ (side) `(sxn_syl3 ab_putsTy ,(snd (parts side)) ,lab ,nil-t)))
					(step (λ (side) `(Lsyl list_lenEq ,(mp* 'abg_putsCons (pth 'anr side) '(La1i sx_noLabel_set) '(La1i sx_Nil_set)))))
					(both `(Lsyl abg_encLen (iand ,(fst (parts 'anl)) (iand (iand ,(code 'anl) ,(code 'anr)) (Lmpd (iand ,(snd (parts 'anl)) ,(snd (parts 'anr))) anl))))))
				`(exp (iand ,(tr (step 'anl) (fst both) (sym (step 'anr))) (mtbird (Lsyl Teqeq1 (Lsyl natvEq ,(step 'anl))) ,(snd both))))))
		(theorem F abg_likeRaw ((C I J class)) #"abg_like I J -> abg_like (ab_raw C I) (ab_raw C J)" 'abg_likeCons)
		(theorem F abg_likeIf ((G p wff) (A B C D class) (a #"G /\ p -> abg_like A C") (b #"G /\ ~ p -> abg_like B D"))
			#"G -> abg_like (ws_if p A B) (ws_if p C D)"
			`(casesd (exp ,(as '(Lsyl ws_ifT anr) '(Lsyl ws_ifT anr) 'a)) (exp ,(as '(Lsyl ws_ifF anr) '(Lsyl ws_ifF anr) 'b))))
		(theorem F abg_likeQuad ((N M class)) #"sx_isNat N /\ sx_isNat M -> abg_like (sx_Cons (sx_iQuad N) sx_Nil) (sx_Cons (sx_iQuad M) sx_Nil)"
			(let* ((nil (mp* 'abg_putsNil nil-t '(La1i sx_noLabel_set) '(La1i sx_Nil_set)))
					(step (λ (side) `(Lsyl list_lenEq ,(tr (mp* 'abg_putsCons (pth 'anr side) '(La1i sx_noLabel_set) '(La1i sx_Nil_set))
						`(sxn_syl3 ab_encEq ,same ,same ,nil) '(La1i abg_encQuad))))) (quad (λ (side) `(Lsyl ab_quadTy ,(pth 'anl side)))))
				`(exp (iand ,(tr (step 'anl) (mp* 'abs_qpLen (quad 'anl) (quad 'anr) nil-t nil-t same) (sym (step 'anr)))
					(mtbird (Lsyl Teqeq1 ,(tr `(Lsyl natvEq ,(step 'anl)) (snd `(Lsyl abg_quadLen ,(quad 'anl))) (sym `(La1i ,(suc 3))))) (La1i (ax_mp ,(nat 3) pPeano1)))))))
		(theorem F abg_likeOctets ((C class)) #"sx_isList sxt_Nat C /\ ~ natv (list_len C) = mz -> abg_like (ab_raw C sx_Nil) (ab_raw C sx_Nil)"
			(let ((nl '(La1i sx_noLabel_set)) (nil '(La1i sx_Nil_set)))
				`(exp (iand ,same (mtbird (Lsyl Teqeq1 (Lsyl natvEq (Lsyl list_lenEq ,(tr (mp* 'abg_putsCons (pth 'anr 'anl) nl nil)
						`(sxn_syl3 ab_encEq ,same ,same ,(mp* 'abg_putsNil nil-t nl nil)) '(La1i abg_encRaw)))))
					(mtbird (Lsyl Teqeq1 (sylc abs_lenAppV ,(pth 'anl 'anl) ,nil-t)) (Lsyl abg_someL (iand (iand ,(num (len (pth 'anl 'anl))) ,(num (len nil-t))) ,(pth 'anl 'anr)))))))))

		# -- What takes a list of instructions behind its own keeps this: abg_F for a function bl_F without recursion

		(define (cat . xs) (string->symbol (string-concatenate (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs))))
		(define (lemma f) (let ((s (symbol->string f))) (cat "abg_" (substring s 3 (string-length s)))))
		(define (walk e tail)
			(cond
				((eq? e tail) 'Lid)
				((eq? (car e) 'ws_if) `(abg_likeIf (Lsyl ,(walk (caddr e) tail) anl) (Lsyl ,(walk (cadddr e) tail) anl)))
				((eq? (car e) 'sx_Cons) `(Lsyl abg_likeCons ,(walk (caddr e) tail)))
				((eq? (car e) 'ab_raw) `(Lsyl abg_likeRaw ,(walk (caddr e) tail)))
				((memq (car e) '(bl_out_k bl_back_k)) (walk (cadr e) tail))
				(else `(Lsyl ,(lemma (car e)) ,(walk (last e #f) tail)))))
		(generate F (λ (env mutation)
			(map
				(λ (f)
					(let* ((d (env-term env f)) (xs (map binder-name (term-args d))) (own (reverse (cdr (reverse xs)))) (at (λ (j) (cons f (append own (list j))))))
						(list 'local (list 'theorem (lemma f) (map (λ (x) (list 'reg x 'class '())) (append own '(I J))) '()
								`(wi (abg_like I J) (abg_like ,(at 'I) ,(at 'J))))
							(walk (list-ref d 5) (last xs #f)))))
				'(bl_rr bl_rc bl_low bl_const bl_mov bl_load bl_keep bl_fetch bl_out__1 bl_back__1))))

		# -- The functions with recursion

		(theorem F abg_seqCg ((I J M L class)) #"M = L -> (abg_like (bl_seq M I) (bl_seq M J) <-> abg_like (bl_seq L I) (bl_seq L J))" '(:steps (by congr)))
		(theorem F abg_seq ((M I J class)) #"(ws_isSet I /\ ws_isSet J) /\ abg_like I J -> sx_isList sxt_Move M -> abg_like (bl_seq M I) (bl_seq M J)"
			(let ((none (λ (side) (mp* 'abl_seqNil nil-t (pth 'anl side)))) (more (λ (side) (mp* 'abl_seqCons (list-at 3) `(Lsyl ,(pth 'anl side) ,(up 3))))))
				(by-list 'abg_seqCg (as (none 'anl) (none 'anr) 'anr) (as (more 'anl) (more 'anr) `(Lsyl abg_rr ,(ih 'abg_seqCg 3))))))

		(theorem F abg_tail ((T Y class)) #"sx_isList T Y /\ ~ sx_head Y = sym_Nil -> sx_isList T (sx_arg2 Y)"
			`(Lmpd (Lsyl sx_isListInv anl) (eord (exp (sylc absurd (Lsyl anr anl) ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode)))) (exp ,(pth 'anr 'anr 'anr)))))
		(def F local abg_loadsOk ((E I J M class) (dummy y set)) wff #"A. y (sx_isList sxt_Nat y -> abg_like (bl_loads E M y I) (bl_loads E M y J))")
		(theorem F abg_loadsCg ((E I J M L class)) #"M = L -> (abg_loadsOk E I J M <-> abg_loadsOk E I J L)" '(:steps (by congr)))
		(theorem F abg_loadsIn ((E I J M Y Z class))
			#"Y = Z -> ((sx_isList sxt_Nat Y -> abg_like (bl_loads E M Y I) (bl_loads E M Y J)) <-> (sx_isList sxt_Nat Z -> abg_like (bl_loads E M Z I) (bl_loads E M Z J)))" '(:steps (by congr)))
		(theorem F abg_loadsAt ((E I J M Y class)) #"abg_loadsOk E I J M /\ ws_isSet Y -> sx_isList sxt_Nat Y -> abg_like (bl_loads E M Y I) (bl_loads E M Y J)" (inst 'abg_loadsIn))
		(theorem F abg_loadsAll ((E I J M class))
			#"(ws_isSet E /\ (ws_isSet I /\ ws_isSet J)) /\ abg_like I J -> sx_isList sxt_Nat M -> abg_loadsOk E I J M"
			(let* ((sets (λ (d side) (list `(Lsyl ,(pth 'anl 'anl) ,(up d)) `(Lsyl sx_indSet ,(at d d)) `(Lsyl ,(pth 'anl 'anr side) ,(up d)))))
					(none (λ (side) (apply mp* (append (list 'abg_loadsNil nil-t) (sets 1 side))))) (more (λ (side) (apply mp* (append (list 'abg_loadsCons (list-at 4)) (sets 4 side)))))
					(rest '(Lsyl abg_tail (iand (Lsyl anr anl) anr))))
				(by-list 'abg_loadsCg `(!! iald y (exp ,(as (none 'anl) (none 'anr) '(Lsyl anr anl))))
					`(!! iald y (exp ,(as (more 'anl) (more 'anr) `(abg_likeIf (Lsyl ,(pth 'anr) (Lsyl ,(up 4) anl))
						(Lsyl abg_load (Lmpd ,rest (Lsyl abg_loadsAt (iand (Lsyl (Lsyl ,(ih 'abg_loadsCg 3) anl) anl) (Lsyl sx_indSet ,rest))))))))))))

		(def F local abg_outOk ((E I J M class) (dummy y set)) wff #"A. y abg_like (bl_out E M y I) (bl_out E M y J)")
		(def F local abg_backOk ((E I J M class) (dummy y set)) wff #"A. y abg_like (bl_back E M y I) (bl_back E M y J)")
		(theorem F abg_outCg ((E I J M L class)) #"M = L -> (abg_outOk E I J M <-> abg_outOk E I J L)" '(:steps (by congr)))
		(theorem F abg_backCg ((E I J M L class)) #"M = L -> (abg_backOk E I J M <-> abg_backOk E I J L)" '(:steps (by congr)))
		(theorem F abg_outIn ((E I J M Y Z class)) #"Y = Z -> (abg_like (bl_out E M Y I) (bl_out E M Y J) <-> abg_like (bl_out E M Z I) (bl_out E M Z J))" '(:steps (by congr)))
		(theorem F abg_backIn ((E I J M Y Z class)) #"Y = Z -> (abg_like (bl_back E M Y I) (bl_back E M Y J) <-> abg_like (bl_back E M Z I) (bl_back E M Z J))" '(:steps (by congr)))
		(theorem F abg_outAt ((E I J M Y class)) #"abg_outOk E I J M /\ ws_isSet Y -> abg_like (bl_out E M Y I) (bl_out E M Y J)" (inst 'abg_outIn))
		(theorem F abg_backAt ((E I J M Y class)) #"abg_backOk E I J M /\ ws_isSet Y -> abg_like (bl_back E M Y I) (bl_back E M Y J)" (inst 'abg_backIn))
		# for the arguments in cells, whose number goes up
		(define (counted cg none more one at-next)
			(let* ((sets (λ (d side) (list `(Lsyl ,(pth 'anl 'anl) ,(up d)) '(La1i ws_setSet) `(Lsyl ,(pth 'anl 'anr side) ,(up d)))))
					(none (λ (side) (apply mp* (append (list none nil-t) (sets 0 side))))) (more (λ (side) (apply mp* (append (list more (list-at 3)) (sets 3 side))))))
				(by-list cg `(!! iald y ,(as (none 'anl) (none 'anr) 'anr))
					`(!! iald y ,(as (more 'anl) (more 'anr) `(Lsyl ,one (Lsyl ,at-next (iand ,(ih cg 3) (La1i (ax_mp ws_setSet nat_incSet))))))))))
		(theorem F abg_outAll ((E I J M class))
			#"(ws_isSet E /\ (ws_isSet I /\ ws_isSet J)) /\ abg_like I J -> sx_isList sxt_Nat M -> abg_outOk E I J M" (counted 'abg_outCg 'abg_outNil 'abg_outCons 'abg_out__1 'abg_outAt))
		(theorem F abg_backAll ((E I J M class))
			#"(ws_isSet E /\ (ws_isSet I /\ ws_isSet J)) /\ abg_like I J -> sx_isList sxt_Nat M -> abg_backOk E I J M" (counted 'abg_backCg 'abg_backNil 'abg_backCons 'abg_back__1 'abg_backAt))

		(def F local abg_via1 ((M K I class) (dummy j set)) wff #"A. j (abg_like I j -> abg_like (bl_via M K I) (bl_via M K j))")
		(def F local abg_via2 ((M K class) (dummy i set)) wff #"A. i abg_via1 M K i")
		(def F local abg_viaOk ((M class) (dummy k set)) wff #"A. k abg_via2 M k")
		(theorem F abg_viaCg ((M L class)) #"M = L -> (abg_viaOk M <-> abg_viaOk L)" '(:steps (by congr)))
		(theorem F abg_viaCgK ((M K L class)) #"K = L -> (abg_via2 M K <-> abg_via2 M L)" '(:steps (by congr)))
		(theorem F abg_viaCgI ((M K I L class)) #"I = L -> (abg_via1 M K I <-> abg_via1 M K L)" '(:steps (by congr)))
		(theorem F abg_viaCgJ ((M K I J L class)) #"J = L -> ((abg_like I J -> abg_like (bl_via M K I) (bl_via M K J)) <-> (abg_like I L -> abg_like (bl_via M K I) (bl_via M K L)))" '(:steps (by congr)))
		(theorem F abg_viaAtK ((M K class)) #"abg_viaOk M /\ ws_isSet K -> abg_via2 M K" (inst 'abg_viaCgK))
		(theorem F abg_viaAtI ((M K I class)) #"abg_via2 M K /\ ws_isSet I -> abg_via1 M K I" (inst 'abg_viaCgI))
		(theorem F abg_viaAtJ ((M K I J class)) #"abg_via1 M K I /\ ws_isSet J -> abg_like I J -> abg_like (bl_via M K I) (bl_via M K J)" (inst 'abg_viaCgJ))
		(theorem F abg_viaAt ((M K I J class)) #"(abg_viaOk M /\ ws_isSet K) /\ (ws_isSet I /\ ws_isSet J) -> abg_like I J -> abg_like (bl_via M K I) (bl_via M K J)"
			`(Lsyl abg_viaAtJ (iand (Lsyl abg_viaAtI (iand (Lsyl abg_viaAtK anl) ,(pth 'anr 'anl))) ,(pth 'anr 'anr))))
		(theorem F abg_viaAll ((M class)) #"T. -> sx_isList sxt_Move M -> abg_viaOk M"
			(let* ((set '(La1i ws_setSet)) (none (mp* 'abl_viaNil nil-t set set)) (more (mp* 'abg_viaStep (list-at 4) set set)) (all (λ (p) `(!! iald k (!! iald i (!! iald j (exp ,p))))))
					(target '(La1i (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_fstSet))) (fetched `(sxn_syl3 bl_fetchSet ,target ,set ,set)))
				(by-list 'abg_viaCg (all (as none none 'anr))
					(all (as more more `(abg_likeIf (Lsyl abg_rr ,(at 5 4)) (Lsyl abg_keep (Lmpd (Lsyl abg_fetch ,(at 5 4))
						(Lsyl abg_viaAt (iand (iand (Lsyl ,(ih 'abg_viaCg 3) ,(up 2)) (La1i (ax_mp ws_setSet nat_incSet))) (iand ,fetched ,fetched)))))))))))

		# -- The end of a body

		(theorem F abg_all ((M I J class)) #"((ws_isSet I /\ ws_isSet J) /\ sx_isList sxt_Move M) /\ abg_like I J -> abg_like (bl_all M I) (bl_all M J)"
			(let* ((sorted (λ (m) `(Lsyl anr (Lsyl sx_isSortedInv (sylc bl_sortTy ,m ,nil-t))))) (one (sorted (pth 'anl 'anr))) (two (sorted (snd one)))
					(via (λ (side) `(sxn_syl3 bl_viaSet (Lsyl sx_indSet ,(snd two)) (La1i sx_Z_set) ,(pth 'anl 'anl side)))) (seq (λ (side) `(sylc bl_seqSet (Lsyl sx_indSet ,(fst two)) ,(via side)))))
				`(Lmpd ,(fst one) (Lsyl abg_seq (iand (iand ,(seq 'anl) ,(seq 'anr))
					(Lmpd ,(fst two) (Lsyl abg_seq (iand (iand ,(via 'anl) ,(via 'anr))
						(Lmpd anr (Lsyl abg_viaAt (iand (iand (Lmpd ,(snd two) (La1i (ax_mp tru abg_viaAll))) (La1i sx_Z_set)) ,(pth 'anl 'anl))))))))))))
		(theorem F abg_args ((E M I J class))
			#"((sx_isPlaces E /\ sx_isList sxt_Nat M) /\ (ws_isSet I /\ ws_isSet J)) /\ abg_like I J -> abg_like (bl_args E M I) (bl_args E M J)"
			(let* ((e (pth 'anl 'anl 'anl)) (m (pth 'anl 'anl 'anr)) (order '(La1i bl_orderTy)) (oS '(La1i bl_orderSet)) (eS `(Lsyl sx_indSet ,e)) (past `(sylc bl_pastTy ,m ,order))
					(k `(La1i (ax_mp ,(sxb-isnat 13) sx_indSet))) (both (λ (f) `(iand ,(f 'anl) ,(f 'anr)))) (tails (pth 'anl 'anr))
					(back (λ (side) (mp* 'bl_backSet eS `(Lsyl sx_indSet ,past) k `(Lsyl ,side ,tails)))) (loads (λ (side) (mp* 'bl_loadsSet eS `(Lsyl sx_indSet ,m) oS (back side))))
					(moves `(sxn_syl3 bl_movesTy ,e ,m ,order)) (all (λ (side) `(sylc bl_allSet (Lsyl sx_indSet ,moves) ,(loads side)))))
				`(Lsyl abg_outAt (iand (Lmpd ,past (Lsyl abg_outAll (iand (iand ,eS ,(both all))
					(Lsyl abg_all (iand (iand ,(both loads) ,moves)
						(Lmpd ,order (Lsyl abg_loadsAt (iand (Lmpd ,m (Lsyl abg_loadsAll (iand (iand ,eS ,(both back))
							(Lsyl abg_backAt (iand (Lmpd ,past (Lsyl abg_backAll (iand (iand ,eS ,tails) anr))) ,k))))) ,oS))))))))
					,k))))
		(def F abg_isEnd ((T class)) wff #"sx_head T = sym_bJump \/ (sx_head T = sym_bJumpInd \/ sx_head T = sym_bExit)")
		(theorem F abg_endLike ((S T L M P Q class))
			#"((sx_isRegs S /\ sx_isBTerm T) /\ abg_isEnd T) /\ ((sx_isLabels L /\ sx_isNat P) /\ (sx_isLabels M /\ sx_isNat Q)) -> abg_like (bl_end S T L P) (bl_end S T M Q)"
			(let* ((e-of (λ (p) `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(apply pth (append p '(anl anl anl)))))))) (e (e-of '(anl))) (jump (at-form 'bJump (pth 'anl 'anl 'anl 'anr) 'anr))
					(octets (λ (a b) `(Lsyl abg_lenSome (iand (La1i ,(sxb-isnat a)) ,(fst `(Lsyl abg_lenSome (iand (La1i ,(sxb-isnat b)) ,nil-t)))))))
					(ind (at-form 'bJumpInd (pth 'anl 'anl 'anl 'anl 'anr) 'anr)) (leave (λ (a b) `(Lsyl abg_likeOctets ,(octets a b)))) (raw `(sylc ab_rawSet (Lsyl sx_indSet ,(fst (octets 255 225))) (La1i sx_Nil_set)))
					(to (λ (side) `(sxn_syl3 nat_subbTy (sylc nat_addTy (Lsyl bl_addressTy (sylc ab_quad_atTy ,(pth 'anl 'anr side 'anl) ,(fst jump))) (La1i ,(sxb-isnat (expt 2 32)))) ,(pth 'anl 'anr side 'anr) (La1i sx_isBool_False))))
					(opcode `(ax_mp sx_Nil_set (ax_mp (ax_mp ,(sxb-isnat 233) sx_indSet) sx_Cons_set)))
					(tail (λ (side) `(sylc ab_rawSet (La1i ,opcode) (sylc sx_Cons_set (Lsyl sx_iQuad_set (Lsyl sx_indSet ,(to side))) (La1i sx_Nil_set))))))
				`(abg_likeIf (Lsyl abg_args (iand (iand (iand ,e ,(snd jump)) (iand ,(tail 'anl) ,(tail 'anr))) (Lsyl abg_likeRaw (Lsyl abg_likeQuad (iand ,(to 'anl) ,(to 'anr))))))
					(abg_likeIf (Lsyl abg_mov (Lsyl abg_args (iand (iand (iand ,(e-of '(anl anl)) ,(snd ind)) (iand ,raw ,raw)) ,(leave 255 225))))
						(abg_likeIf (Lsyl abg_mov (Lsyl abg_low ,(leave 15 5)))
							(Lmpd ,(pth 'anl 'anl 'anl 'anl 'anr) (eord (exp (sylc absurd ,(pth 'anl 'anl 'anl 'anr) anr))
								(eord (exp (sylc absurd ,(pth 'anl 'anl 'anr) anr)) (exp (sylc absurd ,(pth 'anl 'anr) anr))))))))))
		(theorem F pub abg_endLen ((S T L M P Q class))
			#"((sx_isRegs S /\ sx_isBTerm T) /\ abg_isEnd T) /\ ((sx_isLabels L /\ sx_isNat P) /\ (sx_isLabels M /\ sx_isNat Q)) -> list_len (ab_puts (bl_end S T L P) L sx_Nil) = list_len (ab_puts (bl_end S T M Q) M sx_Nil) /\ ~ natv (list_len (ab_puts (bl_end S T L P) L sx_Nil)) = mz"
			(let* ((ty (λ (side) `(Lmpd ,(pth 'anr side 'anr) (Lmpd ,(pth 'anr side 'anl) (sylc bl_endTy ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)))))) (l (pth 'anr 'anl 'anl)) (m (pth 'anr 'anr 'anl))
					(relabel (λ (t from to) (mp* 'abs_putsLen t from to nil-t nil-t same))) (own (relabel (ty 'anl) l lab)) (both `(Lmpd (iand ,(ty 'anl) ,(ty 'anr)) abg_endLike)))
				`(iand ,(tr own (fst both) (relabel (ty 'anr) lab m)) (mtbird (Lsyl Teqeq1 (Lsyl natvEq ,own)) ,(snd both)))))
))
