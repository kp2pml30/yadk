# Both halves of the rows of a small constant and of one of 2 parts: what the machine makes of the item fills the next slot of `rt` with the constant
(define-library (backend baseline proof slot-joins)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way-steps)
		(only (backend baseline proof terms) add-public)
		(only (backend baseline proof joins) join-items)
		(backend baseline proof looptexts)
		(only (backend baseline proof slotways) word-way two-way small few-kinds)
		(prefix (only (backend baseline proof joins) F) backend/baseline/proof/joins:)
		(prefix (only (backend baseline proof slot-rows) F) backend/baseline/proof/slot-rows:)
		(prefix (only (backend baseline proof startings) F) backend/baseline/proof/startings:))
	(export F slot-join)
	(begin
		(define F (unit "backend/baseline/proof/slot-joins"))
		(import-unit F backend/baseline/proof/joins:F)
		(import-unit F backend/baseline/proof/slot-rows:F)
		(import-unit F backend/baseline/proof/startings:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (nat k) `(La1i ,(bkM-nat k)))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))
		(define (sets-of vs) (map (λ (v) (list (hyp v) (str "xSet " (symbol->string v)))) vs))
		(define (without xs ys) (filter (λ (y) (not (memq y xs))) ys))
		(define (text-of v numbers) (if (memq v numbers) (str "(natv " (symbol->string v) ")") (symbol->string v)))
		(define from-set '(ax_mp (ax_mp tu2 (!! blr_fromPairs t a c i v)) (!! blr_pairsSet t i v o p q s)))
		(define kinds "(sx_Cons sx_oAny (sx_Cons sx_oAny sx_Nil))")

		# --The types of the names of the new block are all `any`
		(define any '(La1i sx_isOTy_oAny))
		(theorem F blz_slotAnysC ((S T E J class)) #"S = T /\ E = J -> (blz_kinds S E (blr_anyTypes E) <-> blz_kinds T J (blr_anyTypes J))" (proof (by congr)))
		(theorem F blz_anysIsC ((S E X Y class)) "X = Y -> (blz_kinds S E X <-> blz_kinds S E Y)" (proof (by congr)))
		(theorem F blz_anysNone ((bound b t c x set)) "T. -> blz_kinds sx_Nil mz (blr_anyTypes mz)"
			(named '(iand (iand (La1i sx_isList_Nil) (mEqTrd (Lsyl natvEq blz_lenNil) (La1i natv_Z))) (!! iald b (!! iald t (!! iald c (exp (Lsyl blz_nilNot anr))))))))
		(theorem F blz_anysMore ((S K class) (bound b t c d x j w set))
			#"blz_kinds S K (blr_anyTypes K) /\ pNat K -> blz_kinds (s_lz_types S sx_oAny) (ms K) (blr_anyTypes (ms K))"
			(named `(mpbird (Lsyl blz_anysIsC (Lsyl (!! blr_anyTyped j w) anr)) (Lsyl (!! blz_kindsNext b t c d x ,(num (offset "blc_any-type"))) (iand anl (iand ,any (Lsyl blz_kindAny (La1i tru))))))))
		(theorem F blz_anysOne () "T. -> s_lz_types sx_Nil sx_oAny = sx_Cons sx_oAny sx_Nil"
			`(Lsyl abs_appNilT (Lsyl sx_indSet (sylc sx_isList_Cons (Lsyl sx_isOTy_el ,any) (La1i sx_isList_Nil)))))
		(theorem F blz_typesC ((S T class)) "S = T -> s_lz_types S sx_oAny = s_lz_types T sx_oAny" (proof (by congr)))
		(theorem F blz_anysTwo () (str "T. -> s_lz_types (s_lz_types sx_Nil sx_oAny) sx_oAny = " kinds)
			`(mEqTrd (Lsyl blz_typesC blz_anysOne) (mEqTrd (Lsyl blz_typesUnder (iand ,any (iand (Lsyl sx_isOTy_el ,any) (La1i sx_isList_Nil)))) (sylc sx_Cons_eq ,same blz_anysOne))))
		(theorem F blz_slotAnyKinds () (str "T. -> blz_kinds " kinds " u2 (blr_anyTypes u2)")
			(named `(mpbid (Lsyl blz_slotAnysC (iand blz_anysTwo (mEqTrd (Lsyl Tsuceq blr_anyCount_0) blr_anyCount_1)))
				(Lsyl blz_anysMore (iand (Lsyl blz_anysMore (iand blz_anysNone ,(nat 0))) (La1i (ax_mp ,(bkM-nat 0) blp_natUp)))))))

		# --The 2 halves
		(theorem F blz_slotItemsC ((Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk D Ns Ef Bi V R J Re class))
			"R = J -> (blz_sets Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk D Ns Ef Bi V R Re <-> blz_sets Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk D Ns Ef Bi V J Re)" (proof (by congr)))

		(define only-lifts '(J V Vf B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Rn P L R N))

		# The rows make an object of R slots and SIZE octets with the word `w`, and keep it in the slot `v`
		(define (slot-items r size parts)
			(append
				(list (list "any-const" 64 3 0 0 0 r) (list "any-const" 64 4 0 0 0 size) '("op-new" 0 3 4 m 1 1 1 h) '("any-block" 0 0 m 0 0 0 2 t)
					'("any-const" 64 3 0 0 0 0) '("any-const" 64 4 0 0 0 w) '("op-put-octets" 8 0 1 3 4 0))
				(append parts '(("any-const" 64 3 0 0 0 v) ("op-set" 0 0 2 3 1 0)))))
		(define (part-items i from) (list (list "any-const" 64 3 0 0 0 from) '("op-get" 0 4 2 3 0 0) (list "any-const" 64 3 0 0 0 i) '("op-set" 0 0 1 3 4 0)))

		# SPEC: `op` and `way` of the row; `numbers`, its naturals in the order of its meaning; `more`, what the machine's half knows besides, or #false; `fields` B D V of the item;
		# `made`, what the items are made of; `parts`, the items between the word and the slot; `word`, the word as the machine has it, and `word-is`, that this is `Wn`;
		# `values`, what is known of the constant, of the classes `names`; `limits`, what the machine's half checks, from the proofs of the numbers, of `more` and of `values`.
		# Only a row with words has: the `size` of its object; `values-in`, its values for `items`; `classes` of its own, those with `sets`, and what `kept` of `only-lifts` it knows;
		# the arguments `row-sets` and `mean-sets` of the 2 halves; the `steps`; and what the 2nd half gets in place of the numbers and of `values`, `nums-for` and `values-for`
		(define (slot-join F row spec)
			(define (get k) (cadr (assq k spec)))
			(define (get-or k default) (let ((x (assq k spec))) (if x (cadr x) default)))
			(define (named-it s) (string->symbol (str "blz_" row s)))
			(define numbers (get 'numbers))
			(define text (λ (v) (text-of v numbers)))
			(define (set-of v) (if (memq v numbers) 'sxd_natvSet (hyp v)))
			(define fields (get 'fields))
			(define free (without numbers fields))
			(define nums (let loop ((vs numbers)) (let ((t (str "sx_isNat " (symbol->string (car vs))))) (if (null? (cdr vs)) t (str "(" t #" /\ " (loop (cdr vs)) ")")))))
			(define (number-at p) (λ (v) (let loop ((vs numbers) (p p)) (cond ((eq? (car vs) v) (if (null? (cdr vs)) p (fst p))) (else (loop (cdr vs) (snd p)))))))

			(define joined
				(join-items F (named-it "Texts") (slot-items (get 'slots) (get-or 'size 8) (get 'parts))
					(append (list (list 'w (get 'word-set) (get 'word) "(natv Wn)") '(v sxd_natvSet "(natv Vn)") '(m sxd_natvSet "(natv Mn)") '(t blr_anySet "(blr_anyTypes u2)") (list 'h from-set "(blr_namesFrom u1 u2)"))
						(append (map (λ (p) (list (car p) 'sxd_natvSet (text (cdr p)))) (get 'letters)) (get-or 'values-in '())))))
			(define row-more (get-or 'row-sets '()))
			(define (spaced vs) (foldr (λ (v r) (str " " (text v) r)) "" vs))
			(define items (str "(blr_" row "Items" (spaced (get 'made)) " (natv Mn)" (if (null? row-more) "" " E X") " Is)"))
			(define op (offset (str "blc_op-" row)))
			(define whole
				(str "(blt_with (blt_put blc_op_" row " Fn Fa " (text (car fields)) " (natv Vn) " (text (cadr fields)) " " (text (caddr fields)) ") E X)"))
			(define lifts-alone (without (get-or 'kept '()) only-lifts))
			(define row-classes (append '(E X Is Un Fn Fa) (append free (append numbers (get-or 'classes '())))))
			(define lift-classes (append '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo Rn P L R N Bc Sh Be Sl Y) row-classes))
			(define mean-classes (append '(Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk Dn Ns Ef Bi Ec) (append (get 'names) '(Re))))
			(define row-sets (append '(E X Is Fn Fa) (append free (append numbers (get-or 'sets '())))))
			(define lift-sets (sets-of (append '(M A B C O G Z Y) (without (without row-more '(E X)) row-sets))))
			(define own-sets (append '(Hk Dn Ec) (append (get 'names) '(Re))))
			(define mean-sets (sets-of (cons 'Y (append row-sets own-sets))))
			(define all-sets (sets-of (append '(M A B C O G Z Y) (append row-sets own-sets))))
			(define steps (or (get-or 'steps #false) (number-text (apply way-steps (get 'way)))))
			# what the loop knows, `Y`, stays, whatever it is
			(define ranked
				(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (blr_lispRanked A) (blr_lispGrows A) Lo (blt_put blc_op_" row " Fn Fa " (text (car fields)) " (natv Vn) "
					(text (cadr fields)) " " (text (caddr fields)) ") E X Is Y Un " items " Y Rn " steps " mz bln_row_" row " P L R N b"))
			(define (sets d v r) (str "blz_sets Rr En Ui Ii Ti Ai Oi Wi Yi Ci Li Hk " d " Ns Ef Bi " v " " r " Re"))
			(define means (str (sets "Dn" "(ms (natv Vn))" "Is") " -> " (sets "Y" "(natv Vn)" (str "(pr " whole " Is)"))))
			(define given
				(str "(" (if (get 'more) (str "(" nums #" /\ " (get 'more) ")") nums) #" /\ (pr M (pr Un (pr " whole " Is)) e. Lo -> blr_splitsSlot Lo M A Un " items
					#" Bc Sh Be (natv Mn) (natv Vn) Sl)) /\ (((yb_bits u40 (natv Vn) /\ (paLT (natv Vn) Ns /\ lz_onlyAt Li (natv Vn) Ec)) /\ " (get 'values) #") /\ "
					"(pr (pr Y (pr " whole " Is)) (pr Y " items #") e. Rr /\ pr (pr Hk (blt_with (blt_put blc_any_block mz mz (natv Mn) mz mz mz) u2 (blr_anyTypes u2))) Dn e. En))"))
			(define (nums-at p) (let ((all (pth p 'anl 'anl))) (if (get 'more) (fst all) all)))
			(define (more-at p) (and (get 'more) (pth p 'anl 'anl 'anr)))
			(define (values-at p) (pth p 'anr 'anl 'anr))
			(define op-rest-set (pS 'hFn 'hFa (set-of (car fields)) 'sxd_natvSet (set-of (cadr fields)) (set-of (caddr fields))))
			(define top-set '(xSetP hE hX))
			(define opens-not `(Lsyl (blz_opensNot ,(num op) ,op-rest-set ,top-set ,@(map (λ (o) (ne op (offset o))) '("blc_op-block" "blc_any-block" "blc_op-start")) ,(bkM-lt (offset "blc_op-rest") op)) (La1i tru)))
			(define loop-means (without '(Ui Ii Ti Ai Oi Wi Ci Ef Bi Re) mean-classes))
			(let* ((F (list-ref joined 3))
					(F (add-theorem F (named-it "Lift") `((,@lift-classes ,@(without (get-or 'unused '(Yi)) loop-means) class) (b set) ,@lift-sets) (str given " -> " ranked)
						(named `(Lsyl (,(string->symbol (str "blr_" row "Row")) hM hA hIs hFn hFa ,(set-of (car fields)) sxd_natvSet ,(set-of (cadr fields)) ,(set-of (caddr fields)) sxd_natvSet ,@(map hyp row-more) hY hB hC hO hG hZ)
							(iand ,((get 'limits) (number-at (nums-at 'Lid)) (more-at 'Lid) (values-at 'Lid)) ,(on 'anl 'anr))))))
					(F (add-theorem F (named-it "Means") `((,@(without lifts-alone lift-classes) ,@mean-classes class) ,@mean-sets) (str given " -> " means)
						`(exp (Lsyl (blz_setsLift hY hY (xSetP (xSetP ,(num op) ,op-rest-set) ,top-set) hIs ,(caddr joined))
							(iand
								(mpbird (Lsyl blz_slotItemsC (Lsyl ,(named-it "Texts") ,((get 'word-is) (more-at 'anl))))
									(Lsyl (,(named-it "Sets") hEc ,@(map hyp (get 'names)) hHk hY hDn ,@(map hyp numbers) ,@(map hyp (get-or 'mean-sets '())) ,from-set blr_anySet hIs hRe)
										(iand (iand (iand ,((get-or 'nums-for (λ (number more) (nums-at 'anl))) (number-at (nums-at 'anl)) (more-at 'anl)) (iand (Lsyl blz_namesOne (La1i tru)) (iand (Lsyl blz_slotAnyKinds (La1i tru)) ,(on 'anl 'anr 'anr 'anr)))) (iand ,(on 'anl 'anr 'anl 'anl) ,((get-or 'values-for (λ (more values) values)) (more-at 'anl) (values-at 'anl)))) anr)))
								(iand ,(on 'anl 'anr 'anr 'anl) ,opens-not))))))
					(F (add-public F (named-it "Row") `((,@lift-classes ,@mean-classes class) (b set) ,@all-sets) (str given " -> " ranked #" /\ (" means ")")
						`(iand (,(named-it "Lift") ,@(map car lift-sets)) (,(named-it "Means") ,@(map car mean-sets)))))
					# what the loop has of it
					(F (add-public F (named-it "Shown") `((,@(without lifts-alone lift-classes) ,@loop-means ,@show-classes class) ,@(sets-of (append (cons 'Y row-sets) (append (without '(Re) own-sets) show-sets))))
						(str given " -> " (shown "Y" items) " -> " (shown "Y" (str "(pr " whole " Is)")))
						`(exp (Lsyl (blt_showsLift hSa hDa hY (xSetP (xSetP ,(num op) ,op-rest-set) ,top-set) hIs hIa hNd ,(caddr joined) hJa hY ,(num 0) hTx)
							(iand anr (iand ,(on 'anl 'anr 'anr 'anl) (Lsyl blz_liftOpens (Lsyl blz_notOpens ,opens-not)))))))))
				(add-public F (named-it "Loops") `((,@lift-classes ,@loop-means ,@loop-classes class) (b set) (bound m set) ,@lift-sets)
					(loops (str "(" given ")") (str "(blt_put blc_op_" row " Fn Fa " (text (car fields)) " (natv Vn) " (text (cadr fields)) " " (text (caddr fields)) ") E X") items "Y" "blr_lispGrows" (str "row_" row) steps)
					(loops-from `(Lsyl (,(named-it "Lift") ,@(map car lift-sets)) (Lsyl anl anl))))))

		(define F (slot-join F "word"
			`((way ,word-way) (slots 0) (numbers (Vn Mn Wn)) (more #false) (fields (Bv Dv Wn)) (made (Vn Wn)) (parts ()) (letters ()) (word "(natv Wn)") (word-set sxd_natvSet) (word-is ,(λ (more) same))
				(names ()) (unused ()) (values ,#"(lz_small Yi Ec (natv Wn) /\ yb_bits u40 (natv Wn))")
				(limits ,(λ (number more values) `(iand (Lsyl natvNat ,(number 'Wn)) (Lsyl anl ,(fst values))))))))
		(define F (slot-join F "two"
			`((way ,two-way) (slots 2) (numbers (Vn Mn Wn An Gn)) (fields (An Gn Vv)) (made (An Vn Gn Vv)) (parts ,(append (part-items 0 'a) (part-items 1 'g))) (letters ((a . An) (g . Gn)))
				(more ,(str #"((pNat Vv /\ paLT Vv " (number-text few-kinds) #") /\ natv Wn = pAdd " (number-text small) " Vv)"))
				(word ,(str "(pAdd " (number-text small) " Vv)")) (word-set blm_addSet) (word-is ,(λ (more) `(opsSym ,(snd more)))) (names (Ea Eb))
				(values ,(str #"(((natv Wn = lz_isPair /\ Ec = lm_pair Ea Eb \/ natv Wn = lz_isTyped /\ Ec = lp_typed Ea Eb) /\ yb_bits u40 (natv Wn)) /\ "
					#"((pr (natv An) Ea e. Li /\ (paLT (natv An) (natv Vn) /\ yb_bits u40 (natv An))) /\ (pr (natv Gn) Eb e. Li /\ (paLT (natv Gn) (natv Vn) /\ yb_bits u40 (natv Gn)))))"))
				(limits ,(λ (number more values) `(iand (iand ,(pth values 'anr 'anl 'anr 'anl) ,(pth values 'anr 'anr 'anr 'anl)) ,(fst more)))))))
	))
