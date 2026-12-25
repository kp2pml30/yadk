# The code of `bAnd`, `bOr` and `bXor`
(define-library (backend amd64-baseline proof bitalu)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-code raw two)
		(only (backend amd64-baseline proof doesconst) octet rest)
		(only (backend amd64-baseline proof maskop) num8)
		(prefix (only (backend amd64-baseline proof bitnum) F) backend/amd64-baseline/proof/bitnum:)
		(prefix (only (backend amd64-baseline proof mulop) F) backend/amd64-baseline/proof/mulop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/bitalu"))
		(import-unit F backend/amd64-baseline/proof/bitnum:F)
		(import-unit F backend/amd64-baseline/proof/mulop:F)
		(define same '(La1i mEqId))
		(define (st . xs) (apply string-append xs))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))
		(define (h d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d)))

		# -- XOR of 2 registers

		(define (xor-of j b y) (st "(cpu_bitXor (x_reg R " j ") (x_reg R " b ") " y #" /\ a64_arith R S " j " " y ")"))
		(def F abl_xorOp ((R S J B class) (dummy y set)) wff (st "E. y " (xor-of "J" "B" "y")))
		(theorem F abl_xorOpI ((R S J B class) (bound y set)) (st (xor-of "J" "B" "y") " -> abl_xorOp R S J B") '(!! iex y))
		(theorem F abl_xorOpBy ((R S J B K C Y class)) (st #"J = K /\ B = C -> (" (xor-of "J" "B" "Y") " <-> " (xor-of "K" "C" "Y") ")") '(:steps (by congr)))
		(theorem F pub abl_goXor ((G wff) (N X W J B class) (p r k set) (bound s s3 set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_at W p u1 cpu_x33 /\ cpu_two W p u2 cpu_xC0 J B) /\ (pNat J /\ pNat B)")
				(hs #"G -> E. s3 abl_xorOp r s3 J B") (hx #"G /\ abl_xorOp r s J B -> abl_go N X (pAdd p (Tb1 u1)) s k"))
			#"G -> abl_go N X p r k"
			`(!! abl_goKeep q s m q2 s2 m2 s3 hw (sylc pAddNat (Lsyl anr hw) ,(n 3)) hs
				(orrd (orld (orld ,(put 'j `(Lsyl ,(hc 'anr 'anl) anl) (put 'b `(Lsyl ,(hc 'anr 'anr) ,(up 2))
					`(Lmpd ,(at 3 1) (!! eximd y (exp (iand
						(iand (Lsyl ,(hc 'anl 'anl) ,(up 4)) (mpbird ,(cg 'congr_cpu_two same same same same (at 4 2) (at 4 3)) (Lsyl ,(hc 'anl 'anr) ,(up 4))))
						(iand (mpbird (Lsyl abl_xorOpBy (iand ,(at 4 2) ,(at 4 3))) anr) (iand ,same ,same)))))))))))
				,(cases-ex '(Lmpd anr (Lsyl abl_regXorOf (Lsyl (Lsyl anl hc) anl))) '(j b y)
					`(iand ,(pth 'anr 'anr 'anr) (Lsyl (!! abl_xorOpI y) (mpbid (Lsyl abl_xorOpBy
						(Lsyl (ax_mp ,(nat 192) abl_twoOne) (iand ,(pth 'anr 'anl 'anr) (Lsyl ,(hc 'anl 'anr) ,(pth 'anl 'anl))))) ,(pth 'anr 'anr 'anl)))))
				hx))
		(theorem F abl_doXor ((G wff) (N X V E L T R B J class) (r k set) (bound s s3 set) (hr #"G -> abl_num R /\ abl_num B")
				(hs #"G -> E. s3 abl_xorOp r s3 (natv R) (natv B)")
				(hx #"G /\ abl_xorOp r s (natv R) (natv B) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z)))))) R B J) r k"
			(let* ((hn (λ path `(Lsyl (Lsyl ,(apply pth path) hr) anl))) (rw (raw 'abl_raw3)) (obs (fst rw)))
				`(!! abl_doesI i p (!! abl_goXor s s3 ,c-code
					(iand (iand ,(octet 1 (fst (snd obs)) (sxb-natv #x33)) ,(two 192 2 '(Lsyl hr anl) (fst obs) (snd (snd obs))))
						(iand (Lsyl natvNat ,(hn 'anl 'anl)) (Lsyl natvNat ,(hn 'anr 'anl))))
					(Lsyl hs anl)
					,(rest (n 3) (snd rw) same '(Lsyl hx (iand (Lsyl anl anl) anr)))))))

		# -- The ops by the CPU's numbers: U is the bottom's result for A and B

		(define (words is) (st #"((x_word A /\ x_word B) /\ (x_word U /\ " is " u40 A B U))"))
		(define nats `(iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anl)))
		# the CPU's result Y of OP is U
		(define (one is-lemma word-lemma one-lemma)
			(mp* one-lemma `(iand (Lsyl abl_wordBits (Lsyl ,word-lemma anr)) (Lsyl abl_wordBits ,(pth 'anl 'anr 'anl))) `(Lsyl ,is-lemma (iand ,nats anr)) (pth 'anl 'anr 'anr)))
		(theorem F abl_andOne ((A B U Y class)) (st (words "abp_isAnd") #" /\ cpu_and A B Y -> Y = U") (one 'abl_andIs 'abl_andWord 'abp_andOne))
		(theorem F abl_orOne ((A B U Y class)) (st (words "abp_isOr") #" /\ cpu_or A B Y -> Y = U") (one 'abl_orIs 'abl_orWord 'abp_orOne))
		(theorem F abl_xorOne ((A B U Y class)) (st (words "abp_isXor") #" /\ cpu_bitXor A B Y -> Y = U") (one 'abl_xorIs 'abl_xorWord 'abp_xorOne))
		(theorem F abl_bitAlu ((D J R S V W class)) #"(abl_free J D /\ pNat W) /\ (V = W /\ a64_arith R S J V) -> abl_spare D R S /\ x_reg S J = W"
			`(iand (Lsyl abl_spareArith (iand (iand ,(pth 'anl 'anl) (mpbird (Lsyl bNatCong ,(pth 'anr 'anl)) ,(pth 'anl 'anr))) (Lsyl anr anr)))
				,(tr '(Lsyl abl_arithHas (Lsyl anr anr)) (pth 'anr 'anl))))

		(define (no k v) `(Lsyl (absurd ,(bkM-ne k v)) anl))
		(theorem F abl_andOf ((R S J X class) (bound y set)) #"cpu_quadOp R S cpu_x23 J X -> E. y (cpu_and (x_reg R J) X y /\ a64_arith R S J y)"
			(with-dummies (f) `(eori (eori ,(no 35 139) ,(no 35 3)) (eori ,(no 35 43) (eori anr (eori ,(no 35 11) ,(no 35 59)))))))
		(theorem F abl_orOf ((R S J X class) (bound y set)) #"cpu_quadOp R S cpu_x0B J X -> E. y (cpu_or (x_reg R J) X y /\ a64_arith R S J y)"
			(with-dummies (f) `(eori (eori ,(no 11 139) ,(no 11 3)) (eori ,(no 11 43) (eori ,(no 11 35) (eori anr ,(no 11 59)))))))

		# the registers after it from the ones before, in the context WORDS /\ (x_reg R J = A /\ OP)
		(define (does of-lemma op-cg one-lemma)
			(cases-ex `(Lsyl ,of-lemma (Lsyl anr anr)) '(y)
				`(Lsyl abl_bitAlu (iand (iand (orld ,same) (Lsyl ,(pth 'anl 'anr 'anl 'anl) anl))
					(iand (Lsyl ,one-lemma (iand (Lsyl anl anl) (mpbid ,(cg op-cg `(Lsyl ,(pth 'anr 'anl) anl) same same) (Lsyl anl anr)))) (Lsyl anr anr))))))
		(theorem F abl_andDoes ((R S J A B U class) (bound y set)) (st (words "abp_isAnd") #" /\ (x_reg R J = A /\ cpu_quadOp R S cpu_x23 J B) -> abl_spare J R S /\ x_reg S J = U")
			(does '(!! abl_andOf y) 'congr_cpu_and 'abl_andOne))
		(theorem F abl_orDoes ((R S J A B U class) (bound y set)) (st (words "abp_isOr") #" /\ (x_reg R J = A /\ cpu_quadOp R S cpu_x0B J B) -> abl_spare J R S /\ x_reg S J = U")
			(does '(!! abl_orOf y) 'congr_cpu_or 'abl_orOne))
		(theorem F abl_xorDoes ((R S J C A B U class) (bound y set)) (st (words "abp_isXor") #" /\ ((x_reg R J = A /\ x_reg R C = B) /\ abl_xorOp R S J C) -> abl_spare J R S /\ x_reg S J = U")
			(cases-ex '(Lsyl anr anr) '(y)
				`(Lsyl abl_bitAlu (iand (iand (orld ,same) (Lsyl ,(pth 'anl 'anr 'anl 'anl) anl))
					(iand (Lsyl abl_xorOne (iand (Lsyl anl anl) (mpbid ,(cg 'congr_cpu_bitXor `(Lsyl ,(pth 'anr 'anl 'anl) anl) `(Lsyl ,(pth 'anr 'anl 'anr) anl) same) (Lsyl anl anr)))) (Lsyl anr anr))))))
		# they exist, in the context WORDS /\ (abl_dest J /\ the values): put U
		(define (exists by-lemma op-cg eqs wrap)
			`(Lmpd (Lsyl (!! abl_exArith j v s) (iand ,(pth 'anr 'anl) (Lsyl abl_natSet ,(pth 'anl 'anr 'anl 'anl)))) (!! eximd s (exp ,(wrap
				(put 'y `(Lsyl ,(pth 'anl 'anr 'anl 'anl) anl) `(iand
					(mpbird ,(apply cg (cons op-cg (append (map (λ (e) `(Lsyl ,e ,(up 2))) eqs) '(anr)))) (Lsyl (Lsyl ,by-lemma (iand ,nats (Lsyl anr anl))) ,(up 2)))
					(mpbird (Lsyl abl_arithCg (iand ,same anr)) (Lsyl anr anl)))))))))
		(theorem F abl_exAnd ((J A B U class) (r set) (bound s y set)) (st (words "abp_isAnd") #" /\ (abl_dest J /\ x_reg r J = A) -> E. s cpu_quadOp r s cpu_x23 J B")
			(with-dummies (f) (exists 'abl_andBy 'congr_cpu_and `(,(pth 'anr 'anr) ,same) (λ (p) `(orrd (orrd (orld (iand ,same ,p))))))))
		(theorem F abl_exOr ((J A B U class) (r set) (bound s y set)) (st (words "abp_isOr") #" /\ (abl_dest J /\ x_reg r J = A) -> E. s cpu_quadOp r s cpu_x0B J B")
			(with-dummies (f) (exists 'abl_orBy 'congr_cpu_or `(,(pth 'anr 'anr) ,same) (λ (p) `(orrd (orrd (orrd (orld (iand ,same ,p)))))))))
		(theorem F abl_exXor ((J C A B U class) (r set) (bound s y set)) (st (words "abp_isXor") #" /\ (abl_dest J /\ (x_reg r J = A /\ x_reg r C = B)) -> E. s abl_xorOp r s J C")
			(exists 'abl_xorBy 'congr_cpu_bitXor (list (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr)) (λ (p) p)))

		# -- The code

		(define (clear d) (h d 'anl 'anl)) (define (num d) `(Lsyl abl_numAt ,(clear d)))
		# after the move of A to D: it's spare, and Z has B still
		(define (moved d) `(Lsyl abl_spareMov (iand (iand (orld ,same) ,(h d 'anl 'anr 'anl 'anl 'anl)) ,(at d 1))))
		(define z-still `(Lsyl abl_hasSpare (iand (iand ,(clear 1) ,(h 1 'anr 'anl)) (iand ,(moved 1) ,(h 1 'anl 'anr 'anr)))))
		(define (still d others) `(Lsyl abl_stillHas (iand (iand ,(num d) ,(at d 1)) ,others)))
		# all changes from the move, the registers changed for rcx and the op, by its spare
		(define (all-spare d others op) `(Lsyl abl_spareTrans (iand ,(moved d) (Lsyl abl_spareTrans (iand (Lsyl abl_spareOthers (iand (orrd (orrd (orld ,same))) ,others)) ,op)))))
		(define first-move `(iand ,(fst (num 0)) (Lsyl ,(pth 'anl 'anr 'anl) hr)))
		(theorem F abl_toBits ((G wff) (N X V E L T Q D Y Z O M A B U class) (r k set) (bound u t s3 m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ x_word U)")
				(hm #"G -> (abl_num M /\ nat_lt M (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True) /\ (sx_isNat O /\ abl_group (natv M) (natv O))")
				(hs #"G /\ (abl_dest (natv D) /\ x_reg t (natv D) = A) -> E. s3 cpu_quadOp t s3 (natv O) (natv D) B")
				(hd #"G /\ (x_reg t (natv D) = A /\ cpu_quadOp t m (natv O) (natv D) B) -> abl_spare (natv D) t m /\ x_reg m (natv D) = U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_mov Q D Y (bl_alu Q O M D Z sx_Nil)) r k"
			(let ((did `(Lsyl hd (iand ,(up 2) (iand ,(still 2 '(Lsyl anl anr)) (Lsyl anr anr))))))
				`(!! abl_doOpMov u ,first-move (!! abl_doOpAlu t m s3
					(iand (iand (Lsyl hm anl) ,(fst (num 1))) ,z-still)
					(Lsyl hs (iand ,(up 2) (iand (Lsyl abl_destOf ,(fst (num 2))) ,(still 2 'anr))))
					(Lsyl hx (iand ,(up 2) (iand ,(all-spare 2 '(Lsyl anl anr) (fst did)) ,(snd did))))))))
		(define (numbers d)
			`(iand (iand ,(h d 'anl 'anr 'anl 'anl) ,(h d 'anl 'anr 'anr 'anl)) (iand ,(h d 'anr 'anr) (Lsyl hu ,(up d)))))
		(define (by-alu is m o group does ex)
			`(mpbird (Lsyl abl_doesOf (La1i ,is)) (!! abl_toBits u t s3 m hr (iand ,(num8 m) (iand (La1i ,(sxb-isnat o)) (orld (orrd (,group (iand ,(sxb-natv m) ,(sxb-natv o)))))))
				(mpbird (!! exeqd s3 (Lsyl abl_opAs ,(sxb-natv o))) (Lsyl (!! ,ex s3 y) (iand ,(numbers 1) anr)))
				(Lsyl (!! ,does y) (iand ,(numbers 1) (iand (Lsyl anl anr) (mpbid (Lsyl abl_opAs ,(sxb-natv o)) (Lsyl anr anr)))))
				hx)))
		(theorem F pub abl_toAnd ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ x_word U)")
				(hu #"G -> abp_isAnd u40 A B U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bAnd Y Z)) r k" (by-alu 'abl_toIsAnd 4 #x23 'orrd 'abl_andDoes 'abl_exAnd))
		(theorem F pub abl_toOr ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ x_word U)")
				(hu #"G -> abp_isOr u40 A B U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bOr Y Z)) r k" (by-alu 'abl_toIsOr 1 #x0B 'orld 'abl_orDoes 'abl_exOr))
		(theorem F pub abl_toXor ((G wff) (N X V E L T Q D Y Z A B U class) (r k set) (bound m set)
				(hr #"G -> (abl_clear Q D /\ (abl_has L Q r k Y A /\ abl_has L Q r k Z B)) /\ (sx_isNat Z /\ x_word U)")
				(hu #"G -> abp_isXor u40 A B U")
				(hx #"G /\ (abl_spare (natv D) r m /\ x_reg m (natv D) = U) -> abl_does N X V E L T sx_Nil m k"))
			#"G -> abl_does N X V E L T (bl_to Q D (sx_bXor Y Z)) r k"
			(let* ((others (λ (d) `(mpbid (Lsyl abl_othersBy ,(sxb-natv 1)) (Lsyl anl ,(at d 2))))) (loaded (λ (d) `(Lsyl ,(pth 'anr 'anr) ,(at d 2))))
					(values (λ (d) `(iand ,(still d (others d)) ,(loaded d))))
					(did `(Lsyl (!! abl_xorDoes y) (iand ,(numbers 3) (iand ,(values 3) anr)))))
				`(mpbird (Lsyl abl_doesOf (La1i abl_toIsXor)) (!! abl_doOpMov u ,first-move (!! abl_doOpLoad t (iand ,(fst (num8 1)) ,z-still)
					(!! abl_doXor m s3 (iand ,(fst (num 2)) ,(pth 'anr 'anr 'anl))
						(Lsyl (!! abl_exXor s3 y) (iand ,(numbers 2) (iand (Lsyl abl_destOf ,(fst (num 2))) ,(values 2))))
						(Lsyl hx (iand ,(up 3) (iand ,(all-spare 3 (others 3) (fst did)) ,(snd did))))))))))
))
