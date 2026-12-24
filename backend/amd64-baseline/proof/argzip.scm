# The arguments of a jump and the registers for them, side by side
(define-library (backend amd64-baseline proof argzip)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof argback) F) backend/amd64-baseline/proof/argback:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argzip"))
		(import-unit F backend/amd64-baseline/proof/argback:F)
		(define same '(La1i mEqId))
		(define new '(bi2i mSetEq))
		(define (s . xs) (string-concatenate xs))

		# -- A list of numbers at its first position, and behind that

		(define typed #"(sx_isNat H /\ sx_isList sxt_Nat T)")
		(define whole "(sx_Cons H T)")
		(theorem F abj_natsInv ((H T I W class) (bound j set)) (s "(" typed #" /\ (xSet I /\ xSet W)) /\ pr I W e. sxd_nats " whole #" -> I = mz /\ W = natv H \/ E. j (I = ms j /\ pr j W e. sxd_nats T)")
			`(mpbid (Lsyl (!! abj_consAt j) (Lsyl anr anl)) (Lmpd anr (Lsyl xElR (sylc sxd_natsCons ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr))))))
		(theorem F abj_natsAt0 ((H T W class) (bound j set)) (s "(" typed #" /\ xSet W) /\ pr mz W e. sxd_nats " whole #" -> W = natv H")
			`(Lmpd (Lsyl (!! abj_natsInv j) (iand (iand ,(pth 'anl 'anl) (iand (La1i (xSetN pZeroNat)) ,(pth 'anl 'anr))) anr)) (eord (exp (Lsyl anr anr))
				(!! opsElim j (exp (sylc absurd (Lsyl pPeano1 (Lsyl (!! abp_msNat j n i2) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) (La1i pZeroNat)))) ,(sym '(Lsyl anl anr))))))))
		(theorem F abj_natsAtS ((H T I W class) (bound j set)) (s "(" typed #" /\ (pNat I /\ xSet W)) /\ pr (ms I) W e. sxd_nats " whole #" -> pr I W e. sxd_nats T")
			(let* ((nI (pth 'anl 'anr 'anl)) (nJ `(Lsyl (!! abp_msNat j n i2) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) (Lsyl pSuccNat (Lsyl ,nI anl))))))
				`(Lmpd (Lsyl (!! abj_natsInv j) (iand (iand ,(pth 'anl 'anl) (iand (Lsyl abl_natSet (Lsyl pSuccNat ,nI)) ,(pth 'anl 'anr 'anr))) anr)) (eord
					(exp (sylc absurd (Lsyl pPeano1 (Lsyl ,nI anl)) (Lsyl anl anr)))
					(!! opsElim j (exp (mpbird (Lsyl abj_posCg (mpbid ,(mp* 'pPeano2 `(Lsyl ,nI anl) nJ) (Lsyl anl anr))) (Lsyl anr anr))))))))

		# -- The value N is that of no register in the list D

		(def F abj_out ((N D class) (dummy j set)) wff "A. j (pNat j -> ~ pr j N e. sxd_nats D)")
		(theorem F abj_outIs ((N D class) (bound j set)) "abj_out N D <-> A. j (pNat j -> ~ pr j N e. sxd_nats D)" 'biid)
		(theorem F abj_outCg ((N D I J class)) "I = J -> ((pNat I -> ~ pr I N e. sxd_nats D) <-> (pNat J -> ~ pr J N e. sxd_nats D))" '(:steps (by congr)))
		(theorem F pub abj_outNo ((N D I class)) #"abj_out N D /\ pNat I -> ~ pr I N e. sxd_nats D"
			`(Lmpd anr (!! opsUse j (Lsyl abl_natSet anr) (mpbid (Lsyl abj_outCg anr) (Lsyl (!! eal j) (Lsyl (bi1i (!! abj_outIs j)) ,(pth 'anl 'anl)))))))
		(theorem F pub abj_outCons ((H T N class)) (s "(" typed #" /\ xSet N) /\ abj_out N " whole #" -> ~ N = natv H /\ abj_out N T")
			`(iand (mtd (Lsyl abj_outNo (iand anr (La1i pZeroNat))) (exp (mpbird (Lsyl abj_edge (iand ,same anr)) (Lsyl abj_natsHead ,(pth 'anl 'anl 'anl)))))
				(Lsyl (bi2i (!! abj_outIs j)) (!! ialda j (mtd (Lsyl abj_outNo (iand (Lsyl anr anl) (Lsyl pSuccNat anr)))
					(exp (Lsyl abj_natsNext (iand (iand ,(pth 'anl 'anl 'anl 'anl) (iand (Lsyl anr anl) ,(pth 'anl 'anl 'anl 'anr))) anr))))))))

		# -- The registers D are for names, each one once

		(def F abj_frees ((D class)) wff #"sx_isList sxt_Nat D /\ abl_queue (bl_spare D sx_Nil)")
		(define nil-set '(La1i sx_Nil_set))
		(define (slots t) `(sylc bl_spareTy ,t (La1i sx_isList_Nil)))
		(define (slot p) `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,p (La1i sx_isNat_Z))))
		(define (full h t) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,h) ,t))
		(theorem F abj_slotOf ((Q P A Y class)) #"Q = P -> (abl_slotAt Q A Y <-> abl_slotAt P A Y)" '(:steps (by congr)))
		(theorem F abj_slotEq ((A B class)) #"A = B -> sx_slot A sx_Z = sx_slot B sx_Z" '(:steps (by congr)))
		(theorem F abj_queueOf ((Q P class)) #"Q = P -> (abl_queue Q <-> abl_queue P)" '(:steps (by congr)))
		(def F local abj_member ((D T class) (dummy j set)) wff #"A. j (pr j (natv D) e. sxd_nats T -> abl_slotAt (bl_spare T sx_Nil) D sx_Z)")
		(theorem F abj_memberCg ((D T Q class)) #"T = Q -> (abj_member D T <-> abj_member D Q)" '(:steps (by congr)))
		(theorem F abj_memberAt ((D T class) (i set)) #"abj_member D T -> pr i (natv D) e. sxd_nats T -> abl_slotAt (bl_spare T sx_Nil) D sx_Z"
			'(!! get j (bi1d (imeqd (Lsyl abj_posCg (bi2i mSetEq)) (La1i Lbiid)))))
		(theorem F abj_memberAll ((D T class)) #"sx_isNat D -> sx_isList sxt_Nat T -> abj_member D T"
			(let* ((nH (λ (p) `(Lsyl sx_isNat_elE (Lsyl sx_elOf ,p)))) (g (up 1)) (nD (up 5)) (h (nH (at 5 1))) (t (at 5 2)))
				(by-list 'abj_memberCg
					'(!! iald j (exp (Lsyl xNone (iand (La1i sxd_natsNil) anr))))
					`(!! iald j (exp (mpbird (Lsyl abj_slotOf (sylc abl_spareCons ,(full (nH (at 4 1)) (at 4 2)) ,nil-set))
						(mpbird (Lsyl abl_slotCons (iand (iand ,(slot (nH (at 4 1))) ,(slots (at 4 2))) (iand (Lsyl sx_indSet ,(up 4)) (La1i (ax_mp sx_isNat_Z sx_indSet)))))
							(Lmpd (Lsyl (!! abj_natsInv i) (iand (iand (iand ,(nH (at 4 1)) ,(at 4 2)) (La1i (iani xSetS sxd_natvSet))) anr)) (eord
								(exp (orld (Lsyl abj_slotEq ,(mp* 'natvInj h nD (sym '(Lsyl anr anr))))))
								(!! opsElim i (exp (orrd (Lmpd (Lsyl anr anr) (Lsyl abj_memberAt ,(ih 'abj_memberCg 5)))))))))))))))
		(theorem F pub abj_freesCons ((H T class)) (s "abj_frees " whole " -> ((sx_isNat H /\\ abl_home H) /\\ abj_out (natv H) T) /\\ abj_frees T")
			(let* ((parts '(Lsyl abl_listCons anl)) (h `(Lsyl sx_isNat_elE ,(fst parts))) (t (snd parts)) (arg '(La1i sx_arg1Node))
					(queue `(mpbid (Lsyl abl_queueCons (iand ,(slot h) ,(slots t))) (mpbid (Lsyl abj_queueOf (sylc abl_spareCons anl ,nil-set)) anr))))
				`(iand (iand (iand ,h (mpbid (Lsyl abl_homeCg ,arg) ,(pth queue 'anl 'anl)))
						(Lsyl (bi2i (!! abj_outIs j)) (!! ialda j (mtd (Lsyl abl_outAt (iand (mpbid (Lsyl abl_outCg (La1i sx_arg1Node)) (Lsyl ,(pth queue 'anl 'anr) anl)) (La1i (ax_mp sx_isNat_Z sx_indSet))))
							(exp (Lmpd anr (Lsyl abj_memberAt (sylc abj_memberAll (Lsyl ,h ,(up 2)) (Lsyl ,t ,(up 2))))))))))
					(iand ,t ,(snd queue)))))
		(theorem F pub abj_freesOrder () #"abj_frees bl_order" '(iani bl_orderTy abl_orderQueue))

		# -- The argument x with the register of the value d at the same position

		(define (at-both j x d p) (s "((pNat " j " /\\ sx_isNat " x ") /\\ (pr " j " (natv " x ") e. sxd_nats X /\\ pr " j " " d " e. sxd_nats D) -> pr " x " " d " e. " p ")"))
		(def F abj_zip ((X D P class) (dummy j x d set)) wff (s "A. j A. x A. d " (at-both "j" "x" "d" "P")))
		(theorem F abj_zipIs ((X D P class) (bound j x d set)) (s "abj_zip X D P <-> A. j A. x A. d " (at-both "j" "x" "d" "P")) 'biid)
		(theorem F abj_zipCg ((X D P I A B J M N class)) (s "(I = J /\\ A = M) /\\ B = N -> (" (at-both "I" "A" "B" "P") " <-> " (at-both "J" "M" "N" "P") ")") '(:steps (by congr)))
		(theorem F pub abj_zipAt ((X D P I A B class)) #"(abj_zip X D P /\ xSet B) /\ ((pNat I /\ sx_isNat A) /\ (pr I (natv A) e. sxd_nats X /\ pr I B e. sxd_nats D)) -> pr A B e. P"
			`(Lmpd anr (!! opsUse j (Lsyl abl_natSet ,(pth 'anr 'anl 'anl)) (!! opsUse x (Lsyl sx_indSet ,(pth 'anl 'anr 'anl 'anr)) (!! opsUse d ,(pth (up 2) 'anl 'anr)
				(mpbid (Lsyl abj_zipCg (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(Lsyl (!! eal d) (Lsyl (!! eal x) (Lsyl (!! eal j) (Lsyl (bi1i (!! abj_zipIs j x d)) ,(pth (up 3) 'anl 'anl)))))))))))
		(theorem F abj_zipI ((G wff) (X D P class) (bound j x d set) (h #"G /\ ((pNat j /\ sx_isNat x) /\ (pr j (natv x) e. sxd_nats X /\ pr j d e. sxd_nats D)) -> pr x d e. P")) #"G -> abj_zip X D P"
			'(Lsyl (bi2i (!! abj_zipIs j x d)) (!! iald j (!! iald x (!! ialda d h)))))
		(theorem F pub abj_zipNil ((D P class)) #"abj_zip sx_Nil D P" '(ax_mp tru (!! abj_zipI j x d (Lsyl xNone (iand (La1i sxd_natsNil) (Lsyl anl (Lsyl anr anr)))))))
		(theorem F pub abj_zipNone ((X P class)) #"abj_zip X sx_Nil P" '(ax_mp tru (!! abj_zipI j x d (Lsyl xNone (iand (La1i sxd_natsNil) (Lsyl anr (Lsyl anr anr)))))))
		(theorem F pub abj_zipTo ((G wff) (X D P Q class) (bound j x d set)
				(h #"G /\ (((pNat j /\ sx_isNat x) /\ (pr j (natv x) e. sxd_nats X /\ pr j d e. sxd_nats D)) /\ pr x d e. P) -> pr x d e. Q"))
			#"G -> abj_zip X D P -> abj_zip X D Q"
			'(exp (!! abj_zipI j x d (Lsyl h (iand (Lsyl anl anl) (iand anr (Lsyl abj_zipAt (iand (iand (Lsyl anr anl) (La1i xSetS)) anr))))))))
		(define both #"((sx_isNat A /\ sx_isList sxt_Nat X) /\ (sx_isNat H /\ sx_isList sxt_Nat D))")
		(define zipped "abj_zip (sx_Cons A X) (sx_Cons H D) P")
		(theorem F pub abj_zipHead ((A X H D P class)) (s both " /\\ " zipped " -> pr A (natv H) e. P")
			`(Lsyl abj_zipAt (iand (iand anr (La1i sxd_natvSet)) (iand (iand (La1i pZeroNat) ,(pth 'anl 'anl 'anl)) (iand (Lsyl abj_natsHead ,(pth 'anl 'anl)) (Lsyl abj_natsHead ,(pth 'anl 'anr)))))))
		(theorem F pub abj_zipTail ((A X H D P class)) (s both " /\\ " zipped " -> abj_zip X D P")
			`(!! abj_zipI j x d (Lsyl abj_zipAt (iand (iand (Lsyl anr anl) (La1i xSetS)) (iand (iand (Lsyl pSuccNat ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)) (iand
				(Lsyl abj_natsNext (iand (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anr 'anl 'anl) (La1i sxd_natvSet))) ,(pth 'anr 'anr 'anl)))
				(Lsyl abj_natsNext (iand (iand ,(pth 'anl 'anl 'anr) (iand ,(pth 'anr 'anl 'anl) (La1i xSetS))) ,(pth 'anr 'anr 'anr)))))))))
		(theorem F pub abj_zipCons ((A X H D P class)) (s both " /\\ (pr A (natv H) e. P /\\ abj_zip X D P) -> " zipped)
			(let* ((g (up 1)) (nx (pth g 'anr 'anl 'anr)) (td (pth g 'anl 'anl 'anr)) (in-d `(mpbid (Lsyl abj_posCg (Lsyl anl anr)) ,(pth g 'anr 'anr 'anr)))
					(nI `(Lsyl (!! abp_msNat i n i2) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) ,(pth g 'anr 'anl 'anl)))))
				`(!! abj_zipI j x d (Lmpd (Lsyl (!! abj_natsInv i) (iand (iand ,(pth 'anl 'anl 'anl) (La1i (iani xSetS sxd_natvSet))) ,(pth 'anr 'anr 'anl))) (eord
					(exp (mpbird (Lsyl abj_edge (iand ,(mp* 'natvInj nx (pth g 'anl 'anl 'anl 'anl) '(Lsyl anr anr)) (Lsyl (!! abj_natsAt0 i) (iand (iand ,td (La1i xSetS)) ,in-d))))
						,(pth g 'anl 'anr 'anl)))
					(!! opsElim i (exp (Lsyl abj_zipAt (iand (iand ,(pth g 'anl 'anr 'anr) (La1i xSetS)) (iand (iand ,nI ,nx)
						(iand (Lsyl anr anr) (Lsyl (!! abj_natsAtS n) (iand (iand ,td (iand ,nI (La1i xSetS))) ,in-d)))))))))))))

		# -- The register of the value d has the word of the argument x

		(def F abj_puts ((L Q R K S class) (dummy x d u set)) class #"relationClass x d (A. u (abl_has L Q R K x u -> x_reg S d = u))")
		(theorem F abj_putsCg ((L Q R K S X Y D C class) (bound u set))
			#"X = Y /\ D = C -> (A. u (abl_has L Q R K X u -> x_reg S D = u) <-> A. u (abl_has L Q R K Y u -> x_reg S C = u))" '(:steps (by congr)))
		(theorem F pub abj_putsIs ((L Q R K S class) (x d set) (bound u set)) #"pr x d e. abj_puts L Q R K S <-> A. u (abl_has L Q R K x u -> x_reg S d = u)"
			'(bitr3 xEdge (!! relationAt a b (exp (Lsyl (!! abj_putsCg u) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))

		# -- What is known behind `bl_args`, of the registers S and the memory H

		(def F abj_landed ((L Q R K X S H class) (dummy n set)) wff
			(s #"((pNat (x_reg R x_rax) -> pNat (x_reg S x_rax)) /\ A. n ((pNat n /\ ~ n = mz) /\ abj_out n bl_order -> x_reg S n = x_reg R n)) /\ "
				#"(abj_zip X bl_order (abj_puts L Q R K S) /\ abj_all (bl_past X bl_order) (natv (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (abj_saves L Q R K H))"))
))
