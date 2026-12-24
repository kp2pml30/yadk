# What a collection leaves is the state between collections again, with the halves changed
(define-library (backend collector proof settled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof collecting) F) backend/collector/proof/collecting:)
		(prefix (only (backend collector proof heaped) F) backend/collector/proof/heaped:)
		(prefix (only (backend collector proof divided) F) backend/collector/proof/divided:)
		(prefix (only (backend collector proof emptied) F) backend/collector/proof/emptied:)
		(prefix (only (backend collector proof swapped) F) backend/collector/proof/swapped:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/settled"))
		(import-unit F backend/collector/proof/collecting:F)
		(import-unit F backend/collector/proof/heaped:F)
		(import-unit F backend/collector/proof/divided:F)
		(import-unit F backend/collector/proof/emptied:F)
		(import-unit F backend/collector/proof/swapped:F)
		(define str string-append)
		(define free-body (str
			#"((obl_store n m i L a g D /\ (obl_split m M e /\ cgm_extra e L C S a i g D)) /\ (cgf_heap f I i /\ cgc_addrs i a)) /\ "
			#"(cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) n w /\ cgc_sent w L f X Z R)"))
		(def F cgd_free ((M U L C S A I O P T X R Z n g D class) (dummy f i a m e w set)) wff (str "E. f E. i E. a E. m E. e E. w (" free-body ")"))
		(theorem F cgd_freeI ((M U L C S A I O P T X R Z g D class) (n set) (bound f i a m e w set))
			(str "E. f E. i E. a E. m E. e E. w (" free-body ") -> cgd_free M U L C S A I O P T X R Z n g D") 'Lid)

		# --The empty object stays empty
		(theorem F cgd_nullC ((A class) (p o set)) #"p = mz /\ o = mz -> (pr p o e. A <-> pr mz mz e. A)" (proof (by congr)))
		(theorem F cgd_voidKept ((A H I class)) #"cgd_void H /\ cgf_heap A H I -> cgd_void I"
			(let ((heap '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))
				(named (all '(o k r b t d) `(exp (exp (!! opsUse p (La1i ,V) (Lmpd
					,(mps (inst '(t)) `(Lsyl anr ,(mps '(!! cgf_heapHas p o k r b s d t) heap `(mpbird (Lsyl cgd_nullC (iand (mEqTrd anr anlr) anlr)) (Lsyl cgf_namesNull (Lsyl cgf_heapNames ,heap))))) '(Lsyl anr anll))
					,(elim '(s) (mps '(!! cgd_voidAt p k r b s d) '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) 'anrr '(Lsyl (mEqTrd anr anlr) anl)))))))))))

		# --What `cg_end` starts with
		(define behind "(pAdd (pMul u8 R) u8)")
		(define stored #"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U)")
		(define after #"(pNat D /\ (~ paLT D g /\ ~ paLT (pAdd T S) (pAdd D u8)))")
		(define ready #"((cgm_ready W L C S A I B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I)")
		(define body (str
			"((cgm_both M W2 O P T (pAdd T S) X " behind #" u w /\ ((cgf_heap f I i /\ cgc_addrs i a) /\ cgc_rest w L C a i T g)) /\ "
				#"(((cgm_words T g /\ E. m (mem_raw_readable w T m /\ pAdd T m = g)) /\ cgc_sent w L f X Z R) /\ "
					#"((E. k (obl_space w g k /\ pAdd g k = pAdd T S) /\ E. l (obl_space w O l /\ pAdd O l = P)) /\ "
						#"(mem_raw_readable w B u10000 /\ E. n (pAdd O n = P /\ ~ paLT (pAdd T n) g)))))"))
		(theorem F cgd_collectedE ((M W2 L C S A I B O P T X R Z g class) (u set) (bound w f i a k l m n set))
			(str "cgm_collected M W2 L C S A I B O P T X R Z u g -> E. w E. f E. i E. a " body) 'Lid)
		(define kit (str
			#"((cgd_placed B S O T g D /\ ((pNat R /\ cgc_fills Z R) /\ (obl_within X " behind #" B u10000 /\ ~ paLT X (pAdd B u8)))) /\ "
			"(((cgm_kept W2 w O P T (pAdd T S) X " behind #" /\ mem_raw_storeRel W2 B u8 T U) /\ pNat P) /\ cgm_halves C S B T g D O)) /\ "
			#"((((cgd_void i /\ cgc_rest w L C a i T g) /\ (cgu_held T g w /\ cgc_sent w L f X Z R)) /\ (cgf_heap f I i /\ cgc_addrs i a)) /\ "
			#"((mem_raw_readable w B u10000 /\ E. k (obl_space w g k /\ pAdd g k = pAdd T S)) /\ obl_space w O S))"))
		(theorem F cgd_bothE ((M W O P T E D N class) (u w set)) #"cgm_both M W O P T E D N u w -> obl_split u M w /\ cgm_kept W w O P T E D N" 'Lid)
		(theorem F cgd_heldI ((T G U class) (bound m set)) #"E. m (mem_raw_readable U T m /\ pAdd T m = G) -> cgu_held T G U" 'Lid)
		(theorem F cgd_rootsPast_ ((X B class)) #"(pNat X /\ pNat B) /\ X = pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))) -> ~ paLT X (pAdd B u8)" (proof (by lia :cert ((0 -1)))))
		(theorem F cgd_kitOf ((M W W2 U L C S A I B O P Q T X R Z g D class) (u w f i a set) (bound k l m n set))
			(str "(" ready #" /\ " stored #") /\ (" body #" /\ " after ") -> " kit)
			(let* ((r (λ path (apply pth (cons `(Lsyl (!! cgu_readyE n) ,(pth 'anl 'anl 'anl 'anl)) path)))) (b (λ path (apply pth (append '(anr anl) path))))
					(turned `(iand (iand ,(r 'anl 'anl 'anl) ,(b 'anr 'anl 'anl 'anl)) anrr)) (kept `(Lsyl anr (Lsyl cgd_bothE ,(b 'anl 'anl)))) (within (r 'anr 'anr 'anr 'anl)))
				`(iand
					(iand (iand (Lsyl cgd_place ,turned) (iand ,(r 'anr 'anr 'anl) (iand ,within
							(Lsyl cgd_rootsPast_ (iand (iand ,(pth within 'anl 'anl) (Lsyl anl (Lsyl anl (Lsyl cge_halvesNats ,(r 'anl 'anl 'anl))))) ,(r 'anr 'anl 'anl))))))
						(iand (iand (iand ,kept ,(pth 'anl 'anr 'anr)) (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl cgd_halfPast ,(r 'anl 'anl 'anl)))))) (Lsyl cgd_swap ,turned)))
					(iand (iand (iand (iand (Lsyl cgd_voidKept (iand ,(pth 'anl 'anl 'anr) ,(b 'anl 'anr 'anl 'anl))) ,(b 'anl 'anr 'anr))
							(iand (Lsyl (!! cgd_heldI m) ,(b 'anr 'anl 'anl 'anr)) ,(b 'anr 'anl 'anr))) ,(b 'anl 'anr 'anl))
						(iand (iand ,(b 'anr 'anr 'anr 'anl) ,(b 'anr 'anr 'anl 'anl))
							(Lsyl (!! cgd_emptied k) (iand
								(iand (iand ,(r 'anl 'anl 'anl) (iand ,(r 'anl 'anr 'anl) ,(pth 'anl 'anl 'anl 'anr))) (iand ,(pth 'anl 'anr 'anl) ,(r 'anl 'anl 'anr 'anl 'anl)))
								(iand (iand ,kept ,within) (Lsyl (!! cgd_rename l k) ,(b 'anr 'anr 'anl 'anr))))))))))

		# --Between collections again
		(theorem F cgd_freeOf ((M U W2 L C S A I B O P T X R Z g D class) (w z n set) (bound y f i a k m e set))
			(str "(" kit #") /\ ((mem_raw_storeRel w B u8 T z /\ mem_raw_storeRel z D u8 B y) /\ obl_split n M y) -> cgd_free M U L C S A I O P T X R Z n g D")
			(let* ((c (λ path (apply pth (cons 'anl path)))) (still `(iand ,(c 'anl 'anl 'anl) anrl)) (win (c 'anl 'anl 'anr)))
				`(Lsyl (!! cgd_freeI f i a m e y) (Lsyl (!! iex f) (Lsyl (!! iex i) (Lsyl (!! iex a) (Lmpd
					(Lsyl (!! cgd_divided k m e ,V ,V) (iand
						(iand (iand (iand ,(mps 'cgd_stillRest still (c 'anr 'anl 'anl 'anl 'anr)) ,(mps 'cgd_stillHeld still (c 'anr 'anl 'anl 'anr 'anl))) (iand ,(c 'anr 'anl 'anl 'anl 'anl) anrr))
							(iand ,(c 'anl 'anr 'anr) ,(mps '(!! cgd_stillPage k) still (c 'anr 'anr))))
						,(mps '(!! cgd_stillFree k) still (c 'anr 'anr 'anl 'anr))))
					(!! eximd m (!! eximd e (exp (Lsyl (!! iex y) (iand
						(iand anr (Lsyl ,(c 'anr 'anl 'anr) anl))
						(Lsyl (iand
							(Lsyl cgy_bothI (iand anrr (Lsyl cgd_stillKept (iand ,still (iand ,(c 'anl 'anr 'anl 'anl) (iand ,(c 'anl 'anr 'anl 'anr) ,(pth win 'anr 'anl 'anl)))))))
							,(mps 'cgd_stillSent `(iand ,still ,win) (c 'anr 'anl 'anl 'anr 'anr))) anl)))))))))))))

		# --The 2 stores can be done
		(theorem F cgd_pageHead_ ((B class)) #"pNat B -> ~ paLT B B /\ ~ paLT (pAdd B u10000) (pAdd B u8)" (proof (by lia)))
		(theorem F cgd_pageHead ((B M class)) #"pNat B /\ mem_raw_readable M B u10000 -> mem_raw_readable M B u8"
			(mps 'cgm_readIn `(iand anr (iand anl (La1i ,(bkM-nat 65536)))) `(iand (iand anl (La1i ,(bkM-nat 8))) (Lsyl cgd_pageHead_ anl))))
		(theorem F cgd_out ((M U W2 L C S A I B O P T X R Z g D class) (u w set) (bound f i a k v n z y j l m e set))
			(str "(" kit #") /\ obl_split u M w -> E. v E. n ((mem_raw_storeRel u B u8 T v /\ mem_raw_storeRel v D u8 B n) /\ cgd_free M U L C S A I O P T X R Z n g D)")
			(let* ((placed (pth 'anl 'anl 'anl 'anl)) (order (λ path (apply pth (cons `(Lsyl cgd_placedE ,placed) path)))) (nat-b (order 'anl 'anl 'anl 'anl)) (nat-d (order 'anl 'anr 'anr))
					(size `(orrd ,same)) (bits (λ (side) `(Lsyl cgw_bits (Lsyl ,side (Lsyl cgd_newBits ,placed))))) (room (pth 'anl 'anr 'anr 'anl))
					(end-free (mps '(!! cgw_read k l j) `(Lsyl anr ,room) `(iand (iand ,nat-d ,(order 'anr 'anl 'anl 'anr 'anr)) ,(order 'anr 'anl 'anr 'anl)))))
				`(Lmpd ,(mps '(!! obl_stored v z) 'anr `(iand ,nat-b (Lsyl cgd_pageHead (iand ,nat-b (Lsyl anl ,room)))) `(iand ,size ,(bits 'anl)))
					(!! eximd v (Lcom12 (!! eex z (Lcom12 (exp (Lmpd
						,(mps '(!! obl_stored n y) 'anrr `(iand (Lsyl ,nat-d anl) ,(mps 'abp_readKeep `(Lsyl ,nat-b anl) '(Lsyl anr anrl) `(Lsyl ,end-free anl))) `(iand ,size (Lsyl ,(bits 'anr) anl)))
						(!! eximd n (Lcom12 (!! eex y (Lcom12 (exp (iand
							(iand (Lsyl anl (Lsyl anl anlr)) (Lsyl anl anrl))
							(Lsyl (!! cgd_freeOf y f i a k m e) (iand (Lsyl anl anll) (iand (iand (Lsyl anr (Lsyl anl anlr)) (Lsyl anr anrl)) anrr))))))))))))))))))

		(theorem F pub cgd_settled ((M W W2 U L C S A I B O P Q T X R Z g D class) (u set) (bound k v n set))
			(str "(" ready #" /\ " stored #") /\ (cgm_collected M W2 L C S A I B O P T X R Z u g /\ " after ") -> "
				#"E. v E. n ((mem_raw_storeRel u B u8 T v /\ mem_raw_storeRel v D u8 B n) /\ cgd_free M U L C S A I O P T X R Z n g D)")
			(named `(Lmpd (Lsyl (!! cgd_collectedE w f i a k l m j) anrl) ,(elim '(w f i a)
				'(Lsyl (!! cgd_out f i a k v n z y p q r e) (iand (Lsyl (!! cgd_kitOf k l m j) (iand anll (iand anr (Lsyl anrr anl)))) (Lsyl anl (Lsyl cgd_bothE (Lsyl anl anrl)))))))))
	))
