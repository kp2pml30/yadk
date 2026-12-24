# The relation between collections after an op of the ghost
(define-library (backend collector proof stays)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof pure) apart elim-in)
		(prefix (only (backend object proof memops) F) backend/object/proof/memops:)
		(prefix (only (backend collector proof scan) F) backend/collector/proof/scan:)
		(prefix (only (backend collector proof cells) F) backend/collector/proof/cells:)
		(prefix (only (backend collector proof opsim) F) backend/collector/proof/opsim:)
		(prefix (only (backend collector proof state) F) backend/collector/proof/state:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/stays"))
		(import-unit F backend/collector/proof/state:F)
		(import-unit F backend/collector/proof/opsim:F)
		(import-unit F backend/object/proof/memops:F)
		(import-unit F backend/collector/proof/scan:F)
		(import-unit F backend/collector/proof/cells:F)
		(define str string-append)

		# -- J has the names of I, with objects of the same counts, and is sound too
		(def F local cgj_alike ((I J class) (dummy o e v r b s d set)) wff (str
			#"(A. o (E. e pr o e e. I <-> E. e pr o e e. J) /\ A. v A. r A. b (E. s E. d cgc_obj J v r b s d <-> E. s E. d cgc_obj I v r b s d)) /\ cgc_sound J"))
		(define F (congr-lemmas F '((cgj_alike 2 #t))))
		(theorem F cgj_alikeI ((G wff) (I J class) (bound o e v r b s d set)
				(dom #"G -> (E. e pr o e e. I <-> E. e pr o e e. J)") (obj #"G -> (E. s E. d cgc_obj J v r b s d <-> E. s E. d cgc_obj I v r b s d)") (sound #"G -> cgc_sound J"))
			#"G -> cgj_alike I J" `(iand (iand ,(all '(o) 'dom) ,(all '(v r b) 'obj)) sound))
		(theorem F cgj_dom ((I J class) (bound o e set)) #"cgj_alike I J -> (E. e pr o e e. I <-> E. e pr o e e. J)"
			(named `(Lsyl ,(inst '(o)) (Lsyl anl anl))))
		(theorem F cgj_domNull ((I J class) (bound e set)) #"cgj_alike I J -> (E. e pr mz e e. I <-> E. e pr mz e e. J)"
			(of-names `((o ,(num 0))) '(imp (cgj_alike I J) (iff (ex e (wcel (pr o e) I)) (ex e (wcel (pr o e) J)))) '(!! cgj_dom o e)))
		(theorem F cgj_obj ((I J class) (bound v r b s d set)) #"cgj_alike I J -> (E. s E. d cgc_obj J v r b s d <-> E. s E. d cgc_obj I v r b s d)"
			(named `(Lsyl ,(inst '(v r b)) (Lsyl anr anl))))
		(theorem F cgj_objIn ((I J class) (s1 d1 set) (bound v r b s d set)) #"cgj_alike I J -> cgc_obj J v r b s1 d1 -> E. s E. d cgc_obj I v r b s d"
			`(exp (Lmpd (Lsyl ,(put-names '() `((s ,V) (d ,V)) (λ (lf eq) (lf '(cgc_obj J v r b s d) 'Lid))) anr) (bi1d (Lsyl (!! cgj_obj v r b s d) anl)))))
		(theorem F cgj_objOut ((I J class) (s1 d1 set) (bound v r b s d set)) #"cgj_alike I J -> cgc_obj I v r b s1 d1 -> E. s E. d cgc_obj J v r b s d"
			`(exp (Lmpd (Lsyl ,(put-names '() `((s ,V) (d ,V)) (λ (lf eq) (lf '(cgc_obj I v r b s d) 'Lid))) anr) (bi2d (Lsyl (!! cgj_obj v r b s d) anl)))))
		(theorem F cgj_alikeSame ((I J class)) #"cgc_sound I /\ J = I -> cgj_alike I J"
			`(mpbird ,(congr 'congr_cgj_alike same 'anr) (Lsyl (!! cgj_alikeI o e v r b s d (La1i Lbiid) (La1i Lbiid) Lid) anl)))

		# -- An object that gets other contents

		(theorem F cgj_setDom ((I U class) (a o set) (bound e set) (hU #"xSet U")) #"E. e pr o e e. I -> (E. e pr a e e. I <-> E. e pr a e e. yb_set I o U)"
			'(ibid (La1i (!! cgf_domSet e hU)) (!! cgf_domOf e)))
		(theorem F cgj_setOne ((I U class) (o set) (bound a x y set))
			#"A. a A. x A. y (pr a x e. I -> pr a y e. I -> x = y) -> pr a x e. yb_set I o U -> pr a y e. yb_set I o U -> x = y"
			(let ((case (λ (d) (at d 3))))
				`(exp (exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anlr) (eord
					(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) ,(at 3 2)) (eord
						(exp (mEqTrd ,(snd (case 4)) ,(sym '(Lsyl anr anr)))) (exp (sylc absurd ,(fst 'anr) ,(fst (case 4)))))))
					(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) ,(at 3 2)) (eord
						(exp (sylc absurd ,(fst (case 4)) ,(fst 'anr)))
						(exp ,(mps (inst '(a x y)) (up 4) (snd (case 4)) (snd 'anr))))))))))))
		(theorem F cgj_place ((S R class) (bound i x set)) #"cgc_fills S R -> (E. x pr i x e. S <-> word_below R i)" (named `(Lsyl ,(inst '(i)) anr)))
		(theorem F cgj_setFills ((S R X class) (bound p i x y set) (hX #"xSet X")) #"cgc_fills S R /\ word_below R p -> cgc_fills (yb_set S p X) R"
			(named `(iand
				,(all '(i x y) '(Lsyl (!! cgj_setOne i x y) (Lsyl anl anl)))
				,(all '(i) `(bitrd (bicomd (Lsyl (!! cgj_setDom x hX) (mpbird (Lsyl (!! cgj_place p x) anl) anr))) (Lsyl (!! cgj_place i x) anl))))))
		(define old #"pr o (yo_object k r b s d) e. I")
		(define new "yb_set I o (yo_object k r b T D)")
		(define hu (pS V V V 'hT 'hD))
		(define sets '((hT #"xSet T") (hD #"xSet D")))
		(theorem F cgj_objI ((I S D class) (v k r b set)) #"~ v = mz /\ pr v (yo_object k r b S D) e. I -> cgc_obj I v r b S D"
			(named `(iand anl (!! xPut c ,V (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) anlr)))))
		# from pr k1 (pr r1 (pr b1 _)) = pr k (pr r (pr b _)), the 2 of the counts
		(define (counts p c1 c2)
			(let* ((k `(xInjD ,V ,(pS V V V V) ,V ,(pS V V c1 c2) ,p)) (r `(xInjD ,V ,(pS V V V) ,V ,(pS V c1 c2) ,(snd k))) (b `(xInjD ,V ,(pS V V) ,V ,(pS c1 c2) ,(snd r))))
				(cons (fst r) (fst b))))
		(theorem F cgj_setObjIn ((I T D class) (o k r b s d v r1 b1 s1 d1 set) (bound s2 d2 set) (hT #"xSet T") (hD #"xSet D"))
			(str old #" -> cgc_obj (" new #") v r1 b1 s1 d1 -> E. s2 E. d2 cgc_obj I v r1 b1 s2 d2")
			(let ((not-null (λ (d) `(Lsyl (Lsyl anl (!! cgi_objHas k1)) ,(at d 1)))) (is (counts '(Lsyl anr anr) 'hT 'hD)))
				`(exp (Lmpd (Lsyl anr (Lsyl (!! cgi_objHas k1) anr)) ,(elim '(k1) `(Lmpd (Lsyl (bi1i (obl_setAt ,V ,(pS V V V V V))) anr) (eord
					(exp ,(put-names '() `((s2 ,V) (d2 ,V)) (λ (lf eq) (lf '(cgc_obj I v r1 b1 s2 d2)
						`(Lsyl cgj_objI (iand ,(not-null 3) (sylc xElL (sylc xPairEq ,(sym '(Lsyl anl anr))
							,(congr 'congr_yo_object same (sym (car is)) (sym (cdr is)) same same)) ,(up 3))))))))
					(exp ,(put-names '() `((s2 ,V) (d2 ,V)) (λ (lf eq) (lf '(cgc_obj I v r1 b1 s2 d2) `(Lsyl cgs_objI (iand ,(not-null 3) ,(snd 'anr))))))))))))))
		(theorem F cgj_setObjOut ((I T D class) (o k r b s d v r1 b1 s1 d1 set) (bound s2 d2 set) (hT #"xSet T") (hD #"xSet D"))
			(str "cgc_sound I /\\ " old #" -> cgc_obj I v r1 b1 s1 d1 -> E. s2 E. d2 cgc_obj (" new ") v r1 b1 s2 d2")
			(let* ((not-null (λ (d) `(Lsyl (Lsyl anl (!! cgi_objHas k1)) ,(at d 1)))) (obj (pS V V V V V))
					(is (counts (mps `(cgi_soundFunOf ,obj ,obj) (pth (up 3) 'anl) `(sylc xElL (Lsyl xEq1 anr) anlr) (pth (up 3) 'anr)) V V)))
				`(exp (Lmpd (Lsyl anr (Lsyl (!! cgi_objHas k1) anr)) ,(elim '(k1) `(casesd
					(exp ,(put-names '() '((s2 hT) (d2 hD)) (λ (lf eq) (lf `(cgc_obj (yb_set I o (yo_object k r b T D)) v r1 b1 s2 d2)
						`(Lsyl cgj_objI (iand ,(not-null 3) (mpbird (La1i (obl_setAt ,V ,hu)) (orld (iand anr
							,(congr 'congr_yo_object same (car is) (cdr is) same same))))))))))
					(exp ,(put-names '() `((s2 ,V) (d2 ,V)) (λ (lf eq) (lf `(cgc_obj (yb_set I o (yo_object k r b T D)) v r1 b1 s2 d2)
						`(Lsyl cgj_objI (iand ,(not-null 3) (mpbird (La1i (obl_setAt ,V ,obj)) (orrd (iand anr anlr)))))))))))))))
		(theorem F cgj_soundHas ((I class) (o k r b s d set)) (str "cgc_sound I -> " old #" -> cgc_fills s r /\ (o = mz <-> (r = mz /\ b = mz))")
			(of-names `((w ,V)) '(imp (cgc_sound I) (imp (wcel (pr w (yo_object k r b s d)) I) (and (cgc_fills s r) (iff (= w (mz)) (and (= r (mz)) (= b (mz)))))))
				'(!! cgc_soundAt w)))
		(theorem F cgj_setShape((I T D class) (o k r b s d set) (bound a x k1 r1 b1 s1 d1 set) (hT #"xSet T") (hD #"xSet D"))
			(str "(cgc_sound I /\\ " old #") /\ cgc_fills T r -> pr a x e. " new
				#" -> E. k1 E. r1 E. b1 E. s1 E. d1 (x = yo_object k1 r1 b1 s1 d1 /\ (cgc_fills s1 r1 /\ (a = mz <-> (r1 = mz /\ b1 = mz))))")
			`(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp ,(put-names '() `((k1 ,V) (r1 ,V) (b1 ,V) (s1 hT) (d1 hD)) (λ (lf eq)
					(lf '(and (= x (yo_object k1 r1 b1 s1 d1)) (and (cgc_fills s1 r1) (iff (= a (mz)) (and (= r1 (mz)) (= b1 (mz))))))
						`(iand ,(snd 'anr) (iand ,(pth (up 2) 'anr) (bitrd (Lsyl Teqeq1 ,(fst 'anr))
							,(snd (mps 'cgj_soundHas (pth (up 2) 'anl 'anl) (pth (up 2) 'anl 'anr))))))))))
				(exp ,(mps '(!! cgs_soundAt a x k1 r1 b1 s1 d1) (pth (up 2) 'anl 'anl) (snd 'anr)))))))
		(theorem F cgj_named ((I class) (v r b set) (bound s d s2 d2 set)) "E. s2 E. d2 cgc_obj I v r b s2 d2 -> E. s E. d cgc_obj I v r b s d"
			`(!! eex s2 (!! eex d2 ,(put-names '() `((s ,V) (d ,V)) (λ (lf eq) (lf '(cgc_obj I v r b s d) 'Lid))))))
		(theorem F cgj_soundOne((I class) (bound a x y set)) #"cgc_sound I -> A. a A. x A. y (pr a x e. I -> pr a y e. I -> x = y)" (named 'anl))
		(theorem F cgj_setSound ((I T D class) (o k r b s d set) (hT #"xSet T") (hD #"xSet D"))
			(str "(cgc_sound I /\\ " old #") /\ cgc_fills T r -> cgc_sound (" new ")")
			(named `(iand ,(all '(a x y) '(Lsyl (!! cgj_setOne a x y) (Lsyl (!! cgj_soundOne a x y) (Lsyl anl anl))))
				,(all '(a x) '(!! cgj_setShape a x k1 r1 b1 s1 d1 hT hD)))))
		(theorem F cgj_setAlike((I J T D class) (o k r b s d set) (hT #"xSet T") (hD #"xSet D"))
			(str "((cgc_sound I /\\ " old #") /\ cgc_fills T r) /\ J = " new " -> cgj_alike I J")
			`(mpbird ,(congr 'congr_cgj_alike same 'anr) (Lsyl (!! cgj_alikeI a e v r1 b1 s1 d1
				(Lsyl (!! cgj_setDom e ,hu) (Lsyl (!! cgf_hasDom e) (Lsyl anr anl)))
				(ibid
					(syl6 (!! cgj_named s1 d1 s2 d2) (Lcom12 (!! eex s1 (!! eex d1 (Lcom12 (Lsyl (!! cgj_setObjIn s2 d2 hT hD) (Lsyl anr anl)))))))
					(syl6 (!! cgj_named s1 d1 s2 d2) (Lcom12 (!! eex s1 (!! eex d1 (Lcom12 (Lsyl (!! cgj_setObjOut s2 d2 hT hD) anl)))))))
				(cgj_setSound hT hD)) anl)))

		# -- An op of the ghost

		(theorem F cgj_objectOp ((i f g v j set)) #"cgc_sound i /\ obl_fitsEnv g -> yo_objectOp i f g v j -> cgj_alike i j"
			(let* ((sound (λ (d) (pth (up d) 'anl))) (has (λ (d) `(iand ,(sound d) ,(snd (at d 1)))))
					(fills (λ (d) (fst (mps 'cgj_soundHas (sound d) (snd (at d 1)))))))
				`(syl5 (!! cgf_objectE a o k r b s d q p c x n e) ,(elim-in '(a o k r b s d) `(eord
					(exp (Lsyl cgj_alikeSame (iand ,(sound 2) ,(pth 'anr 'anl 'anr))))
					,(apart (elim-in '(q p c x) `(eord
						(exp (Lsyl (cgj_setAlike (abp_setSet ,V ,(pS V V)) ,V) (iand (iand ,(has 4)
							(Lsyl (!! cgj_setFills p i1 x1 y1 ,V) (iand ,(fills 4) (iand
								(Lsyl obl_natFin (Lsyl anl (Lsyl anr,(mps `(obl_fitsAt ,V ,V) (pth (up 4) 'anr) (at 4 3))))) ,(pth 'anr 'anr 'anl 'anl)))))
							,(pth 'anr 'anr 'anr))))
						,(elim '(n e) `(Lsyl (cgj_setAlike ,V ,V) (iand (iand ,(has 4) ,(fills 4)) ,(pth 'anr 'anr 'anr))))))))))))
		(theorem F cgj_op ((X class) (f i n g v j m c set)) #"cgc_sound i /\ obl_fitsEnv g -> yo_op X f i n g v j m c -> cgj_alike i j"
			(let ((stays (λ (d is) `(Lsyl cgj_alikeSame (iand ,(pth (up d) 'anl) ,is)))))
				`(exp (Lmpd (Lsyl (!! cgf_opE n1 x1) anr) (eord (eord
					(exp ,(stays 2 (pth 'anr 'anr 'anl)))
					(exp ,(mps 'cgj_objectOp (up 2) (fst 'anr))))
					(exp ,(stays 2 (snd 'anr))))))))

		# -- What the relation asks of the store

		(theorem F cgj_lowAt ((L I C class) (bound o w set)) #"cgc_low L I C -> pr o w e. I -> o = mz \/ ~ paLT o C" (named `(Lsyl ,(inst '(o w)) (Lsyl anr anr))))
		(theorem F cgj_some ((I class) (o w set) (bound e set)) #"pr o w e. I -> E. e pr o e e. I" (put-names '() `((e ,V)) (λ (lf eq) (lf '(wcel (pr o e) I) 'Lid))))
		(theorem F cgj_low ((L I J C class)) #"cgj_alike I J -> cgc_low L I C -> cgc_low L J C"
			(named `(exp (iand (Lsyl anl anr) (iand (Lsyl anl (Lsyl anr anr)) ,(all '(o w) `(exp (Lmpd
				(mpbird (Lsyl (!! cgj_dom o e) anll) (Lsyl (!! cgj_some e) anr)) ,(elim '(e) (mps '(!! cgj_lowAt o e) (pth (up 2) 'anr) 'anr))))))))))
		(theorem F cgj_addrsAt ((I A class) (bound o w e set)) #"cgc_addrs I A -> (pr o w e. A <-> o = w /\ E. e pr o e e. I)" (named `(Lsyl ,(inst '(o w)) anr)))
		(theorem F cgj_addrsNull ((I A class) (bound e set)) #"cgc_addrs I A -> E. e pr mz e e. I" (named 'anl))
		(theorem F cgj_addrs ((I J A class)) #"cgj_alike I J -> cgc_addrs I A -> cgc_addrs J A"
			(named `(exp (iand (mpbid (Lsyl (!! cgj_domNull e) anl) (Lsyl (!! cgj_addrsNull e) anr))
				,(all '(o w) '(bitrd (Lsyl (!! cgj_addrsAt o w e) anr) (aneqd (La1i Lbiid) (Lsyl (!! cgj_dom o e) anl))))))))
		(define tile1 "cgc_tile v r b q n")
		(define tile2 "cgc_tile w c f u m")
		(define outside #"~ paLT q O /\ ~ paLT P (pAdd q n)")
		(theorem F cgj_apartAt ((I O P class) (bound v r b s d q n w c f t e u m set))
			(str #"cgc_apart I O P -> cgc_obj I v r b s d /\ " tile1 " -> (" outside #") /\ A. w A. c A. f A. t A. e A. u A. m (cgc_obj I w c f t e /\ " tile2 " -> ~ v = w -> obl_clear q n u m)")
			(named (inst '(v r b s d q n))))
		(theorem F cgj_apartOut ((I O P class) (bound v r b s d q n set)) (str #"cgc_apart I O P -> cgc_obj I v r b s d /\ " tile1 " -> " outside)
			'(syl6 anl (!! cgj_apartAt v r b s d q n w c f t e u m)))
		(theorem F cgj_apartTwo ((I O P class) (bound v r b s d q n w c f t e u m set))
			(str #"cgc_apart I O P -> cgc_obj I v r b s d /\ " tile1 #" -> cgc_obj I w c f t e /\ " tile2 " -> ~ v = w -> obl_clear q n u m")
			`(syl6 (Lsyl ,(inst '(w c f t e u m)) anr) (!! cgj_apartAt v r b s d q n w c f t e u m)))
		(theorem F cgj_apart ((I J O P class)) #"cgj_alike I J -> cgc_apart I O P -> cgc_apart J O P"
			(named `(exp ,(all '(v r b s d q n) `(exp (Lmpd ,(mps '(!! cgj_objIn v r b s1 d1) 'anll (fst 'anr)) ,(elim '(s1 d1) `(iand
				,(mps '(!! cgj_apartOut v r b s1 d1 q n) (pth (up 2) 'anr) `(iand anr ,(snd 'anlr)))
				,(all '(w c f t e u m) `(exp (Lmpd ,(mps '(!! cgj_objIn w c f t1 e1) (pth (up 3) 'anl) (fst 'anr)) ,(elim '(t1 e1)
					(mps '(!! cgj_apartTwo v r b s1 d1 q n w c f t1 e1 u m) (pth (up 4) 'anr) `(iand ,(at 4 2) ,(snd (at 4 1))) `(iand anr ,(snd 'anlr)))))))))))))))
		(theorem F cgj_usedI ((I class) (i set) (bound v r b s d q n set)) #"(cgc_obj I v r b s d /\ obl_region v r b q n) /\ seq_win q n i -> cgm_used I i"
			(named (ex '(v r b s d q n) 'Lid)))
		(theorem F cgj_usedE ((I class) (i set) (bound v r b s d q n set)) #"cgm_used I i -> E. v E. r E. b E. s E. d E. q E. n ((cgc_obj I v r b s d /\ obl_region v r b q n) /\ seq_win q n i)" 'Lid)
		(theorem F cgj_used ((I J class) (i set)) #"cgj_alike I J -> cgm_used I i -> cgm_used J i"
			`(exp (Lmpd (Lsyl (!! cgj_usedE v r b s d q n) anr) ,(elim '(v r b s d q n)
				`(Lmpd ,(mps '(!! cgj_objOut v r b s1 d1) 'anll (pth 'anr 'anl 'anl)) ,(elim '(s1 d1)
					`(Lsyl (!! cgj_usedI v r b s1 d1 q n) (iand (iand anr ,(pth 'anlr 'anl 'anr)) ,(snd 'anlr)))))))))
		(theorem F cgj_countsHead ((E I O P class) (bound v r b s d h set)) #"cgm_counts E I O P -> cgc_obj I v r b s d -> E. h (cgc_headAt E v h /\ cgc_head r b h)"
			(named `(Lsyl ,(inst '(v r b s d)) anl)))
		(theorem F cgj_countsOf ((E I O P class) (bound i x set)) #"cgm_counts E I O P -> pNat i /\ (~ paLT i O /\ paLT i P) -> E. x bytes_at E i x \/ cgm_used I i"
			(named `(Lsyl ,(inst '(i)) anr)))
		(theorem F cgj_counts ((E I J O P class)) #"cgj_alike I J -> cgm_counts E I O P -> cgm_counts E J O P"
			(named `(exp (iand
				,(all '(v r b s d) `(exp (Lmpd ,(mps '(!! cgj_objIn v r b s1 d1) 'anll 'anr) ,(elim '(s1 d1) (mps '(!! cgj_countsHead v r b s1 d1 h) (pth (up 2) 'anr) 'anr)))))
				,(all '(i) `(exp (Lmpd ,(mps '(!! cgj_countsOf i x) 'anlr 'anr) (eord (exp (orld anr)) (exp (orrd ,(mps 'cgj_used (pth (up 2) 'anl) 'anr)))))))))))
		(theorem F cgj_sound ((I J class)) #"cgj_alike I J -> cgc_sound J" (named 'anr))
		(define facts#"(cgc_low L I C /\ (cgc_addrs I A /\ cgc_sound I)) /\ obl_under E")
		(theorem F cgj_extraE ((E L C S A I P Q class) (bound b o t set))
			(str #"cgm_extra E L C S A I P Q -> (" facts #") /\ (((P = mz /\ Q = mz) /\ cgc_apart I mz mz) \/ E. b E. o E. t ((cgm_halves C S b o P Q t /\ cgm_page E S b o Q t) /\ (cgm_counts E I o P /\ cgc_apart I o P)))") 'Lid)
		(theorem F cgj_extraI ((E L C S A I P Q class) (bound b o t set))
			(str "(" facts #") /\ (((P = mz /\ Q = mz) /\ cgc_apart I mz mz) \/ E. b E. o E. t ((cgm_halves C S b o P Q t /\ cgm_page E S b o Q t) /\ (cgm_counts E I o P /\ cgc_apart I o P))) -> cgm_extra E L C S A I P Q") 'Lid)
		(theorem F cgj_extra ((E L C S A I J P Q class)) #"cgj_alike I J -> cgm_extra E L C S A I P Q -> cgm_extra E L C S A J P Q"
			(let* ((e '(Lsyl (!! cgj_extraE b o t) anr)) (facts (fst e)))
				`(exp (Lsyl (!! cgj_extraI b o t) (iand
					(iand (iand ,(mps 'cgj_low 'anl (pth facts 'anl 'anl)) (iand ,(mps 'cgj_addrs 'anl (pth facts 'anl 'anr 'anl)) (Lsyl cgj_sound anl))) ,(snd facts))
					(Lmpd ,(snd e) (eord (exp (orld (iand ,(fst 'anr) ,(mps 'cgj_apart 'anll (snd 'anr)))))
						(Lsyl (syl6 orr (!! eximd b (!! eximd o (!! eximd t (exp (iand ,(fst 'anr) (iand ,(mps 'cgj_counts 'anl (pth 'anr 'anr 'anl)) ,(mps 'cgj_apart 'anl (pth 'anr 'anr 'anr))))))))) anl))))))))
		(theorem F pub cgm_extraStep ((E L C S A P Q X class) (f i n g v j m c set))
			#"cgm_extra E L C S A i P Q /\ obl_fitsEnv g -> yo_op X f i n g v j m c -> cgm_extra E L C S A j P Q"
			`(exp ,(mps 'cgj_extra (mps 'cgj_op `(iand ,(pth '(Lsyl (!! cgj_extraE b1 o1 t1) anll) 'anl 'anl 'anr 'anr) anlr) 'anr) 'anll)))
		))
