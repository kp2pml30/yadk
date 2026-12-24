# A store without an object, and the frame that an object becomes
(define-library (frontend lisp lower proof frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(frontend lisp dialect every)
		(prefix (only (frontend lisp dialect takes) F) frontend/lisp/dialect/takes:)
		(prefix (only (frontend lisp lower proof build) F) frontend/lisp/lower/proof/build:)
		(prefix (only (frontend lisp lower proof read) F) frontend/lisp/lower/proof/read:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/frame"))
		(import-unit F frontend/lisp/lower/proof/build:F)
		(import-unit F frontend/lisp/lower/proof/read:F)
		(import-unit F frontend/lisp/dialect/takes:F)
		(define V 'xSetS)
		(define nil (tset '(0 . 0)))

		# -- A store without an object

		(def F lz_less ((H O class) (dummy a v set)) class #"relationClass a v (pr a v e. H /\ ~ a = O)")
		(theorem F lzLessAt ((H O class) (a w set)) #"pr a w e. lz_less H O <-> pr a w e. H /\ ~ a = O"
			(let ((x '(Lsyl (bi2i mSetEq) anl)) (y '(Lsyl (bi2i mSetEq) anr)))
				(named `(ax_mp (!! relationAt q1 q2 (exp (aneqd (Lsyl skrElL ,(cong2 x y)) (noteqd (Lsyl Teqeq1 ,x))))) (ax_mp xEdge bitr3)))))
		(define (in p) `(Lsyl (bi2i lzLessAt) ,p))
		(define (of p) `(Lsyl (bi1i lzLessAt) ,p))
		(theorem F lzLessHere ((H class) (o set) (bound v set)) #"lzHere (lz_less H o) o -> mz = u1"
			(uses '(v) '(!! lzHereE v) `(sylc absurd ,(snd (of 'anr)) ,refl)))
		(theorem F lzLessNew ((H class) (o set) (bound a v v1 set)) #"lz_newIn (lz_less H o) H o"
			`(ax_mp (iani
					(iani (ax_mp (!! ax_gen a (!! ax_gen v ,(fst (of 'Lid)))) (!! lzGrowsI a v)) (mt (!! lzLessHere v1) ,(ne 0 1)))
					(!! ax_gen a (!! ax_gen v (casesd (exp (orld anr)) (exp (orrd ,(in '(iand anl anr))))))))
				(!! lzNewI a v)))
		(theorem F pub lz_lessNew ((H class) (o set)) #"lz_newIn (lz_less H o) H o" (named 'lzLessNew))
		(define (grown p) `(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (exp ,p)))))
		(theorem F lzGrowsOver ((H G class) (o set)) #"lz_newIn H G o -> lz_grows H G" (named '(Lsyl anl anl)))
		(theorem F lzLessGrows ((K H class) (o set) (bound a v v1 set)) #"lz_newIn K H o -> lz_grows K (lz_less H o)"
			(grown (in `(iand (Lmpd anr (Lsyl (!! lzGrowsAt a v) (Lsyl lzGrowsOver anl))) (sylc (!! lzNotNew v1) (Lsyl (!! lzNewNone v1) anl) anr)))))
		(theorem F pub lz_lessGrows ((K H class) (o set)) #"lz_newIn K H o -> lz_grows K (lz_less H o)" (named 'lzLessGrows))
		(theorem F lzLessMore ((H G class) (o set) (bound a v set)) #"lz_grows H G -> lz_grows (lz_less H o) (lz_less G o)"
			(grown (in `(iand (Lmpd ,(fst (of 'anr)) (Lsyl (!! lzGrowsAt a v) anl)) ,(snd (of 'anr))))))
		(theorem F pub lz_lessMore ((H G class) (o set)) #"lz_grows H G -> lz_grows (lz_less H o) (lz_less G o)" (named 'lzLessMore))
		(theorem F lzLessStore ((H class) (o set) (bound a v w set)) #"lz_storeOnce H /\ lz_storeOk H -> lz_storeOnce (lz_less H o) /\ lz_storeOk (lz_less H o)"
			`(iand
				(Lsyl (!! lzStoreOnceI a v w) (!! iald a (!! iald v (!! iald w (exp (Lsyl lzOnceAt (iand (Lsyl anl anl) (iand ,(fst (of (fst 'anr))) ,(fst (of (snd 'anr)))))))))))
				(Lsyl (!! lzStoreOkI a v) (!! iald a (!! iald v (exp (Lsyl lzKeptAt (iand (Lsyl anr anl) ,(fst (of 'anr))))))))))
		(theorem F pub lz_lessStore ((H class) (o set)) #"lz_storeOnce H /\ lz_storeOk H -> lz_storeOnce (lz_less H o) /\ lz_storeOk (lz_less H o)" (named 'lzLessStore))

		# -- The rows of lists and of a frame

		(theorem F lzPartRow ((H I T class) (bound x p v a z d w t q set))
			(flat #"E. x E. p (
				T = lz_mList x p lm_nil \/
				E. v E. a E. z (T = lz_mList x p (lm_pair v a) /\ ((lz_slot H x p z /\ lz_mValue z v e. I) /\ lz_mList x (ms p) a e. I)) \/
				E. d (T = lz_mNames x p d /\ ~ E. q E. w (pr q w e. d /\ ~ paLT q p)) \/
				E. d E. v E. t E. z ((T = lz_mNames x p d /\ A. w (pr p w e. d <-> w = pr t v)) /\ ((lz_slot H x p z /\ lz_mNames x (ms p) d e. I) /\
					(t = ll_value /\ lz_mValue z v e. I \/ (t = ll_env /\ lz_mEnv z v e. I \/ t = ll_cont /\ lz_mCont z v e. I))))) -> lz_partRow H I T") 'Lid)
		(theorem F lzEnvRow ((C H I T class) (bound x g z a n r j b set))
			(flat #"E. x (T = lz_mEnv x lm_nil \/ E. g E. z (
				(lz_slot H x mz z /\ lz_mEnv z g e. I) /\ (
					E. a E. n ((T = lz_mEnv x (lm_pair (ll_args a) g) /\ lz_word H x (lz_isArgs n)) /\ (ll_drop a n lm_nil /\ lz_mList x u1 a e. I)) \/
					E. r ((T = lz_mEnv x (lm_pair (ll_group r) g) /\ lz_word H x lz_isGroup) /\
						A. j A. n A. b (pr j (pr n b) e. r -> lz_member C H x j n b))))) -> lz_envRow C H I T") 'Lid)
		(define (part i names p) `(Lsyl (bi2i lzRowAt) (orrd (orrd (Lsyl (!! lzPartRow x p v a z d w t q) ,(ex '(x p) (dis i 4 (ex names p))))))))
		(define list-set (λ (p a) `(xSetP ,(num 3) (xSetP (xSetP ,V ,p) ,a))))
		(define env-set (λ (g) `(xSetP ,(num 1) (xSetP ,V ,g))))
		# from the 2 members P and Q, with ROW in the context of 5 facts more
		(define (closed set p q row)
			`(Lmpd (La1i ,set) (Lmpd ,q (Lmpd ,p (!! sx_indI2c x1 z1 y (exp (exp (exp (!! iald i (exp (exp ,row)))))))))))
		(define member (λ (e p) `(Lsyl sktMem (iand ,(at 5 e) ,(at 5 p)))))
		(define (list-of p a) (str "sx_ind (lz_repRule Y C H) (lz_mList x " p " " a ")"))
		(theorem F lzListNil ((Y C H class) (bound x p v a z d w t q i y set)) (str "mz = mz -> " (list-of "p" "lm_nil"))
			`(Lmpd (La1i ,(list-set V nil)) (!! sx_indI0c y (exp (!! iald i ,(part 0 '() 'anr))))))
		(define more-text "(lz_slot H x p z /\\ lz_rep Y C H z v) /\\ ")
		(theorem F lzListMore ((Y C H class) (bound x p v a z d w t q i x1 z1 y set)) (str more-text (list-of "(ms p)" "a") " -> " (list-of "p" "(lm_pair v a)"))
			(closed (list-set V (tset '(2 v . a))) (snd 'anl) 'anr
				(part 1 '(v a z) `(iand ,(at 5 3) (iand (iand ,(fst (fst (up 5))) ,(member 1 4)) ,(member 2 5))))))
		(define frame-text "((lz_word H x (lz_isArgs n) /\\ ll_drop a n lm_nil) /\\ (lz_slot H x mz z /\\ lz_env Y C H z g)) /\\ ")
		(theorem F lzFrameRow ((Y C H class) (bound x g z a n r j b i x1 z1 y set)) (str frame-text (list-of "u1" "a") " -> lz_env Y C H x (lm_pair (ll_args a) g)")
			(closed (env-set (tset '(2 (0 . a) . g))) (pth 'anl 'anr 'anr) 'anr
				`(Lsyl (bi2i lzRowAt) (orld (orrd (Lsyl (!! lzEnvRow x g z a n r j b) ,(ex '(x) `(orrd ,(ex '(g z)
					`(iand (iand ,(pth (up 5) 'anl 'anr 'anl) ,(member 1 4)) (orld ,(ex '(a n)
						`(iand (iand ,(at 5 3) ,(pth (up 5) 'anl 'anl 'anl)) (iand ,(pth (up 5) 'anl 'anl 'anr) ,(member 2 5)))))))))))))))

		(def F local lzList ((Y C H X P A class)) wff #"sx_ind (lz_repRule Y C H) (lz_mList X P A)")
		(theorem F lzListEq ((Y C H X P A Z Q B class)) #"X = Z /\ (P = Q /\ A = B) -> (lzList Y C H X P A <-> lzList Y C H Z Q B)" (proof (by congr)))
		(theorem F lzNilAs ((Y C H class) (x p set) (bound x1 p1 v a z d w t q i y set)) #"lzList Y C H x p lm_nil"
			`(ax_mp tru ,(wits `((x1 ,V) (p1 ,V)) `(mpbid (Lsyl lzListEq (iand ,(at 2 1) (iand ,(at 2 2) ,refl))) (La1i (ax_mp mEqId (!! lzListNil x1 p1 v a z d w t q i y)))))))
		(theorem F lzNilAt ((Y C H class) (x p set)) #"lzList Y C H x p lm_nil" (named 'lzNilAs))
		(theorem F lzMoreC ((Y C H X P Z W A class) (x p z v a set)) (flat #"x = X /\ (p = P /\ (z = Z /\ (v = W /\ a = A))) ->
			(((lz_slot H x p z /\ lz_rep Y C H z v) /\ lzList Y C H x (ms p) a -> lzList Y C H x p (lm_pair v a)) <->
				((lz_slot H X P Z /\ lz_rep Y C H Z W) /\ lzList Y C H X (ms P) A -> lzList Y C H X P (lm_pair W A)))") (proof (by congr)))
		(define more #"(lz_slot H x p z /\ lz_rep Y C H z v) /\ lzList Y C H x (ms p) a -> lzList Y C H x p (lm_pair v a)")
		(theorem F lzMoreAs ((Y C H class) (x p z v a set) (bound x2 p2 z2 v2 a2 d w t q i x1 z1 y set)) more
			`(ax_mp tru ,(wits `((x2 ,V) (p2 ,V) (z2 ,V) (v2 ,V) (a2 ,V))
				`(mpbid ,(at-all 5 'lzMoreC 1 2 3 4 5) (La1i (!! lzListMore x2 p2 v2 a2 z2 d w t q i x1 z1 y))))))
		(theorem F lzMoreAt ((Y C H class) (x p z v a set)) more (named 'lzMoreAs))

		# -- The list of the items

		(def F lz_listIn ((Y C H X P A class) (dummy i v t set)) wff #"A. i A. v A. t (ll_drop A i (lm_pair v t) -> lz_repIn Y C H X (pAdd P i) v)")
		(theorem F lzItemOneC ((Y C H X P A I W T class) (i v t set)) (flat #"i = I /\ (v = W /\ t = T) ->
			((ll_drop A i (lm_pair v t) -> lz_repIn Y C H X (pAdd P i) v) <-> (ll_drop A I (lm_pair W T) -> lz_repIn Y C H X (pAdd P I) W))") (proof (by congr)))
		(theorem F lzItemIn ((Y C H X P A I W T class) (bound i v t set) (hI #"xSet I") (hW #"xSet W") (hT #"xSet T"))
			#"lz_listIn Y C H X P A -> ll_drop A I (lm_pair W T) -> lz_repIn Y C H X (pAdd P I) W"
			(wits '((i hI) (v hW) (t hT)) `(mpbid ,(at-all 3 'lzItemOneC 1 2 3) ,(all-of '(i v t) (up 3)))))
		(theorem F lzMoved ((P I class)) #"pNat P /\ pNat I -> pAdd P (ms I) = pAdd (ms P) I" (proof (by lia)))
		(theorem F lzTail ((Y C H class) (x p a w b set) (bound i v t i1 v1 t1 set)) #"(pNat p /\ lz_listIn Y C H x p a) /\ a = lm_pair w b -> lz_listIn Y C H x (ms p) b"
			(let ((nat-i `(Lsyl (ltkNatAt ,V ,V ,(tset '(2 v . t))) anr)))
				`(!! iald i (!! iald v (!! iald t (exp
					(mpbid (Lsyl lzInC (Lsyl lzMoved (iand ,(pth 'anl 'anl 'anl) ,nat-i)))
						(Lmpd (mpbird (Lsyl ldrDropC (iand ,(snd 'anl) (iand ,refl ,refl))) (Lsyl (ll_dropNextAt ,V ,V ,V ,(tset '(2 v . t))) (iand ,nat-i anr)))
							(Lsyl (!! lzItemIn i1 v1 t1 smMsSet ,V ,V) ,(pth 'anl 'anl 'anr))))))))))
		(define items (λ (k p a) (str "pNat " p " /\\ (ll_drop " a " " k " lm_nil /\\ lz_listIn Y C H x " p " " a ") -> lzList Y C H x " p " " a)))
		(define F (every F 'lzItemsIn '(Y C H x) '(p a) items))
		(theorem F lzItemsIn0 ((Y C H class) (x p a set)) (items "mz" "p" "a")
			`(mpbid (Lsyl lzListEq (iand ,refl (iand ,refl (Lsyl (ltkZeroAt ,V ,nil) ,(fst 'anr))))) (La1i lzNilAt)))
		(theorem F lzItemsInS ((Y C H class) (x p a k set) (bound w b z i v t i1 v1 t1 p2 a2 set))
			(str "pNat k /\\ lzItemsInAll Y C H x k -> (" (items "(ms k)" "p" "a") ")")
			`(exp ,(uses '(w b) `(Lsyl (!! ldrRestE w b) (Lsyl (ltkRestOfAt ,V ,V ,nil) (iand ,(fst 'anl) ,(fst (snd 'anr)))))
				(uses '(z) `(Lsyl (!! lzRepInE z) (mpbird (Lsyl lzInC (Lsyl lzPlus0 ,(fst (at 2 1))))
						(Lmpd (mpbird (Lsyl ldrDropC (iand ,(fst 'anr) (iand ,refl ,refl))) (La1i (ll_dropFirstAt ,(tset '(2 w . b)))))
							(Lsyl (!! lzItemIn i1 v1 t1 ,(num 0) ,V ,V) ,(snd (snd (at 2 1)))))))
					`(mpbird (Lsyl lzListEq (iand ,refl (iand ,refl ,(fst (at 3 2)))))
						(Lsyl lzMoreAt (iand anr
							(Lmpd (iand (Lsyl pSuccNat ,(fst (at 3 1))) (iand ,(snd (at 3 2))
									(Lsyl (!! lzTail i v t i1 v1 t1) (iand (iand ,(fst (at 3 1)) ,(snd (snd (at 3 1)))) ,(fst (at 3 2))))))
								(Lsyl (!! lzItemsInAt p2 a2 smMsSet ,V) ,(snd (up 3)))))))))))
		(define F (induct F 'lzItemsIn '((Y C H class) (x set)) '(Y C H x) '(p a) '(w b z i v t i1 v1 t1 p2 a2) #false
			'lzItemsIn0 '(!! lzItemsInS w b z i v t i1 v1 t1 p2 a2)))
		(theorem F lzItemsHave ((Y C H class) (x n set)) "pNat n -> lzItemsInAll Y C H x n" (named 'lzItemsInOf))

		(define (frame-of x n a z g)
			(str "((lz_word H " x " (lz_isArgs " n ") /\\ ll_drop " a " " n " lm_nil) /\\ (lz_slot H " x " mz " z " /\\ lz_env Y C H " z " " g ")) /\\ lz_listIn Y C H " x " u1 " a
				" -> lz_env Y C H " x " (lm_pair (ll_args " a ") " g ")"))
		(theorem F lzFrameNat1 () #"pNat u1" (proof (by lia)))
		(theorem F lzFrameSet ((Y C H class) (bound x g z a n r j b i x1 z1 y p1 a1 set)) (frame-of "x" "n" "a" "z" "g")
			`(Lsyl (!! lzFrameRow x g z a n r j b i x1 z1 y) (iand anl
				(Lmpd (iand (La1i lzFrameNat1) (iand ,(pth 'anl 'anl 'anr) anr))
					(Lsyl (!! lzItemsInAt p1 a1 ,(num 1) ,V) (Lsyl lzItemsHave (Lsyl (ltkNatAt ,V ,V ,nil) ,(pth 'anl 'anl 'anr))))))))
		(theorem F lzFrameC ((Y C H X N A Z G class) (x n a z g set)) (str "x = X /\\ (n = N /\\ (a = A /\\ (z = Z /\\ g = G))) -> ((" (frame-of "x" "n" "a" "z" "g") ") <-> (" (frame-of "X" "N" "A" "Z" "G") "))")
			(proof (by congr)))
		(theorem F lzFrameClass ((Y C H X A G N Z class) (bound x g z a n r j b i x1 z1 y p1 a1 set)
				(hX #"xSet X") (hA #"xSet A") (hG #"xSet G") (hN #"xSet N") (hZ #"xSet Z")) (frame-of "X" "N" "A" "Z" "G")
			`(ax_mp tru ,(wits '((x hX) (n hN) (a hA) (z hZ) (g hG))
				`(mpbid ,(at-all 5 'lzFrameC 1 2 3 4 5) (La1i (!! lzFrameSet x g z a n r j b i x1 z1 y p1 a1))))))
		(theorem F pub lz_frameIs ((Y C H X A G N Z class) (hX #"xSet X") (hA #"xSet A") (hG #"xSet G") (hN #"xSet N") (hZ #"xSet Z")) (frame-of "X" "N" "A" "Z" "G")
			(named '(lzFrameClass hX hA hG hN hZ)))
))
