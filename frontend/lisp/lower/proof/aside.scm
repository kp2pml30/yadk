# The store without 1 object, into which the program still writes
(define-library (frontend lisp lower proof aside)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY const-op)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:))
	(export F set-in-set)
	(begin
		(define F (unit "frontend/lisp/lower/proof/aside"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(define V 'xSetS)

		(def F lz_aside ((H class) (o set) (dummy a v set)) class #"relationClass a v (pr a v e. H /\ ~ a = o)")
		(theorem F lzAsideC ((H class) (o a v b w set)) #"a = b /\ v = w -> (pr a v e. H /\ ~ a = o <-> pr b w e. H /\ ~ b = o)" (proof (by congr)))
		(theorem F lzAsideEdge ((H class) (o a v set)) #"iterEdge a v (lz_aside H o) <-> pr a v e. H /\ ~ a = o"
			`(!! relationAt a1 v1 (exp (Lsyl lzAsideC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F lzAsideAt ((H class) (o a v set)) #"pr a v e. lz_aside H o <-> pr a v e. H /\ ~ a = o"
			'(ibii (Lsyl (bi1i lzAsideEdge) (bi2i xEdge)) (Lsyl (bi1i xEdge) (bi2i lzAsideEdge))))
		(theorem F lzAsideGrows1 ((H class) (o set) (bound a v set)) #"lz_grows (lz_aside H o) H"
			'(ax_mp (!! ax_gen a (!! ax_gen v (Lsyl anl (bi1i lzAsideAt)))) (!! lzGrowsI a v)))
		(theorem F pub lz_asideGrows ((H class) (o set)) #"lz_grows (lz_aside H o) H" (named 'lzAsideGrows1))
		(theorem F lzAsideKeep1 ((H G class) (o set) (bound a v set)) #"lz_grows H G -> lz_grows (lz_aside H o) (lz_aside G o)"
			'(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (exp (Lsyl (bi2i lzAsideAt)
				(iand (Lmpd (Lsyl anl (Lsyl (bi1i lzAsideAt) anr)) (Lsyl (!! lzGrowsAt a v) anl)) (Lsyl anr (Lsyl (bi1i lzAsideAt) anr)))))))))
		(theorem F pub lz_asideKeep ((H G class) (o set)) #"lz_grows H G -> lz_grows (lz_aside H o) (lz_aside G o)" (named 'lzAsideKeep1))
		(theorem F lzAsideNew1 ((K H class) (o set) (bound a v v1 set)) #"lz_newIn K H o -> lz_grows K (lz_aside H o)"
			'(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (exp (Lsyl (bi2i lzAsideAt)
				(iand (Lmpd anr (Lsyl (!! lzGrowsAt a v) (Lsyl lzGrowsNew anl))) (sylc (!! lzNotNew v1) (Lsyl (!! lzNewNone v1) anl) anr))))))))
		(theorem F pub lz_asideNew ((K H class) (o set)) #"lz_newIn K H o -> lz_grows K (lz_aside H o)" (named 'lzAsideNew1))
		(theorem F lzAsideNone ((H class) (o set) (bound v set)) #"~ E. v pr o v e. lz_aside H o"
			`(ax_mp ,(ne 0 1) (con3 (!! eex v (sylc absurd (Lsyl anr (bi1i lzAsideAt)) (La1i mEqId))))))
		(theorem F lzAsideNewIn1 ((H class) (o set) (bound a v set)) #"lz_newIn (lz_aside H o) H o"
			'(ax_mp (iani (iani lz_asideGrows (!! lzAsideNone v)) (!! ax_gen a (!! ax_gen v (casesd (exp (orld anr)) (exp (orrd (Lsyl (bi2i lzAsideAt) Lid)))))))
				(!! lzNewI a v)))
		(theorem F lzAsideNewIn ((H class) (o set)) #"lz_newIn (lz_aside H o) H o" (named 'lzAsideNewIn1))

		# -- What a store has at 1 place
		(theorem F lzAsidePlaceE ((G N V class) (bound w set)) #"skv_is G N V -> (xSet N /\ xSet V) /\ A. w (pr N w e. G <-> w = V)" 'Lid)
		(theorem F lzAsidePlaceI ((G N V class) (bound w set)) #"(xSet N /\ xSet V) /\ A. w (pr N w e. G <-> w = V) -> skv_is G N V" 'Lid)
		(define (place-at d) `(Lsyl (!! eal w) (Lsyl anr (Lsyl (!! lzAsidePlaceE w) ,(snd (up d))))))
		(define (same-place in out)
			`(Lsyl (!! lzAsidePlaceI w) (iand (Lsyl anl (Lsyl (!! lzAsidePlaceE w) anr)) (!! iald w (ibid (exp (mpbid ,(place-at 1) ,in)) (exp ,out))))))
		(theorem F lzAsideIs ((H V class) (o p set) (bound w set)) #"~ p = o /\ skv_is H p V -> skv_is (lz_aside H o) p V"
			(same-place '(Lsyl anl (Lsyl (bi1i lzAsideAt) anr)) `(Lsyl (bi2i lzAsideAt) (iand (mpbird ,(place-at 1) anr) ,(fst (up 1))))))
		(theorem F pub lz_asideObj ((H R B S D class) (o p set)) #"~ p = o /\ skv_obj H p R B S D -> skv_obj (lz_aside H o) p R B S D"
			(named `(iand ,(fst 'anr) (Lsyl (!! lzAsideIs w) (iand anl ,(snd 'anr))))))
		(theorem F lzAsideApart ((H G V class) (o p set) (bound v w set)) #"lz_newIn H G p /\ skv_is H o V -> ~ o = p"
			'(!! opsUse w (Lsyl skv_set anr)
				(sylc (!! lzNotNew v) (Lsyl (!! lzNewNone v) (Lsyl anl anl)) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl skv_val (Lsyl anr anl))))))
		(theorem F lzAsideMoreC ((H G class) (a v b w set)) #"a = b /\ v = w -> ((pr a v e. H -> pr a v e. G) <-> (pr b w e. H -> pr b w e. G))" (proof (by congr)))
		(theorem F lzAsideMore ((H G class) (o w set)) #"lz_grows H G -> pr o w e. H -> pr o w e. G"
			(wits `((a1 ,V) (v1 ,V)) `(mpbid (Lsyl lzAsideMoreC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! lzGrowsAt a1 v1) ,(up 2)))))
		(theorem F lzAsideStays ((H G V class) (o p set) (bound w v w1 a1 v1 set)) #"lz_newIn H G p /\ skv_is H o V -> skv_is G o V"
			(same-place `(Lsyl (!! lzIsOld a1 v1) (iand ,(fst (up 1)) (iand (Lsyl (!! lzAsideApart v w1) anl) anr)))
				`(Lmpd (mpbird ,(place-at 1) anr) (Lsyl lzAsideMore (Lsyl lzGrowsNew ,(fst (up 1)))))))
		(theorem F pub lz_objStays ((H G R B S D class) (o p set)) #"lz_newIn H G p /\ skv_obj H o R B S D -> ~ p = o /\ skv_obj G o R B S D"
			(named `(iand (Lsyl (con3 Teqcom) (Lsyl (!! lzAsideApart v w1) (iand anl ,(snd 'anr))))
				(iand ,(fst 'anr) (Lsyl (!! lzAsideStays w v w1 a1 v1) (iand anl ,(snd 'anr)))))))

		# -- Other slots for the object
		(theorem F lzAsideLess ((K H class) (bound a v w set)) #"lz_grows K H /\ (lz_storeOnce H /\ lz_storeOk H) -> lz_storeOnce K /\ lz_storeOk K"
			(let ((more (λ (d p) `(Lmpd ,p (Lsyl (!! lzGrowsAt a v) ,(fst (up d)))))))
				`(iand
					(Lsyl (!! lzStoreOnceI a v w) (!! iald a (!! iald v (!! iald w (exp
						(Lsyl lzOnceAt (iand ,(fst (snd (up 1))) (iand ,(more 1 (fst 'anr)) (Lmpd ,(snd 'anr) (Lsyl (!! lzGrowsAt a w) ,(fst (up 1))))))))))))
					(Lsyl (!! lzStoreOkI a v) (!! iald a (!! iald v (exp (Lsyl lzKeptAt (iand ,(snd (snd (up 1))) ,(more 1 'anr))))))))))
		(define new "yb_set H o (yo_object yo_refKind R B T D)")
		(theorem F pub lz_asideSet ((H R B S D T class) (o set))
			(str #"((lz_storeOnce H /\ lz_storeOk H) /\ pNat o) /\ (skv_obj H o R B S D /\ (xSet T /\ lz_whole R B T D)) -> "
				"((lz_storeOnce (" new ") /\\ lz_storeOk (" new ")) /\\ lz_grows (lz_aside H o) (lz_aside (" new ") o)) /\\ skv_obj (" new ") o R B T D")
			(let ((sets (λ path (apply pth (append '(anr anl anl) path)))))
				(named
					(note
						`(iand (iand ,(sets 'anl) (iand ,(sets 'anr 'anl) (iand ,(pth 'anr 'anr 'anl) ,(sets 'anr 'anr 'anr))))
							(Lsyl skv_here (iand ,(sets 'anl) (Lsyl lzObjectSet ,(sets 'anr 'anr 'anr)))))
						`(iand
							(iand
								(Lsyl lz_newStore (iand
									(iand (Lsyl (!! lzAsideLess a v w) (iand (La1i lz_asideGrows) ,(pth 'anl 'anl 'anl)))
										(iand (La1i (ax_mp lzAsideNewIn lz_newSet)) ,(pth 'anl 'anl 'anr)))
									(iand anr ,(pth 'anl 'anr 'anr 'anr))))
								(La1i (ax_mp (ax_mp lzAsideNewIn lz_newSet) lz_asideNew)))
							anr)))))

		# -- The write
		(def F lz_setIn ((O C V Y J class)) class #"yb_let C (yb_const u40 V) (yb_do (yo_writeSlot O C Y) J)")
		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (set-in-set o c v y j) (pS (num 5) c (number v) (pS (num 6) (pS (num 10) (num 7) o c y) j)))
		(theorem F pub lz_setInRun ((Q wff) (I T P X H M G N O R S D C V Y Z J B class) (o set) (bound h f set)
				(hG #"xSet G") (hO #"xSet O") (hC #"xSet C") (hV #"xSet V") (hY #"xSet Y") (hZ #"xSet Z") (hJ #"xSet J")
				(is #"Q -> ((skv_is G O (pr yo_any (yo_ofObj o)) /\ ~ O = C) /\ skv_obj H o R u8 S D) /\ ((pNat N /\ ~ paLT C (lz_free N)) /\ ((yb_bits u40 V /\ paLT V R) /\ (skv_is G Y (pr yo_any Z) /\ ~ Y = C)))")
				(go #"Q /\ (h = yb_set H o (yo_object yo_refKind R u8 (yb_set S V Z) D) /\ lz_carries G f N) -> skr_run I T P X h M f J B"))
			#"Q -> skr_run I T P X H M G (lz_setIn O C V Y J) B"
			(let* ((base (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))) (store (pS (num 10) (num 7) 'hO 'hC 'hY)) (word (pS BV64 'hV)))
				`(skr_sets
					(skr_let hC ,(number 'hV) ,(pS (num 6) store 'hJ)
						(iand (Lsyl (skv_opConst ,(num 64)) (iand anr ,(base 1 'anr 'anr 'anl 'anl))) (La1i (xPairNe ,BV64)))
						(skr_do ,store hJ
							(Lsyl (skv_opWriteSlot hO hC hY)
								(iand anr (iand
									(iand
										(iand (Lsyl skv_there (iand ,(base 1 'anl 'anl 'anr) ,(base 1 'anl 'anl 'anl))) ,(base 1 'anl 'anr))
										(iand (iand (La1i (ax_mp (iani hC ,word) skv_here)) ,(base 1 'anr 'anr 'anl 'anr))
											(Lsyl skv_there (iand ,(base 1 'anr 'anr 'anr 'anr) ,(base 1 'anr 'anr 'anr 'anl)))))
									(La1i (iani hV hZ)))))
							(!! opsUse h (Lsyl skvSetSet (iand ,(fst 'anr) (iand (La1i ,V) (Lsyl lzObjectSet ,(base 1 'anl 'anr 'anl 'anr 'anr 'anr)))))
								(!! opsUse f (La1i (ax_mp (iani hG (iani hC ,word)) skvSetSet))
									(mpbird (Lsyl lzRunSame (iand (opsSym ,(at 2 1)) (opsSym anr)))
										(Lsyl go (iand ,(up 3) (iand ,(at 2 1)
											(mpbird (Lsyl lzCarriesC anr) (Lsyl lz_carriesSet ,(base 3 'anr 'anl)))))))))))))
	)))
