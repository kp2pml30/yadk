# A store with a new object
(define-library (frontend lisp lower proof made)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend sx baseline proof fresh) F) frontend/sx/baseline/proof/fresh:)
		(prefix (only (frontend lisp lower proof ops) F) frontend/lisp/lower/proof/ops:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/made"))
		(import-unit F frontend/lisp/lower/proof/ops:F)
		(import-unit F frontend/sx/baseline/proof/fresh:F)
		(define V 'xSetS)

		(define new-text #"(lz_grows H G /\ ~ E. v pr o v e. H) /\ A. a A. v (pr a v e. G -> a = o \/ pr a v e. H)")
		(def F lz_newIn ((H G class) (o set) (dummy a v set)) wff new-text)
		(theorem F lzNewE ((H G class) (o set) (bound a v set)) (str "lz_newIn H G o -> " new-text) 'Lid)
		(theorem F lzNewI ((H G class) (o set) (bound a v set)) (str new-text " -> lz_newIn H G o") 'Lid)
		(theorem F lzNewC ((H G I class) (o set)) #"G = I -> (lz_newIn H G o <-> lz_newIn H I o)" (proof (by congr)))
		(theorem F lzGrowsAt ((H G class) (bound a v set)) #"lz_grows H G -> pr a v e. H -> pr a v e. G" (all-of '(a v) 'Lid))
		(theorem F lzGrowsI ((H G class) (bound a v set)) #"A. a A. v (pr a v e. H -> pr a v e. G) -> lz_grows H G" 'Lid)
		(define (new p) `(Lsyl (!! lzNewE a v) ,p))
		(define (only-new p) `(Lsyl (!! eal v) (Lsyl (!! eal a) ,(snd (new p)))))
		(theorem F lzNewSelf ((H class) (o set) (bound a v set)) #"~ E. v pr o v e. H -> lz_newIn H H o"
			'(Lsyl (!! lzNewI a v) (iand (iand (La1i (ax_mp (!! ax_gen a (!! ax_gen v Lid)) (!! lzGrowsI a v))) Lid) (La1i (!! ax_gen a (!! ax_gen v (orrd Lid)))))))
		# what H has is not the object o
		(def F local lzHere ((H class) (o set) (dummy v set)) wff #"E. v pr o v e. H")
		(theorem F lzHereE ((H class) (o set) (bound v set)) #"lzHere H o -> E. v pr o v e. H" 'Lid)
		(theorem F lzHereI ((H class) (o w set)) #"pr o w e. H -> lzHere H o" (named (put-as 'q1 V '(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) anl))))
		(theorem F lzNotNew ((H class) (o a w set) (bound v set)) #"~ E. v pr o v e. H -> pr a w e. H -> ~ a = o"
			'(exp (mtd anl (exp (Lsyl (!! lzHereE v) (Lsyl lzHereI (mpbid (Lsyl skrElL (Lsyl xEq1 anr)) anlr)))))))
		(theorem F lzNewNone ((H G class) (o set) (bound v set)) #"lz_newIn H G o -> ~ E. v pr o v e. H" (named (pth 'anl 'anr)))
		(theorem F lzNewSet1 ((H G X class) (o set) (bound a v v1 set)) #"lz_newIn H G o -> lz_newIn H (yb_set G o X) o"
			`(Lsyl (!! lzNewI a v) (iand
				(iand
					(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (exp (Lsyl (bi2i skvSetAt) (orrd (iand
						(sylc (!! lzNotNew v1) (Lsyl (!! lzNewNone v1) anl) anr)
						(Lmpd anr (Lsyl (!! lzGrowsAt a v) ,(fst (fst (new 'anl))))))))))))
					,(snd (fst (new 'Lid))))
				(!! iald a (!! iald v (exp ,(split '(Lsyl (bi1i skvSetAt) anr)
					`(orld ,(fst 'anr))
					`(Lmpd ,(snd 'anr) ,(only-new (up 2))))))))))
		(theorem F lzNewMade1 ((H G R B class) (o set) (bound a v v1 set)) #"yo_makes H R B o G /\ ~ (R = mz /\ B = mz) -> lz_newIn H G o /\ pNat o"
			(split '(Lsyl (bi1i (!! skvMakes v)) anl)
				`(sylc absurd ,(snd (up 1)) ,(fst 'anr))
				`(iand
					(mpbird (Lsyl lzNewC ,(snd (snd 'anr))) (Lsyl (!! lzNewSet1 a v v1) (Lsyl (!! lzNewSelf a v) ,(snd (fst (snd 'anr))))))
					,(fst (fst (snd 'anr))))))
		(theorem F pub lz_newMade ((H G R B class) (o set)) #"yo_makes H R B o G /\ ~ (R = mz /\ B = mz) -> lz_newIn H G o /\ pNat o" (named 'lzNewMade1))
		(theorem F pub lz_newSet ((H G X class) (o set)) #"lz_newIn H G o -> lz_newIn H (yb_set G o X) o" (named 'lzNewSet1))

		(def F lz_whole ((R B S D class) (dummy p x set)) wff #"A. p (paLT p R -> E. x skv_is S p x) /\ bytes_seq D B")
		(define F (congr-lemmas F '((lz_whole 4 #t))))
		(theorem F lzStoreOnceI ((G class) (bound a v w set)) #"A. a A. v A. w (pr a v e. G /\ pr a w e. G -> v = w) -> lz_storeOnce G" 'Lid)
		(theorem F lzStoreOkI ((G class) (bound a v set)) #"A. a A. v (pr a v e. G -> lzKept a v) -> lz_storeOk G" 'Lid)
		(theorem F lzKeptI ((o v set) (bound r b s d set)) #"(pNat o /\ v = yo_object yo_refKind r b s d) /\ lz_whole r b s d -> lzKept o v" (ex '(r b s d) 'Lid))
		(define (kept r b s d) (str "(pNat o /\\ v = yo_object yo_refKind " r " " b " " s " " d ") /\\ lz_whole " r " " b " " s " " d))
		(theorem F lzKeptSame ((o v r b s d r1 b1 s1 d1 set))
			(str "r1 = r /\\ (b1 = b /\\ (s1 = s /\\ d1 = d)) -> (" (kept "r1" "b1" "s1" "d1") " <-> " (kept "r" "b" "s" "d") ")") (proof (by congr)))
		(theorem F lzNewKept ((o v r b s d set) (bound r1 b1 s1 d1 set)) (str (kept "r" "b" "s" "d") " -> lzKept o v")
			(wits `((r1 ,V) (b1 ,V) (s1 ,V) (d1 ,V)) `(Lsyl (!! lzKeptI r1 b1 s1 d1) (mpbird ,(at-all 4 'lzKeptSame 1 2 3 4) ,(up 4)))))
		(define given #"((lz_storeOnce H /\ lz_storeOk H) /\ (lz_newIn H G o /\ pNat o)) /\ ")
		(define object "yo_object yo_refKind r b s d")
		# what the store has at a, where this is the new object and where it is not
		(theorem F lzIsNew ((G V class) (o a v set)) #"skv_is G o V /\ (a = o /\ pr a v e. G) -> v = V"
			`(Lsyl skv_only (iand anl (mpbid (Lsyl skrElL (Lsyl xEq1 ,(fst 'anr))) ,(snd 'anr)))))
		(theorem F lzIsOld ((H G class) (o u w set) (bound a v set)) #"lz_newIn H G o /\ (~ u = o /\ pr u w e. G) -> pr u w e. H"
			(wits `((a ,V) (v ,V))
				(let ((here (at-all 2 'lzPlaceEq 1 2)))
					(split `(Lmpd (mpbird ,here ,(snd (snd (up 2)))) ,(only-new (fst (up 2))))
						`(sylc absurd ,(fst (snd (up 3))) (mEqTrd (opsSym ,(at 3 1)) anr))
						`(mpbid (Lsyl lzPlaceEq (iand ,(at 3 1) ,(at 3 2))) anr)))))
		(theorem F lzNewStore1 ((H G class) (o r b s d set) (bound a v w a1 v1 r1 b1 s1 d1 set))
			(str given "(skv_is G o (" object ") /\\ lz_whole r b s d) -> lz_storeOnce G /\\ lz_storeOk G")
			(let* ((new (λ (d) (fst (snd (fst (up d)))))) (stored (λ (d) (fst (fst (up d))))) (obj (λ (d) (fst (snd (up d))))))
				`(iand
					(Lsyl (!! lzStoreOnceI a v w) (!! iald a (!! iald v (!! iald w (exp (casesd
						(exp ,(to `(Lsyl lzIsNew (iand ,(obj 2) (iand anr ,(fst (at 2 1))))) `(Lsyl lzIsNew (iand ,(obj 2) (iand anr ,(snd (at 2 1)))))))
						(exp (Lsyl lzOnceAt (iand ,(fst (stored 2)) (iand
							(Lsyl (!! lzIsOld a1 v1) (iand ,(new 2) (iand anr ,(fst (at 2 1)))))
							(Lsyl (!! lzIsOld a1 v1) (iand ,(new 2) (iand anr ,(snd (at 2 1)))))))))))))))
					(Lsyl (!! lzStoreOkI a v) (!! iald a (!! iald v (exp (casesd
						(exp (Lsyl (!! lzNewKept r1 b1 s1 d1) (iand (iand (mpbird (Lsyl bNatCong anr) ,(snd (snd (fst (up 2))))) (Lsyl lzIsNew (iand ,(obj 2) (iand anr ,(at 2 1))))) ,(snd (snd (up 2))))))
						(exp (Lsyl lzKeptAt (iand ,(snd (stored 2)) (Lsyl (!! lzIsOld a1 v1) (iand ,(new 2) (iand anr ,(at 2 1)))))))))))))))
		(theorem F pub lz_newStore ((H G R B S D class) (o set)) (str given "(skv_obj G o R B S D /\\ lz_whole R B S D) -> lz_storeOnce G /\\ lz_storeOk G")
			(let ((sets (pth 'anr 'anl 'anl 'anr)))
				(named (with-sets `((q1 ,(pth sets 'anl 'anl)) (q2 ,(pth sets 'anl 'anr)) (q3 ,(pth sets 'anr 'anl)) (q4 ,(pth sets 'anr 'anr)))
					(λ (d lf rl eq)
						`(Lsyl (!! lzNewStore1 a v w a1 v1 r1 b1 s1 d1)
							(iand ,(fst (up d))
								,(rl '(and (skv_is G o (yo_object yo_refKind q1 q2 q3 q4)) (lz_whole q1 q2 q3 q4)) `(iand ,(pth (up d) 'anr 'anl 'anr) ,(snd (snd (up d))))))))))))

		(theorem F lzRepInKeep ((Y C H G X P W class)) #"lz_grows H G -> lz_repIn Y C H X P W -> lz_repIn Y C G X P W"
			(named '(!! eximd q1 (animd lzSlotKeep lz_repKeep))))
		(def F local lzBufferAt ((U H M Z class) (dummy u set)) wff #"E. u (pr M u e. U /\ lz_word H Z u)")
		(theorem F lzBufferKeep ((U H G M Z class)) #"lz_grows H G -> lzBufferAt U H M Z -> lzBufferAt U G M Z" (named '(!! eximd q1 (anim2d lzWordKeep))))
		(def F local lzHasAll ((Y C L H Z class) (dummy i v set)) wff #"A. i A. v (pr i v e. L -> lz_repIn Y C H Z i v)")
		(theorem F lzHasAllKeep ((Y C L H G Z class)) #"lz_grows H G -> lzHasAll Y C L H Z -> lzHasAll Y C L G Z"
			(named '(!! alimd q1 (!! alimd q2 (imim2d lzRepInKeep)))))
		(theorem F lzWorldIn ((U Y C L H M Z class)) #"lz_world U Y C L H M Z <-> (lz_storeOnce H /\ lz_storeOk H) /\ (lzBufferAt U H M Z /\ lzHasAll Y C L H Z)" '(ibii Lid Lid))
		(theorem F pub lz_worldKeep ((U Y C L H G M Z class))
			#"(lz_world U Y C L H M Z /\ lz_grows H G) /\ (lz_storeOnce G /\ lz_storeOk G) -> lz_world U Y C L G M Z"
			(let ((old (λ (step) `(snd (Lsyl (bi1i lzWorldIn) ,(fst 'anl))))) (w (snd `(Lsyl (bi1i lzWorldIn) ,(fst 'anl)))))
				`(Lsyl (bi2i lzWorldIn) (iand anr (iand
					(Lmpd ,(fst w) (Lsyl lzBufferKeep ,(snd 'anl)))
					(Lmpd ,(snd w) (Lsyl lzHasAllKeep ,(snd 'anl))))))))
))
