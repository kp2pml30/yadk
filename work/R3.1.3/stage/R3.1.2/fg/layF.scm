# Transpiled once from R3.1.3/stage/R3.1.2/fg/layF.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg layF)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(prefix (only (R3.1.3 stage R3.1.2 fg ty) F) R3.1.3/stage/R3.1.2/fg/ty:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-chain ws-cong-add ws-cong-table ws-has ws-other ws-subst ws-unfold)
		(only (R3.1.1 stage R2.2-zf.1b validation validation) ws-proj)
		(only (R3.1.3 stage R2.3.2b yair sumDen) nth))
	(export F fglf-cc fglf-cw fglf-mcw fglf-exps fglf-ccw fglf-conj fglf-nest fglf-range)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/layF"))
		(import-unit F R3.1.3/fg/defs:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/ty:F)
		(define fglf-rules
			'((fg_der fgl_fDerCong (1 2 4)) (fg_lok fgl_fLokCong (2 3 4 6 7 8 9 10 11 12 13 14 15))
				(fg_lstep fgl_fLstepCong (2 3 4)) (fg_lctx fgl_fLctxCong (2 3 4 6 7 8 9 10 11 12))
				(fg_fok fgl_fFokCong (4 5 6 7 8 9 10 11 12 13))))
		(define (fglf-with table)
		(define (fglf-find h) (tac-return (get table h #f)))
		(define-values (fglf-table fglf-cc fglf-cw)
			(letrec
				((fglf-table
						(lambda (e v f)
							(mm1-lazy
								(tac-bind (fglf-find (car e)) (lambda (%m6) (cond ((and (mm1-pair? %m6) (mm1-pair? (cdr %m6)) (mm1-null? (cdr (cdr %m6)))) (let* ((lem (car %m6)) (is (car (cdr %m6)))) (if (mm1-truthy (ws-other (cdr e) v is 0)) (tac-bind (ws-unfold e) (lambda (%v8) (mm1-call f %v8 v))) (tac-bind (mm1-map (mm1-efn (lambda (i) (mm1-lazy (fglf-cc (nth i (cdr e)) v)))) is) (lambda (%v9) (tac-return (ws-chain lem %v9))))))) (#true (tac-bind (ws-unfold e) (lambda (%v10) (mm1-call f %v10 v)))) (else (mm1-error "match: no arm matches" %m6))))))))
					(fglf-cc
						(lambda (e v)
							(mm1-lazy
								(if (mm1-not (ws-has e v)) (tac-return '(La1i mEqId)) (if (mm1-equal? e v) (tac-return 'Lid) (let ((%m15 e)) (cond ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'cv) (mm1-pair? (cdr %m15)) (mm1-null? (cdr (cdr %m15)))) (tac-return 'Lid)) ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'ws_if) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-pair? (cdr (cdr (cdr %m15)))) (mm1-null? (cdr (cdr (cdr (cdr %m15)))))) (let* ((p (car (cdr %m15))) (a (car (cdr (cdr %m15)))) (b (car (cdr (cdr (cdr %m15)))))) (tac-bind (fglf-cw p v) (lambda (%v17) (tac-bind (fglf-cc a v) (lambda (%v18) (tac-bind (fglf-cc b v) (lambda (%v19) (tac-return (list 'ws_ifEqd %v17 %v18 %v19)))))))))) ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'cab) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-null? (cdr (cdr (cdr %m15))))) (let* ((p (car (cdr (cdr %m15))))) (tac-bind (fglf-cw p v) (lambda (%v20) (tac-return (list 'mAbsCond %v20)))))) (#true (fglf-table e v (mm1-efn fglf-cc))) (else (mm1-error "match: no arm matches" %m15)))))))))
					(fglf-cw
						(lambda (p v)
							(mm1-lazy
								(if (mm1-not (ws-has p v)) (tac-return 'biidd) (let ((%m35 p)) (cond ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wi) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fglf-cw a v) (lambda (%v37) (tac-bind (fglf-cw b v) (lambda (%v38) (tac-return (list 'imeqd %v37 %v38)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wn) (mm1-pair? (cdr %m35)) (mm1-null? (cdr (cdr %m35)))) (let* ((a (car (cdr %m35)))) (tac-bind (fglf-cw a v) (lambda (%v39) (tac-return (list 'noteqd %v39)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wa) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fglf-cw a v) (lambda (%v40) (tac-bind (fglf-cw b v) (lambda (%v41) (tac-return (list 'aneqd %v40 %v41)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'or) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fglf-cw a v) (lambda (%v42) (tac-bind (fglf-cw b v) (lambda (%v43) (tac-return (list 'oreqd %v42 %v43)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wb) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fglf-cw a v) (lambda (%v44) (tac-bind (fglf-cw b v) (lambda (%v45) (tac-return (list 'bieqd %v44 %v45)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wal) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fglf-cw a v) (lambda (%v46) (tac-return (list 'aleqd %v46)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wex) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fglf-cw a v) (lambda (%v47) (tac-return (list 'exeqd %v47)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'welc) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fglf-cc a v) (lambda (%v48) (tac-return (list 'Lsyl 'bCEval %v48)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wceq) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fglf-cc a v) (lambda (%v49) (tac-bind (fglf-cc b v) (lambda (%v50) (tac-return (list 'Teqeqd %v49 %v50)))))))) (#true (fglf-table p v (mm1-efn fglf-cw))) (else (mm1-error "match: no arm matches" %m35)))))))))
				(values fglf-table fglf-cc fglf-cw)))
		(define (fglf-mcwk p vs ws k n)
			(mm1-lazy
				(tac-bind
					(tac-bind (fglf-cw p (car vs))
						(lambda (%v53) (tac-return (list 'Lsyl %v53 (ws-proj k n)))))
					(lambda (s)
						(if (mm1-null? (cdr vs)) (tac-return s)
							(tac-bind
								(fglf-mcwk (ws-subst p (list (car vs)) (list (car ws))) (cdr vs) (cdr ws) (+ k 1) n)
								(lambda (%v54) (tac-return (list 'bitrd s %v54)))))))))
		(define (fglf-mcw p vs ws n) (mm1-lazy (fglf-mcwk p vs ws 1 n)))
		(define (fglf-exps m p) (if (= m 1) p (list 'exp (fglf-exps (- m 1) p))))
		(define (fglf-ccw p vs ws n)
			(mm1-lazy (tac-bind (fglf-mcw p vs ws n) (lambda (%v56) (tac-return (fglf-exps n %v56))))))
		(values fglf-cc fglf-cw fglf-mcw fglf-exps fglf-ccw))
		(define-values (fglf-cc fglf-cw fglf-mcw fglf-exps fglf-ccw) (fglf-with (ws-cong-add ws-cong-table fglf-rules)))
		(define (rules-before name)
			(let loop ((t ws-cong-table) (rs fglf-rules))
				(if (eq? name (caar rs)) t (loop (put t (caar rs) (cdar rs)) (cdr rs)))))
		(define (prove-rule p vs ws n)
			(let-values (((cc cw mcw exps ccw) (fglf-with (rules-before (car p))))) (ccw p vs ws n)))
		(define-values (layout-cc layout-cw layout-mcw layout-exps layout-ccw) (fglf-with (rules-before 'fg_fok)))
		(define (fglf-conj ps) (foldl (cdr ps) (car ps) (lambda (acc p) (list 'iand acc p))))
		(define (fglf-nest hs k body)
			(if (mm1-null? hs) body
				(list 'fgl_fEx1 (list 'Lsyl (car hs) (ws-proj 1 k)) (fglf-nest (cdr hs) (+ k 1) body))))
		(define (fglf-range a b) (if (> a b) '() (cons a (fglf-range (+ a 1) b))))
		(theorem F fgl_fEx1
			((G wff) (A class) (bound x set) (P (wff x)) (hA #"G -> ws_isSet A") (h #"G /\ x = A -> P"))
			#"G -> E. x P"
			'(Lmpd hA @ eximd @ exp h))
		(theorem F fgl_fEx2
			((G wff) (A B class) (bound x y set) (P (wff x y)) (hA #"G -> ws_isSet A") (hB #"G -> ws_isSet B")
				(h #"G /\ x = A /\ y = B -> P"))
			#"G -> E. x E. y P"
			'(fgl_fEx1 hA @ fgl_fEx1 (Lsyl hB anl) h))
		# Fold values: the start or one edge after an earlier value
		(theorem F fgl_fInvAt ((z set) (R class) (n v set) (bound a b m u set))
			#"iterEdge n v (relationClass a b (foldVal z R a b /\ (b = z \/ E. m E. u (foldVal z R m u /\ iterEdge u b R)))) <-> foldVal z R n v /\ (v = z \/ E. m E. u (foldVal z R m u /\ iterEdge u v R))"
			'(relationAt @ exp @ aneqd (bitrd (Lsyl foldL anl) (Lsyl foldR anr)) @ oreqd
				(Teqeq1d @ Lsyl (bi2i mSetEq) anr) @ exeqd @ exeqd @ aneq2d @ Lsyl edgeR anr))
		(theorem F fgl_fWit ((z set) (R class) (n v w set) (bound m u set))
			#"foldVal z R n v /\ iterEdge v w R -> E. m E. u (foldVal z R m u /\ iterEdge u w R)"
			'(fgl_fEx2 (La1i ws_setSet) (La1i ws_setSet) @ iand
				(mpbird
					(bitrd (Lsyl foldL @ Lsyl (bi1i mSetEq) @ Lsyl anr anl)
						(Lsyl foldR @ Lsyl (bi1i mSetEq) anr)) (Lsyl anl anll))
				(mpbird (Lsyl edgeL @ Lsyl (bi1i mSetEq) anr) (Lsyl anr anll))))
		(theorem F fgl_fInvStable ((z set) (R class) (bound a b m u set))
			#"foldStable z R (relationClass a b (foldVal z R a b /\ (b = z \/ E. m E. u (foldVal z R m u /\ iterEdge u b R))))"
			'(iani (!! ax_gen aux1 @ Lsyl (bi2i fgl_fInvAt) @ iand foldZero @ Lsyl orl @ La1i mEqId)
				(!! ax_gen aux3 @ !! ax_gen aux2 @ !! ax_gen aux4 @ !! ax_gen aux5 @ exp @ exp @ Lsyl (bi2i fgl_fInvAt) @ iand
					(Lmpd anr @ Lmpd anlr @ Lsyl foldSucc @ Lsyl anl @ Lsyl (bi1i fgl_fInvAt) anll) @ Lsyl
					orr @ Lsyl fgl_fWit @ iand (Lsyl anl @ Lsyl (bi1i fgl_fInvAt) anll) anr)))
		(theorem F fgl_fFoldInv ((z set) (R class) (n v set) (bound m u set))
			#"foldVal z R n v -> v = z \/ E. m E. u (foldVal z R m u /\ iterEdge u v R)"
			'(Lsyl anr @ Lsyl (bi1i (!! fgl_fInvAt aux1 aux2)) @ ax_mp fgl_fInvStable foldInduction))
		(theorem F fgl_fBase ((S Rl class) (bound s t k set))
			#"ws_isSet S -> E. s E. t E. k (s = S /\ t = S /\ foldVal s Rl k t)"
			'(fgl_fEx2 Lid Lid @ Lmpd (La1i emptySet) @ eximd @ exp @ iand
				(iand (Lsyl anlr anl) (Lsyl anr anl)) @ mpbid
				(Lsyl foldR @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl anlr anl) (Lsyl anr anl))
				(Lsyl foldZero anr)))
		# Sethood
		(theorem F fgl_fUnAt ((q U w p set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr))
					(iand (sylc memberFlip an3l anlr) anr)) anllr))
		(theorem F fgl_fCompIn ((t a p q U V set) (bound y z set))
			#"zOp t a p -> A. y (E. z (y es. z /\ z es. q) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> p es. q -> a es. V"
			'(!! eex s @ !! eex w @ exp @ exp @ exp @ Lmpd
				(Lmpd anr @ Lmpd (Lsyl upRight (Lsyl anr an3l)) @ Lsyl fgl_fUnAt anllr) @ Lmpd
				(Lsyl upRight (Lsyl anlr an3l)) @ Lsyl fgl_fUnAt anlr))
		(theorem F fgl_fProjSet
			((P C class) (bound a t p set) (R (wff t))
				(h #"a ec. C <-> E. t E. p (R /\ zOp t a p /\ p ec. P)"))
			#"ws_isSet P -> ws_isSet C"
			'(!! eex q @ !! opsUse U (La1i (! ax_un U y z q)) @ !! opsUse V (La1i (! ax_un V y z U)) @
				Lsyl (!! bsSep aux1) @ !! iald a @ exp @ Lmpd (Lsyl (bi1i h) anr) @ !! opsElim t @ !! opsElim p @
				exp @ Lmpd (Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl an3l anl)) (Lsyl anr anr))) @
				Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl fgl_fCompIn (Lsyl anlr anr)))
		(theorem F fgl_fSetEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			'(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F fgl_fFstSet ((P class)) #"ws_isSet P -> ws_isSet (ws_fst P)"
			'(!! fgl_fProjSet aux1 aux2 aux3 ws_fstAt))
		(theorem F fgl_fSndSet ((P class)) #"ws_isSet P -> ws_isSet (ws_snd P)"
			'(!! fgl_fProjSet aux1 aux2 aux3 ws_sndAt))
		(theorem F fgl_fPrSetL ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet A"
			'(Lsyl (fgl_fSetEq ws_fstPr) fgl_fFstSet))
		(theorem F fgl_fPrSetR ((A B class)) #"ws_isSet (ws_pr A B) -> ws_isSet B"
			'(Lsyl (fgl_fSetEq ws_sndPr) fgl_fSndSet))
		(theorem F fgl_fMsSet ((A class)) #"ws_isSet A -> ws_isSet (ms A)"
			'(!! eex aux1 @ !! opsUse b (La1i successorExists) @ Lsyl iex @ mEqTrd (Lsyl mSuccBridge anr)
				(mSuccEqd anl)))
		(theorem F fgl_fFinAt ((n v set) (bound a b set))
			#"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n"
			'(relationAt @ a1d opsFiniteEq))
		(theorem F fgl_fPlusFin ((a b c set)) #"zPlus a b c -> finiteNat b"
			'(Lsyl (bi1i (!! fgl_fFinAt aux1 aux2)) @ ax_mp
				(iani (!! ax_gen e @ Lsyl (bi2i fgl_fFinAt) finiteZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i fgl_fFinAt) @ sylc finiteStep (Lsyl (bi1i fgl_fFinAt) anll) anlr))
				foldInduction))
		# `pAdd` is always a set: a fold index is finite, so the sum is unique
		(theorem F fgl_fAddSet ((A B class)) #"ws_isSet (pAdd A B)"
			'(cases
				(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl fgl_fPlusFin anr)
					anr)
				(mpbird
					(Lsyl ws_isSetCong @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
						(syl5
							(Lsyl (eximi @ eximi @ eximi anl) (bi1i @ !! mBeta aux1 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq))
							absurd) (La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
					(La1i (ws_natSet pZeroNat)))))
		(theorem F fgl_fSeqI ((S N V class)) #"seq_of S N V -> fg_isSeq S"
			'(!! fgl_fEx1 aux1 (Lsyl ws_natSet seq_nat) @ mpbid (Lsyl seq_lenCong @ Lsyl Teqcom anr)
				(Lsyl ws_univSeq anl)))
		(theorem F fgl_fSeqNil () #"fg_isSeq bytes_empty"
			'(ax_mp (! seq_emptySeq (seq_univ)) fgl_fSeqI))
		(theorem F fgl_fSeqSet ((S class)) #"fg_isSeq S -> ws_isSet S"
			'(!! eex aux1 ws_seqSet))
		(theorem F fgl_fSeqCons ((X S class)) #"ws_isSet X -> fg_isSeq S -> fg_isSeq (seq_cons X S)"
			'(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ Lsyl fgl_fSeqI @ sylc ws_consSeq (Lsyl ws_univ anl) anr))
		# Five-field records (`fg_lc`, `fg_fr`)
		(theorem F fgl_fRecSet
			((G wff) (A B C D E class) (h1 #"G -> ws_isSet A") (h2 #"G -> ws_isSet B") (h3 #"G -> ws_isSet C")
				(h4 #"G -> ws_isSet D") (h5 #"G -> ws_isSet E"))
			#"G -> ws_isSet (ws_pr A (ws_pr B (ws_pr C (ws_pr D E))))"
			'(sylc ws_prSet h1 @ sylc ws_prSet h2 @ sylc ws_prSet h3 @ sylc ws_prSet h4 h5))
		(theorem F fgl_fRecSets ((a set) (A B C D E class))
			#"a = ws_pr A (ws_pr B (ws_pr C (ws_pr D E))) -> ws_isSet A /\ ws_isSet B /\ ws_isSet C /\ ws_isSet D /\ ws_isSet E"
			(let*
				((s '(mpbid ws_isSetCong (La1i ws_setSet))) (r1 `(Lsyl fgl_fPrSetR ,s))
					(r2 `(Lsyl fgl_fPrSetR ,r1)) (r3 `(Lsyl fgl_fPrSetR ,r2)))
				`(iand
					(iand (iand (iand (Lsyl fgl_fPrSetL ,s) (Lsyl fgl_fPrSetL ,r1)) (Lsyl fgl_fPrSetL ,r2))
						(Lsyl fgl_fPrSetL ,r3)) (Lsyl fgl_fPrSetR ,r3))))
		(theorem F fgl_fRecInj ((A B C D E A2 B2 C2 D2 E2 class))
			#"ws_pr A (ws_pr B (ws_pr C (ws_pr D E))) = ws_pr A2 (ws_pr B2 (ws_pr C2 (ws_pr D2 E2))) -> A = A2 /\ B = B2 /\ C = C2 /\ D = D2 /\ E = E2"
			(let*
				((i2 '(Lsyl ws_prInj (Lsyl anr ws_prInj))) (i3 `(Lsyl ws_prInj (Lsyl anr ,i2)))
					(i4 `(Lsyl ws_prInj (Lsyl anr ,i3))))
				`(iand (iand (iand (iand (Lsyl anl ws_prInj) (Lsyl anl ,i2)) (Lsyl anl ,i3)) (Lsyl anl ,i4))
					(Lsyl anr ,i4))))
		# Opaque congruences keep the unfoldings of `fg_lok` / `fg_fok` below the bound variable limit
		(theorem F fgl_fDerCong ((F L R D J L2 R2 J2 class))
			#"L = L2 -> R = R2 -> J = J2 -> (fg_der F L R D J <-> fg_der F L2 R2 D J2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (prove-rule '(fg_der F L R D J) '(L R J) '(L2 R2 J2) 3))))
		(theorem F fgl_fLokCong
			((M D Fn Tb Cm class) (w set)
				(G Z Cp Bt X T Zi O H Q Fn2 Tb2 Cm2 G2 Z2 Cp2 Bt2 X2 T2 Zi2 O2 H2 Q2 class))
			#"Fn = Fn2 -> Tb = Tb2 -> Cm = Cm2 -> G = G2 -> Z = Z2 -> Cp = Cp2 -> Bt = Bt2 -> X = X2 -> T = T2 -> Zi = Zi2 -> O = O2 -> H = H2 -> Q = Q2 -> (fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q <-> fg_lok M D Fn2 Tb2 Cm2 w G2 Z2 Cp2 Bt2 X2 T2 Zi2 O2 H2 Q2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29)
					(prove-rule '(fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q)
						'(Fn Tb Cm G Z Cp Bt X T Zi O H Q) '(Fn2 Tb2 Cm2 G2 Z2 Cp2 Bt2 X2 T2 Zi2 O2 H2 Q2) 13))))
		(theorem F fgl_fLstepCong ((M D Fn Tb Cm class) (w a b set) (Fn2 Tb2 Cm2 class))
			#"Fn = Fn2 -> Tb = Tb2 -> Cm = Cm2 -> (fg_lstep M D Fn Tb Cm w a b <-> fg_lstep M D Fn2 Tb2 Cm2 w a b)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (prove-rule '(fg_lstep M D Fn Tb Cm w a b) '(Fn Tb Cm) '(Fn2 Tb2 Cm2) 3))))
		(theorem F fgl_fLctxCong
			((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt Fn2 Tb2 Cm2 Cpb2 B02 Ls2 G2 Z2 Cp2 Bt2 class))
			#"Fn = Fn2 -> Tb = Tb2 -> Cm = Cm2 -> Cpb = Cpb2 -> B0 = B02 -> Ls = Ls2 -> G = G2 -> Z = Z2 -> Cp = Cp2 -> Bt = Bt2 -> (fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt <-> fg_lctx M D Fn2 Tb2 Cm2 w Cpb2 B02 Ls2 G2 Z2 Cp2 Bt2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(prove-rule '(fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt) '(Fn Tb Cm Cpb B0 Ls G Z Cp Bt)
						'(Fn2 Tb2 Cm2 Cpb2 B02 Ls2 G2 Z2 Cp2 Bt2) 10))))
		# Label steps
		(theorem F fgl_fLstepAB ((M D Fn Tb Cm class) (w a b a2 b2 set))
			#"a = a2 /\ b = b2 -> (fg_lstep M D Fn Tb Cm w a b <-> fg_lstep M D Fn Tb Cm w a2 b2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (layout-mcw '(fg_lstep M D Fn Tb Cm w a b) '(a b) '(a2 b2) 2))))
		(theorem F fgl_fLrelAt ((M D Fn Tb Cm class) (w a b set))
			#"iterEdge a b (fg_lrel M D Fn Tb Cm w) <-> fg_lstep M D Fn Tb Cm w a b"
			'(!! relationAt aux1 aux2 @ exp @ Lsyl fgl_fLstepAB @ iand (Lsyl (bi2i mSetEq) anl)
				(Lsyl (bi2i mSetEq) anr)))
		(theorem F fgl_fLbodyCong
			((M D Fn Tb Cm class) (w a b set)
				(Ls G Z Cp Bt X T Zi O H Q Ls2 G2 Z2 Cp2 Bt2 X2 T2 Zi2 O2 H2 Q2 class))
			#"Ls = Ls2 /\ G = G2 /\ Z = Z2 /\ Cp = Cp2 /\ Bt = Bt2 /\ X = X2 /\ T = T2 /\ Zi = Zi2 /\ O = O2 /\ H = H2 /\ Q = Q2 -> ((a = fg_lc Ls G Z Cp Bt /\ b = fg_lc (ws_cons X Ls) (seq_cons T G) Zi (ms Cp) (pAdd Bt (ws_len (ws_lOuter X))) /\ fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q) <-> (a = fg_lc Ls2 G2 Z2 Cp2 Bt2 /\ b = fg_lc (ws_cons X2 Ls2) (seq_cons T2 G2) Zi2 (ms Cp2) (pAdd Bt2 (ws_len (ws_lOuter X2))) /\ fg_lok M D Fn Tb Cm w G2 Z2 Cp2 Bt2 X2 T2 Zi2 O2 H2 Q2))"
			(mm1-proof
				(layout-mcw
					'(wa
						(wa (wceq (cv a) (fg_lc Ls G Z Cp Bt))
							(wceq (cv b) (fg_lc (ws_cons X Ls) (seq_cons T G) Zi (ms Cp) (pAdd Bt (ws_len (ws_lOuter X))))))
						(fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q)) '(Ls G Z Cp Bt X T Zi O H Q)
					'(Ls2 G2 Z2 Cp2 Bt2 X2 T2 Zi2 O2 H2 Q2) 11)))
		(theorem F fgl_fLstepI
			((Hc wff) (M D Fn Tb Cm class) (w a b set) (Ls G Z Cp Bt X T Zi O H Q class)
				(h1 #"Hc -> a = fg_lc Ls G Z Cp Bt")
				(h2
					#"Hc -> b = fg_lc (ws_cons X Ls) (seq_cons T G) Zi (ms Cp) (pAdd Bt (ws_len (ws_lOuter X)))")
				(h3 #"Hc -> fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q") (hX #"Hc -> ws_isSet X")
				(hT #"Hc -> ws_isSet T") (hZ #"Hc -> ws_isSet Zi") (hO #"Hc -> ws_isSet O")
				(hH #"Hc -> ws_isSet H") (hQ #"Hc -> ws_isSet Q"))
			#"Hc -> fg_lstep M D Fn Tb Cm w a b"
			(mm1-proof
				(let* ((s (lambda (k) (list 'Lsyl (ws-proj k 5) '(Lsyl fgl_fRecSets h1)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
						(fglf-nest `(,(s 1) ,(s 2) ,(s 3) ,(s 4) ,(s 5) hX hT hZ hO hH hQ) 1
							(list 'mpbird
								(list 'Lsyl 'fgl_fLbodyCong (fglf-conj (map (lambda (i) (ws-proj i 12)) (fglf-range 2 12))))
								(list 'Lsyl '(iand (iand h1 h2) h3) (ws-proj 1 12))))))))
		(theorem F fgl_fLokXZ ((M D Fn Tb Cm class) (w set) (G Z Cp Bt X T Zi O H Q X2 Zi2 class))
			#"X = X2 -> Zi = Zi2 -> (fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q <-> fg_lok M D Fn Tb Cm w G Z Cp Bt X2 T Zi2 O H Q)"
			(mm1-proof
				(layout-ccw '(fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q) '(X Zi) '(X2 Zi2) 2)))
		(theorem F fgl_fAddOuterEq ((B X Y class))
			#"X = Y -> pAdd B (ws_len (ws_lOuter X)) = pAdd B (ws_len (ws_lOuter Y))"
			(mm1-proof (layout-cc '(pAdd B (ws_len (ws_lOuter X))) 'X)))
		(theorem F fgl_fLstepE
			((M D Fn Tb Cm class) (w a b set) (Ls G Z Cp Bt class) (bound g z cp bt t o h q set))
			#"b = fg_lc Ls G Z Cp Bt -> fg_lstep M D Fn Tb Cm w a b -> E. g E. z E. cp E. bt E. t E. o E. h E. q ( Ls = ws_cons (ws_fst Ls) (ws_snd Ls) /\ G = seq_cons t g /\ Cp = ms cp /\ Bt = pAdd bt (ws_len (ws_lOuter (ws_fst Ls))) /\ a = fg_lc (ws_snd Ls) g z cp bt /\ fg_lok M D Fn Tb Cm w g z cp bt (ws_fst Ls) t Z o h q)"
			(mm1-proof
				(let* ((E '(Lsyl fgl_fRecInj (sylc Teqtr3 anl (Lsyl anr anrl)))))
					(let* ((e (lambda (k) (list 'Lsyl (ws-proj k 5) E))))
						(let*
							((fx (list 'mEqTrd (list 'Lsyl 'ws_fstEq (e 1)) '(La1i ws_fstPr)))
								(sx (list 'mEqTrd (list 'Lsyl 'ws_sndEq (e 1)) '(La1i ws_sndPr))))
							(refine
								`(Lcom12 (!! eex aux1 (Lcom12 (eximd (eximd (eximd (eximd (Lcom12 (!! eex aux2 (Lcom12 (eximd (Lcom12 (!! eex aux3 (Lcom12 (eximd (eximd (eximd (exp (iand (iand (iand (iand (iand (mEqTrd ,(e 1) (Lsyl Teqcom (sylc ws_prEq ,fx ,sx))) ,(e 2)) ,(e 4)) (mEqTrd ,(e 5) (Lsyl fgl_fAddOuterEq (Lsyl Teqcom ,fx)))) (mEqTrd (Lsyl anl anrl) (sylc ws_prEq (Lsyl Teqcom ,sx) (La1i mEqId)))) (mpbid (sylc fgl_fLokXZ (Lsyl Teqcom ,fx) (Lsyl Teqcom ,(e 3))) anrr))))))))))))))))))))))))))
		(theorem F fgl_fLokSeq ((M D Fn Tb Cm class) (w set) (G Z Cp Bt X T Zi O H Q class))
			#"fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q -> fg_isSeq G"
			(ws-proj 1 12))
		# A label context is the function base or a push on a smaller one
		(theorem F fgl_fLcases
			((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class) (bound g z cp bt t o h q set))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> (Ls = mz /\ G = seq_cons (ws_results Fn) bytes_empty /\ Z = ws_results Fn /\ Cp = Cpb /\ Bt = B0) \/ E. g E. z E. cp E. bt E. t E. o E. h E. q (Ls = ws_cons (ws_fst Ls) (ws_snd Ls) /\ G = seq_cons t g /\ Cp = ms cp /\ Bt = pAdd bt (ws_len (ws_lOuter (ws_fst Ls))) /\ fg_lctx M D Fn Tb Cm w Cpb B0 (ws_snd Ls) g z cp bt /\ fg_lok M D Fn Tb Cm w g z cp bt (ws_fst Ls) t Z o h q)"
			'(!! eex aux1 @ !! eex aux5 @ !! eex aux2 @ Lmpd (Lsyl fgl_fFoldInv anr) @ eord
				(exp @ Lsyl orl @ Lsyl fgl_fRecInj @ sylc Teqtr3 (Lsyl anlr anl)
					(sylc Teqtr anr (Lsyl anll anl)))
				(Lcom12 @ !! eex aux3 @ !! eex aux4 @ Lcom12 @ exp @ Lsyl orr @ Lmpd
					(sylc fgl_fLstepE (Lsyl anlr anl) (Lsyl (bi1i fgl_fLrelAt) (Lsyl anr anr))) @ eximd @
					eximd @ eximd @ eximd @ eximd @ eximd @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anl @ Lsyl anl anr)
						(Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
							(iand (Lsyl anll @ Lsyl anl anl) (Lsyl anlr anr)) (Lsyl anrl anl)))
					(Lsyl anr anr))))
		# Label contexts
		(theorem F fg_lctxBase ((M D Fn Tb Cm class) (w set) (Cpb B0 class))
			#"pNat Cpb -> pNat B0 -> ws_tys (ws_results Fn) -> fg_lctx M D Fn Tb Cm w Cpb B0 mz (seq_cons (ws_results Fn) bytes_empty) (ws_results Fn) Cpb B0"
			'(exp @ exp @ Lsyl (!! fgl_fBase aux1 aux2 aux3) @ fgl_fRecSet (La1i @ ws_natSet pZeroNat)
				(Lsyl fgl_fSeqSet @ sylc fgl_fSeqCons (Lsyl fg_tysSet anr) (La1i fgl_fSeqNil))
				(Lsyl fg_tysSet anr) (Lsyl ws_natSet anll) (Lsyl ws_natSet anlr)))
		(theorem F fg_lctxNil ((M D Fn Tb Cm class) (w set) (Cpb B0 G Z Cp Bt class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 mz G Z Cp Bt -> G = seq_cons (ws_results Fn) bytes_empty /\ Z = ws_results Fn /\ Cp = Cpb /\ Bt = B0"
			`(Lsyl
				(eori (iand (iand (iand (Lsyl anlr @ Lsyl anl anl) (Lsyl anlr anl)) anlr) anr) @ eex @ eex
					@ eex @ eex @ eex @ eex @ eex @ eex @ Lsyl (sylc absurd (La1i ws_prNe) Teqcom)
					,(ws-proj 1 6)) (!! fgl_fLcases aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)))
		(theorem F fg_lctxPush ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt X T Zi O H Q class))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> ws_isSet X -> ws_isSet T -> ws_isSet Zi -> ws_isSet O -> ws_isSet H -> ws_isSet Q -> fg_lok M D Fn Tb Cm w G Z Cp Bt X T Zi O H Q -> fg_lctx M D Fn Tb Cm w Cpb B0 (ws_cons X Ls) (seq_cons T G) Zi (ms Cp) (pAdd Bt (ws_len (ws_lOuter X)))"
			(mm1-proof
				(let* ((c (lambda (k) (ws-proj k 8))))
					(let* ((tL (list 'Lsyl 'anlr (c 1))))
						(let*
							((s (lambda (k) (list 'Lsyl (ws-proj k 5) (list 'Lsyl 'fgl_fRecSets tL))))
								(k (lambda (p) (list 'Lsyl p 'anll))))
							(refine
								`(eex (eex (eex (exp (exp (exp (exp (exp (exp (exp (Lsyl iex (fgl_fEx1 (fgl_fRecSet (sylc ws_prSet ,(c 2) ,(s 1)) (Lsyl fgl_fSeqSet (sylc fgl_fSeqCons ,(c 3) (Lsyl fgl_fLokSeq ,(c 8)))) ,(c 4) (Lsyl fgl_fMsSet ,(s 4)) (La1i fgl_fAddSet)) (Lmpd (La1i successorExists) (eximd (exp (iand (iand ,(k (list 'Lsyl 'anll (c 1))) anlr) (Lmpd (Lsyl (bi2i fgl_fLrelAt) (fgl_fLstepI ,(k tL) anlr ,(k (c 8)) ,(k (c 2)) ,(k (c 3)) ,(k (c 4)) ,(k (c 5)) ,(k (c 6)) ,(k (c 7)))) (Lmpd anr (Lsyl (! foldSucc aux2 _ aux1 aux3 aux4 aux5) ,(k (list 'Lsyl 'anr (c 1))))))))))))))))))))))))))))
		(theorem F fg_lctxPop
			((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class) (bound g z cp bt t o h q set))
			#"fg_lctx M D Fn Tb Cm w Cpb B0 Ls G Z Cp Bt -> ~ Ls = mz -> E. g E. z E. cp E. bt E. t E. o E. h E. q ( Ls = ws_cons (ws_fst Ls) (ws_snd Ls) /\ G = seq_cons t g /\ Cp = ms cp /\ Bt = pAdd bt (ws_len (ws_lOuter (ws_fst Ls))) /\ fg_lctx M D Fn Tb Cm w Cpb B0 (ws_snd Ls) g z cp bt /\ fg_lok M D Fn Tb Cm w g z cp bt (ws_fst Ls) t Z o h q)"
			`(exp @ Lmpd (Lsyl fgl_fLcases anl) @ eord
				(exp @ sylc absurd (Lsyl anr anl) (Lsyl ,(ws-proj 1 5) anr)) (La1i Lid)))
		# Frame steps
		(theorem F fgl_fFokCong
			((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu Fs2 Fn2 Fp2 Cpb2 U2 X2 Gn2 Gp2 Gc2 Gu2 class))
			#"Fs = Fs2 -> Fn = Fn2 -> Fp = Fp2 -> Cpb = Cpb2 -> U = U2 -> X = X2 -> Gn = Gn2 -> Gp = Gp2 -> Gc = Gc2 -> Gu = Gu2 -> (fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu <-> fg_fok M B D w Fs2 Fn2 Fp2 Cpb2 U2 X2 Gn2 Gp2 Gc2 Gu2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45)
					(prove-rule '(fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu) '(Fs Fn Fp Cpb U X Gn Gp Gc Gu)
						'(Fs2 Fn2 Fp2 Cpb2 U2 X2 Gn2 Gp2 Gc2 Gu2) 10))))
		(theorem F fgl_fFstepAB ((M B D class) (w a b a2 b2 set))
			#"a = a2 /\ b = b2 -> (fg_fstep M B D w a b <-> fg_fstep M B D w a2 b2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (fglf-mcw '(fg_fstep M B D w a b) '(a b) '(a2 b2) 2))))
		(theorem F fgl_fFrelAt ((M B D class) (w a b set))
			#"iterEdge a b (fg_frel M B D w) <-> fg_fstep M B D w a b"
			'(!! relationAt aux1 aux2 @ exp @ Lsyl fgl_fFstepAB @ iand (Lsyl (bi2i mSetEq) anl)
				(Lsyl (bi2i mSetEq) anr)))
		(theorem F fgl_fFbodyCong
			((M B D class) (w a b set)
				(Fs Fn Fp Cpb U X Gn Gp Gc Gu Fs2 Fn2 Fp2 Cpb2 U2 X2 Gn2 Gp2 Gc2 Gu2 class))
			#"Fs = Fs2 /\ Fn = Fn2 /\ Fp = Fp2 /\ Cpb = Cpb2 /\ U = U2 /\ X = X2 /\ Gn = Gn2 /\ Gp = Gp2 /\ Gc = Gc2 /\ Gu = Gu2 -> ((a = fg_fr Fs Fn Fp Cpb U /\ b = fg_fr (ws_cons X Fs) Gn Gp Gc Gu /\ fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu) <-> (a = fg_fr Fs2 Fn2 Fp2 Cpb2 U2 /\ b = fg_fr (ws_cons X2 Fs2) Gn2 Gp2 Gc2 Gu2 /\ fg_fok M B D w Fs2 Fn2 Fp2 Cpb2 U2 X2 Gn2 Gp2 Gc2 Gu2))"
			(mm1-proof
				(fglf-mcw
					'(wa
						(wa (wceq (cv a) (fg_fr Fs Fn Fp Cpb U))
							(wceq (cv b) (fg_fr (ws_cons X Fs) Gn Gp Gc Gu)))
						(fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu)) '(Fs Fn Fp Cpb U X Gn Gp Gc Gu)
					'(Fs2 Fn2 Fp2 Cpb2 U2 X2 Gn2 Gp2 Gc2 Gu2) 10)))
		(theorem F fgl_fFstepI
			((Hc wff) (M B D class) (w a b set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class)
				(h1 #"Hc -> a = fg_fr Fs Fn Fp Cpb U") (h2 #"Hc -> b = fg_fr (ws_cons X Fs) Gn Gp Gc Gu")
				(h3 #"Hc -> fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu") (hX #"Hc -> ws_isSet X")
				(hN #"Hc -> ws_isSet Gn") (hP #"Hc -> ws_isSet Gp") (hC #"Hc -> ws_isSet Gc")
				(hU #"Hc -> ws_isSet Gu"))
			#"Hc -> fg_fstep M B D w a b"
			(mm1-proof
				(let* ((s (lambda (k) (list 'Lsyl (ws-proj k 5) '(Lsyl fgl_fRecSets h1)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(fglf-nest `(,(s 1) ,(s 2) ,(s 3) ,(s 4) ,(s 5) hX hN hP hC hU) 1
							(list 'mpbird
								(list 'Lsyl 'fgl_fFbodyCong (fglf-conj (map (lambda (i) (ws-proj i 11)) (fglf-range 2 11))))
								(list 'Lsyl '(iand (iand h1 h2) h3) (ws-proj 1 11))))))))
		(theorem F fgl_fFokE
			((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu Fs2 X2 Gn2 Gp2 Gc2 Gu2 class))
			#"Fs = Fs2 -> X = X2 -> Gn = Gn2 -> Gp = Gp2 -> Gc = Gc2 -> Gu = Gu2 -> (fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu <-> fg_fok M B D w Fs2 Fn Fp Cpb U X2 Gn2 Gp2 Gc2 Gu2)"
			(mm1-proof
				(fglf-ccw '(fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu) '(Fs X Gn Gp Gc Gu)
					'(Fs2 X2 Gn2 Gp2 Gc2 Gu2) 6)))
		(theorem F fgl_fFstepE ((M B D class) (w a b set) (Fs Gn Gp Gc Gu class) (bound fn fp cb u set))
			#"b = fg_fr Fs Gn Gp Gc Gu -> fg_fstep M B D w a b -> E. fn E. fp E. cb E. u (Fs = ws_cons (ws_fst Fs) (ws_snd Fs) /\ a = fg_fr (ws_snd Fs) fn fp cb u /\ fg_fok M B D w (ws_snd Fs) fn fp cb u (ws_fst Fs) Gn Gp Gc Gu)"
			(mm1-proof
				(let* ((E '(Lsyl fgl_fRecInj (sylc Teqtr3 anl (Lsyl anr anrl)))))
					(let* ((e (lambda (k) (list 'Lsyl 'Teqcom (list 'Lsyl (ws-proj k 5) E)))))
						(let*
							((fx (list 'mEqTrd (list 'Lsyl 'ws_fstEq (list 'Lsyl (ws-proj 1 5) E)) '(La1i ws_fstPr)))
								(sx (list 'mEqTrd (list 'Lsyl 'ws_sndEq (list 'Lsyl (ws-proj 1 5) E)) '(La1i ws_sndPr))))
							(refine
								`(Lcom12 (!! eex aux1 (Lcom12 (eximd (eximd (eximd (eximd (Lcom12 (!! eex aux2 (!! eex aux3 (!! eex aux4 (!! eex aux5 (!! eex aux6 (Lcom12 (exp (iand (iand (mEqTrd (Lsyl ,(ws-proj 1 5) ,E) (Lsyl Teqcom (sylc ws_prEq ,fx ,sx))) (mEqTrd (Lsyl anl anrl) (sylc ws_prEq (Lsyl Teqcom ,sx) (La1i mEqId)))) (mpbid ,(ws-chain 'fgl_fFokE (list (list 'Lsyl 'Teqcom sx) (list 'Lsyl 'Teqcom fx) (e 2) (e 3) (e 4) (e 5))) anrr)))))))))))))))))))))))
		# A frame context is the root or a push on a smaller one
		(theorem F fgl_fFcases ((M B D class) (w set) (Fs Fn Fp Cpb U class) (bound fn fp cb u set))
			#"fg_fctx M B D w Fs Fn Fp Cpb U -> (Fs = mz /\ Fn = mz /\ Fp = mz /\ Cpb = mz /\ U = mz) \/ E. fn E. fp E. cb E. u (Fs = ws_cons (ws_fst Fs) (ws_snd Fs) /\ fg_fctx M B D w (ws_snd Fs) fn fp cb u /\ fg_fok M B D w (ws_snd Fs) fn fp cb u (ws_fst Fs) Fn Fp Cpb U)"
			'(!! eex aux1 @ !! eex aux5 @ !! eex aux2 @ Lmpd (Lsyl fgl_fFoldInv anr) @ eord
				(exp @ Lsyl orl @ Lsyl fgl_fRecInj @ sylc Teqtr3 (Lsyl anlr anl)
					(sylc Teqtr anr (Lsyl anll anl)))
				(Lcom12 @ !! eex aux3 @ !! eex aux4 @ Lcom12 @ exp @ Lsyl orr @ Lmpd
					(sylc fgl_fFstepE (Lsyl anlr anl) (Lsyl (bi1i fgl_fFrelAt) (Lsyl anr anr))) @ eximd @
					eximd @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anl @ Lsyl anl anr)
						(Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
							(iand (Lsyl anll @ Lsyl anl anl) (Lsyl anlr anr)) (Lsyl anrl anl)))
					(Lsyl anr anr))))
		# Frame contexts
		(theorem F fg_fctxBase ((M B D class) (w set)) #"fg_fctx M B D w mz mz mz mz mz"
			(mm1-proof
				(let* ((z '(La1i (ws_natSet pZeroNat))))
					(refine `(ax_mp (ax_mp tru (fgl_fRecSet ,z ,z ,z ,z ,z)) (!! fgl_fBase aux1 aux2 aux3))))))
		(theorem F fg_fctxNil ((M B D class) (w set) (Fn Fp Cpb U class))
			#"fg_fctx M B D w mz Fn Fp Cpb U -> Fn = mz /\ Fp = mz /\ Cpb = mz /\ U = mz"
			`(Lsyl
				(eori (iand (iand (iand (Lsyl anlr @ Lsyl anl anl) (Lsyl anlr anl)) anlr) anr) @ !! eex aux1 @ !! eex aux2
					@ !! eex aux3 @ !! eex aux4 @ Lsyl (sylc absurd (La1i ws_prNe) Teqcom) ,(ws-proj 1 3)) fgl_fFcases))
		(theorem F fg_fctxPush ((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class))
			#"fg_fctx M B D w Fs Fn Fp Cpb U -> ws_isSet X -> ws_isSet Gn -> ws_isSet Gp -> ws_isSet Gc -> ws_isSet Gu -> fg_fok M B D w Fs Fn Fp Cpb U X Gn Gp Gc Gu -> fg_fctx M B D w (ws_cons X Fs) Gn Gp Gc Gu"
			(mm1-proof
				(let* ((c (lambda (k) (ws-proj k 7))))
					(let* ((tL (list 'Lsyl 'anlr (c 1))))
						(let*
							((s (lambda (k) (list 'Lsyl (ws-proj k 5) (list 'Lsyl 'fgl_fRecSets tL))))
								(k (lambda (p) (list 'Lsyl p 'anll))))
							(refine
								`(eex (eex (eex (exp (exp (exp (exp (exp (exp (Lsyl iex (fgl_fEx1 (fgl_fRecSet (sylc ws_prSet ,(c 2) ,(s 1)) ,(c 3) ,(c 4) ,(c 5) ,(c 6)) (Lmpd (La1i successorExists) (eximd (exp (iand (iand ,(k (list 'Lsyl 'anll (c 1))) anlr) (Lmpd (Lsyl (bi2i fgl_fFrelAt) (fgl_fFstepI ,(k tL) anlr ,(k (c 7)) ,(k (c 2)) ,(k (c 3)) ,(k (c 4)) ,(k (c 5)) ,(k (c 6)))) (Lmpd anr (Lsyl (! foldSucc aux2 _ aux1 aux3 aux4 aux5) ,(k (list 'Lsyl 'anr (c 1)))))))))))))))))))))))))))
		(theorem F fg_fctxPop ((M B D class) (w set) (Fs Gn Gp Gc Gu class) (bound fn fp cb u set))
			#"fg_fctx M B D w Fs Gn Gp Gc Gu -> ~ Fs = mz -> E. fn E. fp E. cb E. u (Fs = ws_cons (ws_fst Fs) (ws_snd Fs) /\ fg_fctx M B D w (ws_snd Fs) fn fp cb u /\ fg_fok M B D w (ws_snd Fs) fn fp cb u (ws_fst Fs) Gn Gp Gc Gu)"
			`(exp @ Lmpd (Lsyl fgl_fFcases anl) @ eord
				(exp @ sylc absurd (Lsyl anr anl) (Lsyl ,(ws-proj 1 5) anr)) (La1i Lid)))))
