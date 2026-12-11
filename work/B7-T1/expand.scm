# Transpiled once from B7-T1/expand.mm1 at d92a773; this is the source
(define-library (B7-T1 expand)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.4.1 sys write) F) R2.4.1/sys/write:))
	(export F b7-up b7-pr b7-s b7-op b7-tail b7-rec b7-seg b7-app b7-weaken b7-puts b7-wit)
	(begin
		(define F (unit "B7-T1/expand"))
		(import-unit F R2.4.1/sys/write:F)
		# Finite iteration of a (possibly nondeterministic) relation on sets
		(def F b7_walk ((R class) (x y set) (dummy n set)) wff #"E. n foldVal x R n y")
		(theorem F b7_walkR ((R class) (x a b set)) #"a =s b -> (b7_walk R x a <-> b7_walk R x b)"
			(fresh '(!! exeqd n foldR)))
		(theorem F b7_walkL ((R class) (a b y set)) #"a =s b -> (b7_walk R a y <-> b7_walk R b y)"
			(fresh
				'(!! exeqd n @ !! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @
					imeqd cellR cellR)))
		(theorem F b7_walkId ((R class) (x set)) #"b7_walk R x x"
			(fresh '(eximi (!! foldZero e) emptySet)))
		(theorem F b7_copy ((a set) (bound b set)) #"E. b b =s a"
			'(!! put1 b Lid))
		(theorem F b7_succTransport ((bound a b c d set) (z set) (R class) (n m v w set))
			#"a =s n -> b =s m -> c =s v -> d =s w -> foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			'(exp @ exp @ exp @ mpbid
				(imeqd (bitrd (Lsyl foldL an3l) (Lsyl foldR anlr)) @ imeqd
					(bitrd (Lsyl succEqL an3l) (Lsyl succEqR anllr)) @ imeqd
					(bitrd (Lsyl edgeL anlr) (Lsyl edgeR anr)) (bitrd (Lsyl foldL anllr) (Lsyl foldR anr)))
				(La1i foldSucc)))
		(theorem F b7_succ ((z set) (R class) (n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			(fresh
				'(!! opsUse a (La1i b7_copy) @ !! opsUse b (La1i b7_copy) @ !! opsUse c (La1i b7_copy) @ !!
					opsUse d (La1i b7_copy) @ Lmpd an4l @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl
					b7_succTransport an3lr)))
		(theorem F b7_walkSnoc ((R class) (x y z set)) #"b7_walk R x y -> iterEdge y z R -> b7_walk R x z"
			(fresh
				'(!! eex n @ exp @ mpi (!! successorExists m) @ !! eximd m @ exp @ Lmpd anlr @ sylc b7_succ
					anll anr)))
		(def F local b7_pred ((P class) (dummy n v set)) class #"relationClass n v (v ec. P)")
		(theorem F b7_predAt ((P class) (n v set)) #"iterEdge n v (b7_pred P) <-> v ec. P"
			(fresh '(relationAt @ a1i clCong)))
		(theorem F b7_stable
			((bound v w set) (R P class) (x set) (step #"v ec. P -> iterEdge v w R -> w ec. P"))
			#"x ec. P -> foldStable x R (b7_pred P)"
			(fresh
				'(iand (!! iald e @ a1d (bi2i b7_predAt))
					(La1i @ !! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i b7_predAt) @ sylc step (Lsyl (bi1i b7_predAt) anll) anr))))
		(theorem F b7_walkInd
			((bound v w set) (R P class) (x y set) (step #"v ec. P -> iterEdge v w R -> w ec. P"))
			#"x ec. P -> b7_walk R x y -> y ec. P"
			(fresh
				'(Lcom12 @ !! eex n @ Lcom12 @ exp @ Lsyl (bi1i b7_predAt) @ sylc foldInduction
					(Lsyl (b7_stable step) anl) anr)))
		(def F local b7_from ((R class) (x set) (dummy v set)) class #"{v | b7_walk R x v}")
		(theorem F b7_fromAt ((R class) (x v set)) #"v ec. b7_from R x <-> b7_walk R x v"
			(fresh '(foldBeta b7_walkR)))
		(theorem F b7_walkCat ((R class) (x y z set)) #"b7_walk R x y -> b7_walk R y z -> b7_walk R x z"
			(fresh
				'(exp @ Lsyl (bi1i b7_fromAt) @ sylc
					(b7_walkInd
						(exp @ Lsyl (bi2i b7_fromAt) @ sylc b7_walkSnoc (Lsyl (bi1i b7_fromAt) anl) anr))
					(Lsyl (bi2i b7_fromAt) anl) anr)))
		(def F local b7_last ((R class) (x y set) (dummy v set)) wff
			#"y =s x \/ E. v (b7_walk R x v /\ iterEdge v y R)")
		(def F local b7_lastC ((R class) (x set) (dummy y set)) class #"{y | b7_last R x y}")
		(theorem F b7_lastAt ((R class) (x y set)) #"y ec. b7_lastC R x <-> b7_last R x y"
			(fresh '(foldBeta @ oreqd eqeq1 (!! exeqd v @ aneq2d edgeR))))
		(theorem F b7_lastWalk ((R class) (x y set)) #"b7_last R x y -> b7_walk R x y"
			(fresh '(eori (mpbird b7_walkR (La1i b7_walkId)) (!! eex v @ imp b7_walkSnoc))))
		(theorem F b7_walkCases ((R class) (x y set)) #"b7_walk R x y -> b7_last R x y"
			(fresh
				'(Lsyl (bi1i b7_lastAt) @ ax_mp (ax_mp (orl eqid) (bi2i b7_lastAt)) @ !! b7_walkInd v w @ exp
					@ Lsyl (bi2i b7_lastAt) @ orrd @ Lsyl (!! iex v) @ iand
					(Lsyl b7_lastWalk @ Lsyl (bi1i b7_lastAt) anl) anr)))
		(def F b7_at ((R A B class) (dummy x y set)) wff #"A. x A. y (x ec. A -> y ec. B -> b7_walk R x y)")
		(theorem F b7_atUse ((bound x y set) (R A B class))
			#"b7_at R A B -> x ec. A -> y ec. B -> b7_walk R x y"
			'(Lsyl (!! eal y) (!! eal x)))
		(theorem F b7_atCat ((R A B C class) (bound v set))
			#"E. v v ec. B -> b7_at R A B -> b7_at R B C -> b7_at R A C"
			(fresh
				'(!! eex v @ exp @ exp @ !! iald x @ !! iald y @ exp @ exp @ sylc b7_walkCat
					(Lmpd an4l @ sylc (!! b7_atUse x v) an3lr anlr)
					(Lmpd anr @ sylc (!! b7_atUse v y) anllr an4l))))
		(theorem F b7_atId ((bound x y set) (A R class) (uniq #"x ec. A -> y ec. A -> x =s y")) #"b7_at R A A"
			'(!! ax_gen x @ !! ax_gen y @ exp @ mpbid (Lsyl b7_walkR (imp uniq)) (La1i b7_walkId)))
		(theorem F b7_atOne ((bound x y set) (R A B class) (step #"x ec. A -> y ec. B -> iterEdge x y R"))
			#"b7_at R A B"
			'(!! ax_gen x @ !! ax_gen y @ exp @ sylc b7_walkSnoc (La1i b7_walkId) (imp step)))
		(def F b7_pair ((a b set) (dummy x set)) class #"{x | zOp a b x}")
		(theorem F b7_pairAt ((a b x set)) #"x ec. b7_pair a b <-> zOp a b x"
			(fresh '(foldBeta opCongP)))
		(theorem F b7_pairEx ((a b set) (bound x set)) #"E. x x ec. b7_pair a b"
			'(eximi (bi2i b7_pairAt) (!! orderedPairExists x)))
		(theorem F b7_pairId ((a b x y set)) #"x ec. b7_pair a b -> y ec. b7_pair a b -> x =s y"
			'(exp @ sylc opUnique (Lsyl (bi1i b7_pairAt) anl) (Lsyl (bi1i b7_pairAt) anr)))
		(def F b7_zipStep ((x y set) (dummy a b c d i set)) wff
			#"E. a E. b E. c E. d E. i ((zOp i a c /\ zOp i b d) /\ (zOp a b x /\ zOp c d y))")
		(def F b7_zip ((dummy x y set)) class #"relationClass x y (b7_zipStep x y)")
		(theorem F b7_zipAt ((x y set)) #"iterEdge x y b7_zip <-> b7_zipStep x y"
			(fresh
				'(relationAt @ exp @ !! exeqd a @ !! exeqd b @ !! exeqd c @ !! exeqd d @ !! exeqd i @ aneq2d @
					aneqd (Lsyl opCongP anl) (Lsyl opCongP anr))))
		(theorem F b7_zipI ((bound a b c d i set) (x y set))
			#"((zOp i a c /\ zOp i b d) /\ (zOp a b x /\ zOp c d y)) -> iterEdge x y b7_zip"
			'(Lsyl (bi2i b7_zipAt) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ Lsyl (!! iex c) @ Lsyl (!! iex d)
				(!! iex i)))
		(theorem F b7_zipMake ((a b c d i x y set))
			#"zOp i a c -> zOp i b d -> x ec. b7_pair a b -> y ec. b7_pair c d -> iterEdge x y b7_zip"
			(fresh
				'(exp @ exp @ exp @ !! opsUse aa (La1i b7_copy) @ !! opsUse bb (La1i b7_copy) @ !! opsUse cc
					(La1i b7_copy) @ !! opsUse dd (La1i b7_copy) @ !! opsUse ii (La1i b7_copy) @ Lsyl
					(!! b7_zipI aa bb cc dd ii) @ iand
					(iand
						(mpbird (bitrd (Lsyl fOpL anr) (bitrd (Lsyl fOpR an4lr) (Lsyl opCongP anllr)))
							(Lsyl an3l an5l))
						(mpbird (bitrd (Lsyl fOpL anr) (bitrd (Lsyl fOpR an3lr) (Lsyl opCongP anlr)))
							(Lsyl anllr an5l)))
					(iand
						(mpbird (bitrd (Lsyl fOpL an4lr) (Lsyl fOpR an3lr))
							(Lsyl (bi1i b7_pairAt) (Lsyl anlr an5l)))
						(mpbird (bitrd (Lsyl fOpL anllr) (Lsyl fOpR anlr))
							(Lsyl (bi1i b7_pairAt) (Lsyl anr an5l)))))))
		# Synchronized prepend onto two arbitrary residual lists
		(def F b7_zipPart ((a b c d set)) wff #"b7_at b7_zip (b7_pair a b) (b7_pair c d)")
		(theorem F pub b7_zipId ((a b set)) #"b7_zipPart a b a b"
			(fresh '(b7_atId b7_pairId)))
		(theorem F pub b7_zipCons ((a b c d i set)) #"zOp i a c -> zOp i b d -> b7_zipPart a b c d"
			(fresh
				'(exp @ !! iald x @ !! iald y @ exp @ exp @ sylc b7_walkSnoc (La1i b7_walkId) @ Lmpd anr @
					Lmpd anlr @ sylc b7_zipMake an3l anllr)))
		(theorem F pub b7_zipCat ((a b c d e f set))
			#"b7_zipPart a b c d -> b7_zipPart c d e f -> b7_zipPart a b e f"
			(fresh '(ax_mp b7_pairEx b7_atCat)))
		(def F b7_append ((p s t set) (dummy e set)) wff #"E. e (zEmpty e /\ b7_zipPart e s p t)")
		(def F b7_list ((p set) (dummy e set)) wff #"E. e (zEmpty e /\ b7_append p e p)")
		(theorem F b7_pairEqL ((a b s set)) #"a =s b -> b7_pair a s = b7_pair b s"
			(fresh '(mAbsCond fOpL)))
		(theorem F b7_atEqL ((R A B C class)) #"A = B -> (b7_at R A C <-> b7_at R B C)"
			(fresh '(!! aleqd x @ !! aleqd y @ imeq1d bCEval)))
		(theorem F pub b7_appendNil ((e s set)) #"zEmpty e -> b7_append e s s"
			(fresh
				'(!! put f @ exp @ iand (mpbird (Lsyl emptyEq anl) anr)
					(mpbird (Lsyl b7_atEqL (Lsyl b7_pairEqL anl)) (La1i b7_zipId)))))
		(theorem F pub b7_appendCons ((p s t q u i set))
			#"b7_append p s t -> zOp i p q -> zOp i t u -> b7_append q s u"
			(fresh
				'(!! eex e @ exp @ exp @ Lsyl (!! iex e) @ iand an3l
					(sylc b7_zipCat anllr (sylc b7_zipCons anlr anr)))))
		(theorem F b7_pairEqR ((s a b set)) #"a =s b -> b7_pair s a = b7_pair s b"
			(fresh '(mAbsCond fOpR)))
		(theorem F b7_atEqR ((R A B C class)) #"B = C -> (b7_at R A B <-> b7_at R A C)"
			(fresh '(!! aleqd x @ !! aleqd y @ imeq2d @ imeq1d bCEval)))
		(theorem F b7_appP ((a b s t set)) #"a =s b -> (b7_append a s t <-> b7_append b s t)"
			(fresh '(!! exeqd e @ aneq2d @ Lsyl b7_atEqR b7_pairEqL)))
		(theorem F b7_appS ((p a b t set)) #"a =s b -> (b7_append p a t <-> b7_append p b t)"
			(fresh '(!! exeqd e @ aneq2d @ Lsyl b7_atEqL b7_pairEqR)))
		(theorem F b7_appT ((p s a b set)) #"a =s b -> (b7_append p s a <-> b7_append p s b)"
			(fresh '(!! exeqd e @ aneq2d @ Lsyl b7_atEqR b7_pairEqR)))
		(theorem F pub b7_listNil ((e set)) #"zEmpty e -> b7_list e"
			(fresh
				'(!! put f @ exp @ iand (mpbird (Lsyl emptyEq anl) anr)
					(mpbird (Lsyl b7_appS anl) (Lsyl b7_appendNil anr)))))
		(theorem F pub b7_listCons ((p q i set)) #"b7_list p -> zOp i p q -> b7_list q"
			(fresh '(!! eex e @ exp @ Lsyl (!! iex e) @ iand anll (Lmpd anr @ sylc b7_appendCons anlr anr))))
		(def F b7_suffix ((s t set) (dummy p set)) wff #"E. p b7_append p s t")
		(theorem F pub b7_suffixId ((s set)) #"b7_suffix s s"
			(fresh '(eximi (!! b7_appendNil) emptySet)))
		(theorem F pub b7_suffixCons ((s t u i set)) #"b7_suffix s t -> zOp i t u -> b7_suffix s u"
			(fresh
				'(!! eex p @ exp @ mpi (!! orderedPairExists q) @ !! eximd q @ exp @ Lmpd anlr @ sylc
					b7_appendCons anll anr)))
		# H contains exactly the proved standalone segments (pre-world, call, post-world, system prefix)
		(def F b7_seg ((H class) (h a k s set) (dummy r set)) wff #"E. r (sys_record h a k s r /\ r ec. H)")
		(def F b7_cfg ((h c t set) (dummy x set)) class #"{x | sys_tail h c t x}")
		(theorem F b7_cfgAt ((h c t x set)) #"x ec. b7_cfg h c t <-> sys_tail h c t x"
			(fresh '(foldBeta @ !! exeqd v @ aneq2d opCongP)))
		(theorem F b7_cfgEx ((h c t set) (bound x set)) #"E. x x ec. b7_cfg h c t"
			'(eximi (bi2i b7_cfgAt) (!! sys_tailExists x)))
		(theorem F b7_cfgId ((h c t x y set)) #"x ec. b7_cfg h c t -> y ec. b7_cfg h c t -> x =s y"
			(fresh
				'(exp @ !! opsUse v (Lsyl (bi1i b7_cfgAt) anl) @ !! opsUse w (Lsyl (bi1i b7_cfgAt) anlr) @
					sylc opUnique (anwl anrr) (mpbird (Lsyl fOpR (sylc opUnique (anwl anrl) anrl)) anrr))))
		(def F b7_emit ((H class) (x y set) (dummy a c d h k s t u set)) wff
			#"E. h E. a E. k E. s E. c E. d E. t E. u (((b7_seg H h a k s /\ zOp a c d) /\ b7_append s t u) /\ (sys_tail k c t x /\ sys_tail h d u y))")
		(def F b7_provider ((H class) (dummy x y set)) class #"relationClass x y (b7_emit H x y)")
		(theorem F b7_emitAt ((H class) (x y set)) #"iterEdge x y (b7_provider H) <-> b7_emit H x y"
			(fresh
				'(relationAt @ exp @ !! exeqd h @ !! exeqd a @ !! exeqd k @ !! exeqd s @ !! exeqd c @ !! exeqd
					d @ !! exeqd t @ !! exeqd u @ aneq2d @ aneqd (!! exeqd v @ aneq2d (Lsyl opCongP anl))
					(!! exeqd w @ aneq2d (Lsyl opCongP anr)))))
		(def F b7_expandPart ((H class) (h c t k d u set)) wff
			#"b7_at (b7_provider H) (b7_cfg k d u) (b7_cfg h c t)")
		(def F b7_expand ((H class) (h c t k set) (dummy e set)) wff
			#"E. e (zEmpty e /\ b7_expandPart H h c t k e e)")
		(theorem F pub b7_expandId ((H class) (h c t set)) #"b7_expandPart H h c t h c t"
			(fresh '(b7_atId b7_cfgId)))
		(theorem F pub b7_expandCat ((H class) (h c t k d u j f v set))
			#"b7_expandPart H h c t k d u -> b7_expandPart H k d u j f v -> b7_expandPart H h c t j f v"
			(fresh '(Lcom12 @ ax_mp b7_cfgEx b7_atCat)))
		(define (b7-up p n) (if (= n 0) p (b7-up (list 'anwl p) (- n 1))))
		(define (b7-pr n i) (b7-up (if (= i 1) 'Lid 'anr) (- n i)))
		(define (b7-s lem eq) (list 'Lsyl lem eq))
		(define (b7-op a b c) (list 'bitrd (b7-s 'fOpL a) (list 'bitrd (b7-s 'fOpR b) (b7-s 'opCongP c))))
		(define (b7-tail a b c d) (list 'exeqd (list 'aneqd (b7-op b c 'eqidd) (b7-op a 'eqidd d))))
		(define (b7-rec a b c d e) (list 'exeqd (list 'aneqd (b7-tail b c d 'eqidd) (b7-op a 'eqidd e))))
		(define (b7-seg a b c d) (list 'exeqd (list 'aneq1d (b7-rec a b c d 'eqidd))))
		(define (b7-app a b c)
			(list 'bitrd (b7-s 'b7_appP a) (list 'bitrd (b7-s 'b7_appS b) (b7-s 'b7_appT c))))
		(define (b7-weaken vars pf)
			(if (mm1-null? vars) pf (list '!! 'opsUse (car vars) '(La1i b7_copy) (b7-weaken (cdr vars) pf))))
		(define (b7-puts vs pf)
			(if (mm1-null? vs) pf (list '!! 'put (car vs) (list 'Lcom12 (list 'exp (b7-puts (cdr vs) pf))))))
		(define (b7-wit vars pf)
			(if (mm1-null? vars) pf (list 'Lsyl (list '!! 'iex (car vars)) (b7-wit (cdr vars) pf))))
		(theorem F b7_emitI ((H class) (h a k s c d t u x y set))
			#"(((b7_seg H h a k s /\ zOp a c d) /\ b7_append s t u) /\ (sys_tail k c t x /\ sys_tail h d u y)) -> iterEdge x y (b7_provider H)"
			(mm1-proof
				(let* ((vs '(hh aa kk ss cc dd tt uu)) (eq (lambda (i) (b7-pr 9 (+ i 1)))))
					(let
						((congr
								(list 'aneqd (list 'aneqd (list 'aneqd (b7-seg (eq 1) (eq 2) (eq 3) (eq 4)) (b7-op (eq 2) (eq 5) (eq 6))) (b7-app (eq 4) (eq 7) (eq 8))) (list 'aneqd (b7-tail (eq 3) (eq 5) (eq 7) 'eqidd) (b7-tail (eq 1) (eq 6) (eq 8) 'eqidd)))))
						(fresh
							(b7-weaken vs
								(list 'Lsyl '(bi2i b7_emitAt) (b7-wit vs (list 'mpbird congr (b7-pr 9 1))))))))))
		(theorem F pub b7_expandHead ((H class) (h a k s c d t u set))
			#"b7_seg H h a k s -> zOp a c d -> b7_append s t u -> b7_expandPart H h d u k c t"
			(fresh
				'(exp @ exp @ !! iald x @ !! iald y @ exp @ exp @ sylc b7_walkSnoc (La1i b7_walkId) @ Lsyl
					b7_emitI @ iand anll (iand (Lsyl (bi1i b7_cfgAt) anlr) (Lsyl (bi1i b7_cfgAt) anr)))))
		(theorem F b7_cfgCong
			((G wff) (h c t k d u set) (a #"G -> h =s k") (b #"G -> c =s d") (f #"G -> t =s u"))
			#"G -> b7_cfg h c t = b7_cfg k d u"
			(fresh (list 'mAbsCond (b7-tail 'a 'b 'f 'eqidd))))
		(theorem F pub b7_expandNil ((H class) (h e set)) #"zEmpty e -> b7_expand H h e e h"
			(fresh
				'(!! put f @ exp @ iand (mpbird (Lsyl emptyEq anl) anr)
					(mpbird (Lsyl b7_atEqL (b7_cfgCong eqidd anl anl)) (La1i b7_expandId)))))
		(theorem F b7_cfgInject
			((G wff) (h c t k d u x y set) (eq #"G -> x =s y") (l #"G -> x ec. b7_cfg h c t")
				(r #"G -> y ec. b7_cfg k d u"))
			#"G -> (h =s k /\ c =s d /\ t =s u)"
			'(sys_tailEqD eq (Lsyl (bi1i b7_cfgAt) l) (Lsyl (bi1i b7_cfgAt) r)))
		(theorem F b7_emitNotEmpty ((H class) (x y h e t set))
			#"y ec. b7_cfg h e t -> iterEdge x y (b7_provider H) -> ~ zEmpty e"
			(fresh
				'(Lcom12 @ Lsyl
					(!! eex h2 @ !! eex a @ !! eex k @ !! eex s @ !! eex c @ !! eex d @ !! eex t2 @ !! eex u @
						exp @ mpbid
						(noteqd
							(Lsyl emptyEq
								(Lsyl anlr @ sys_tailEqD eqidd (Lsyl anrr anl) (Lsyl (bi1i b7_cfgAt) anr))))
						(Lsyl opNonEmpty (Lsyl anlr (Lsyl anl anl)))) (bi1i b7_emitAt))))
		(theorem F b7_emptyWalk ((H class) (x y h e t set))
			#"zEmpty e -> y ec. b7_cfg h e t -> b7_walk (b7_provider H) x y -> y =s x"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl b7_walkCases anr) @ eord idd @ Lcom12 @ !! eex v @ Lcom12 @ exp @
					sylc absurd (sylc b7_emitNotEmpty (Lsyl anlr anl) anrr) (Lsyl anll anl))))
		(theorem F pub b7_expandEmptyInv ((H class) (h e t k set))
			#"zEmpty e -> b7_expand H h e t k -> (h =s k /\ zEmpty t)"
			(mm1-proof
				(let* ((run '(Lmpd anr (sylc (!! b7_atUse x y) (anwll anrr) anlr))))
					(let ((same (list 'Lmpd run '(sylc b7_emptyWalk (anwll anl) anr))))
						(let ((fields (list 'b7_cfgInject same 'anr 'anlr)))
							(fresh
								`(Lcom12 (!! eex f (Lcom12 (exp (!! opsUse x (La1i b7_cfgEx) (!! opsUse y (La1i b7_cfgEx) (iand (Lsyl anll ,fields) (mpbird (Lsyl emptyEq (Lsyl anr ,fields)) (anwll anrl)))))))))))))))
		(def F b7_graph ((bound h a k s set) (P (wff h a k s)) (dummy r set)) class
			#"{r | E. h E. a E. k E. s (sys_record h a k s r /\ P)}")
		(theorem F b7_graphAt ((bound h a k s set) (P (wff h a k s)) (r set))
			#"r ec. b7_graph h a k s P <-> E. h E. a E. k E. s (sys_record h a k s r /\ P)"
			(fresh
				'(foldBeta @ !! exeqd h @ !! exeqd a @ !! exeqd k @ !! exeqd s @ aneq1d @ !! exeqd t @ aneq2d
					opCongP)))
		(theorem F pub b7_segBeta
			((bound h a k s set) (P (wff h a k s)) (i b j u set) (Q wff)
				(cong #"(h =s i /\ a =s b /\ k =s j /\ s =s u) -> (P <-> Q)"))
			#"b7_seg (b7_graph h a k s P) i b j u <-> Q"
			(mm1-proof
				(let* ((vs '(h a k s)))
					(let
						((fwd
								'(!! eex r (imp (syl5 (bi1i b7_graphAt) (!! opsElim h (!! opsElim a (!! opsElim k (!! opsElim s (exp (mpbid (Lsyl cong (sys_recordEqD anrl anl)) anrr)))))))))))
						(let ((q (b7-pr 5 1)))
							(letrec ((p (lambda (i) (b7-pr 5 (+ i 1)))))
								(let ((rec (b7-rec (p 1) (p 2) (p 3) (p 4) 'eqidd))) (let ((sub (list 'mpbird (list 'Lsyl 'cong (list 'iand (list 'iand (list 'iand (p 1) (p 2)) (p 3)) (p 4))) (b7-s 'anl q)))) (let ((inside (b7-puts vs (list 'iand (list 'mpbird rec (b7-s 'anr q)) sub)))) (fresh (list 'ibii fwd (list 'mpi '(!! sys_recordExists r) (list '!! 'eximd 'r (list 'exp (list 'iand 'anr (b7-s '(bi2i b7_graphAt) inside))))))))))))))))
		(theorem F b7_edgePair ((P class) (a b x set)) #"zOp a b x -> (x ec. P <-> iterEdge a b P)"
			(fresh
				'(ibid
					(exp @ !! put q @ exp @ iand (mpbird (Lsyl opCongP anl) anrl)
						(mpbird (Lsyl clCong anl) anrr))
					(Lcom12 @ !! eex q @ Lcom12 @ exp @ mpbid (Lsyl clCong (sylc opUnique anrl anl)) anrr))))
		(theorem F b7_zipClosed
			((P class) (bound a b c d i x y set)
				(step #"iterEdge a b P -> zOp i a c -> zOp i b d -> iterEdge c d P"))
			#"x ec. P -> iterEdge x y b7_zip -> y ec. P"
			'(syl5 (bi1i b7_zipAt) @ !! opsElim a @ !! opsElim b @ !! opsElim c @ !! opsElim d @ !! opsElim i
				@ exp @ mpbird (Lsyl b7_edgePair (Lsyl anrr anr)) @ Lmpd (Lsyl anlr anr) @ sylc step
				(mpbid (Lsyl b7_edgePair (Lsyl anrl anr)) anl) (Lsyl anll anr)))
		(theorem F pub b7_zipInd
			((P class) (p q r s set) (bound a b c d i set)
				(step #"iterEdge a b P -> zOp i a c -> zOp i b d -> iterEdge c d P"))
			#"iterEdge p q P -> b7_zipPart p q r s -> iterEdge r s P"
			(fresh
				'(exp @ !! opsUse x (La1i b7_pairEx) @ !! opsUse y (La1i b7_pairEx) @ mpbid
					(Lsyl b7_edgePair (Lsyl (bi1i b7_pairAt) anr)) @ sylc (b7_walkInd (b7_zipClosed step))
					(mpbird (Lsyl b7_edgePair (Lsyl (bi1i b7_pairAt) anlr)) (anwll anl))
					(Lmpd anr @ sylc (!! b7_atUse x y) (anwll anr) anlr))))
		(def F b7_zipLift ((a b v c d set) (dummy w set)) wff
			#"E. w (b7_zipPart a v c w /\ b7_zipPart b v d w)")
		(def F local b7_zipLiftR ((a b v set) (dummy c d set)) class
			#"relationClass c d (b7_zipLift a b v c d)")
		(theorem F b7_zipLiftAt ((a b v c d set)) #"iterEdge c d (b7_zipLiftR a b v) <-> b7_zipLift a b v c d"
			(fresh
				'(relationAt @ exp @ !! exeqd w @ aneqd (Lsyl b7_atEqR (Lsyl b7_pairEqL anl))
					(Lsyl b7_atEqR (Lsyl b7_pairEqL anr)))))
		(theorem F b7_zipLiftBase ((a b v set)) #"b7_zipLift a b v a b"
			(fresh
				'(!! put1 w @ mpbid
					(aneqd (Lsyl b7_atEqR (Lsyl b7_pairEqR eqcom)) (Lsyl b7_atEqR (Lsyl b7_pairEqR eqcom)))
					(La1i (iani b7_zipId b7_zipId)))))
		(theorem F b7_zipLiftStep ((a b v c d c2 d2 i set))
			#"b7_zipLift a b v c d -> zOp i c c2 -> zOp i d d2 -> b7_zipLift a b v c2 d2"
			(fresh
				'(!! eex w @ exp @ exp @ mpi (!! orderedPairExists w2) @ !! eximd w2 @ exp @ iand
					(sylc b7_zipCat an4l (sylc b7_zipCons anllr anr))
					(sylc b7_zipCat an3lr (sylc b7_zipCons anlr anr)))))
		(theorem F pub b7_zipFrame ((a b c d v set)) #"b7_zipPart a b c d -> b7_zipLift a b v c d"
			(fresh
				'(Lsyl (bi1i b7_zipLiftAt) @ ax_mp (ax_mp b7_zipLiftBase (bi2i b7_zipLiftAt)) @ b7_zipInd @
					exp @ exp @ Lsyl (bi2i b7_zipLiftAt) @ Lmpd anr @ sylc b7_zipLiftStep
					(Lsyl (bi1i b7_zipLiftAt) anll) anlr)))
		(theorem F pub b7_appendFrame ((s t u v set) (bound w set))
			#"b7_append s t u -> E. w (b7_append s v w /\ b7_zipPart t v u w)"
			(fresh
				'(!! eex e @ Lmpd (Lsyl b7_zipFrame anr) @ !! eximd w @ exp @ iand
					(Lsyl (!! iex e) (iand anll anrl)) anrr)))
		(def F b7_prop ((P class) (h c t set) (dummy x set)) wff #"E. x (x ec. b7_cfg h c t /\ x ec. P)")
		(theorem F b7_propAt ((P class) (h c t x set)) #"sys_tail h c t x -> (x ec. P <-> b7_prop P h c t)"
			(fresh
				'(ibid
					(exp @ !! put y @ exp @ iand (mpbird (Lsyl clCong anl) (Lsyl (bi2i b7_cfgAt) anrl))
						(mpbird (Lsyl clCong anl) anrr))
					(Lcom12 @ !! eex y @ Lcom12 @ exp @ mpbid
						(Lsyl clCong (sylc b7_cfgId anrl (Lsyl (bi2i b7_cfgAt) anl))) anrr))))
		(theorem F b7_emitClosed
			((H P class) (bound h a k s c d t u x y set)
				(step
					#"b7_prop P k c t -> b7_seg H h a k s -> zOp a c d -> b7_append s t u -> b7_prop P h d u"))
			#"x ec. P -> iterEdge x y (b7_provider H) -> y ec. P"
			'(syl5 (bi1i b7_emitAt) @ !! opsElim h @ !! opsElim a @ !! opsElim k @ !! opsElim s @ !! opsElim c
				@ !! opsElim d @ !! opsElim t @ !! opsElim u @ exp @ mpbird (Lsyl b7_propAt (Lsyl anrr anr)) @
				Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anllr anr) @ sylc step
				(mpbid (Lsyl b7_propAt (Lsyl anrl anr)) anl) (Lsyl an3l anr)))
		(theorem F pub b7_expandInd
			((H P class) (i b v j f w set) (bound h a k s c d t u set)
				(step
					#"b7_prop P k c t -> b7_seg H h a k s -> zOp a c d -> b7_append s t u -> b7_prop P h d u"))
			#"b7_prop P j f w -> b7_expandPart H i b v j f w -> b7_prop P i b v"
			(fresh
				'(!! eex x @ exp @ !! opsUse y (La1i b7_cfgEx) @ Lsyl (!! iex y) @ iand anr
					(sylc (b7_walkInd (b7_emitClosed step)) (anwl anlr)
						(Lmpd anr @ sylc (!! b7_atUse x y) anlr (anwl anll))))))
		(def F b7_frame ((H class) (k f v a b h c t set) (dummy i j set)) wff
			#"E. i E. j ((b7_zipPart f a c i /\ b7_zipPart v b t j) /\ b7_expandPart H h i j k a b)")
		(def F local b7_frameC ((H class) (k f v a b set) (dummy c h t x set)) class
			#"{x | E. h E. c E. t (sys_tail h c t x /\ b7_frame H k f v a b h c t)}")
		(theorem F b7_frameCong
			((G wff) (H class) (k f v a b h c t h2 c2 t2 set) (hh #"G -> h =s h2") (cc #"G -> c =s c2")
				(tt #"G -> t =s t2"))
			#"G -> (b7_frame H k f v a b h c t <-> b7_frame H k f v a b h2 c2 t2)"
			(fresh
				'(!! exeqd i @ !! exeqd j @ aneqd
					(aneqd (Lsyl b7_atEqR (Lsyl b7_pairEqL cc)) (Lsyl b7_atEqR (Lsyl b7_pairEqL tt)))
					(Lsyl b7_atEqR (b7_cfgCong hh eqidd eqidd)))))
		(theorem F b7_frameAt ((H class) (k f v a b x set) (bound h c t set))
			#"x ec. b7_frameC H k f v a b <-> E. h E. c E. t (sys_tail h c t x /\ b7_frame H k f v a b h c t)"
			(fresh '(foldBeta @ !! exeqd h @ !! exeqd c @ !! exeqd t @ aneq1d @ !! exeqd z @ aneq2d opCongP)))
		(theorem F b7_frameBeta ((H class) (k f v a b h c t set))
			#"b7_prop (b7_frameC H k f v a b) h c t <-> b7_frame H k f v a b h c t"
			(mm1-proof
				(let* ((vs '(hh cc tt)) (p (lambda (i) (b7-pr 4 (+ i 1)))))
					(let ((g '(sys_tailEqD eqidd anrl (Lsyl (bi1i b7_cfgAt) anl))))
						(let
							((fwd `(!! eex x (imp (syl5 (bi1i b7_frameAt) (!! opsElim hh (!! opsElim cc (!! opsElim tt (exp (mpbid (b7_frameCong (Lsyl anll ,g) (Lsyl anlr ,g) (Lsyl anr ,g)) anrr))))))))))
							(let
								((back (b7-puts vs (list 'iand (list 'mpbird (b7-tail (p 1) (p 2) (p 3) 'eqidd) (b7-s '(bi1i b7_cfgAt) (b7-s 'anr (b7-pr 4 1)))) (list 'mpbird (list 'b7_frameCong (p 1) (p 2) (p 3)) (b7-s 'anl (b7-pr 4 1)))))))
								(fresh (list 'ibii fwd (list 'mpi '(!! b7_cfgEx x) (list '!! 'eximd 'x (list 'exp (list 'iand 'anr (b7-s '(bi2i b7_frameAt) back)))))))))))))
		(theorem F b7_frameBase ((H class) (k f v a b set)) #"b7_frame H k f v a b k f v"
			(fresh
				'(!! put1 i @ !! put j @ Lcom12 @ exp @ iand
					(iand (mpbird (Lsyl b7_atEqR (Lsyl b7_pairEqR anl)) (La1i b7_zipId))
						(mpbird (Lsyl b7_atEqR (Lsyl b7_pairEqR anr)) (La1i b7_zipId)))
					(mpbird (Lsyl b7_atEqR (b7_cfgCong eqidd anl anr)) (La1i b7_expandId)))))
		(theorem F b7_frameStep ((H class) (k f v a b h z l s c d t u set))
			#"b7_frame H k f v a b l c t -> b7_seg H h z l s -> zOp z c d -> b7_append s t u -> b7_frame H k f v a b h d u"
			(mm1-proof
				(let* ((p (lambda (i) (b7-pr 6 i))))
					(let ((cz (b7-s 'anll (p 1))))
						(let ((tz (b7-s 'anlr (p 1))))
							(let ((ex (b7-s 'anr (p 1))))
								(let ((cz2 (list 'sylc 'b7_zipCat cz (list 'sylc 'b7_zipCons (p 3) (p 5))))) (let ((tz2 (list 'sylc 'b7_zipCat tz (b7-s 'anr (p 6))))) (let ((single (list 'Lmpd (b7-s 'anl (p 6)) (list 'sylc 'b7_expandHead (p 2) (p 5))))) (let ((out (list 'iand (list 'iand cz2 tz2) (list 'sylc 'b7_expandCat single ex)))) (fresh `(!! eex i (!! eex j (exp (exp (exp (!! opsUse m (La1i (! orderedPairExists z i m)) (!! opsUse n (Lsyl (! b7_appendFrame s t u j n) anlr) (Lsyl (!! iex m) (Lsyl (!! iex n) ,out))))))))))))))))))))
		(theorem F pub b7_expandFrame ((H class) (h c t k f v a b set))
			#"b7_expandPart H h c t k f v -> b7_frame H k f v a b h c t"
			(fresh
				'(Lsyl (bi1i b7_frameBeta) @ ax_mp (ax_mp b7_frameBase (bi2i b7_frameBeta)) @ b7_expandInd @
					exp @ exp @ exp @ Lsyl (bi2i b7_frameBeta) @ Lmpd anr @ Lmpd anlr @ sylc b7_frameStep
					(Lsyl (bi1i b7_frameBeta) an3l) anllr)))
		# Two independently completed expansions compose, constructing both standalone concatenations
		(theorem F pub b7_expandAppend ((H class) (h c t k d u l set) (bound i j set))
			#"b7_expand H h c t k -> b7_expand H k d u l -> E. i E. j ((b7_append c d i /\ b7_append t u j) /\ b7_expand H h i j l)"
			(fresh
				'(!! eex e @ Lcom12 @ !! eex f @ Lcom12 @ exp @ Lmpd (Lsyl b7_expandFrame anlr) @ !! eximd i @
					!! eximd j @ exp @ iand
					(iand (Lsyl (!! iex e) (iand (anwl anll) (Lsyl anll anr)))
						(Lsyl (!! iex e) (iand (anwl anll) (Lsyl anlr anr))))
					(Lsyl (!! iex f) @ iand (anwl anrl) (sylc b7_expandCat anrr (anwl anrr))))))
		(theorem F b7_cfgRun ((H class) (h c t k d u x y set))
			#"x ec. b7_cfg k d u -> y ec. b7_cfg h c t -> b7_walk (b7_provider H) x y -> b7_expandPart H h c t k d u"
			(fresh
				'(exp @ exp @ !! iald p @ !! iald q @ exp @ exp @ mpbid
					(bitrd (Lsyl b7_walkL (sylc b7_cfgId an4l anlr)) (Lsyl b7_walkR (sylc b7_cfgId an3lr anr)))
					anllr)))
		(def F b7_afterHead ((H class) (h i c u j set) (dummy k s t set)) wff
			#"E. k E. s E. t ((b7_seg H h i k s /\ b7_append s t u) /\ b7_expand H k c t j)")
		(theorem F b7_headBody
			((H class) (h i c d u j x y v set) (bound e h2 a k s c2 d2 t u2 set)
				(G (wff e h2 a k s c2 d2 t u2)) (ge #"G -> zEmpty e") (gx #"G -> x ec. b7_cfg j e e")
				(gy #"G -> y ec. b7_cfg h d u") (gc #"G -> zOp i c d")
				(gv #"G -> b7_walk (b7_provider H) x v")
				(g
					#"G -> ((b7_seg H h2 a k s /\ zOp a c2 d2) /\ b7_append s t u2) /\ (sys_tail k c2 t v /\ sys_tail h2 d2 u2 y)"))
			#"G -> b7_afterHead H h i c u j"
			(mm1-proof
				(let* ((cs '(sys_tailEqD eqidd (Lsyl anrr g) (Lsyl (bi1i b7_cfgAt) gy))))
					(let ((op (list 'sys_pairEqD (b7-s 'anlr cs) '(Lsyl anlr (Lsyl anl g)) 'gc)))
						(let
							((seg (list 'mpbid (b7-seg (b7-s 'anll cs) (b7-s 'anl op) 'eqidd 'eqidd) '(Lsyl an3l g))))
							(let ((app (list 'mpbid (b7-s 'b7_appT (b7-s 'anr cs)) '(Lsyl anlr g))))
								(let ((run (list 'Lmpd 'gv (list 'sylc 'b7_cfgRun 'gx (list 'mpbid (b7-s 'tagElt (list 'b7_cfgCong 'eqidd (b7-s 'anr op) 'eqidd)) '(Lsyl (bi2i b7_cfgAt) (Lsyl anrl g))))))) (fresh (b7-wit '(k s t) (list 'iand (list 'iand seg app) (b7-wit '(e) (list 'iand 'ge run))))))))))))
		(theorem F pub b7_expandHeadInv ((H class) (h i c d u j set))
			#"zOp i c d -> b7_expand H h d u j -> b7_afterHead H h i c u j"
			(mm1-proof
				(let* ((p (lambda (n i) (b7-pr n i))))
					(let ((run '(Lmpd anr (sylc (!! b7_atUse x y) (anwll anrr) anlr))))
						(let ((fields '(b7_cfgInject anr (anwl anr) (anwl anlr))))
							(let
								((zero (list 'exp (list 'sylc 'absurd (b7-s 'opNonEmpty (b7-up 'anl 3)) (list 'mpbird (b7-s 'emptyEq (b7-s 'anlr fields)) (b7-up 'anrl 3))))))
								(let ((next (list '!! 'b7_headBody 'e 'hh 'aa 'kk 'ss 'cc 'dd 'tt 'uu (b7-up 'anrl 4) (b7-up 'anr 3) (b7-up 'anr 2) (b7-up 'anl 4) '(anwl anrl) 'anr))) (let ((elim `(Lmpd (Lsyl (bi1i b7_emitAt) anrr) (!! opsElim hh (!! opsElim aa (!! opsElim kk (!! opsElim ss (!! opsElim cc (!! opsElim dd (!! opsElim tt (!! opsElim uu (exp ,next)))))))))))) (fresh `(Lcom12 (!! eex e (Lcom12 (exp (!! opsUse x (La1i b7_cfgEx) (!! opsUse y (La1i b7_cfgEx) (Lmpd (Lsyl b7_walkCases ,run) (eord ,zero (!! opsElim v (exp ,elim)))))))))))))))))))))
