(define-library (R3.1.3 top rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top judge) F) R3.1.3/top/judge:)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/rules"))
		(import-unit F R3.1.3/top/judge:F)
		(theorem F tm_one () #"ms mz = u1"
			'(ax_mp (! mEqId mz) (mEqTrd (opsSym (bkS_nadd1 (La1i pZeroNat))) (Dadd01 (La1i bkS_su1Nat)))))
		(theorem F tm_glenCong ((L J M G G2 class)) #"G = G2 -> (bk_glen L J M G <-> bk_glen L J M G2)" (proof (by cong)))
		# A node that is no branch is a group of 1
		(theorem F tm_gokMid ((L D J M class)) #"p4c_midOk L D J M mz -> tm_gok L D J M"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) `(iand orl
				(!! opsUse g (Lsyl (!! eximi g anr) (La1i bkS_su1Nat)) @ Lsyl (!! iex g) @ iand
					(mpbird (Lsyl tm_glenCong anr) (Lsyl orl (iand (Lsyl p4cL_midNotBr anl) (La1i mEqId))))
					(mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 1 64)))))))
		(theorem F tm_pos ((T class)) #"pNat T -> paLT mz T -> ~ paLT T u1"
			'(exp @ mpbid (Lsyl (noteqd ordLtCongR) (La1i tm_one)) @ Lmpd
				(imp @ con2d @ exp @ mpbird (noteqd (Lsyl ordLtCongR anr)) (La1i (ordIrrefl pZeroNat)))
				(bkS_Tsyl3 tm_from anl (La1i pZeroNat) (Lsyl ordZeroLeast anl))))
		(theorem F tm_armBall ((L D J M G class) (bound t set))
			#"tm_armAll L D J M u1 G -> A. t (word_below G t -> paLT mz t -> (ms t = G /\ p4c_endOk L J M t) \/ (paLT (ms t) G /\ p4c_midOk L D J M t))"
			'(!! iald t @ exp @ exp @ Lmpd (sylc tm_pos (word_belowNat anlr) anr) (Lmpd anlr (Lsyl (!! eal t) anll))))
		(theorem F tm_armGlen ((L D J M G class)) #"bk_isBr (bk_node L J M mz) -> pNat G -> tm_armAt L D J M u1 G -> bk_glen L J M G"
			'(exp @ exp @ Lsyl orr @ iand anll @ iand (iand anlr (Lsyl anll anr)) @ iand
				(Lmpd (Lsyl anlr anr) (!! eximd t @ a1i @ iand anlr (Lsyl p4cL_endOkEnd anr)))
				(!! iald t @ exp @ exp @ Lmpd (Lmpd anr (Lmpd anlr (Lsyl (!! eal t) (Lsyl (!! tm_armBall t) (Lsyl (Lsyl anr anr) anll))))) @
					a1i @ eori (Lsyl orl (Lsyl orl anl)) (Lsyl (eori (Lsyl orl orr) orr) (Lsyl p4cL_midKind anr)))))
		(theorem F tm_brEx ((G wff) (N X B C class) (bound x b c set) (P (wff x)) (Q wff) (hs #"G -> (ir_isSet X /\ ir_isSet B) /\ ir_isSet C")
				(hn #"G -> N = ir_br X B C") (hp #"G -> x = X -> P") (hq #"G -> Q"))
			#"G -> E. x E. b E. c ((N = ir_br x b c /\ P) /\ Q)"
			'(!! tm_exI x (Lsyl anll hs) @ !! tm_exI b (Lsyl anlr (Lsyl hs anl)) @ !! tm_exI c (Lsyl anr (Lsyl hs anll)) @
				iand (iand (tm_headCong anllr anlr anr (Lsyl hn (Lsyl anll anl))) (Lsyl (imp hp) anll)) (Lsyl hq (Lsyl anll anl))))
		(define (by-sets lem)
			`(exp @ !! opsUse x (Lsyl anll anl) @ !! opsUse b (Lsyl anlr anll)
				(!! opsUse c (Lsyl anr an3l) ,(lem '(tm_headCong anllr anlr anr (Lsyl anr (Lsyl anll anl)))))))
		(theorem F tm_isBr ((N X B C class)) #"(ir_isSet X /\ ir_isSet B) /\ ir_isSet C -> N = ir_br X B C -> bk_isBr N"
			(by-sets (lambda (h) `(Lsyl (!! iex x) @ Lsyl (!! iex b) @ Lsyl (!! iex c) ,h))))
		(theorem F tm_brNotOp ((N X B C class)) #"(ir_isSet X /\ ir_isSet B) /\ ir_isSet C -> N = ir_br X B C -> ~ bk_isOp N"
			(by-sets (lambda (h) `(Lsyl bkS_notOpBr ,h))))
		(theorem F tm_effNotOp ((N F A K class)) #"(ir_isSet F /\ ir_isSet A) /\ ir_isSet K -> N = ir_eff F A K -> ~ bk_isOp N"
			(by-sets (lambda (h) `(Lsyl bkS_notOpEff ,h))))
		# A branch on a typed index whose group is a supported arm
		(theorem F tm_gokBr ((L D J M X B C W S class) (hS #"pAdd u2 W = S") (nS #"pNat S") (lS #"paLT S bk_fs"))
			#"(ir_isSet X /\ ir_isSet B) /\ ir_isSet C -> bk_node L J M mz = ir_br X B C -> p4c_arg L J M mz X (ir_tWord ir_w1) -> ~ paLT bk_fs (bk_en L J M mz) -> tm_arm L D J M u1 W -> tm_gok L D J M"
			(let
				((gl '(bkS_Tsyl3 tm_armGlen (sylc tm_isBr (Lsyl an4l anl) (Lsyl an3lr anl)) (Lsyl anll anr) (Lsyl anr anr))))
				(with-dummies ()
					`(exp @ exp @ exp @ exp @ Lmpd anr @ !! sem_eexd g @ exp @ iand
						(Lsyl orr @ !! tm_brEx x b c (Lsyl an4l anl) (Lsyl an3lr anl) (exp @ mpbird (Lsyl p4cS_fargCong anr) (Lsyl (Lsyl anllr anl) anl))
							(iand (Lsyl anlr anl) (Lsyl (!! iex g) (iand ,gl (Lsyl (!! tm_armBall t) (Lsyl (Lsyl anr anr) anr))))))
						(Lsyl (!! iex g) (iand ,gl
							(bkS_Tsyl3 ordTrans (Lsyl anll anr)
								(mpbid (La1i (ordLtCongR (Teqtr (Taddeq1 (Teqtr (Tsuceq (Teqcom tm_one)) bkL_u2e)) hS))) (Lsyl anlr anr)) (La1i lS))))))))
		# Every position with the operation `F A` in the environment `G` is supported and gives a `Y`
		(def F local tm_opAt ((L D J G F A Y M T class) (dummy k set)) wff
			#"A. k (bk_node L J M T = ir_op F A k -> paLT (bk_en L J M T) bk_fs -> tm_env L D J M T G -> p4c_midOk L D J M T /\ (p4c_resTy (bk_node L J M T) Y /\ (Y = ir_tMem ir_w64 -> tm_mem D (bk_node L J M T))))")
		(def F local tm_op ((L D J G F A Y class) (dummy m t set)) wff
			#"(ir_isSet F /\ ir_isSet A) /\ A. m A. t (pNat m -> pNat t -> tm_opAt L D J G F A Y m t)")
		# Every position with the effect `F A` in the environment `G` is supported
		(def F local tm_effAt ((L D J G F A M T class) (dummy k set)) wff
			#"A. k (bk_node L J M T = ir_eff F A k -> tm_env L D J M T G -> p4c_midOk L D J M T)")
		(def F local tm_eff ((L D J G F A class) (dummy m t set)) wff
			#"(ir_isSet F /\ ir_isSet A) /\ A. m A. t (pNat m -> pNat t -> tm_effAt L D J G F A m t)")
		# Every position with the terminator `X` and `N` results of the types `G` is supported
		(def F local tm_endAt ((L D J N G X M T class)) wff
			#"bk_node L J M T = X -> bk_en L J M T = N -> tm_env L D J M T G -> p4c_endOk L J M T")
		(def F local tm_end ((L D J N G X class) (dummy m t set)) wff
			#"ir_isSet X /\ A. m A. t (pNat m -> pNat t -> tm_endAt L D J N G X m t)")
		# From every position with the tree `X` and `N` results of the types `G`, all nodes are supported and fewer than `W`
		(def F local tm_spAt ((L D J N G X W M class)) wff
			#"bk_node L J M mz = X -> bk_en L J M mz = N -> tm_env L D J M mz G -> tm_tail L D J M W")
		(def F local tm_sp ((L D J N G X W class) (dummy m set)) wff
			#"ir_isSet X /\ A. m (pNat m -> tm_spAt L D J N G X W m)")
		# The same inside a group
		(def F local tm_arAt ((L D J N G X W M T class)) wff
			#"bk_node L J M T = X -> bk_en L J M T = N -> tm_env L D J M T G -> tm_arm L D J M T W")
		(def F local tm_ar ((L D J N G X W class) (dummy m t set)) wff
			#"ir_isSet X /\ A. m A. t (pNat m -> pNat t -> tm_arAt L D J N G X W m t)")
		(theorem F tm_inst2 ((M T class) (bound m t set) (P (wff m t)) (Q wff) (c #"m = M /\ t = T -> (P <-> Q)"))
			#"A. m A. t (pNat m -> pNat t -> P) -> pNat M -> pNat T -> Q"
			'(Lsyl (!! bkK_al2ex m) @ !! alimi m @ Lcom12 @ syl6 (!! bkK_al2ex t) @ !! alimd t @ exp @ exp @
				mpbid (Lsyl c (iand (Lsyl anr anll) anrr)) @ Lmpd (Lsyl indNatCv anrl) @ Lmpd (Lsyl indNatCv (Lsyl anl anll)) anlr))
		(theorem F tm_inst1 ((M class) (bound m set) (P (wff m)) (Q wff) (c #"m = M -> (P <-> Q)")) #"A. m (pNat m -> P) -> pNat M -> Q"
			'(Lsyl (!! bkK_al2ex m) @ !! alimi m @ exp @ mpbid (Lsyl c anrr) @ Lmpd (Lsyl indNatCv anrl) anl))
		(theorem F tm_spC ((L D J N G X W M M2 class)) #"M = M2 -> (tm_spAt L D J N G X W M <-> tm_spAt L D J N G X W M2)" (proof (by cong)))
		(theorem F tm_arC ((L D J N G X W M T M2 T2 class)) #"M = M2 /\ T = T2 -> (tm_arAt L D J N G X W M T <-> tm_arAt L D J N G X W M2 T2)" (proof (by cong)))
		(theorem F tm_effC ((L D J G F A M T M2 T2 class)) #"M = M2 /\ T = T2 -> (tm_effAt L D J G F A M T <-> tm_effAt L D J G F A M2 T2)" (proof (by cong)))
		(theorem F tm_opC ((L D J G F A Y M T M2 T2 class)) #"M = M2 /\ T = T2 -> (tm_opAt L D J G F A Y M T <-> tm_opAt L D J G F A Y M2 T2)" (proof (by cong)))
		(theorem F tm_endC ((L D J N G X M T M2 T2 class)) #"M = M2 /\ T = T2 -> (tm_endAt L D J N G X M T <-> tm_endAt L D J N G X M2 T2)" (proof (by cong)))
		(theorem F tm_spUse ((L D J N G X W M class)) #"tm_sp L D J N G X W -> pNat M -> tm_spAt L D J N G X W M"
			(with-dummies (aux1) '(Lsyl (tm_inst1 tm_spC) anr)))
		(theorem F tm_arUse ((L D J N G X W M T class)) #"tm_ar L D J N G X W -> pNat M -> pNat T -> tm_arAt L D J N G X W M T"
			(with-dummies (aux1 aux2) '(Lsyl (tm_inst2 tm_arC) anr)))
		(theorem F tm_effInst ((L D J G F A M T class)) #"tm_eff L D J G F A -> pNat M -> pNat T -> tm_effAt L D J G F A M T"
			(with-dummies (aux1 aux2) '(Lsyl (tm_inst2 tm_effC) anr)))
		(theorem F tm_effUse ((L D J G F A K M T class))
			#"tm_eff L D J G F A -> pNat M -> pNat T -> ir_isSet K -> bk_node L J M T = ir_eff F A K -> tm_env L D J M T G -> p4c_midOk L D J M T"
			(with-dummies ()
				(bkE 4 '(!! opsUse k anr @ exp @ Lmpd (tm_headCong (La1i mEqId) (La1i mEqId) anlr anr) @ Lsyl (!! eal k) @
					Lsyl (bkS_Tsyl3 tm_effInst an3l anllr anlr) (Lsyl anl anl)))))
		(theorem F tm_opInst ((L D J G F A Y M T class)) #"tm_op L D J G F A Y -> pNat M -> pNat T -> tm_opAt L D J G F A Y M T"
			(with-dummies (aux1 aux2) '(Lsyl (tm_inst2 tm_opC) anr)))
		(theorem F tm_opUse ((L D J G F A Y K M T class))
			#"tm_op L D J G F A Y -> pNat M -> pNat T -> ir_isSet K -> bk_node L J M T = ir_op F A K -> paLT (bk_en L J M T) bk_fs -> tm_env L D J M T G -> p4c_midOk L D J M T /\ (p4c_resTy (bk_node L J M T) Y /\ (Y = ir_tMem ir_w64 -> tm_mem D (bk_node L J M T)))"
			(with-dummies ()
				(bkE 4 '(!! opsUse k anr @ exp @ Lmpd (tm_headCong (La1i mEqId) (La1i mEqId) anlr anr) @ Lsyl (!! eal k) @
					Lsyl (bkS_Tsyl3 tm_opInst an3l anllr anlr) (Lsyl anl anl)))))
		# A tree with an operation, an effect, a terminator or a branch in front, on a spine and in a group
		(theorem F tm_nodeSet ((F A K C class) (hC #"ir_isSet C")) #"(ir_isSet F /\ ir_isSet A) /\ ir_isSet K -> ir_isSet (ir_pair C (ir_pair F (ir_pair A K)))"
			'(Lsyl (ir_pairIsSet hC) @ sylc ir_pairIsSet anll @ sylc ir_pairIsSet anlr anr))
		(theorem F tm_tailCong ((L D J M W W2 class)) #"W = W2 -> (tm_tail L D J M W <-> tm_tail L D J M W2)" (proof (by cong)))
		(theorem F tm_armCong ((L D J M T W W2 class)) #"W = W2 -> (tm_arm L D J M T W <-> tm_arm L D J M T W2)" (proof (by cong)))
		(theorem F tm_effSets ((L D J G F A class)) #"tm_eff L D J G F A -> ir_isSet F /\ ir_isSet A" (with-dummies (aux1 aux2) 'anl))
		(theorem F tm_opSets ((L D J G F A Y class)) #"tm_op L D J G F A Y -> ir_isSet F /\ ir_isSet A" (with-dummies (aux1 aux2) 'anl))
		(theorem F tm_spSet ((L D J N G X W class)) #"tm_sp L D J N G X W -> ir_isSet X" (with-dummies (aux1) 'anl))
		(theorem F tm_arSet ((L D J N G X W class)) #"tm_ar L D J N G X W -> ir_isSet X" (with-dummies (aux1 aux2) 'anl))
		(theorem F tm_endSet ((L D J N G X class)) #"tm_end L D J N G X -> ir_isSet X" (with-dummies (aux1 aux2) 'anl))
		# the conclusion of `tm_opUse` at the position given by the last of `n` antecedents, with the naturals `nm` and `nt`
		(define (op-use n nm nt kid)
			`(Lmpd anr (Lmpd (mpbird (Lsyl word_ltCongL anlr) (La1i lN)) (Lmpd anllr (Lmpd (Lsyl ,kid ,(bkA n 1))
				(bkS_Tsyl3 tm_opUse (Lsyl ho ,(bkA n 1)) ,nm ,nt))))))
		# the rules on a spine and in a group: binders, the positions, the lemmas of the next position and of the tail
		(define spine
			(list 5 (lambda (p) `(!! iald m @ exp ,p)) (bkA 5 2) '(La1i pZeroNat)
				(lambda (s t lem) (if lem `(sylc ,s an3lr ,lem) `(Lsyl ,s an3lr)))
				'(sylc tm_spUse (Lsyl hk an4l) (Lsyl pSuccNat an3lr)) 'tm_tailS 'tm_gokMid 'tm_tailCong '(Lsyl tm_spSet hk)))
		(define group
			(list 6 (lambda (p) `(!! iald m @ !! iald t @ exp @ exp ,p)) (bkA 6 2) (bkA 6 3)
				(lambda (s t lem) (if lem `(bkS_Tsyl3 ,t ,(bkA 6 2) an3lr ,lem) `(sylc ,t ,(bkA 6 2) an3lr)))
				`(bkS_Tsyl3 tm_arUse (Lsyl hk ,(bkA 6 1)) ,(bkA 6 2) (Lsyl pSuccNat an3lr)) 'tm_armS 'Lid 'tm_armCong '(Lsyl tm_arSet hk)))
		(define (rule where node-set head parts)
			(apply
				(lambda (n quants nm nt next use tail gok cong kid)
					(define sets `(iand (Lsyl ,head ho) ,kid))
					(parts n nm nt next kid `(Lsyl ,sets ,(bkA n 1))
						(lambda (mid env en node)
							`(iand (Lsyl (tm_nodeSet ,node-set) ,sets)
								,(quants
									`(exp @ exp @ exp @ Lmpd (Lmpd ,env (Lmpd ,en (Lmpd (Lmpd anllr ,node) ,use)))
										(syl6 (bi1i (,cong eW)) (bkS_Tsyl3 ,tail ,(if (eq? n 5) nm nt) (La1i nW) (Lsyl ,gok ,mid)))))))))
				where))
		(define (op-rule where)
			(rule where 'ir_czIsSet 'tm_opSets
				(lambda (n nm nt next kid st done)
					(let* ((use (op-use n nm nt kid)) (res `(Lsyl anl (Lsyl anr ,use))))
						(done `(Lsyl anl ,use) `(Lmpd (Lsyl anr (Lsyl anr ,use)) (Lmpd ,res ,(next '(tm_envOpS hG hY) '(tm_envOpT hG hY) 'anr)))
							`(mEqTrd ,(next 'bkS_enOpS 'bkS_enOpT `(Lsyl p4cS_nresOp ,res)) (mEqTrd (Tsuceqd anlr) (La1i eN)))
							`(Lmpd ,(if (eq? n 5) nm nt) ,(if (eq? n 5) `(Lsyl tm_nextOpS ,st) `(sylc tm_nextOpT ,st ,nm))))))))
		(define (eff-rule where)
			(rule where 'ir_catS1 'tm_effSets
				(lambda (n nm nt next kid st done)
					(let* ((no `(sylc tm_effNotOp ,st anllr)))
						(done `(Lmpd anr (Lmpd anllr (Lmpd (Lsyl ,kid ,(bkA n 1)) (bkS_Tsyl3 tm_effUse (Lsyl ho ,(bkA n 1)) ,nm ,nt))))
							`(Lmpd anr ,(next 'tm_envKeepS 'tm_envKeepT no)) `(mEqTrd ,(next 'bkS_enKeepS 'bkS_enKeepT no) anlr)
							`(Lmpd ,(if (eq? n 5) nm nt) ,(if (eq? n 5) `(Lsyl tm_nextEffS ,st) `(sylc tm_nextEffT ,st ,nm))))))))
		(theorem F tm_spOp
			((P wff) (L D J N G F A K Y N2 W W2 class) (hG #"ir_isSet G") (hY #"ir_isSet Y") (eN #"ms N = N2") (lN #"paLT N bk_fs") (nW #"pNat W") (eW #"ms W = W2")
				(ho #"P -> tm_op L D J G F A Y") (hk #"P -> tm_sp L D J N2 (ir_pair Y G) K W"))
			#"P -> tm_sp L D J N G (ir_op F A K) W2"
			(op-rule spine))
		(theorem F tm_arOp
			((P wff) (L D J N G F A K Y N2 W W2 class) (hG #"ir_isSet G") (hY #"ir_isSet Y") (eN #"ms N = N2") (lN #"paLT N bk_fs") (nW #"pNat W") (eW #"ms W = W2")
				(ho #"P -> tm_op L D J G F A Y") (hk #"P -> tm_ar L D J N2 (ir_pair Y G) K W"))
			#"P -> tm_ar L D J N G (ir_op F A K) W2"
			(op-rule group))
		(theorem F tm_spEff
			((P wff) (L D J N G F A K W W2 class) (nW #"pNat W") (eW #"ms W = W2") (ho #"P -> tm_eff L D J G F A") (hk #"P -> tm_sp L D J N G K W"))
			#"P -> tm_sp L D J N G (ir_eff F A K) W2"
			(eff-rule spine))
		(theorem F tm_arEff
			((P wff) (L D J N G F A K W W2 class) (nW #"pNat W") (eW #"ms W = W2") (ho #"P -> tm_eff L D J G F A") (hk #"P -> tm_ar L D J N G K W"))
			#"P -> tm_ar L D J N G (ir_eff F A K) W2"
			(eff-rule group))
		(theorem F tm_endInst ((L D J N G X M T class)) #"tm_end L D J N G X -> pNat M -> pNat T -> tm_endAt L D J N G X M T"
			(with-dummies (aux1 aux2) '(Lsyl (tm_inst2 tm_endC) anr)))
		(define (end-rule where set cong tail)
			(apply
				(lambda (n quants nm nt . rest)
					`(iand (Lsyl tm_endSet h)
						,(quants `(exp @ exp @ exp @ mpbid (La1i (,cong tm_one)) @ sylc ,tail ,(if (eq? n 5) nm nt)
							(Lmpd anr (Lmpd anlr (Lmpd anllr (bkS_Tsyl3 tm_endInst (Lsyl h ,(bkA n 1)) ,nm ,nt))))))))
				where))
		(theorem F tm_spEnd ((P wff) (L D J N G X class) (h #"P -> tm_end L D J N G X")) #"P -> tm_sp L D J N G X u1"
			(end-rule spine 'tm_endSet 'tm_tailCong 'tm_tailZ))
		(theorem F tm_arEnd ((P wff) (L D J N G X class) (h #"P -> tm_end L D J N G X")) #"P -> tm_ar L D J N G X u1"
			(end-rule group 'tm_endSet 'tm_armCong 'tm_armZ))
		(theorem F tm_armCongT ((L D J M T T2 W class)) #"T = T2 -> (tm_arm L D J M T W <-> tm_arm L D J M T2 W)" (proof (by cong)))
		(theorem F tm_spBr
			((P wff) (L D J N G X B C Wb S W W2 class) (hX #"tm_at G X (ir_tWord ir_w1)") (lN #"~ paLT bk_fs N")
				(hS #"pAdd u2 Wb = S") (nS #"pNat S") (lS #"paLT S bk_fs") (nW #"pNat W") (eW #"ms W = W2")
				(hb #"P -> tm_ar L D J N G B Wb") (hk #"P -> tm_sp L D J N G C W"))
			#"P -> tm_sp L D J N G (ir_br X B C) W2"
			(let*
				((sets '(iand (iand (La1i (tm_atX hX)) (Lsyl tm_arSet hb)) (Lsyl tm_spSet hk))) (st `(Lsyl ,sets an4l)) (nm 'an3lr)
					(no `(sylc tm_brNotOp ,st anllr)))
				`(iand (Lsyl (tm_nodeSet (ir_pairIsSet ir_czIsSet ir_catS1)) ,sets)
					(!! iald m @ exp @ exp @ exp @ exp @ Lmpd
						(Lmpd (Lmpd anr (sylc tm_envKeepS ,nm ,no)) (Lmpd (mEqTrd (sylc bkS_enKeepS ,nm ,no) anlr)
							(Lmpd (Lmpd anllr (sylc tm_nextElse ,st ,nm)) (sylc tm_spUse (Lsyl hk an4l) (Lsyl pSuccNat ,nm)))))
						(syl6 (bi1i (tm_tailCong eW)) (bkS_Tsyl3 tm_tailS ,nm (La1i nW)
							(Lmpd
								(mpbid (La1i (tm_armCongT tm_one))
									(Lmpd (Lmpd anr (bkS_Tsyl3 tm_envKeepT ,nm (La1i pZeroNat) ,no)) (Lmpd (mEqTrd (bkS_Tsyl3 bkS_enKeepT ,nm (La1i pZeroNat) ,no) anlr)
										(Lmpd (mEqTrd (La1i (bkS_nCongT tm_one)) (Lmpd anllr (sylc tm_nextThen ,st ,nm)))
											(bkS_Tsyl3 tm_arUse (Lsyl hb an4l) ,nm (La1i (pSuccNat pZeroNat)))))))
								(Lmpd (mpbird (noteqd (Lsyl ordLtCongR anlr)) (La1i lN)) (Lmpd (sylc tm_atArg anr (La1i hX)) (Lmpd anllr (Lsyl (tm_gokBr hS nS lS) ,st)))))))))))
		# A signature of `K` value types
		(def F local tm_sig ((S K class) (dummy n y set)) wff
			#"(ir_isSet S /\ bk_list S K) /\ A. n A. y (pNat n -> bk_nth S n y -> bk_valTy y)")))
