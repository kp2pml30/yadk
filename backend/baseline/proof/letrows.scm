# Rows of rank 0 whose result goes to a register that `take` frees, by emitrows.scm: what they have in common in front of their own code and behind it
#
# Sr are the registers in front of the row, OP is its op and Cx its new name. The steps are for a chain of `add-emit-run`, whose text is `bl_op Sr OP`
#   (opened IS NEXT)                       the text is that of `bl_spill` for the name that leaves and then that of the op, IS a theorem without premises, `bl_op Sr OP = bl_let Sr OP`
#   (inner IS NEXT)                        the op's own text is another one, by the theorem IS; to be used behind `taking`
#   (taking BACK NEXT)                     the call of `take`; BACK is the first way behind it. The places are `abl_left Sr` then, and the register is `abl_next Sr`
#   (giving BACK NEW WIDTH AFTER SETS)     the call of `given`, `next` and the end: (NEW STATE) proves `blt_isName Cx`, (WIDTH STATE) that the width is a number below 256, AFTER is
#                                          the theorem `bl_after Sr Cx OP = bl_take Sr Cx`, and SETS that the state and the widths behind it are sets
#                                          IS and AFTER may also be procedures from the state to a proof
#   (next-reg STATE)                      `abl_num (abl_next Sr)`, and (named-left STATE P) from P, that Y is a name, `blr_named (abl_left Sr) Y`
(define-library (backend baseline proof letrows)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof links) name-at)
		(only (backend baseline proof bundles) bundled)
		(only (backend baseline proof chains) via-way via-turn returned retext replace requeue has)
		(only (backend baseline proof anychains) relabel)
		(only (backend baseline proof takes) take-contract given-contract)
		(only (backend baseline proof rowchains) finish-row)
		(only (backend baseline proof emitrows) ended)
		(prefix (only (backend baseline proof known) F) backend/baseline/proof/known:)
		(prefix (only (backend baseline proof openedrows) F) backend/baseline/proof/openedrows:)
		(prefix (only (backend baseline proof takes) F) backend/baseline/proof/takes:)
		(prefix (only (backend baseline proof emitrows) F) backend/baseline/proof/emitrows:))
	(export F opened inner taking giving next-reg named-left)
	(begin
		(define F (unit "backend/baseline/proof/letrows"))
		(import-unit F backend/baseline/proof/known:F)
		(import-unit F backend/baseline/proof/openedrows:F)
		(import-unit F backend/baseline/proof/takes:F)
		(import-unit F backend/baseline/proof/emitrows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# --The word of a place whose width is known
		(define (pair-is x v w) (str "(pr " x " " v #" e. D /\ pr " x " " w " e. D -> " v " = " w ")"))
		(theorem F blr_singlePairC ((D X V W class) (x z w set)) (str #"x = X /\ (z = V /\ w = W) -> (" (pair-is "x" "z" "w") " <-> " (pair-is "X" "V" "W") ")") (proof (by congr)))
		(theorem F blr_singlePair ((D X V W class) (bound x z w set) (hX "xSet X") (hV "xSet V") (hW "xSet W")) (str "blr_single D -> " (pair-is "X" "V" "W"))
			`(!! opsUse x (La1i hX) (!! opsUse z (La1i hV) (!! opsUse w (La1i hW) (mpbid (Lsyl blr_singlePairC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (!! eal w) (Lsyl (!! eal z) (Lsyl (!! eal x) (Lsyl (!! blr_singleAll x z w) ,(up 3))))))))))
		(define (word t) (str "(pAdd " t " (pAdd (pMul u100 W) (pMul u10000 G)))"))
		(define (wide-text t) (str "((pNat " t #" /\ paLT " t #" u100) /\ mem_raw_loadRel M (blk_name A (natv Y)) u8 " (word t) ")"))
		(theorem F blr_wideSplit ((T J H class)) #"(pNat T /\ pNat J) /\ pNat H -> pAdd (pAdd T (pMul u100 J)) (pMul u10000 H) = pAdd T (pAdd (pMul u100 J) (pMul u10000 H))" (proof (by lia)))
		(define from-place #"((bls_places M A G U D /\ (sx_isNat Y /\ bls_isName (natv Y))) /\ blr_single D) /\ (pr (natv Y) W e. D /\ ~ W = mz)")
		(define (at-name n) (str "(sx_isNat " n #" /\ bls_isName (natv " n ")) -> E. x E. v E. w (bla_words M (blk_name A (natv " n #")) x v /\ (bls_is G x v (bl_place U " n #") w /\ pr (natv " n ") w e. D))"))
		(theorem F blr_placeC ((M A G U D Y class) (n set) (bound x v w set)) (str "n = Y -> ((" (at-name "n") ") <-> (" (at-name "Y") "))") (proof (by congr)))
		(theorem F blr_placeAll ((M A G U D class) (bound n x v w set)) (str "bls_places M A G U D -> A. n (" (at-name "n") ")") 'Lid)
		(theorem F blr_placeAt ((M A G U D Y class) (bound n x v w set)) (str #"bls_places M A G U D /\ sx_isNat Y -> " (at-name "Y"))
			`(!! opsUse n (Lsyl sx_indSet anr) (mpbid (Lsyl (!! blr_placeC x v w) anr) (Lsyl (!! eal n) (Lsyl (!! blr_placeAll n x v w) (Lsyl anl anl))))))
		(theorem F blr_isOut ((G X V P W class) (bound g r set))
			(str #"bls_is G X V P W -> E. g E. r ((((pNat g /\ pNat r) /\ paLT r u10000) /\ X = pAdd r (pMul u10000 g)) /\ ((g = G /\ bls_kind r V P W) \/ (paLT g G /\ (P = sx_pCell /\ W = mz))))") 'Lid)
		(theorem F blr_kindOut ((R V P W class) (bound t set)) #"bls_kind R V P W -> E. t (((pNat t /\ pNat W) /\ paLT t u100) /\ R = pAdd t (pMul u100 W))"
			(named '(!! eximi t anl)))
		(theorem F pub blr_wideWord ((M A G U D Y W class) (bound t set) (hW "xSet W")) (str from-place " -> E. t " (wide-text "t"))
			(let ((width `(Lsyl (!! blr_singlePair i j k sxd_natvSet xSetS hW) ,(on 'anl 'anr))))
				(named `(Lmpd (Lmpd ,(on 'anl 'anl 'anr) (Lsyl (!! blr_placeAt n x v w) (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anl))))
					(Lcom12 (!! eex x (!! eex v (!! eex w (exp
						(Lmpd (Lmpd (iand ,(on 'anl 'anr 'anr) ,(on 'anr 'anr 'anl)) (Lsyl ,width anr))
							(exp (Lmpd (Lsyl (!! blr_isOut g r) ,(on 'anl 'anl 'anr 'anl)) (Lcom12 (!! eex g (!! eex r (exp
								(Lmpd ,(on 'anl 'anr) (eord
									(exp (Lmpd (Lsyl (!! blr_kindOut t) ,(on 'anr 'anr)) (!! eximd t (exp (iand (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anl 'anr))
										(mpbid ,(congr 'congr_mem_raw_loadRel same same same
												(tr (on 'anl 'anl 'anl 'anl 'anr) `(sylc pAddEq ,(on 'anr 'anr) ,same)
													`(Lsyl blr_wideSplit (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl 'anl 'anl 'anl 'anl 'anl)))
													`(sylc pAddEq ,same (sylc pAddEq (sylc pMulEq ,same ,(on 'anl 'anl 'anr 'anr)) (sylc pMulEq ,same ,(on 'anl 'anr 'anl))))))
											,(on 'anl 'anl 'anr 'anl 'anl 'anl 'anl)))))))
									(exp (sylc absurd ,(on 'anl 'anr 'anl 'anr 'anr 'anr) ,(tr `(opsSym ,(on 'anl 'anr 'anr)) (on 'anr 'anr 'anr))))))))))))))))))))))

		# --The registers in front of the row
		(define (regs-of st) (pth (has st 'was) 'anl 'anr))
		(define (ok-of st) (pth (regs-of st) 'anl 'anl))
		(define (slot-of st) `(Lsyl blr_firstSlot ,(fst (regs-of st))))
		(define (next-reg st) (pth (slot-of st) 'anr 'anr))
		(define (named-left st name) `(Lsyl anr (Lsyl blr_namedLeft (iand ,(ok-of st) ,name))))
		(theorem F blr_takePre ((S class) (bound a set)) #"abl_regsOk S /\ natv (list_len (sx_arg2 S)) = Tb0 (Tb0 (Tb1 u1)) -> ((sx_isNat (blr_leaves S) /\ blr_homed (sx_arg1 S) (blr_leaves S)) /\ abl_num (abl_next S)) /\ sx_isList sxt_Slot (blr_behindIt S)"
			(let* ((slot 'blr_firstSlot) (nat (pth slot 'anr 'anl 'anl 'anl)))
				`(iand (iand (iand ,nat (Lsyl (!! blr_homedIn a) (iand (Lsyl anr (Lsyl (bi1i abl_regsParts) anl)) ,nat))) ,(pth slot 'anr 'anr)) ,(pth slot 'anr 'anl 'anl 'anr))))

		# --The steps
		(define (proof-in is st) (if (procedure? is) (is st) `(La1i ,is)))
		(define (opened is next)
			(retext (λ (st) (tr (proof-in is st) `(Lsyl abl_letIs ,(ok-of st))))
				(requeue (λ (st) (fst (slot-of st))) (bundled next))))
		(define (inner is next) (retext (λ (st) `(La1i ,is)) next))
		(define (taking back next)
			(via-turn take-contract (λ (st) `(Lsyl (!! blr_takePre ,(name-at st 0)) ,(fst (regs-of st))))
				(relabel (λ (st) `(Lsyl (!! blr_labelsLeft ,(name-at st 0)) (iand ,(ok-of st) ,(snd (regs-of st))))) (bundled (returned back next)))))
		(theorem F blr_behindC ((S T Ls Nb class))
			(let ((of (λ (s) (str #"((abl_regsOk " s #" /\ natv (list_len (sx_arg2 " s #")) = Tb0 (Tb0 (Tb1 u1))) /\ blr_labels (sx_arg1 " s ") Ls Nb)"))))
				(str "S = T -> (" (of "S") " <-> " (of "T") ")")) (proof (by congr)))
		# an equation for the state that the next row has, whose arguments the context fixes
		(theorem F blr_thenTo ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw T D I Qn Rn E P L R N X class) (b set))
			#"blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw T D I Qn Rn E P L R N b /\ T = X -> T = X" 'anr)
		(define (giving back new width after sets)
			(let ((after (λ (st) `(Lsyl blr_thenTo (iand ,(has st 'then) ,(proof-in after st))))))
				(via-turn given-contract
					(λ (st) (let ((slot (snd (slot-of st)))) `(iand (iand (iand ,(new st) ,(width st)) ,(snd slot)) ,(fst slot))))
					(bundled (returned back (via-way back (λ (st) '())
						(replace 'places (λ (st) (sym (tr `(Lsyl sxx_arg1Eq ,(after st)) `(Lsyl abl_takeIs ,(ok-of st)))))
							(requeue (λ (st) (sym (tr `(Lsyl sxx_arg2Eq ,(after st)) `(Lsyl blr_takeQueue ,(ok-of st)))))
								(bundled (ended (finish-row (append sets '(hJ))
									(λ (st) `(mpbird (Lsyl blr_behindC ,(after st))
										(Lsyl (!! blr_takeRegs ,(name-at st 0)) (iand (iand ,(fst (regs-of st)) ,(fst (new st))) ,(snd (regs-of st)))))))))))))))))
))
