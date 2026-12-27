# The state of the compiler's sink as `bl-op` and `bl-after` have it: the places of the names, and what keeps them
#
# E is `Places` of select.scm, G the number of the block, D has pairs of a name and its width
(define-library (backend baseline proof state)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof common) field)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend amd64-baseline proof regs) F) backend/amd64-baseline/proof/regs:)
		(prefix (only (backend baseline proof marks) F) backend/baseline/proof/marks:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/state"))
		(import-unit F backend/baseline/proof/marks:F)
		(import-unit F backend/amd64-baseline/proof/regs:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --The relation
		(def F bls_kind ((R V P W class) (dummy t n set)) wff
			(str #"E. t ((((pNat t /\ pNat W) /\ paLT t u100) /\ R = pAdd t (pMul u100 W)) /\ ((t = blc_cell /\ P = sx_pCell) \/ E. n ((sx_isNat n /\ natv n = V) /\ "
				#"(t = blc_register /\ P = sx_pReg n \/ (t = blc_constant /\ P = sx_pConst n \/ t = blc_label /\ P = sx_pLab n)))))"))
		# the words X and V of a place; those of a block before it mean the cell
		(def F bls_is ((G X V P W class) (dummy g r set)) wff
			(str #"E. g E. r ((((pNat g /\ pNat r) /\ paLT r u10000) /\ X = pAdd r (pMul u10000 g)) /\ "
				#"((g = G /\ bls_kind r V P W) \/ (paLT g G /\ (P = sx_pCell /\ W = mz))))"))
		# the names of the sink
		(def F bls_isName ((N class)) wff #"pNat N /\ paLT N blc_names")
		(theorem F bls_name1 ((N class)) #"pNat N /\ paLT N u1000 -> paLT N u2000" (proof (by lia :cert ((0 1)))))
		(theorem F pub bls_isOwn ((N class)) "bls_isName N -> blk_isName N" '(iand anl bls_name1))
		(def F bls_places ((M A G E D class) (dummy n x v w set)) wff
			(str #"A. n ((sx_isNat n /\ bls_isName (natv n)) -> E. x E. v E. w (bla_words M (blk_name A (natv n)) x v /\ "
				#"(bls_is G x v (bl_place E n) w /\ pr (natv n) w e. D)))"))
		# at the mark C, K changes ago, the places had what they have in W
		(def F bls_holds ((W M A C K class) (dummy n x y set)) wff #"A. n A. x A. y (blk_isName n -> bla_words W (blk_name A n) x y -> blu_had M C K (blk_name A n) x y)")
		(define F (congr-lemmas F '((blk_name 2 #f) (blk_isName 1 #t) (blu_at 2 #f) (blk_behind 2 #t) (bls_is 5 #t))))

		# --A fork
		(theorem F blk_noneAdd ((K class)) "pNat K -> pAdd mz K = K" (proof (by lia)))
		(theorem F bls_holdsAt ((W M A C K N X Y class) (hN "xSet N") (hX "xSet X") (hY "xSet Y"))
			#"bls_holds W M A C K /\ blk_isName N -> bla_words W (blk_name A N) X Y -> blu_had M C K (blk_name A N) X Y"
			(of-names '((n hN) (x hX) (y hY))
				'(imp (and (bls_holds W M A C K) (blk_isName n)) (imp (bla_words W (blk_name A n) x y) (blu_had M C K (blk_name A n) x y)))
				'(imp (Lsyl (!! eal y) (Lsyl (!! eal x) (!! eal n))))))
		(theorem F bls_undoneAt1 ((W M A C K class) (bound j c n x y set))
			(str #"blk_undone W M A C K -> ((pNat j /\ C = blu_at c j) /\ (blk_behind A c /\ blk_isName n)) -> "
				"blu_had W c (pAdd j K) (blk_name A n) x y -> blu_had M c j (blk_name A n) x y")
			'(Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal n) (Lsyl (!! eal c) (Lsyl (!! eal j) anr))))))
		(theorem F bls_undoneAt ((W M A C K N X Y class) (hN "xSet N") (hX "xSet X") (hY "xSet Y") (hC "xSet C"))
			#"(blk_undone W M A C K /\ pNat K) /\ (blk_behind A C /\ blk_isName N) -> blu_had W C K (blk_name A N) X Y -> bla_words M (blk_name A N) X Y"
			(let ((at '(!! bls_undoneAt1 j c n x y)) (c(on 'anr 'anl 'anl 'anr)))
				(define set-form
					(of-names `((j (xSetN pZeroNat)) (c hC) (n hN) (x hX) (y hY))
						'(imp (blk_undone W M A C K) (imp (and (and (pNat j) (= C (blu_at c j))) (and (blk_behind A c) (blk_isName n)))
							(imp (blu_had W c (pAdd j K) (blk_name A n) x y) (blu_had M c j (blk_name A n) x y)))) at))
				`(syld (Lsyl bi1 ,(congr 'congr_blu_had same same `(opsSym (Lsyl blk_noneAdd ,(on 'anl 'anr))) same same same))
					(syld (Lmpd (iand (iand (La1i pZeroNat) (opsSym (Lsyl blk_atNone ,c))) anr) (Lsyl ,set-form ,(on 'anl 'anl)))
						(La1i (bi1i blu_hadNow))))))
		# what keeps the words of all places keeps the relation
		(theorem F bls_keep ((H wff) (W M A G E D class) (bound n x v set)
				(h #"H /\ bls_isName (natv n) -> bla_words W (blk_name A (natv n)) x v -> bla_words M (blk_name A (natv n)) x v")) "H -> bls_places W A G E D -> bls_places M A G E D"
			(named `(exp (!! iald n (exp (Lmpd (Lmpd anr (Lsyl (!! eal n) anlr)) (!! eximd x (!! eximd v (!! eximd w (anim1d (Lsyl h (iand anll anrr))))))))))))
		# W is the memory at the start of the 1st arm, N that at its end, M that at the start of the 2nd one
		(theorem F pub bls_fork ((W N M A C K G E D class) (hC "xSet C"))
			#"((bls_holds W N A C K /\ blk_undone N M A C K) /\ (pNat K /\ blk_behind A C)) -> bls_places W A G E D -> bls_places M A G E D"
			(named `(!! bls_keep n x v (syld
				(Lsyl (bls_holdsAt sxd_natvSet xSetS xSetS) (iand ,(on 'anl 'anl 'anl) (Lsyl bls_isOwn anr)))
				(Lsyl (bls_undoneAt sxd_natvSet xSetS xSetS hC) (iand (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr 'anl)) (iand ,(on 'anl 'anr 'anr) (Lsyl bls_isOwn anr))))))))
		(theorem F pub bls_start ((W A C class)) "T. -> bls_holds W W A C mz" (named '(!! iald n (!! iald x (!! iald y (La1i (La1i (bi2i blu_hadNow))))))))

		# --A place is assigned
		(theorem F bls_apart ((A F T N class)) #"((pNat A /\ (pNat T /\ pNat N)) /\ pNat F) /\ paLT T N -> ~ pAdd (pAdd A F) (pMul u10 T) = pAdd (pAdd A F) (pMul u10 N)" (proof (by lia :cert (lt ((0 16))))))
		(theorem F bls_apartUp ((A F T N class)) #"((pNat A /\ (pNat T /\ pNat N)) /\ pNat F) /\ paLT N T -> ~ pAdd (pAdd A F) (pMul u10 T) = pAdd (pAdd A F) (pMul u10 N)" (proof (by lia :cert (gt ((0 16))))))
		(theorem F bls_nameNe ((A T N class)) #"(pNat A /\ (pNat T /\ pNat N)) /\ ~ T = N -> ~ blk_name A T = blk_name A N"
			`(Lmpd (Lsyl blk_twoNames (iand ,(on 'anl 'anr) anr)) (eord ,@(map (λ (l) `(exp (Lsyl ,l (iand (iand ,(on 'anl 'anl) (La1i ,(bkM-nat (field "places")))) anr)))) '(bls_apart bls_apartUp)))))
		(theorem F bls_putIn ((H wff) (W M A G E D Q T P X V R class) (bound n x v w set) (hX "xSet X") (hV "xSet V") (hR "xSet R")
				(places "H -> bls_places W A G E D") (types #"H -> (sx_isPlaces E /\ sx_isNat T) /\ sx_isPlace P") (new #"H -> bla_words M (blk_name A (natv T)) X V /\ bls_is G X V P R")
				(name #"H -> pNat A /\ bls_isName (natv T)")
				(rest #"H /\ bls_isName (natv n) -> ~ blk_name A (natv T) = blk_name A (natv n) -> bla_words W (blk_name A (natv n)) x v -> bla_words M (blk_name A (natv n)) x v")
				(wide "H -> pr (natv T) R e. Q") (widths "H /\\ ~ natv n = natv T -> pr (natv n) w e. D -> pr (natv n) w e. Q"))
			"H -> bls_places M A G (bl_put E T P) Q"
			(let* ((c (λ (p) `(Lsyl ,p anll))) (e (c '(Lsyl anl (Lsyl anl types)))) (t (c '(Lsyl anr (Lsyl anl types)))) (p (c '(Lsyl anr types))) (n (on 'anl 'anr 'anl)))
				(define natv-is '(Lsyl natvEq anr))
				(define inj `(sylc natvInj ,n ,t))
				(named `(!! iald n (exp (casesd
					(exp ,(put-names '() '((x hX) (v hV) (w hR)) (λ (lf eq)
						(lf '(and (bla_words M (blk_name A (natv n)) x v) (and (bls_is G x v (bl_place (bl_put E T P) n) w) (wcel (pr (natv n) w) Q)))
							`(iand (mpbird ,(congr 'congr_bla_words same (congr 'congr_blk_name same natv-is) same same) ,(c '(Lsyl anl new)))
								(iand (mpbird ,(congr 'congr_bls_is same same same `(mEqTrd (sylc bl_placeEq ,same anr) ,(mps 'abl_atName e t p)) same) ,(c '(Lsyl anr new)))
									(mpbird (Lsyl ylElL (Lsyl xEq1 ,natv-is)) ,(c 'wide))))))))
					(exp (Lmpd (Lmpd anlr (Lsyl (!! eal n) ,(c 'places)))
						(!! eximd x (!! eximd v (!! eximd w (animd
							(Lmpd (Lsyl bls_nameNe (iand (iand ,(c '(Lsyl anl name)) (iand (Lsyl natvNat ,t) (Lsyl natvNat ,n))) (Lmpd anr (con3d (syl5 Teqcom ,inj)))))
								(Lsyl rest (iand anll ,(on 'anl 'anr 'anr))))
							(animd (Lsyl bi2 ,(congr 'congr_bls_is same same same (mps 'abl_atNameNe e t n p 'anr) same))
								(Lsyl widths (iand anll (Lmpd anr (con3d ,inj)))))))))))))))))
))
