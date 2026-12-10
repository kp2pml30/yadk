# Transpiled from R2.5.1/quote/lemmas.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote lemmas)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 quote reach) F) R2.5.1/quote/reach:)
		(prefix (only (hello R1.2.1 bytes closure) F) R1.2.1/bytes/closure:)
		(prefix (only (hello R1.2.1 literals sample) F) R1.2.1/literals/sample:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/lemmas.mm1"))
		(import-unit F R2.5.1/quote/reach:F)
		(import-unit F R1.2.1/bytes/closure:F)
		(import-unit F R1.2.1/literals/sample:F)
		(theorem F quote_use2
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F quote_use3
			((bound x y z set) (G Q wff) (P (wff x y z)) (n #"G -> E. x E. y E. z P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ Lcom12 @ exp h))
		(theorem F quote_use5
			((bound x y z u v set) (G Q wff) (P (wff x y z u v)) (n #"G -> E. x E. y E. z E. u E. v P")
				(h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex u @ !! eex v @ Lcom12 @ exp h))
		(theorem F quote_use6
			((bound x y z u v w set) (G Q wff) (P (wff x y z u v w))
				(n #"G -> E. x E. y E. z E. u E. v E. w P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex u @ !! eex v @ !! eex w @ Lcom12 @ exp
				h))
		(theorem F quote_use8
			((bound x y z u v w p q set) (G Q wff) (P (wff x y z u v w p q))
				(n #"G -> E. x E. y E. z E. u E. v E. w E. p E. q P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex u @ !! eex v @ !! eex w @ !! eex p @
				!! eex q @ Lcom12 @ exp h))
		(theorem F quote_stepAt ((Hc M G class) (s h d u v set) (bound l t l2 t2 w set))
			#"iterEdge u v (quote_runStep Hc M G s h d) <-> E. l E. t E. l2 E. t2 E. w (zOp l t u /\ zOp l2 t2 v /\ zOp w l2 l /\ quote_exec Hc M G s h d w t t2)"
			(fresh
				'(relationAt @ exp @ !! exeqd l @ !! exeqd t @ !! exeqd l2 @ !! exeqd t2 @ !! exeqd w @ aneq1d
					@ aneq1d @ aneqd (Lsyl opCongP anl) (Lsyl opCongP anr))))
		(theorem F quote_accAt ((M D G class) (u v set) (bound w set))
			#"iterEdge u v (quote_accStep M D G) <-> E. w (zOp w v u /\ quote_stmtOk M D G w)"
			(fresh '(relationAt @ exp @ !! exeqd w @ aneq1d @ bitrd (Lsyl opCongP anl) (Lsyl opCongB anr))))
		(theorem F quote_oneWord () #"paLT (Tb1 mz) word_mod64"
			'(ordTrans (anli sys_fits1) (anri sys_fits1) sys_capWord))
		# Every typed literal is a 64-bit word
		(theorem F quote_typedWord ((T class) (v set)) #"quote_typed T v -> word_below word_mod64 v"
			'(iand (Lsyl lit_fin anl) @ Lmpd anr @ eord
				(exp @ Lsyl (eor (mpbiri sys_zeroWord word_ltCongL) (mpbiri quote_oneWord word_ltCongL))
					(Lsyl anr anr)) (La1i anr)))
		(theorem F quote_valWord ((G X T class) (v set)) #"quote_val G X T v -> word_below word_mod64 v"
			(fresh '(Lsyl quote_typedWord anl)))
		# An accepted slice of the initial memory is a readable request of that world
		(theorem F quote_request
			((G wff) (D class) (s h d a n set) (hd #"G -> d = D") (hm #"G -> sys_mem s h d")
				(ha #"G -> word_below word_mod64 a") (hn #"G -> word_below word_mod64 n")
				(hl #"G -> quote_span D a n"))
			#"G -> sys_request s h a n (bytes_slice d a n)"
			(fresh
				(let* ((seqd '(mpbird (Lsyl sys_seqEq (Lsyl hd anl)) (Lsyl anll anr))) (klt '(Lsyl anlr anr)))
					`(!! opsUse k (Lsyl anl hl)
						(iand
							(iand (iand (Lsyl ha anl) (Lsyl hn anl))
								(Lmpd (Lsyl anr anr) (Lmpd (word_belowNat (Lsyl hn anl)) (Lmpd (word_belowNat (Lsyl ha anl)) (Lsyl bytes_sliceSeq ,seqd)))))
							(Lsyl
								(!! put m (bi2d (aneqd sys_memCong (!! aleqd i (!! aleqd b (imeq2d (!! exeqd q (aneq2d sys_atCongM))))))))
								(iand (Lsyl hm anl) (!! iald i (!! iald b (exp (Lmpd (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt q)) anr)) (!! eximd q (exp (iand (iand anrl (iand (Lsyl anl (Lsyl anl (sylc bytes_bound (Lsyl ,seqd (Lsyl anl anl)) anrr))) (Lmpd (Lsyl ,klt (Lsyl anl anl)) (sylc ordTrans (Lsyl indNatCv (Lsyl anl (Lsyl anl (sylc bytes_bound (Lsyl ,seqd (Lsyl anl anl)) anrr)))) (Lsyl anr (Lsyl anl (sylc bytes_bound (Lsyl ,seqd (Lsyl anl anl)) anrr))))))) (sylc sys_graphAt (Lsyl ,seqd (Lsyl anl anl)) anrr)))))))))))))))
		# An accepted statement can take one step from the initial world under any host
		(theorem F quote_execExists ((Hc M D G class) (s h w t2 set) (bound d t set))
			#"quote_host Hc -> d = D -> sys_mem s h d -> quote_stmtOk M D G w -> E. t quote_exec Hc M G s h d w t t2"
			(fresh
				(let*
					((host '(Lsyl an3l anl)) (dD '(Lsyl anllr anl)) (mem '(Lsyl anlr anl))
						(wk '(Lsyl an4l anr)) (kM '(Lsyl an3lr anr)) (va '(Lsyl anllr anr))
						(vn '(Lsyl anlr anr)) (span '(Lsyl anr anr))
						(req `(quote_request ,dD ,mem (Lsyl quote_valWord ,va) (Lsyl quote_valWord ,vn) ,span))
						(up '(Lsyl anl anl)))
					`(exp
						(exp
							(exp
								(!! quote_use5 k x y a n anr (!! quote_use3 r l e (Lmpd (Lsyl anr ,span) (Lmpd (Lsyl sys_requestSeq ,req) (Lsyl (!! eal n) (Lsyl (!! eal a) (Lsyl (!! eal d) ,host))))) (Lmpd (La1i orderedPairExists) (!! eximd t (exp (Lsyl (!! iex k) (Lsyl (!! iex x) (Lsyl (!! iex y) (iand (Lsyl ,wk ,up) (iand (Lsyl ,kM ,up) (Lsyl (!! iex a) (iand (Lsyl ,va ,up) (Lsyl (!! iex n) (iand (Lsyl ,vn ,up) (Lsyl (!! iex r) (Lsyl (!! iex l) (Lsyl (!! iex e) (iand (iand (iand (iand (iand (Lsyl ,req ,up) (Lsyl (Lsyl anll anr) anl)) (La1i eqid)) (Lsyl (Lsyl anlr anr) anl)) (Lsyl (Lsyl anr anr) anl)) anr))))))))))))))))))))))))
		(theorem F quote_stepI ((Hc M G class) (s h d u v set) (bound l t l2 t2 w set))
			#"zOp l t u -> zOp l2 t2 v -> zOp w l2 l -> quote_exec Hc M G s h d w t t2 -> iterEdge u v (quote_runStep Hc M G s h d)"
			'(exp @ exp @ exp @ Lsyl (bi2i quote_stepAt) @ Lsyl (!! iex l) @ Lsyl (!! iex t) @ Lsyl
				(!! iex l2) @ Lsyl (!! iex t2) @ Lsyl (!! iex w) Lid))
		(theorem F quote_reachEqL ((a b v set) (R class))
			#"a =s b -> (quote_reach a R v <-> quote_reach b R v)"
			(fresh '(!! exeqd n @ aneq2d quote_foldBaseEq)))
		(theorem F quote_reachEqR ((a b z set) (R class))
			#"a =s b -> (quote_reach z R a <-> quote_reach z R b)"
			(fresh '(!! exeqd n @ aneq2d foldR)))
		# An empty statement list has a run with empty trace that already ended
		(theorem F quote_runEnd ((bound l set) (R class) (bound v z tr u set))
			#"zEmpty l -> E. v E. z E. tr E. u (zOp l tr u /\ quote_reach u R v /\ zOp z z v /\ zEmpty z)"
			(fresh
				'(!! opsUse p (La1i orderedPairExists) @ Lsyl
					(!! put v @ bi2d @ !! exeqd z @ !! exeqd tr @ !! exeqd u @ aneq1d @ aneqd
						(aneq2d quote_reachEqR) opCongP) @ Lsyl
					(!! put z @ bi2d @ !! exeqd tr @ !! exeqd u @ aneqd
						(aneq2d @ Lsyl word_opBoth @ iand Lid Lid) emptyCong) @ Lsyl
					(!! put tr @ bi2d @ !! exeqd u @ aneq1d @ aneq1d @ aneq1d opCongB) @ Lsyl
					(!! put u @ bi2d @ aneq1d @ aneq1d @ aneqd opCongP quote_reachEqL) @ iand
					(iand (iand anr (La1i quote_reachRefl)) anr) anl)))))
