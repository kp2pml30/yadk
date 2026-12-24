# Each item of the binary format, up to instructions, begins octets in at most 1 way
(define-library (backend wasm proof items)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset)
		(only (core form) def-text assert-text)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp source once) grows same-out use-in same-in)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model wasm wasm32 binary) F) model/wasm/wasm32/binary:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend lisp source once) F) frontend/lisp/source/once:))
	(export F step-at spares closed xpair more-of rest-of same-of once add sm item lists list-of named for-sets closed-item derived literal hex)
	(begin
		(define F (unit "backend/wasm/proof/items"))
		(import-unit F model/wasm/wasm32/binary:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/lisp/source/once:F)
		(import-unit F logic/word/lia:F)
		(define (step-at c) `(!! relationAt i1 y1 @ exp @ Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define (closed p) `(ax_mp tru ,p))
		(define (xpair a b) `(sylc xPairEq ,a ,b))
		(define (spares k) (map (λ (i) (string->symbol (str "n" i))) (iota 1 1 (+ k 1))))

		# -- 1 octet
		(theorem F woAtC ((O class) (i j b set)) #"i = j -> (bytes_at O i b <-> bytes_at O j b)" '(Lsyl edgeL (bi1i mSetEq)))
		(theorem F woSeqOf ((O class)) #"x_seq O -> seq_of O (x_len O) seq_octets" '(bi1i seq_bytes))
		(theorem F woHasOnce ((O B C class)) #"x_seq O /\ (w32_hasAt O mz B /\ w32_hasAt O mz C) -> B = C"
			(open (fst 'anr)
				(list '(i x)
					(open (snd (snd 'anl))
						(list '(j y)
							(lets ((a (at 2 1)) (b (at 2 2)) (same (to (fst (fst b)) (fst (fst a)))))
								(tr (sym (snd (fst a)))
									(tr `(Lsyl (bi2i mSetEq) (sxn_syl3 seq_unique (Lsyl woSeqOf ,(fst (up 2))) ,(snd a) (mpbid (Lsyl woAtC ,same) ,(snd b))))
										(snd (fst b))))))))))
		(theorem F woLess((N class)) #"pNat N /\ paLT mz N -> paLT u1 (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F woLessSum ((N class) (j set)) #"(pNat N /\ finiteNat j) /\ pAdd (ms u1) j = ms N -> pAdd u1 j = N" (proof (by lia :cert ((0 1)))))
		(theorem F woGap ((N class) (bound j set)) #"pNat N /\ paLT mz N -> E. j (finiteNat j /\ pAdd u1 j = N)"
			`(Lmpd woLess (!! eximd j (exp (iand ,(fst 'anr) (Lsyl woLessSum (iand (iand ,(fst 'anl) ,(fst 'anr)) ,(snd 'anr))))))))
		(theorem F woHasRest ((O B class)) #"x_seq O /\ w32_hasAt O mz B -> x_seq (seq_drop O u1) /\ pNat B"
			(open 'anr
				(list '(i x)
					(lets ((q (at 1 1)) (s `(Lsyl woSeqOf ,(fst (up 1)))) (in `(sylc seq_bound ,s ,(snd q))))
						`(iand
							,(open `(Lsyl (!! woGap j) (iand (Lsyl seq_nat ,s) (mpbid (Lsyl word_ltCongL ,(fst (fst q))) ,(snd (fst in)))))
								(list '(j)
									`(Lsyl x_seqView (Lsyl (bi2i seq_bytes)
											(Lmpd ,(snd 'anr) (Lmpd (Lsyl indNatCv ,(fst 'anr)) (Lmpd (La1i ,(nat 1)) (Lsyl seq_dropSeq ,(down s)))))))))
							(mpbid (Lsyl lgNatC ,(snd (fst q))) (Lsyl indNatCv (Lsyl anl (Lsyl (bi1i seq_octetsAt) ,(snd in))))))))))
		(theorem F woByteC ((O S C Q class)) #"O = S -> (wb_byte O C Q <-> wb_byte S C Q)" (proof (by congr)))
		(theorem F woByteOnce ((O R S B C P Q class)) #"(x_seq O /\ (wb_byte R B P /\ wb_byte S C Q)) /\ (O = R /\ O = S) -> B = C /\ P = Q"
			(lets ((as (λ (side p) `(mpbird (Lsyl woByteC ,(side 'anr)) ,p))) (a (as fst (fst (snd 'anl)))) (b (as snd (snd (snd 'anl)))))
				`(iand (Lsyl woHasOnce (iand ,(fst 'anl) (iand ,(fst a) ,(fst b)))) ,(to (snd a) (snd b)))))
		(theorem F woSeqC ((A B class)) #"A = B -> (x_seq A <-> x_seq B)" (proof (by congr)))
		(theorem F woByteRest ((O S B P class)) #"(x_seq O /\ wb_byte S B P) /\ O = S -> x_seq P /\ pNat B"
			(lets ((b `(mpbird (Lsyl woByteC anr) ,(snd 'anl))) (r `(Lsyl woHasRest (iand ,(fst 'anl) ,(fst b)))))
				`(iand (mpbird (Lsyl woSeqC ,(snd b)) ,(fst r)) ,(snd r))))

		# -- 2 derivations by 1 rule R of <k, <o, <x, p>>>, where `o` are octets: `p` are octets too, and `k` and `o` fix `x` and `p`
		(def F local woRest ((Y class) (dummy k o v p set)) wff #"A. k A. o A. v A. p (Y = pr k (pr o (pr v p)) -> x_seq o -> x_seq p)")
		(theorem F woRestC ((Y Z class)) #"Y = Z -> (woRest Y <-> woRest Z)" (proof (by congr)))
		(def F local woRests ((dummy y set)) class #"{y | woRest y}")
		(theorem F woRestsAt ((y set) (bound k o v p set)) #"y ec. woRests <-> A. k A. o A. v A. p (y = pr k (pr o (pr v p)) -> x_seq o -> x_seq p)"
			'(ax_mp mEqId (!! indBeta x woRestC)))
		(def F local woSame ((Y X class) (dummy k o v p w q set)) wff
			#"A. k A. o A. v A. p A. w A. q (Y = pr k (pr o (pr v p)) /\ X = pr k (pr o (pr w q)) -> x_seq o -> v = w /\ p = q)")
		(theorem F woSameC ((Y X Z W class)) #"Y = Z /\ X = W -> (woSame Y X <-> woSame Z W)" (proof (by congr)))
		(def F local woSames ((dummy y x set)) class #"relationClass y x (woSame y x)")
		(theorem F woSamesAt ((y x set) (bound k o v p w q set))
			#"pr y x e. woSames <-> A. k A. o A. v A. p A. w A. q (y = pr k (pr o (pr v p)) /\ x = pr k (pr o (pr w q)) -> x_seq o -> v = w /\ p = q)"
			(same-in 'woSameC))
		(theorem F woUseRest ((R M K class) (o v p set)) #"(pr K (pr o (pr v p)) e. loWith woRests R M /\ x_seq o) /\ xSet K -> x_seq p"
			`(!! opsUse k1 anr(!! opsUse o1 (La1i xSetS) (!! opsUse v1 (La1i xSetS) (!! opsUse p1 (La1i xSetS)
							(!! opsUse y1 (La1i ,(tset '(k1 o1 v1 . p1)))
								(mpbid (Lsyl woSeqC ,(at 5 4))
									(Lmpd (mpbird (Lsyl woSeqC ,(at 5 2)) ,(snd (fst (up 5))))
										(Lmpd ,(at 5 5)
											(Lsyl (!! eal p1) (Lsyl (!! eal v1) (Lsyl (!! eal o1) (Lsyl (!! eal k1)
															(Lsyl (bi1i (!! woRestsAt k1 o1 v1 p1))
																(sylc sx_elEq ,(tr (at 5 5) `(sylc xPairEq ,(at 5 1) (sylc xPairEq ,(at 5 2) (sylc xPairEq ,(at 5 3) ,(at 5 4)))))
																	(Lsyl anl (Lsyl (!! loWithAt x) ,(fst (fst (up 5))))))))))))))))))))
		(theorem F woUseRestE ((R M K class) (o v p r set)) #"(pr K (pr o (pr v p)) e. loWith woRests R M /\ x_seq r) /\ (r = o /\ xSet K) -> x_seq p"
			`(Lsyl woUseRest (iand (iand ,(fst 'anl) (mpbid (Lsyl woSeqC ,(fst 'anr)) ,(snd 'anl))) ,(snd 'anr))))
		(theorem F woUse ((N R K L class) (o v p r w q set))
			#"((pr K (pr o (pr v p)) e. loWith N R woSames /\ sx_ind R (pr L (pr r (pr w q)))) /\ (xSet K /\ x_seq o)) /\ (K = L /\ o = r) -> v = w /\ p = q"
			(use-in '(bi1i (!! woSamesAt k1 o1 v1 p1 w1 q1))
				`(Lsyl loUse (iand ,(fst (fst 'anl))
						(mpbird (Lsyl sx_indCong (sylc xPairEq ,(fst 'anr) (sylc xPairEq ,(snd 'anr) ,refl))) ,(snd (fst 'anl)))))
				'(k1 o1 v1 p1 w1 q1) (cons (fst (snd 'anl)) (map (λ (x) '(La1i xSetS)) '(1 2 3 4 5))) '(k1 o1 v1 . p1) '(k1 o1 w1 . q1)
				(λ (p is)
					(let ((both `(Lmpd (mpbird (Lsyl woSeqC ,(is 'o1)) ,(snd (snd (fst (up 8))))) ,p)))
						`(iand ,(tr (sym (is 'v1)) (tr (fst both) (is 'w1))) ,(tr (sym (is 'p1)) (tr (snd both) (is 'q1))))))))
		# the wffs of the steps of a rule STEP, an edge by names
		(define (more-of step) (string-append "A. z (z es. r -> z ec. s) /\\ " step " r y -> " step " s y"))
		(define (rest-of given step)
			(string-append given "(((A. z (z es. i -> z ec. loWith woRests R M) /\\ " step #" i y) /\ y = pr k (pr o (pr v p))) /\ x_seq o) -> x_seq p"))
		(define (same-of given step)
			(string-append given "((((A. z (z es. i -> z ec. loWith woRests R woSames) /\\ " step " i y) /\\ (A. u (u es. j -> u ec. sxuOf R) /\\ " step
				#" j x)) /\ (y = pr k (pr o (pr v p)) /\ x = pr k (pr o (pr w q)))) /\ x_seq o) -> v = w /\ p = q"))
		# all that the rule derives is in `loWith woRests R woSames`; GIVEN takes a step to one without what was given
		(define (once given mono at rest same)
			`(!! loOnce i j x y z u ,mono
				(Lsyl (bi2i (!! woRestsAt k o v p))
					(!! iald k (!! iald o (!! iald v (!! iald p (exp (exp (Lsyl ,(given `(!! ,rest k o v p z)) (anim1 (anim1 (anim2 (bi1i ,at))))))))))))
				,(same-out at '(bi2i (!! woSamesAt k o v p w q)) '(k o v p w q) `(exp ,(given `(!! ,same k o v p w q z u))))))

		# -- LEB128
		(def F local woLeb ((i y set) (dummy s n o x p b q j m set)) wff
			(flat #"E. s E. n E. o E. x E. p E. b E. q (y = pr (pr s n) (pr o (pr x p)) /\ ((finiteNat n /\ finiteNat x) /\ wb_byte o b q) /\ (
				wb_lebLast s n b x /\ p = q \/
				~ paLT b u80 /\ E. j E. m (((finiteNat j /\ ~ j = mz) /\ pAdd j wb_7 = n) /\ (pr (pr s j) (pr q (pr m p)) e. i /\ pAdd x u80 = pAdd (pMul u80 m) b))))"))
		(theorem F woLebC ((i y j x set)) #"i = j /\ y = x -> (woLeb i y <-> woLeb j x)" (proof (by congr)))
		(theorem F woLebAt ((i y set)) #"iterEdge i y wb_lebRule <-> woLeb i y" (with-dummies ,(spares 9) (step-at 'woLebC)))
		(theorem F woLebMore ((r s y set) (bound z set)) (more-of "woLeb") (proof (by decide wb_byte wb_lebLast finiteNat)))
		(theorem F woLebMono () #"sx_mono wb_lebRule" (grows 'woLebAt 'woLebMore))
		(theorem F woPowC ((A B class)) #"A = B -> pow2 A = pow2 B" (proof (by congr)))
		(theorem F woCancel ((x z set)) #"(finiteNat x /\ finiteNat z) /\ pAdd x u80 = pAdd z u80 -> x = z" (proof (by lia :cert ((0 1)))))
		(theorem F woSeven ((x z set)) #"(finiteNat x /\ finiteNat z) /\ pAdd x wb_7 = pAdd z wb_7 -> x = z" (proof (by lia :cert ((0 1)))))
		(theorem F woLastOnce ((S T N M B C class) (x z set))
			#"((wb_lebLast S N B x /\ wb_lebLast T M C z) /\ (finiteNat x /\ finiteNat z)) /\ (S = T /\ (N = M /\ B = C)) -> x = z"
			(proof (by decide woCancel (same woPowC))))
		(theorem F woLastOnly ((S N B X class)) #"wb_lebLast S N B X -> paLT B u80" (with-dummies (j) 'anl))
		(theorem F woLebRest ((R M class) (i y set) (bound k o v p z set)) (rest-of "" "woLeb")(proof (by decide woByteRest woUseRestE (same woSeqC) wb_lebLast finiteNat)))
		(theorem F woLebSame ((R class) (i j y x set) (bound k o v p w q z u set)) (same-of "" "woLeb")
			(proof (by decide woByteOnce woByteRest woUse woLastOnce woLastOnly woCancel woSeven)))
		(theorem F woLebOnce ((Y class)) #"sx_ind wb_lebRule Y -> Y e. loWith woRests wb_lebRule woSames"
			(once (λ (p) p) 'woLebMono'woLebAt 'woLebRest 'woLebSame))

		# -- Items of any relation `A`, as the class K of its <o, <x, p>>
		(def F local woRel ((bound o x p set) (A (wff o x p)) (dummy y set)) class #"{y | E. o E. x E. p (y = pr o (pr x p) /\ A)}")
		(def F local woOk ((K class) (dummy o v p w q set)) wff
			#"A. o A. v A. p A. w A. q (x_seq o -> pr o (pr v p) e. K -> x_seq p /\ (pr o (pr w q) e. K -> v = w /\ p = q))")
		(theorem F woOkAt ((K class) (bound o v p w q set))
			#"woOk K -> x_seq o -> pr o (pr v p) e. K -> x_seq p /\ (pr o (pr w q) e. K -> v = w /\ p = q)"
			'(Lsyl (!! eal q) (Lsyl (!! eal w) (Lsyl (!! eal p) (Lsyl (!! eal v) (!! eal o))))))
		(theorem F woMoved ((K class) (o r v p set)) #"o = r /\ pr r (pr v p) e. K -> pr o (pr v p) e. K"
			`(sylc xElL (sylc xPairEq ,(sym 'anl) ,refl) anr))
		(theorem F woItemRest ((K class) (bound o s v p set)) #"((woOk K /\ x_seq o) /\ pr s (pr v p) e. K) /\ o = s -> x_seq p"
			`(Lsyl anl (Lmpd (Lsyl woMoved (iand anr ,(snd 'anl))) (Lmpd ,(snd (fst 'anl)) (Lsyl (!! woOkAt o v p w q) ,(fst (fst 'anl)))))))
		(theorem F woItemOnce ((K class) (bound o r s v p w q set))
			#"((woOk K /\ x_seq o) /\ (pr r (pr v p) e. K /\ pr s (pr w q) e. K)) /\ (o = r /\ o = s) -> v = w /\ p = q"
			`(Lmpd (Lsyl woMoved (iand ,(snd 'anr) ,(snd (snd 'anl))))
				(Lsyl anr (Lmpd (Lsyl woMoved (iand ,(fst 'anr) ,(fst (snd 'anl)))) (Lmpd ,(snd (fst 'anl)) (Lsyl (!! woOkAt o v p w q) ,(fst (fst 'anl))))))))
		(theorem F woRelC ((bound o x p set) (A (wff o x p)) (Y Z class)) #"Y = Z -> (E. o E. x E. p (Y = pr o (pr x p) /\ A) <-> E. o E. x E. p (Z = pr o (pr x p) /\ A))"
			'(!! exeqd o (!! exeqd x (!! exeqd p (aneq1d Teqeq1)))))
		(define (exists3 body) `(!! eximi o (!! eximi x (!! eximi p ,body))))
		(theorem F woRelBy ((bound o x p set) (A (wff o x p)) (a b q set)) #"pr a (pr b q) e. woRel o x p A -> wb_by o x p A a b q"
			(lets ((v 'xSetS) (vv '(xSetP xSetS xSetS)) (i `(xInjD ,v ,vv ,v ,vv anl)) (j `(xInjD ,v ,v ,v ,v ,(snd i))))
				`(Lsyl ,(exists3 `(iand (iand ,(sym (fst i)) (iand ,(sym (fst j)) ,(sym (snd j)))) anr)) (!! sx_abE y v1 (!! woRelC o x p)))))
		(theorem F woByRel ((bound o x p set) (A (wff o x p)) (a b q set)) #"wb_by o x p A a b q -> pr a (pr b q) e. woRel o x p A"
			`(Lsyl (ax_mp ,(tset '(a b . q)) (!! sx_abI y v1 (!! woRelC o x p)))
				,(exists3 `(iand (sylc xPairEq ,(sym (fst 'anl)) (sylc xPairEq ,(sym (fst (snd 'anl))) ,(sym (snd (snd 'anl))))) anr))))


		# -- `w32_cat` of 2 sets is a set: what is in A, and the image of B under the shift by N
		(def F local woShift ((N class) (y z set) (dummy j i v set)) wff #"E. j E. i E. v (y = pr j v /\ (pAdd N j = i /\ z = pr i v))")
		(theorem F woShiftC ((N class) (y z w set)) #"z = w -> (woShift N y z <-> woShift N y w)" (proof (by congr)))
		(theorem F woShiftSome ((N class) (y z set) (bound w set)) #"woShift N y z -> E. w woShift N y w" '(!! xPut w (! xSetS z) (mpbird (Lsyl woShiftC anr) anl)))
		(theorem F woAddC ((A B C class)) #"A = B -> pAdd C A = pAdd C B" (proof (by congr)))
		(theorem F woShiftOne ((N class) (y z w set)) #"woShift N y z /\ woShift N y w -> z = w" (proof (by decide (same woAddC))))
		(theorem F woShiftFun ((N class) (bound x y z set)) #"A. y E. x A. z (woShift N y z -> z =s x)"
				`(!! ax_gen y (cases
					(!! eex w (!! xPut x (! xSetS w) (!! iald z (exp (Lsyl (bi1i mSetEq) ,(to `(Lsyl woShiftOne (iand anr ,(fst 'anl))) (snd 'anl)))))))
					(!! xPut x (! xSetS y) (!! iald z (exp (sylc absurd ,(fst 'anl) (Lsyl (!! woShiftSome w) anr))))))))
		(def F local woImage ((N class) (b x set) (dummy y z set)) wff #"A. z (z es. x <-> E. y (y es. b /\ woShift N y z))")
		(theorem F woImageAt ((N class) (b x t set) (bound y set)) #"woImage N b x -> E. y (y es. b /\ woShift N y t) -> t es. x"
			'(!! get z (exp (Lsyl bi2 (mpbid (Lsyl (bieqd elemEq (!! exeqd y (aneq2d (Lsyl woShiftC (bi2i mSetEq))))) anl) anr)))))
		(theorem F woCatEdge ((N A B class) (t set) (bound i b j set))
			#"t ec. bytes_cat A N B -> E. i E. b (zOp i b t /\ (bytes_at A i b \/ E. j (bytes_at B j b /\ pAdd N j = i)))"
			'(bi1i (!! relationBit i b)))
		(theorem F woCatRight ((N class) (b x u i v set) (bound t j set))
			#"E. j (bytes_at b j v /\ pAdd N j = i) -> woImage N b x /\ (incl x u /\ zOp i v t) -> t es. u"
			`(!! eex j (exp ,(el (fst 'anl) (el-ex '(p1) (leaf
				`(sylc inclAt ,(fst (snd (snd (up 1)))) (sylc (!! woImageAt y1) ,(fst (snd (up 1)))
					(!! xPut y1 (! xSetS p1) (iand (Lsyl (bi1i mMember) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(snd (at 2 1))))
						(!! xPut j1 xSetS (!! xPut i1 xSetS (!! xPut v1 xSetS
							(iand ,(tr (at 4 1) (tr (downs 4 `(Lsyl (bi1i xOp) ,(fst 'anr))) (xpair (sym (at 3 1)) (sym (at 3 3)))))
								(iand ,(tr `(Lsyl woAddC ,(at 3 1)) (tr (downs 5 (snd 'anl)) (sym (at 3 2))))
									,(tr (downs 5 `(Lsyl (bi1i xOp) ,(snd (snd 'anr)))) (xpair (sym (at 3 2)) (sym (at 3 3)))))))))))))))))))
		(theorem F woCatBelow ((N class) (a b x u set) (bound t set)) #"(woImage N b x /\ (incl a u /\ incl x u)) /\ t ec. bytes_cat a N b -> t es. u"
			(open '(Lsyl (!! woCatEdge i1 v1 j3) anr)
				(list '(i1 v1)
					(cases* (snd 'anr)
						`(sylc inclAt ,(fst (snd (fst (up 2)))) (Lsyl (bi1i mMember) (sylc bsAtMember ,(fst (at 2 1)) anr)))
						`(sylc woCatRight anr (iand ,(fst (fst (up 2))) (iand ,(snd (snd (fst (up 2)))) ,(fst (at 2 1)))))))))
		(theorem F woCatSetS ((N class) (a b set)) #"xSet (bytes_cat a N b)"
			`(ax_mp (ax_mp (!! woShiftFun x y z) (! ax_rep x y z b _)) (!! eex x
				(!! opsUse u (La1i (! ws_hull2 a x u)) (Lsyl (!! bsSep s t) (!! iald t (exp woCatBelow)))))))
		(theorem F woSetC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F woCatC ((A B C D class)) #"A = C /\ B = D -> w32_cat A B = w32_cat C D" (proof (by congr)))
		(theorem F woCatSet ((A B class) (ha #"xSet A") (hb #"xSet B")) #"xSet (w32_cat A B)"
			(closed (wits '((a ha) (b hb)) `(mpbid (Lsyl woSetC (Lsyl woCatC (iand ,(at 2 1) ,(at 2 2)))) (La1i woCatSetS)))))
		(theorem F woMsC ((A B class)) #"A = B -> ms A = ms B" (proof (by congr)))
		(theorem F woMsSet ((A class) (ha #"xSet A")) #"xSet (ms A)"
			(closed (wits '((a ha)) '(mpbid (Lsyl woSetC (Lsyl woMsC anr)) (La1i smMsSet)))))

		# -- N items, one behind the other
		(def F local woTimes ((K class) (i y set) (dummy n a b l q r set)) wff
			(flat #"E. q y = pr mz (pr q (pr mz q)) \/
				E. n E. a E. b E. l E. q E. r ((pr a (pr b q) e. K /\ pr n (pr q (pr l r)) e. i) /\ y = pr (ms n) (pr a (pr (w32_cat b l) r)))"))
		(def F local woTimesBy ((bound o x p set) (A (wff o x p)) (i y set) (dummy n a b l q r set)) wff
			(flat #"E. q y = pr mz (pr q (pr mz q)) \/
				E. n E. a E. b E. l E. q E. r ((wb_by o x p A a b q /\ pr n (pr q (pr l r)) e. i) /\ y = pr (ms n) (pr a (pr (w32_cat b l) r)))"))
		(theorem F woTimesC ((bound o x p set) (A (wff o x p)) (i y j z set)) #"i = j /\ y = z -> (woTimesBy o x p A i y <-> woTimesBy o x p A j z)" (proof (by congr)))
		(theorem F woTimesAt ((bound o x p set) (A (wff o x p)) (i y set)) #"iterEdge i y (wb_timesRule o x p A) <-> woTimes (woRel o x p A) i y"
			`(bitr ,(step-at 'woTimesC)
				(oreq2i (!! exeqi n1 (!! exeqi n2 (!! exeqi n3 (!! exeqi n4 (!! exeqi n5 (!! exeqi n6 (aneq1i (aneq1i (ibii woByRel woRelBy))))))))))))
		(theorem F woTimesMore ((K class) (r s y set) (bound z set)) (more-of "woTimes K") (proof (by decide (sets woMsSet woCatSet))))
		(theorem F woTimesMono ((bound o x p set) (A (wff o x p))) #"sx_mono (wb_timesRule o x p A)" (grows 'woTimesAt '(!! woTimesMore z)))
		(theorem F woMsInj ((n m set) (Y Z R I class)) #"(pr n Y e. I /\ sx_ind R (pr m Z)) /\ ms n = ms m -> n = m"
			`(!! opsUse u (La1i successorExists) @ !! opsUse v (La1i successorExists) @ mpbid (opsInj ,refl ,refl anlr anr) (Lsyl anr (Lsyl anl anl))))
		(theorem F woMsNot ((n set) (Y I class)) #"pr n Y e. I /\ mz = ms n -> mz = u1"
			'(sylc absurd (La1i smMsNe) anr))
		(theorem F woTimesRest ((K R M class) (i y set) (bound k o v p z set)) (rest-of #"woOk K /\ " "woTimes K")
			(proof (by decide woItemRest woUseRestE (same woSeqC) (sets woMsSet woCatSet))))
		(theorem F woTimesSame ((K R class) (i j y x set) (bound k o v p w q z u set))
			(same-of #"woOk K /\ " "woTimes K")
			(proof (by decide woItemOnce woItemRest woUse woMsInj woMsNot (same woCatC) (sets woMsSet woCatSet))))
		(theorem F woTimesOnce ((bound e f h1 set) (A (wff e f h1)) (Y class) (h #"woOk (woRel e f h1 A)"))
			#"sx_ind (wb_timesRule e f h1 A) Y -> Y e. loWith woRests (wb_timesRule e f h1 A) woSames"
			(once (λ (p) `(Lsyl ,p (iand (La1i h) Lid))) 'woTimesMono 'woTimesAt 'woTimesRest 'woTimesSame))

		# -- What a rule derives of octets, by a rule that `once` is for
		(def F local woIndOk ((R class) (dummy y set)) wff #"A. y (sx_ind R y -> y ec. loWith woRests R woSames)")
		(theorem F woIndUse ((R Y class)) #"woIndOk R /\ sx_ind R Y -> Y e. loWith woRests R woSames"
			`(!! opsUse y1 (Lsyl sx_indSet anr) (sylc xElL anr (Lsyl sx_elOf
				(Lmpd (mpbird (Lsyl sx_indCong anr) ,(snd 'anl)) (Lsyl (!! eal y1) ,(fst 'anl)))))))
		(define (at-item e) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,e ,refl))))
		(theorem F woIndRest ((R K X class) (o s p set))
			#"((woIndOk R /\ x_seq o) /\ sx_ind R (pr K (pr s (pr X p)))) /\ ((o = s /\ xSet K) /\ xSet X) -> x_seq p"
			`(!! opsUse v ,(snd 'anr)
				(Lsyl woUseRestE (iand
						(iand (sylc xElL ,(at-item (sym 'anr)) (Lsyl woIndUse (iand ,(fst (fst (fst 'anl))) ,(snd (fst 'anl))))) ,(snd (fst (fst 'anl))))
						,(fst (snd 'anl))))))
		(theorem F woIndOnce ((R K L X Z class) (o r s p q set))
			(flat #"((woIndOk R /\ x_seq o) /\ (sx_ind R (pr K (pr r (pr X p))) /\ sx_ind R (pr L (pr s (pr Z q))))) /\
				(((o = r /\ o = s) /\ (K = L /\ xSet K)) /\ (xSet X /\ xSet Z)) -> X = Z /\ p = q")
			`(!! opsUse v ,(fst (snd 'anr)) (!! opsUse w ,(snd (snd (snd 'anl)))
				,(lets ((v= (at 2 1)) (w= 'anr) (h (fst (up 2))) (e (fst (snd (up 2)))) (o=r (fst (fst e))) (o=s (snd (fst e)))
						(use `(Lsyl woUse (iand
									(iand
										(iand (sylc xElL ,(at-item (sym v=)) (Lsyl woIndUse (iand ,(fst (fst h)) ,(fst (snd h)))))
											(mpbird (Lsyl sx_indCong ,(at-item w=)) ,(snd (snd h))))
										(iand ,(snd (snd e)) (mpbid (Lsyl woSeqC ,o=r) ,(snd (fst h)))))
									(iand ,(fst (snd e)) ,(tr2 o=r o=s))))))
					`(iand ,(tr (sym v=) (tr (fst use) w=)) ,(snd use))))))

		# -- An item F of octets has 2 lemmas for `decide`, F with "Rest": what is left are octets, and F with "Once": the octets fix the
		# item and what is left. A closed `woOk` says both of an item, for the lists of it
		(define (rel f) (string-append "woRel o x p (" f " o x p)"))
		(define (cong-wff f) (string-append "O = R /\\ (X = Y /\\ P = Q) -> (" f " O X P <-> " f " R Y Q)"))
		(define (rest-wff f) (string-append "(x_seq o /\\ " f " s X p) /\\ (o = s /\\ xSet X) -> x_seq p"))
		(define (once-wff f)
			(string-append "(x_seq o /\\ (" f " r X p /\\ " f " s Z q)) /\\ ((o = r /\\ o = s) /\\ (xSet X /\\ xSet Z)) -> X = Z /\\ p = q"))
		(theorem F woByOut ((bound o x p set) (A (wff o x p)) (B wff) (O X P class) (h #"o = O /\ (x = X /\ p = P) -> (A <-> B)")) #"wb_by o x p A O X P -> B"
			`(!! eex o (!! eex x (!! eex p (mpbid (Lsyl h anl) anr)))))
		(theorem F woOkI ((K class) (bound o v p w q set) (A (wff o v p)) (B (wff o w q))
				(a #"pr o (pr v p) e. K -> A") (b #"pr o (pr w q) e. K -> B") (r #"x_seq o /\ A -> x_seq p") (s #"x_seq o /\ (A /\ B) -> v = w /\ p = q"))
			#"woOk K"
			`(!! ax_gen o (!! ax_gen v (!! ax_gen p (!! ax_gen w (!! ax_gen q (exp
				(iand (Lsyl r (anim2 a)) (exp (Lsyl s (iand ,(fst 'anl) (iand (Lsyl a ,(snd 'anl)) (Lsyl b anr)))))))))))))

		(define (sm . parts) (string->symbol (apply str parts)))
		(define (add u name binders stmt proof)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		# the names of 1 small letter in a wff of O, X and P: it binds them
		(define (letters wff)
			(let loop ((cs (string->list wff)) (before #\space) (l '()))
				(cond
					((null? cs) (reverse l))
					((and (<= #\a (car cs) #\z) (memq before '(#\space #\()) (or (null? (cdr cs)) (memq (cadr cs) '(#\space #\)))))
						(let ((v (string->symbol (list->string (list (car cs))))))
							(loop (cdr cs) (car cs) (if (memq v l) l (cons v l)))))
					(else (loop (cdr cs) (car cs) l)))))
		(define (add-def u name wff)
			(let ((ds (letters wff)))
				(put u 'decls (cons (list 'def name 'local (def-text name `((O X P class) ,@(if (null? ds) '() `((dummy ,@ds set)))) 'wff wff) #false)
					(get u 'decls '())))))
		# F is a name for the wff of O, X and P
		(define (named u f wff)
			(add (add-def u (sm f) wff) (sm f 'C) '((O X P R Y Q class)) (cong-wff f) '(:steps (by congr))))
		(define (with-lemmas u f rest once)
			(add (add u (sm f 'Rest) '((X class) (o s p set)) (rest-wff f) rest) (sm f 'Once) '((X Z class) (o r s p q set)) (once-wff f) once))
		(define (closed-item u f)
			(let ((in `(Lsyl (woByOut ,(sm f 'C)) woRelBy)))
				(add u (sm f 'Ok) '((bound o x p set)) (string-append "woOk (" (rel f) ")")
					`(!! woOkI o1 v1 p1 w1 q1 ,in ,in
						(Lsyl ,(sm f 'Rest) (iand Lid (La1i (iani mEqId xSetS))))
						(Lsyl ,(sm f 'Once) (iand Lid (La1i (iani (iani mEqId mEqId) (iani xSetS xSetS)))))))))
		# the lemmas for a class X from those for sets
		(define (for-sets u f rest once)
			(lets ((c (sm f 'C)) (moved (λ (e p) `(mpbid (Lsyl ,c (iand ,refl (iand ,(sym e) ,refl))) ,p))))
				(with-lemmas
					(add (add u (sm f 'RestS) '((o s x p set)) (string-append "(x_seq o /\\ " f " s x p) /\\ o = s -> x_seq p") rest)
						(sm f 'OnceS) '((o r s x z p q set))
						(string-append "(x_seq o /\\ (" f " r x p /\\ " f " s z q)) /\\ (o = r /\\ o = s) -> x = z /\\ p = q") once)
					f
					`(!! opsUse v ,(snd 'anr) (Lsyl ,(sm f 'RestS) (iand (iand ,(fst (fst 'anl)) ,(moved 'anr (snd (fst 'anl)))) ,(fst (snd 'anl)))))
					`(!! opsUse v ,(fst (snd 'anr)) (!! opsUse w ,(snd (snd (snd 'anl)))
						(Lmpd (Lsyl ,(sm f 'OnceS) (iand
									(iand ,(fst (fst (up 2))) (iand ,(moved (at 2 1) (fst (snd (fst (up 2))))) ,(moved 'anr (snd (snd (fst (up 2)))))))
									,(fst (snd (up 2)))))
							(exp (iand ,(tr (sym (at 3 1)) (tr (fst 'anr) (at 3 2))) ,(snd 'anr)))))))))
		# an item that `decide` is enough for, by LEMMAS
		(define (item u f wff . lemmas)
			(closed-item (for-sets (named u f wff) f `(:steps (by decide ,@lemmas)) `(:steps (by decide ,@lemmas))) f))

		# an item that a rule with the proof OK derives, with a number or a set proved by K in front
		(theorem F woLebOk () #"woIndOk wb_lebRule" '(!! ax_gen y (Lsyl sx_elAt woLebOnce)))
		(define (derived u f wff ok k)
			(let ((in `(iand (iand (La1i ,ok) ,(fst 'anl)) ,(snd 'anl))))
				(closed-item (with-lemmas (named u f wff) f
						`(Lsyl woIndRest (iand ,in (iand (iand ,(fst 'anr) (La1i ,k)) ,(snd 'anr))))
						`(Lsyl woIndOnce (iand ,in (iand (iand ,(fst 'anr) (La1i (iani mEqId ,k))) ,(snd 'anr))))) f)))
		(define F (derived F "woU32" #"wb_u u20 O X P" 'woLebOk (tset '(0 . 32))))
		(define F (derived F "woU64" #"wb_u u40 O X P" 'woLebOk (tset '(0 . 64))))
		(define F (derived F "woI32" #"wb_i u20 O X P" 'woLebOk (tset '(1 . 32))))
		(define F (derived F "woI64" #"wb_i u40 O X P" 'woLebOk (tset '(1 . 64))))

		# -- Lists of an item: F of what is joined, for an item G; `ONE` of vectors with 1 element
		(def F local woListsOf ((R O X P class) (dummy n q set)) wff #"E. n E. q (woU32 O n q /\ sx_ind R (pr n (pr q (pr X P))))")
		(theorem F woListsRest ((R class) (o s x p set)) #"(woIndOk R /\ (x_seq o /\ woListsOf R s x p)) /\ o = s -> x_seq p"
			(proof (by decide woU32Rest woIndRest)))
		(theorem F woListsOnce ((R class) (o r s x z p q set))
			#"(woIndOk R /\ (x_seq o /\ (woListsOf R r x p /\ woListsOf R s z q))) /\ (o = r /\ o = s) -> x = z /\ p = q"
			(proof (by decide woU32Rest woU32Once woIndOnce)))
		(define (lists u f g)
			(let ((ok `(anim1 (iand (La1i (!! ax_gen y (Lsyl sx_elAt (!! woTimesOnce o1 x1 p1 ,(sm g 'Ok))))) Lid))))
				(closed-item (for-sets (named u f (string-append "wb_lists o x p (" g " o x p) O X P")) f `(Lsyl woListsRest ,ok) `(Lsyl woListsOnce ,ok)) f)))
		(define (list-of u f g)
			(let ((one (string-append f "One")))
				(lists (item u one (string-append "E. x (X = bytes_one x /\\ " g " O x P)") (sm g 'Rest) (sm g 'Once) '(same seq_oneCong) '(sets xOneSet)) f one)))
		(theorem F woRepC ((X Y N M class)) #"X = Y /\ N = M -> seq_rep X N = seq_rep Y M" (proof (by congr)))
		(define F (item F "woValtype" #"wb_valtype O X P" 'woByteRest 'woByteOnce))
		(define F (list-of F "woValtypes" "woValtype"))
		(define F (item F "woFunctype"
			#"E. a E. b E. q E. r ((wb_byte O (wb_x wb_6 mz) q /\ woValtypes q a r) /\ (woValtypes r b P /\ X = w32_sig a b))"
			'woByteRest 'woByteOnce 'woValtypesRest 'woValtypesOnce))
		(define F (list-of F "woTypes" "woFunctype"))
		(define F (item F "woChar" #"wb_byte O X P /\ paLT X u80" 'woByteRest 'woByteOnce))
		(define F (list-of F "woName" "woChar"))
		(define F (item F "woImport"
			#"E. m E. n E. j E. q E. r E. s ((woName O m q /\ woName q n r) /\ (wb_byte r mz s /\ woU32 s j P) /\ X = w32_import m n j)"
			'woByteRest 'woByteOnce 'woNameRest 'woNameOnce 'woU32Rest 'woU32Once))
		(define F (list-of F "woImports" "woImport"))
		(define F (list-of F "woIndices" "woU32"))
		(define F (item F "woTable" #"E. q E. r ((wb_byte O (wb_x wb_7 mz) q /\ wb_byte q mz r) /\ woU64 r X P)" 'woByteRest 'woByteOnce 'woU64Rest 'woU64Once))
		(define F (list-of F "woTables" "woTable"))
		(define F (item F "woMem" #"E. q (wb_byte O mz q /\ woU64 q X P)" 'woByteRest 'woByteOnce 'woU64Rest 'woU64Once))
		(define F (list-of F "woMems" "woMem"))
		(define F (item F "woExport"
			#"E. n E. k E. j E. q E. r ((woName O n q /\ (wb_byte q k r /\ paLT k u4)) /\ (woU32 r j P /\ X = w32_export n k j))"
			'woByteRest 'woByteOnce 'woNameRest 'woNameOnce 'woU32Rest 'woU32Once))
		(define F (list-of F "woExports" "woExport"))
		(define F (item F "woSome" #"E. f (woU32 O f P /\ X = w32_some f)" 'woU32Rest 'woU32Once))
		(define F (list-of F "woSomes" "woSome"))
		(define F (item F "woLocals" #"E. n E. t E. q ((woU32 O n q /\ woValtype q t P) /\ X = seq_rep t n)" 'woU32Rest 'woU32Once 'woValtypeRest 'woValtypeOnce '(same woRepC)))
		(define F (lists F "woLocalLists" "woLocals"))

		# -- Instructions. The operators of a width are a range of octets, `woFam` says which operator an octet C + O is
		(def F local woFam ((C B O class)) wff #"(pNat C /\ pNat O) /\ B = pAdd C O")
		(theorem F woFamOnce ((C B D O N class)) #"(woFam C B O /\ woFam C D N) /\ B = D -> O = N"
			(proof (by lia :cert ((1 1) (0 -1) (2 1)))))
		# octets as numerals, as `decide` compares them; octets A to B, C + O for the operator O
		(define (literal n) (if (= n 0) "mz" (string-append (if (even? n) "(Tb0 " "(Tb1 ") (literal (quotient n 2)) ")")))
		(define digits '("mz" "u1" "u2" "wb_3" "u4" "wb_5" "wb_6" "wb_7" "u8" "wb_9" "wb_a" "wb_b" "wb_c" "wb_d" "wb_e" "wb_f"))
		(define (hex n) (string-append "(wb_x " (list-ref digits (quotient n 16)) " " (list-ref digits (remainder n 16)) ")"))
		(define F (fold (λ (u n) (add u (sm "woX" n) '() (string-append (hex n) " = " (literal n)) '(:steps (by lia)))) F
			'(16 18 19 32 33 40 41 49 54 55 60 64 65 66 69 80 167 173)))
		(define (is-octet n) `(ax_mp (mEqTrd Lid (La1i ,(sm "woX" n))) anim1))
		(define (both a b) `(ax_mp ,b (ax_mp ,a orim)))
		(define (each . ps) (fold both (car ps) (cdr ps)))
		(define (octets a b) (string-append "paLT " (literal a) " (ms B) /\\ paLT B (ms " (literal b) ")"))
		(define (family a b) (string-append "(" (octets a b) ") /\\ (woFam " (hex a) " B o"))
		(define (is n) (string-append "B = " (literal n) " /\\ "))
		(def F local woPlain ((B I class) (dummy o set)) wff
			(flat (string-append #"(B = mz /\ I = w32_unreachable \/ " (is 167) #"I = w32_wrap \/ " (is 173) #"I = w32_extendI32 mz) \/ ("
				(is 69) #"I = w32_unop w32_op_eqz u20 \/ " (is 80) #"I = w32_unop w32_op_eqz u40) \/
				E. o (" (family 70 79) #" /\ I = w32_relop o u20) \/ " (family 81 90) #" /\ I = w32_relop o u40) \/ "
				(family 106 120) #" /\ I = w32_binop o u20) \/ " (family 124 138) #" /\ I = w32_binop o u40))")))
		(define (in-family last a b) (string-append "(finiteNat o /\\ ~ paLT " last " o) /\\ B = pAdd " (hex a) " o -> " (octets a b)))
		(theorem F woRel32 ((B class) (o set)) (in-family "w32_op_ge_u" 70 79) (proof (by lia :cert (((0 -1)) ((0 1) (1 1))))))
		(theorem F woRel64 ((B class) (o set)) (in-family "w32_op_ge_u" 81 90) (proof (by lia :cert (((0 -1)) ((0 1) (1 1))))))
		(theorem F woBin32 ((B class) (o set)) (in-family "w32_op_rotr" 106 120) (proof (by lia :cert (((0 -1)) ((0 1) (1 1))))))
		(theorem F woBin64 ((B class) (o set)) (in-family "w32_op_rotr" 124 138) (proof (by lia :cert (((0 -1)) ((0 1) (1 1))))))
		(define (fam h l in)
			(lets ((fin (fst (up 2))) (is (fst 'anr)))
				`(iand (Lsyl ,in (iand (iand ,fin ,(fst (snd (up 1)))) ,is)) (iand (iand (iand (La1i (woXNat ,(nat h) ,(nat l))) (Lsyl bNatCv ,fin)) ,is) ,(snd 'anr)))))
		(theorem F woXNat ((H L class) (h #"pNat H") (l #"pNat L")) #"pNat (wb_x H L)" (proof (by lia)))
		(theorem F woPlainTo ((B I class)) #"wb_plain B I -> woPlain B I"
			(each (each 'Lid (is-octet 167) (is-octet 173)) (each (is-octet 69) (is-octet 80)) `(!! eximi o
				,(cases* (snd 'Lid)
					(cases* (snd 'anr) `(orld (orld (orld ,(fam 4 6 'woRel32)))) `(orld (orld (orrd ,(fam 5 1 'woRel64)))))
					(cases* (snd 'anr) `(orld (orrd ,(fam 6 10 'woBin32))) `(orrd ,(fam 7 12 'woBin64)))))))
		(def F local woIndexed ((B X I class)) wff
			(string-append "(" (is 32) #"I = w32_localGet X \/ " (is 33) #"I = w32_localSet X) \/ (" (is 16) #"I = w32_call X \/ " (is 18)
				#"I = w32_returnCall X) \/ (" (is 64) #"X = mz) /\ I = w32_memoryGrow"))
		(theorem F woIndexedTo ((B X I class)) #"wb_indexed B X I -> woIndexed B X I"
			(each (each (is-octet 32) (is-octet 33)) (each (is-octet 16) (is-octet 18)) `(ax_mp ,(is-octet 64) anim1)))
		(def F local woAccess ((B A X I class)) wff
			(string-append (is 40) #"I = w32_load u20 u4 mz X A \/ " (is 41) #"I = w32_load u40 u8 mz X A \/ " (is 49) #"I = w32_load u40 u1 mz X A \/ "
				(is 54) #"I = w32_storeInt u20 u4 X A \/ " (is 55) #"I = w32_storeInt u40 u8 X A \/ " (is 60) #"I = w32_storeInt u40 u1 X A"))
		(theorem F woAccessTo ((B A X I class)) #"wb_access B A X I -> woAccess B A X I" (apply each (map is-octet '(40 41 49 54 55 60))))
		(define F (item F "woInstr"
			(flat (string-append #"E. b E. q (wb_byte O b q /\ (
				woPlain b X /\ P = q \/
				E. x (woU32 q x P /\ woIndexed b x X) \/
				E. x (b = " (literal 65) #" /\ (woI32 q x P /\ X = w32_const u20 x) \/ b = " (literal 66) #" /\ (woI64 q x P /\ X = w32_const u40 x)) \/
				E. x E. r (b = " (literal 19) #" /\ ((woU32 q x r /\ woU32 r mz P) /\ X = w32_returnCallIndirect x)) \/
				E. a E. r E. x (((woU32 q a r /\ paLT a u40) /\ woU32 r x P) /\ woAccess b a x X)))"))
			'woByteRest 'woByteOnce 'woFamOnce 'woU32Rest 'woU32Once 'woI32Rest 'woI32Once 'woI64Rest 'woI64Once '(same woSeqC)))
		(theorem F woInstrTo ((O I P class)) #"wb_instr O I P -> woInstr O I P"
			`(!! eximi b (!! eximi q (ax_mp
				,(each '(ax_mp woPlainTo anim1) '(!! eximi x (ax_mp woIndexedTo anim2)) `(!! eximi x ,(each (is-octet 65) (is-octet 66)))
					`(!! eximi x (!! eximi r ,(is-octet 19))) '(!! eximi a (!! eximi r (!! eximi x (ax_mp woAccessTo anim2))))) anim2))))))
