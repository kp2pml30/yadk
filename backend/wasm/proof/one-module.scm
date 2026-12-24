# A file is at most 1 module. Each item of the format begins octets in at most 1 way
(define-library (backend wasm proof one-module)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp source once) grows same-out use-in same-in)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model wasm wasm32 binary) F) model/wasm/wasm32/binary:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend lisp source once) F) frontend/lisp/source/once:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/one-module"))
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

		# -- From here on an item `F S X P` of octets has 2 lemmas for `decide`: `P` are octets if `O` = `S` are, and `O` fixes `X` and `P`
		(define (rest-wff f) (string-append #"(x_seq o /\ " f #" s X p) /\ (o = s /\ xSet X) -> x_seq p"))
		(define (once-wff f)
			(string-append #"(x_seq o /\ (" f #" r X p /\ " f #" s Z q)) /\ ((o = r /\ o = s) /\ (xSet X /\ xSet Z)) -> X = Z /\ p = q"))
		(theorem F woIndRest ((R K X class) (o s p set) (k #"xSet K") (h #"sx_ind R (pr K (pr s (pr X p))) -> pr K (pr s (pr X p)) e. loWith woRests R woSames"))
			#"(x_seq o /\ sx_ind R (pr K (pr s (pr X p)))) /\ (o = s /\ xSet X) -> x_seq p"
			`(!! opsUse v ,(snd 'anr)
				(Lsyl woUseRestE (iand
						(iand (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))) (Lsyl h ,(snd (fst 'anl)))) ,(fst (fst 'anl)))
						(iand ,(fst (snd 'anl)) (La1i k))))))
		(theorem F woIndOnce ((R K X Z class) (o r s p q set) (k #"xSet K")
				(h #"sx_ind R (pr K (pr r (pr X p))) -> pr K (pr r (pr X p)) e. loWith woRests R woSames"))
			#"(x_seq o /\ (sx_ind R (pr K (pr r (pr X p))) /\ sx_ind R (pr K (pr s (pr Z q))))) /\ ((o = r /\ o = s) /\ (xSet X /\ xSet Z)) -> X = Z /\ p = q"
			`(!! opsUse v ,(fst (snd 'anr)) (!! opsUse w ,(snd (snd (snd 'anl)))
					,(lets ((g (up 2)) (v= (at 2 1)) (w= 'anr) (o=r (fst (fst (snd g)))) (o=s (snd (fst (snd g))))
							(at-x (λ (e) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,e ,refl)))))
							(use `(Lsyl woUse (iand
										(iand (iand (sylc xElL ,(at-x (sym v=))(Lsyl h ,(fst (snd (fst g))))) (mpbird (Lsyl sx_indCong ,(at-x w=)) ,(snd (snd (fst g)))))
											(iand (La1i k) (mpbid (Lsyl woSeqC ,o=r) ,(fst (fst g)))))
										(iand ,refl ,(tr2 o=r o=s))))))
						`(iand ,(tr (sym v=) (tr (fst use) w=)) ,(snd use))))))
		(def F local woU32 ((O X P class)) wff #"wb_u u20 O X P")
		(def F local woU64 ((O X P class)) wff #"wb_u u40 O X P")
		(def F local woI32 ((O X P class)) wff #"wb_i u20 O X P")
		(def F local woI64 ((O X P class)) wff #"wb_i u40 O X P")
		(theorem F woU32Rest ((X class) (o s p set)) (rest-wff "woU32") `(woIndRest ,(tset '(0 . 32)) woLebOnce))
		(theorem F woU64Rest ((X class) (o s p set)) (rest-wff "woU64") `(woIndRest ,(tset '(0 . 64)) woLebOnce))
		(theorem F woI32Rest ((X class) (o s p set)) (rest-wff "woI32") `(woIndRest ,(tset '(1 . 32)) woLebOnce))
		(theorem F woI64Rest ((X class) (o s p set)) (rest-wff "woI64") `(woIndRest ,(tset '(1 . 64)) woLebOnce))
		(theorem F woU32Once ((X Z class) (o r s p q set)) (once-wff "woU32") `(woIndOnce ,(tset '(0 . 32)) woLebOnce))
		(theorem F woU64Once ((X Z class) (o r s p q set)) (once-wff "woU64") `(woIndOnce ,(tset '(0 . 64)) woLebOnce))
		(theorem F woI32Once ((X Z class) (o r s p q set)) (once-wff "woI32") `(woIndOnce ,(tset '(1 . 32)) woLebOnce))
		(theorem F woI64Once ((X Z class) (o r s p q set)) (once-wff "woI64") `(woIndOnce ,(tset '(1 . 64)) woLebOnce))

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

		# -- An item F is right as a class, `woOk`, from its 2 lemmas and back. In F the `wb_` definitions have no bound arguments,
		# so that `decide` can take it
		(define (rel f) (string-append "woRel o x p (" f " o x p)"))
		(define (ok-wff f) (string-append "woOk (" (rel f) ")"))
		(define (cong-wff f) (string-append "O = R /\\ (X = Y /\\ P = Q) -> (" f " O X P <-> " f " R Y Q)"))
		(define (in-wff f) (string-append "xSet X -> (pr a (pr X b) e. " (rel f) " <-> " f " a X b)"))
		(theorem F woElC ((A B C class)) #"A = B -> (A e. C <-> B e. C)" (proof (by congr)))
		(theorem F woByOut ((bound o x p set) (A (wff o x p)) (B wff) (a b q set) (h #"o = a /\ (x = b /\ p = q) -> (A <-> B)")) #"wb_by o x p A a b q <-> B"
			(let ((is `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
				`(ibii (!! eex o (!! eex x (!! eex p (mpbid (Lsyl h anl) anr))))
					(!! xPut o (! xSetS a) (!! xPut x (! xSetS b) (!! xPut p (! xSetS q) (iand ,is (mpbird (Lsyl h ,is) ,(up 3)))))))))
		(theorem F woRelIs ((bound o x p set) (A (wff o x p)) (B wff) (a b q set) (h #"o = a /\ (x = b /\ p = q) -> (A <-> B)"))
			#"pr a (pr b q) e. woRel o x p A <-> B"
			'(bitr (ibii woRelBy woByRel) (woByOut h)))
		(define (in-item c)
			`(!! opsUse v Lid (bitrd (Lsyl woElC (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)))
				(bitrd (La1i (woRelIs ,c)) (Lsyl ,c (iand ,refl (iand anr ,refl)))))))

		(def F local woByteF ((O X P class)) wff #"wb_byte O X P")
		(theorem F woByteFC ((O X P R Y Q class)) (cong-wff "woByteF") (proof (by congr)))
		(theorem F woByteFIn ((bound o x p set) (a b set) (X class)) (in-wff "woByteF") (in-item 'woByteFC))))
