# A block ends: what the records below its item are, and that they are there behind the change, where the block lies in front of the finished ones
(define-library (frontend lisp reader proof endstate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) meet at-of clashed tset)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend object proof simtac) congr)
		(prefix (only (frontend lisp reader proof widerset) F) frontend/lisp/reader/proof/widerset:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/endstate"))
		(import-unit F frontend/lisp/reader/proof/widerset:F)
		(define str string-append)

		# -- What the item means
		(theorem F lrlEndNoDoes ((M B V E C P G K F X Y I W class) (H wff)) #"C = Tb0 (Tb1 u2) /\ lrl_does M B V E C P G K F X Y I W -> H"
			(let ((no (λ (d k) `(sylc absurd (La1i ,(ne 10 k)) ,(tr (sym (downs d 'anl)) (fst 'anr))))))
				(cases* 'anr
					(cases* 'anr (cases* 'anr (no 3 0) (no 3 3)) (cases* 'anr (no 3 5) (cases* 'anr (no 4 1) (no 4 2))))
					(cases* 'anr (no 2 4) (no 2 6)))))
		(theorem F lrlItemEnd ((M B V E C P G K F X Y I W N D Q R class)) #"C = Tb0 (Tb1 u2) /\ lrl_item M B V E C P G K F X Y I W N D Q R -> lrl_doesEnd I W N D R /\ Q = N"
			(let ((no (λ (d k) `(sylc absurd (La1i ,(ne 10 k)) ,(tr (sym (downs d 'anl)) (fst 'anr))))))
				(cases* 'anr
					(cases* 'anr `(Lsyl lrlEndNoDoes (iand ,(downs 2 'anl) ,(fst 'anr))) (no 2 7))
					(cases* 'anr (no 2 8) (cases* 'anr (no 3 9) (snd (snd 'anr)))))))
		(theorem F lrlEndMeansC ((M B V E S I J W C D N class)) #"I = J /\ C = N -> (lrl_means M B V E S I W C D <-> lrl_means M B V E S J W N D)" (proof (by congr)))
		(theorem F lrlEndTakenC ((C D N class) (e set)) "C = N -> (lrl_fresh e C D <-> lrl_fresh e N D)" (proof (by congr)))
		(theorem F lrlEndFreshC ((C D N class) (b e set)) #"b = e /\ C = N -> (lrl_fresh b C D <-> lrl_fresh e N D)" '(bitrd (Lsyl lrlFreshInC anl) (Lsyl lrlEndTakenC anr)))
		(theorem F lrlEndAddC ((C D class) (b e set)) "b = e -> (C = lt_add D b <-> C = lt_add D e)" (proof (by congr)))
		(theorem F lrlEndMoreC ((W A B V class)) "A = B -> (W = pAdd A V <-> W = pAdd B V)" (proof (by congr)))
		(def F local lrlMeansEnded ((M B V E S R W C D class) (b set) (dummy v e set)) wff #"E. v E. e (W = pAdd u1 v /\ ((lrl_fresh b C e /\ D = lt_add e b) /\ lrl_means M B V E S R v C e))")
		(theorem F lrlMeansEnd ((M B V E class) (c p g k f x y s i w q d b t o r set))
			#"(c = Tb0 (Tb1 u2) /\ i = pr (lra_end b t o) r) /\ lrl_means M B V E (pr (lrl_todo c p g k f x y) s) i w q d -> lrlMeansEnded M B V E s r w q d b"
			(open `(Lsyl (!! lrl_meansPop h1 r1 a1 v1 n1 d1) (iand (mpbird (noteqd (Lsyl Teqeq1 ,(fst 'anl))) (La1i ,(ne 10 11))) anr)) (list '(h1 r1 a1 v1 n1 d1)
				(let* ((is (fst 'anr)) (item `(Lsyl lrlItemEnd (iand ,(down (fst 'anl)) ,(fst (snd 'anr)))))) (open (fst item) (list '(b1 t1 o1)
					(let* ((ends 'anr) (as (at-of (meet '((7 b1 t1 . o1) . r1) '((7 b t . o) . r) (tr (sym (tr (down (fst is)) `(sylc xPairEq ,(fst (snd ends)) ,refl))) (downs 2 (snd 'anl)))))) (same (sym (down (snd item)))))
						(ex '(v1 d1) `(iand (mpbid (Lsyl lrlEndMoreC ,(snd (snd ends))) ,(down (snd is)))
							(iand (iand (mpbid (Lsyl lrlEndFreshC (iand ,(as 'b1) ,same)) ,(fst (fst ends))) (mpbid (Lsyl lrlEndAddC ,(as 'b1)) ,(snd (fst ends))))
								(mpbid (Lsyl lrlEndMeansC (iand ,(as 'r1) ,same)) ,(down (snd (snd 'anr))))))))))))))

		# -- What the records are: the block at work from X to L, which others may wait around, and the finished ones from U on
		(def F local lrlInner ((M G X L B T J C class) (dummy m a v set)) wff #"E. m E. a E. v (lrl_begun M G X L mz v m J mz C /\ lrl_headed M X B T m a v)")
		(def F local lrlOuterOf ((M A Q Y T G S I P X D class) (dummy z h w c u n l set)) wff
			(flat #"E. z E. h E. w E. c E. u E. n E. l (lrl_nested M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) G (lrc_out A Q) S I z h w c u n l /\ lrl_outer M G S z h w c u n l X P D)"))
		(def F local lrlEndingAt ((M A Q Y T G O S I P J X B H Z K L U class) (dummy d e r c set)) wff
			(flat #"E. d E. e E. r E. c ((((pNat d /\ pNat e) /\ pNat r) /\ K = pAdd (pAdd d e) r) /\ ((lrlOuterOf M A Q Y T G S I P X d /\ lrlInner M G X L B H J e) /\
				((~ paLT U L /\ ~ paLT O U) /\ (lrlMarks c Z /\ blv_codeBlocks M Z lrl_numbers G c (blv_at U mz) (blv_at O r)))))"))
		(def F local lrlEnds ((M A Q Y T G O S I J X Z K class) (dummy b t p r j l u set)) wff
			(flat #"E. b E. t E. p E. r E. j E. l E. u ((I = pr (lra_end b t p) r /\ J = lra_got j) /\ ((lrc_field M A blf_reader_low l /\ lrc_field M A blf_reader_high u) /\
				lrlEndingAt M A Q Y T G O S r p J X b t Z K l u))"))

		(def F local lrlIsGot ((O class) (dummy q set)) wff "E. q O = lra_got q")
		(theorem F lrlDoneGot ((M C L W N O E class)) "lrl_worked M C L W N mz O E -> lrlIsGot O"
			(open 'Lid (list '(q1) (ex '(q1) (fst 'anr))) (list '(x1 j1 o1 h1 k1) (clashed (meet 0 '(h1 . k1) (fst (snd 'anr)))))))
		(theorem F lrlBegunGot ((M L W J V N O T class) (hM "xSet M") (hL "xSet L")) "lrl_begun M L W J mz V N O mz T -> lrlIsGot O"
			`(Lsyl lrlDoneGot (Lsyl (lrlDoneClasses hM (ax_mp tru lrlNumbersSet) hL) (eori lrlNotGoingOn anr))))
		(theorem F lrlEndBegunC ((M L W X J H V N O P T class)) #"W = X /\ (H = mz /\ P = mz) -> (lrl_begun M L W J H V N O P T <-> lrl_begun M L X J mz V N O mz T)" (proof (by congr)))
		(theorem F lrlEndSumC ((K T D R class)) "T = D -> (K = pAdd T R <-> K = pAdd D R)" (proof (by congr)))
		(theorem F lrlWrittenEnds ((M A Q Y T E Z K class) (a p g k f x y s i o set) (hM "xSet M"))
			"lrl_written M A Q Y T a E (pr (lrl_todo (Tb0 (Tb1 u2)) p g k f x y) s) i o Z K -> lrlEnds M A Q Y T a E s i o x Z K"
			(open 'Lid (list '(p1 h1 w1 a1 v1 n1 c1 l1 t1)
				(let* ((low (fst (fst 'anr))) (nest (fst (snd (fst 'anr)))) (outer (snd (snd (fst 'anr)))))
					(open (snd 'anr) (list '(u1 r1 d1) (let ((done 'anr)) (cases* (down (snd outer))
						`(sylc absurd (La1i (xPairNe ,(tset '(10 p g k f x . y)))) ,(fst (fst 'anr)))
						(open (snd 'anr) (list '(e1) (let ((begun (fst (fst 'anr))) (sizes (snd 'anr)))
							(open `(Lsyl (!! lrl_nestedPopEnd b2 t2 o2 j2 z2 h2 w2 c2 u2 n2 l2 blm_addSet) ,(downs 3 nest)) (list '(b2 t2 o2 j2 z2 h2 w2 c2 u2 n2 l2)
								(let* ((is (fst 'anr)) (parts (snd 'anr)) (begun `(mpbid (Lsyl lrlEndBegunC (iand ,(snd (fst is)) (iand ,(snd (snd is)) ,(fst (snd is))))) ,(down begun))))
									(open `(Lsyl (lrlBegunGot hM xSetS) ,begun) (list '(q2)
										(let* ((is (down is)) (parts (down parts)) (done (downs 4 done)) (high (fst (fst done))) (sizes (downs 2 sizes)))
											(ex '(b2 t2 o2 j2 q2 l1 u1) `(iand (iand ,(fst (fst is)) anr) (iand (iand ,(downs 5 low) ,(fst high))
												,(ex '(c1 e1 r1 d1) `(iand
													(iand (iand ,(fst sizes) ,(fst (snd (fst done)))) (mpbid (Lsyl lrlEndSumC ,(snd sizes)) ,(snd (snd (fst done)))))
													(iand (iand
															,(ex '(z2 h2 w2 c2 u2 n2 l2) `(iand ,(snd parts) ,(fst (fst parts))))
															,(ex '(n1 a1 v1) `(iand ,(down begun) ,(snd (fst parts)))))
														(iand ,(snd high) (iand (Lsyl (bi1i (!! lrlMarksAll q8 q9)) ,(fst (snd done))) ,(snd (snd done)))))))))))))))))))))))))))

		# -- The block in front of the finished ones
		(define put-set `(smSetSet xSetS (xSetP xSetS ,(num-set 0))))
		(define done-set '(smSetSet xSetS (xSetP xSetS (xSetP xSetS xSetS))))
		(theorem F lrlMarkSameC ((D Z class) (k b set)) #"k = b -> ((pr k mz e. D <-> lrlSome Z k) <-> (pr b mz e. D <-> lrlSome Z b))" (proof (by congr)))
		(theorem F lrlMarksUse ((D Z class) (b set)) "lrlMarks D Z -> (pr b mz e. D <-> lrlSome Z b)" (use-all '(k1) '(b) 'lrlMarkSameC))
		(theorem F lrlEndSetC ((N Z W L D U V class)) "Z = W -> (blv_codeBlocks N Z lrl_numbers L D U V <-> blv_codeBlocks N W lrl_numbers L D U V)" (proof (by congr)))
		(define begun #"((lrl_begun M a x l mz g n q mz e /\ q = lra_got j) /\ lrl_headed M x b t n f g)")
		(define sizes #"((((pNat v /\ pNat y) /\ (pNat u /\ pNat r)) /\ (pNat e /\ pNat d)) /\ ((l = pAdd x y /\ u = pAdd v y) /\ (pNat o /\ (~ paLT o u /\ ~ paLT v x))))")
		(define ground (str "((" begun #" /\ " sizes #") /\ ((bytes_slice N v y = bytes_slice M x y /\ (~ lrlSome z b /\ lrlMarks c z)) /\ lrl_but M N u o mz)) /\ blv_codeBlocks M z lrl_numbers a c (blv_at u mz) (blv_at o r)"))
		(define more "(yb_set z b (pr t j))")
		(theorem F lrlEndBlocks ((M N class) (a x l g n q e j b t f v y u r d o z c set) (hM "xSet M"))
			(str ground " -> blv_codeBlocks N " more " lrl_numbers a (yb_set c b mz) (blv_at v mz) (blv_at o (pAdd e r))")
			(let* ((g (fst 'anl)) (sz (snd g)) (nats (fst sz)) (u (fst (snd (fst nats)))) (r (snd (snd (fst nats)))) (ends (snd sz)) (o (fst (snd ends))) (below (fst (snd (snd ends))))
					(facts (fst (snd 'anl))) (free (fst (snd facts)))
					(old `(Lsyl (!! lrl_blocksGrown w9 xSetS ,(tset '(u . 0)) ,(tset '(o . r))) (iand ,free (Lsyl (lrlBlocksSame xSetS) (iand (iand (iand (iand (iand ,u ,o) (iand ,u (iand ,o ,r))) ,(snd (snd 'anl)))
						(iand (Lsyl ordIrrefl ,u) (iand ,below (Lsyl ordIrrefl ,o)))) anr))))))
				(open `(Lmpd ,below (Lsyl (!! cgc_left f1) (iand ,u ,o))) (list '(f1)
					(let* ((d (λ (p) (downs 2 p))) (is 'anr))
						`(!! opsUse z3 (La1i ,done-set) (mpbid (Lsyl lrlEndSetC anr) (Lsyl (lrl_endBegun hM xSetS) (iand
							(iand ,(d (fst g)) (iand (iand (iand ,(d (fst (fst nats))) (iand (Lsyl indNatCv ,(fst '(Lsyl anr anl))) ,(d r))) ,(d (fst (snd nats))))
								(iand ,(d (fst (fst ends))) (iand ,(d (snd (fst ends))) ,(sym (snd '(Lsyl anr anl)))))))
							(iand (iand ,(d (fst facts)) (mpbird (noteqd (Lsyl lrlMarksUse ,(d (snd (snd facts))))) ,(d free)))
								(iand (mpbird (Lsyl lrlEndSetC anr) ,(d old)) (iand (La1i (ax_mp tru lrlInSelf))
									(mpbird (Lsyl lnInC (iand ,refl anr)) (Lsyl (bi2i (obl_setAt xSetS (xSetP xSetS xSetS))) (orld (iand ,refl ,refl))))))))))))))))
		(theorem F lrlEndCount ((D E R K class)) #"((pNat D /\ pNat E) /\ pNat R) /\ K = pAdd (pAdd D E) R -> K = pAdd D (pAdd E R)" (proof (by lia :cert ((0 1)))))
		(theorem F lrlEndTop ((V Y U O X class)) #"(((pNat V /\ pNat Y) /\ pNat O) /\ pNat X) /\ (U = pAdd V Y /\ (~ paLT O U /\ ~ paLT V X)) -> ~ paLT O V /\ ~ paLT O X" (proof (by lia :cert (((0 -1) (1 1)) ((2 1) (0 -1) (1 1))))))
		(theorem F lrlEndUp ((V Y U class)) #"(pNat V /\ pNat Y) /\ U = pAdd V Y -> ~ paLT U V" (proof (by lia :cert ((0 -1)))))
		(theorem F lrlEndPartsC((N Z L D U O R E S class)) #"D = E /\ R = S -> (blv_codeBlocks N Z lrl_numbers L D U (blv_at O R) <-> blv_codeBlocks N Z lrl_numbers L E U (blv_at O S))" (proof (by congr)))
		(theorem F lrlEndMarksC ((D E Z class)) "D = E -> (lrlMarks D Z <-> lrlMarks E Z)" (proof (by congr)))
		(theorem F lrlEndFinished ((M N A K class) (a x l g n q e j b t f y u r d o z c set) (bound v set) (hM "xSet M"))
			(str "(" ground #") /\ ((pNat x /\ lrc_field N A blf_reader_high v) /\ K = pAdd (pAdd d e) r) -> lrl_finished N A a o " more " x d K")
			(let* ((g (fst (fst 'anl))) (sz (snd g)) (nats (fst sz)) (e (fst (snd nats))) (r (snd (snd (fst nats)))) (ends (snd sz)) (facts (fst (snd (fst 'anl)))) (d (λ (p) (downs 2 p)))
					(top `(Lsyl lrlEndTop (iand (iand (iand ,(fst (fst nats)) ,(fst (snd ends))) ,(fst (fst 'anr))) (iand ,(snd (fst ends)) ,(snd (snd ends)))))))
				`(!! opsUse d3 (La1i ,put-set) (!! opsUse r3 ,(down `(Lsyl blr_natSet (sylc pAddNat ,e ,r)))
					,(ex '(v r3 d3) `(iand
						(iand (iand ,(d (snd (fst 'anr))) (iand ,(d (snd (snd (snd ends)))) ,(d (fst top))))
							(iand (mpbird (Lsyl lgNatC anr) ,(d `(sylc pAddNat ,e ,r)))
								,(tr (d `(Lsyl lrlEndCount (iand (iand (iand ,(snd (snd nats)) ,e) ,r) ,(snd 'anr)))) (congr 'congr_pAdd refl (sym 'anr)))))
						(iand (Lsyl (bi2i (!! lrlMarksAll q8 q9)) (mpbird (Lsyl lrlEndMarksC (Lsyl anr anl)) ,(d `(Lsyl (lrlMarksMore (xSetP xSetS xSetS)) (iand ,(snd (snd facts)) ,(fst (snd facts)))))))
							(mpbird (Lsyl lrlEndPartsC (iand (Lsyl anr anl) anr)) ,(d '(Lsyl (lrlEndBlocks hM) anl))))))))))

		# -- All records behind the change of the octets D
		(theorem F lrlButPart ((D P L M N A Q K O I J class)) #"((lrc_ready P L M A Q K /\ lrc_ends M A Q O) /\ blm_same D M N) /\ (blm_far D (blm_span I J) /\ (~ paLT I A /\ ~ paLT O J)) -> lrl_but M N I J mz"
			`(Lsyl lrl_sameBut (iand (iand ,(snd 'anl) (Lsyl lrlReadableTo (iand ,(fst 'anl) ,(snd 'anr)))) (Lsyl lrl_farSpares ,(fst 'anr)))))
		(define room #"((lrc_ready P L M A Q W /\ lrc_ends M A Q o) /\ blm_same D M N)")
		(define fars #"(blm_far D (blm_span (lrc_nodes A Q) (lrc_symbols A Q)) /\ (blm_far D (blm_span (lrc_out A Q) x) /\ blm_far D (blm_span u o)))")
		(define moved #"(((pNat v /\ pNat y) /\ ((l = pAdd x y /\ u = pAdd v y) /\ ~ paLT v x)) /\ bytes_slice N v y = bytes_slice M x y)")
		(define fields #"(lrc_field N A blf_reader_low x /\ lrc_field N A blf_reader_high v)")
		(theorem F lrlEndWritten ((D P L M N A Q Y T K W class) (a o s i p q j b t z l u y set) (bound x v set) (hM "xSet M"))
			(str "(((" room #" /\ " fars #") /\ (" moved #" /\ " fields #")) /\ (q = lra_got j /\ ~ lrlSome z b)) /\ lrlEndingAt M A Q Y T a o s i p q x b t z K l u -> lrl_written N A Q Y T a o s i p " more " K")
			(open 'anr (list '(d1 e1 r1 c1) (open (fst (fst (snd 'anr))) (list '(z1 h1 w1 g1 u1 n1 k1) (open (down (snd (fst (snd 'anr)))) (list '(m1 a1 v1)
				(let* ((g (downs 3 'anl)) (change (fst g)) (known (snd g)) (room (fst (fst change))) (fars (snd (fst change))) (moved (fst (snd change))) (fields (snd (snd change)))
						(counts (downs 2 'anr)) (outer-of (down 'anr)) (inner 'anr)
						(sums (fst counts)) (done (snd (snd counts))) (nest (fst outer-of)) (outer (snd outer-of)) (begun (fst inner)) (headed (snd inner))
						(ready (fst (fst room))) (ends (snd (fst room))) (nats `(Lsyl lrc_readyNats ,ready)) (out `(Lsyl lrc_nat_out ,nats)) (o (fst (snd ends)))
						(sizes (fst moved)) (vy (fst sizes)) (is (fst (snd sizes))) (x (fst (fst `(Lsyl lrlHeadedSizes ,headed)))) (u `(mpbird (Lsyl lgNatC ,(snd is)) (sylc pAddNat ,(fst vy) ,(snd vy))))
						(top `(Lsyl lrlEndTop (iand (iand (iand ,vy ,o) ,x) (iand ,(snd is) (iand ,(snd (fst done)) ,(snd (snd sizes)))))))
						(from `(Lsyl (lrl_nestedFrom blm_addSet) (iand ,out ,nest))) (w (fst (fst from))) (first-op (snd (fst from)))
						(x-out `(Lsyl lrlInsideLow (iand (iand ,out (iand ,first-op ,x)) (iand (Lsyl lrlInsideLow (iand (iand ,out (iand ,w ,first-op)) (iand ,(snd (snd from)) ,(fst (snd from))))) ,(fst outer)))))
						(v-out `(Lsyl lrlInsideLow (iand (iand ,out (iand ,x ,(fst vy))) (iand ,x-out ,(snd (snd sizes))))))
						(from-out (λ (nat above) `(Lsyl lrlInsideLow (iand (iand ,(fst nats) (iand ,out ,nat)) (iand (Lsyl lrlOutUp ,ready) ,above)))))
						(u-out `(Lsyl lrlInsideLow (iand (iand ,out (iand ,(fst vy) ,u)) (iand ,v-out (Lsyl lrlEndUp (iand ,vy ,(snd is)))))))
						(front `(Lsyl lrlButPart (iand ,room (iand ,(fst (snd fars)) (iand (Lsyl lrlOutUp ,ready) ,(snd top)))))) (behind `(Lsyl lrlButPart (iand ,room (iand ,(snd (snd fars)) (iand ,(from-out u u-out) (Lsyl ordIrrefl ,o))))))
						(wide `(iand (iand ,out ,front) ,x)) (less '(La1i (ax_mp tru lrlLessSelf))))
					(ex '(z1 h1 w1 g1 u1 n1 k1 x d1) `(iand (iand ,(fst fields) (iand
							(Lsyl (lrl_nestedKept blm_addSet) (iand (iand (iand (iand (Lsyl lrc_nat_nodes ,nats) (Lsyl lrc_nat_symbols ,nats)) (iand ,(snd room) ,(fst fars)))
								(iand (iand ,out (Lsyl lrlInside (iand ,wide (iand (Lsyl ordIrrefl ,out) ,(fst outer))))) ,less)) ,nest))
							(Lsyl lrlOuterGoes (iand (iand (iand ,wide ,less) (iand ,(snd (snd from)) (Lsyl ordIrrefl ,x))) ,outer))))
						(Lsyl (!! lrlEndFinished v hM) (iand (iand (iand
								(iand (iand (iand ,begun ,(fst known)) ,headed) (iand (iand (iand ,vy (iand ,u ,(snd (fst sums)))) (iand ,(snd (fst (fst sums))) ,(fst (fst (fst sums)))))
									(iand ,is (iand ,o (iand ,(snd (fst done)) ,(snd (snd sizes)))))))
								(iand (iand ,(snd moved) (iand ,(snd known) ,(fst (snd done)))) ,behind)) ,(snd (snd done)))
							(iand (iand ,x ,(snd fields)) ,(snd sums))))))))))))))
))
