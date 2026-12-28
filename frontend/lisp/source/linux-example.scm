# What the plainest events are on Linux, and that an exit status belongs to 1 way for a program to end
(define-library (frontend lisp source linux-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed at-of)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp source steps) wits)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/linux-example"))
		(import-unit F frontend/lisp/source/linux:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define F (congr-lemmas F '((pr 2 #f))))
		(define (word codes) (foldr (λ (c l) `(2 (8 . ,c) . ,l)) '(0 . 0) codes))
		(define (spares k) (map (λ (i) (string->symbol (str "d" i))) (iota 1 1 (+ k 1))))

		(theorem F pub lke_ok ((G H class)) #"lk_event lm_ok G H <-> H = pr (linux_amd64_exitEvent mz) G"
			(let*
				((clash (λ (is) (λ (names o) (el-ex names (leaf (clashed (meet '(0 . 0) o is))))))) (other (clash (fst (fst 'anr)))) (asked (clash (fst 'anr))))
				(with-dummies (d1 d2 d3 d4 d5 d6)
					`(ibii
						,(el 'Lid
							(el-or
								(list (leaf (snd 'anr)) (other '(m g) '(1 . m)) (other '(n m g) '(4 . 0)) (other '(s t g) '(2 s . t)) (other '(s n r) '(3 . s))
									(other '(n r) '(5 . 0)) (asked '(m n) `(6 (10 . ,(word '(112 117 116))) m . n)) (asked '(n) '(7 . n)))))
						,(nth-or 0 8 `(iand ,refl Lid))))))

		# -- Writes

		(theorem F lkSet ((A class)) #"x_seq A -> xSet A" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F lkSaidC ((M N class)) #"M = N -> lk_said M = lk_said N" (proof (by congr)))
		(theorem F lkNextC ((S T B N C D M class)) #"T = C /\ (B = D /\ N = M) -> (lk_next S T B N <-> lk_next S C D M)" (proof (by congr)))
		(theorem F lkMovedC ((N M R Q class)) #"N = M /\ R = Q -> (io_moved N R <-> io_moved M Q)" (proof (by congr)))
		(theorem F lkTakenC ((T U B C R Q class)) #"T = U /\ (B = C /\ R = Q) -> io_cat T (seq_take B R) = io_cat U (seq_take C Q)" (proof (by congr)))
		(def F local lkWriteP ((F S class) (x y set) (dummy t b n r g set)) wff
			#"E. t E. b E. n E. r E. g ((lk_next S t b n /\ io_moved n r) /\ (x = pr t g /\ y = pr (io_cat t (seq_take b r)) (pr (linux_amd64_writeEvent F b r) g)))")
		(theorem F lkWriteC ((F S class) (x y v w set)) #"x = v /\ y = w -> (lkWriteP F S x y <-> lkWriteP F S v w)" (proof (by congr)))
		(define (rule-at c) `(!! relationAt a1 b1 (exp (Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F lkWriteAt ((F S class) (x y set)) #"iterEdge x y (lk_write F S) <-> lkWriteP F S x y" (with-dummies ,(spares 5) (rule-at 'lkWriteC)))
		(theorem F lkAll ((S N class)) #"bytes_seq S N /\ io_moved N N -> lk_next S mz S N /\ io_cat mz (seq_take S N) = S"
			`(iand (iand ,(fst (fst 'anr)) (iand anl
					(mpbird (Lsyl ioStartsC (Lsyl ioCatNilL anl)) (Lsyl ioStartsAll (iand (Lsyl x_seqView anl) ,refl)))))
				,(tr '(Lsyl ioCatC (iand (La1i mEqId) ioTakeAll)) '(Lsyl ioCatNilL anl))))
		(theorem F lkTellsC ((S R K L class) (g set)) #"S = R /\ K = L -> (lk_tells S g K <-> lk_tells R g L)" (proof (by congr)))
		(theorem F lkNatSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(define call-sets '((s (Lsyl lkSet (Lsyl x_seqView anl))) (n (Lsyl lkNatSet (Lsyl bytes_nat anl)))))
		(define (sylc-call s n) `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,s ,n))) ,refl))
		(theorem F lkTold ((S N class) (g set)) #"bytes_seq S N /\ io_moved N N -> lk_tells S g (pr (linux_amd64_writeEvent u2 S N) g)"
			(gets 0 call-sets
				(lets ((is (λ (i) (at 8 i))) (all `(Lsyl lkAll ,(up 8))) (parts `(iand ,(is 4) (iand ,(is 1) ,(is 2)))) (r=n (is 8))
						(taken (tr (is 1) (to (sym (snd all)) `(Lsyl lkTakenC (iand ,(is 4) (iand ,(is 1) ,(tr r=n (is 2))))))))
						(write
							(ex '(z s n r u)
								`(iand (iand (mpbird (Lsyl lkNextC ,parts) ,(fst all)) (mpbird (Lsyl lkMovedC (iand ,(is 2) ,(tr r=n (is 2)))) ,(snd (up 8))))
									(iand ,(tr (is 5) `(sylc xPairEq ,(sym (is 4)) ,(sym (is 7))))
										,(tr (is 6)
											`(sylc xPairEq ,taken ,(tr (is 3) `(sylc xPairEq (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 ,(sym r=n)))) ,(sym (is 7))))))))))
						(chain `(Lsyl ioRS (iand (Lsyl ioR0 (La1i mEqId)) (Lsyl (bi2i lkWriteAt) ,write)))))
					(wits `((j ,(tset '((1 2 s . n) . g))) (z ,(num-set 0)) (x ,(tset '(0 . g))) (y ,(tset '(s . j))) (u (! xSetS g)) (r (! xSetS n)))
						(ex '(s j)
							`(iand ,(ex '(x y) `(iand (iand ,(is 5) ,(is 6)) ,chain))
								(orld (iand ,(is 1) ,(sym (tr (is 3) (sylc-call (is 1) (is 2))))))))))))
		(theorem F lkCallSet ((S N class) (g set)) #"bytes_seq S N /\ io_moved N N -> xSet (pr (linux_amd64_writeEvent u2 S N) g)"
			(gets 0 call-sets
				(wits `((j ,(tset '((1 2 s . n) . g)))) `(Lsyl (!! iex j) ,(tr (at 3 3) (sylc-call (at 3 1) (at 3 2)))))))
		(theorem F pub lke_error ((N class) (m g set))
			#"bytes_seq (lk_said m) N /\ io_moved N N -> lk_event (lm_err m) g (pr (linux_amd64_exitEvent u1) (pr (linux_amd64_writeEvent u2 (lk_said m) N) g))"
			(with-dummies ,(spares 4)
				(gets 0 '((h lkCallSet))
					(wits '((q (! xSetS m)))
						(nth-or 1 8 (ex '(q h)
							`(iand
								(iand (Lsyl xEq2 ,(sym 'anr)) (mpbird (Lsyl lkTellsC (iand (Lsyl lkSaidC anr) ,(at 2 1))) (Lsyl lkTold ,(up 2))))
								(Lsyl xEq2 ,(sym (at 2 1))))))))))

		# -- Exits: that one was added by an event that is another only repeats one before

		(theorem F lkExits ((h k set) (E C class) (he #"xSet E")) #"io_exits k C /\ k = pr E h -> E = linux_amd64_exitEvent C \/ io_exits h C"
			(wits '((d he))
				(cases* `(Lsyl ioExitCons (iand ,(fst 'anl) ,(tr (snd 'anl) (sym '(Lsyl xEq1 anr)))))
					`(orld ,(tr (sym (snd 'anl)) 'anr)) '(orrd anr))))
		(theorem F lkSkip ((h k set) (E C class) (Q wff) (he #"xSet E") (ne #"E = linux_amd64_exitEvent C -> Q") (more #"io_exits h C -> Q"))
			#"io_exits k C /\ k = pr E h -> Q" '(Lsyl (eori ne more) (lkExits he)))
		(define (the x h) (list 'the x h))
		(define exit-event (cons 60 (the 'C 'hc)))
		(define write-event `(1 ,(the 'F 'hf) b . r))
		# G -> io_exits h C from the proofs that K has an exit, and that it is EVENT and then h
		(define (skip event has is) `(Lsyl (lkSkip ,(tset event) ,(clashed (meet event exit-event 'Lid)) Lid) (iand ,has ,is)))
		(def F local lkWP ((g set) (C class) (dummy y t k set)) class #"{y | A. t A. k (y = pr t k -> x_seq t /\ (io_exits k C -> io_exits g C))}")
		(theorem F lkWPAt ((g y set) (C class) (bound t k set))
			#"y ec. lkWP g C <-> A. t A. k (y = pr t k -> x_seq t /\ (io_exits k C -> io_exits g C))"
			'(!! mBeta z @ !! aleqd t @ !! aleqd k @ imeq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F lkWPUse ((g y set) (C class) (bound t k set)) #"y ec. lkWP g C /\ y = pr t k -> x_seq t /\ (io_exits k C -> io_exits g C)"
			'(Lmpd anr (Lsyl (!! eal k) (Lsyl (!! eal t) (Lsyl (bi1i (!! lkWPAt t k)) anl)))))
		(theorem F lkWP0 ((g x set) (C T class) (hs #"x_seq T") (ht #"xSet T")) #"x = pr T g -> x ec. lkWP g C"
			(let ((same `(xInjD ht xSetS xSetS xSetS ,(tr2 'anl 'anr))))
				`(Lsyl (bi2i (!! lkWPAt t k)) (!! iald t @ !! iald k @ exp @ iand
					(mpbid (Lsyl ioSeqC ,(fst same)) (La1i hs))
					(bi2d (Lsyl ioExitsH ,(snd same)))))))
		(theorem F lkWPS ((G wff) (F S C class) (g v w set) (hf #"xSet F") (hc #"xSet C")) #"(G /\ v ec. lkWP g C) /\ iterEdge v w (lk_write F S) -> w ec. lkWP g C"
			(open '(Lsyl (bi1i lkWriteAt) anr)
				(list '(t b n r j)
					(note `(Lsyl lkWPUse (iand ,(snd (fst (up 1))) ,(fst (snd 'anr))))
						(note `(Lsyl ioCatSeq (iand ,(fst 'anr) (Lsyl ioTakeSeq (iand ,(fst (snd (fst (fst (at 2 1))))) ,(snd (fst (at 2 1)))))))
							(gets 0 '((q (Lsyl lkSet anr)))
								`(Lsyl (bi2i (!! lkWPAt u k)) (!! iald u @ !! iald k @ exp
									,(let ((same `(xInjD xSetS xSetS xSetS ,(tset (cons write-event 'j)) ,(tr2 'anr (tr (snd (snd (at 5 1))) (sym `(Lsyl xEq1 ,(at 5 4))))))))
										`(iand (mpbid (Lsyl ioSeqC ,(tr (sym (at 5 4)) (sym (fst same)))) ,(at 5 3))
											(exp (Lmpd ,(skip write-event 'anr (down (snd same))) ,(snd (at 6 2))))))))))))))
		(theorem F lkWrites ((F S C class) (g set) (bound t k set) (hf #"xSet F") (hc #"xSet C")) #"lk_writes F S t g k /\ io_exits k C -> io_exits g C"
			(open 'anl
				(list '(x y)
					`(Lmpd ,(snd 'anl) ,(snd `(Lsyl lkWPUse (iand
						(Lsyl (!! ioInd v w (lkWPS hf hc)) (iand (iand (La1i tru) (Lsyl (lkWP0 ioSeqNil ,(num-set 0)) ,(fst (fst 'anr)))) ,(snd 'anr)))
						,(snd (fst 'anr)))))))))
		(theorem F lkFails ((F S T C class) (g k set) (hf #"xSet F") (hc #"xSet C")) #"lk_fails F S T g k /\ io_exits k C -> io_exits g C"
			(open 'anl (list '(b n r) (skip write-event (snd 'anl) (snd 'anr)))))
		(theorem F lkMoves ((F S T N C class) (g k set) (hf #"xSet F") (hn #"xSet N") (hc #"xSet C")) #"lk_moves F S T N g k /\ io_exits k C -> io_exits g C"
			(open 'anl (list '(b m) (skip `(1 ,(the 'F 'hf) b . ,(the 'N 'hn)) (snd 'anl) (snd 'anr)))))
		(theorem F lkPuts ((X V C class) (g k set) (hc #"xSet C")) #"lk_put X V g k /\ io_exits k C -> io_exits g C"
			`(imp ,(el-ex '(f p s)
				`(Lsyl (eori ,(el-ex '(n) '(Lsyl (exp (lkMoves xSetS xSetS hc)) anr)) (Lsyl (exp (lkFails xSetS hc)) anr)) anr))))
		(theorem F lkExitsBack ((g h set) (C class)) #"h = g /\ io_exits h C -> io_exits g C" '(mpbid (Lsyl ioExitsH anl) anr))
		(theorem F lkTells ((S C class) (g k set) (hc #"xSet C")) #"lk_tells S g k /\ io_exits k C -> io_exits g C"
			(open 'anl
				(list '(t j)
					`(Lsyl (lkWrites ,(num-set 2) hc) (iand ,(fst 'anr)
						,(cases* (snd 'anr)
							`(Lsyl lkExitsBack (iand ,(snd 'anr) ,(snd (up 2))))
							`(Lsyl (lkFails ,(num-set 2) hc) (iand anr ,(snd (up 2))))))))))

		# -- The events of the program that an exit with C needs

		(def F local lkStepP ((x y set) (dummy h g e k set)) wff #"E. h E. g E. e E. k ((x = pr h g /\ y = pr (pr e h) k) /\ lk_event e g k)")
		(theorem F lkEventC ((e f g h k j set)) #"e = f /\ (g = h /\ k = j) -> (lk_event e g k <-> lk_event f h j)" (proof (by congr)))
		(theorem F lkStepC ((x y v w set)) #"x = v /\ y = w -> (lkStepP x y <-> lkStepP v w)" (proof (by congr)))
		(theorem F lkStepAt ((x y set)) #"iterEdge x y lk_step <-> lkStepP x y" (with-dummies ,(spares 4) (rule-at 'lkStepC)))
		(theorem F lkChainL ((a b y set) (R class)) #"a =s b -> (io_chain a R y <-> io_chain b R y)" '(!! exeqd n (Lsyl foldInit Lid)))
		(theorem F lkLinuxAt ((H class) (g set) (bound x y h k set))
			#"g ec. lm_linux H <-> E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lk_step y)) /\ io_chain g io_adds k)"
			'(!! mBeta z @ !! exeqd x @ !! exeqd y @ !! exeqd h @ !! exeqd k @ aneq2d lkChainL))
		(def F local lkHP ((e set) (dummy h set)) class #"{h | io_has h e}")
		(theorem F lkHPAt ((e y set)) #"y ec. lkHP e <-> io_has y e" '(!! mBeta x (Lsyl ioHasH (bi2i mSetEq))))
		(theorem F lkHPS ((G wff) (e v w set)) #"(G /\ v ec. lkHP e) /\ iterEdge v w io_adds -> w ec. lkHP e"
			(open '(Lsyl (bi1i (!! ioAddAt d)) anr)
				(list '(d) `(Lsyl (bi2i lkHPAt) (Lsyl ioHasMore (iand (Lsyl (bi1i lkHPAt) ,(snd (fst 'anl))) anr))))))
		(theorem F lkMore ((g k set) (C class)) #"io_chain g io_adds k /\ io_exits g C -> io_exits k C"
			(open 'anr
				(list '(e)
					`(Lsyl (!! iex e) (iand ,(fst 'anr) (Lsyl (bi1i lkHPAt) (Lsyl (!! ioInd v w lkHPS)
						(iand (iand (La1i tru) (Lsyl (bi2i lkHPAt) ,(snd 'anr))) ,(fst 'anl)))))))))

		# other names for what there is
		(theorem F lkSome ((Q class) (h set) (bound e f set)) #"E. e (e ec. Q /\ io_has h e) -> E. f (f ec. Q /\ io_has h f)"
			'(!! eex e @ !! xPut f (! xSetS e) (mpbird (aneqd (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) (Lsyl ioHasC anr)) anl)))
		(theorem F lkSomeH ((H Q class) (bound i h f set))
			#"E. i (i ec. H /\ E. f (f ec. Q /\ io_has i f)) -> E. h (h ec. H /\ E. f (f ec. Q /\ io_has h f))"
			'(!! eex i @ !! xPut h (! xSetS i)
				(mpbird (aneqd (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) (Lsyl (!! exeqd f (aneq2d ioHasH)) anr)) anl)))
		# the events in Q are the only ones whose calls have an exit with C: then a history on Linux with one is of a program with one
		(def F local lkJ ((Q C class) (dummy y h k f set)) class
			#"{y | A. h A. k (y = pr h k -> io_exits k C -> E. f (f ec. Q /\ io_has h f))}")
		(theorem F lkJAt ((Q C class) (y set) (bound h k f set))
			#"y ec. lkJ Q C <-> A. h A. k (y = pr h k -> io_exits k C -> E. f (f ec. Q /\ io_has h f))"
			'(!! mBeta z @ !! aleqd h @ !! aleqd k @ imeq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F lkJUse ((Q C class) (y set) (bound h k f set)) #"y ec. lkJ Q C /\ y = pr h k -> io_exits k C -> E. f (f ec. Q /\ io_has h f)"
			'(Lmpd anr (Lsyl (!! eal k) (Lsyl (!! eal h) (Lsyl (bi1i (!! lkJAt h k f)) anl)))))
		(theorem F lkJ0 ((Q C class) (x set)) #"x = pr mz mz -> x ec. lkJ Q C"
			`(Lsyl (bi2i (!! lkJAt h k f)) (!! iald h @ !! iald k @ exp @ exp
				(Lsyl ioExitsNil (iand ,(snd `(xInjD xSetS xSetS ,(num-set 0) ,(num-set 0) ,(tr2 (down 'anr) (up 2)))) anr)))))
		(theorem F lkJS ((G wff) (Q C class) (v w set) (bound e g k set)
				(only #"lk_event e g k /\ io_exits k C -> e ec. Q \/ io_exits g C"))
			#"(G /\ v ec. lkJ Q C) /\ iterEdge v w lk_step -> w ec. lkJ Q C"
			(open '(Lsyl (bi1i lkStepAt) anr)
				(list '(h g e k)
					`(Lsyl (bi2i (!! lkJAt i j f)) (!! iald i @ !! iald j @ exp @ exp
						,(let ((same `(xInjD xSetS xSetS ,(tset '(e . h)) xSetS ,(tr2 (down 'anr) (snd (fst (at 3 1)))))))
							(cases* `(Lsyl only (iand ,(snd (at 3 1)) (Lsyl lkExitsBack (iand ,(snd same) anr))))
								`(Lsyl (!! lkSome e f) (Lsyl (!! iex e) (iand anr (Lsyl ioHasHere ,(down (fst same))))))
								(open `(Lmpd anr (Lsyl (!! lkJUse h g u) (iand ,(snd (fst (up 4))) ,(fst (fst (at 4 1))))))
									(list '(u) `(Lsyl (!! lkSome u f) (Lsyl (!! iex u) (iand ,(fst 'anr) (Lsyl ioHasMore (iand ,(snd 'anr) ,(downs 2 (fst same))))))))))))))))
		(theorem F lkNeeds ((H Q C class) (g set) (bound h f e k j set)
				(only #"lk_event e j k /\ io_exits k C -> e ec. Q \/ io_exits j C"))
			#"g ec. lm_linux H /\ io_exits g C -> E. h (h ec. H /\ E. f (f ec. Q /\ io_has h f))"
			(open `(Lsyl (bi1i (!! lkLinuxAt x y i l)) anl)
				(list '(x y i l)
					(let ((at-end
								`(Lsyl (!! ioInd v w (!! lkJS e j k only)) (iand (iand (La1i tru) (Lsyl lkJ0 ,(fst (fst (fst 'anr))))) ,(snd (snd (fst 'anr)))))))
						`(Lsyl (!! lkSomeH i h f) (Lsyl (!! iex i) (iand ,(fst (snd (fst 'anr)))
							(Lmpd (Lsyl lkMore (iand ,(snd 'anr) ,(snd 'anl))) (Lsyl (!! lkJUse i l f) (iand ,at-end ,(snd (fst (fst 'anr)))))))))))))

		# the events with an exit with C are the only ones: ENDS a proof that one is in Q which isn't that of `exit`, and QUITS for that
		(define (only c ends quits)
			(lets ((hc (num-set c)) (has (snd 'anl))
					(skip (λ (event p) `(Lsyl (lkSkip ,(tset event) ,(clashed (meet event (cons 60 c) 'Lid)) Lid) (iand ,has ,p))))
					(quit (λ (i back) (if (= i c) `(orld ,ends) `(orrd ,(back (skip (cons 60 i) (snd 'anr))))))))
				(open 'anl
					(list '() (quit 0 (λ (p) p)))
					(list '(o h) (quit 1 (λ (p) `(Lsyl (lkTells ,hc) (iand ,(snd (fst 'anr)) ,p)))))
					(list '(n o h) (quit 2 (λ (p) `(Lsyl (lkTells ,hc) (iand ,(snd (snd (fst 'anr))) ,p)))))
					(list '(s t h) `(orrd (Lsyl (lkWrites ,(num-set 1) ,hc) (iand ,(snd (fst 'anr))
						,(cases* (snd 'anr)
							`(Lsyl lkExitsBack (iand ,(snd 'anr) ,(down has)))
							`(Lsyl (lkFails ,(num-set 1) ,hc) (iand ,(snd 'anr) ,(down has))))))))
					(list '(s n r) `(orrd ,(skip '(0 0 n r . s) (snd (fst 'anr)))))
					(list '(n r) `(orrd ,(skip '(0 0 n r . 0) (snd (fst 'anr)))))
					(list '(o n) `(orrd (Lsyl (lkPuts ,hc) (iand ,(snd 'anr) ,has))))
					(list '(n)
						(cases* `(Lsyl (lkExits ,(tset '(60 . n))) (iand ,has ,(snd 'anr)))
							`(orld ,(quits (tr (down (fst 'anr)) `(Lsyl xEq2 ,(snd `(xInjD ,(num-set 60) xSetS ,(num-set 60) ,hc anr))))))
							'(orrd anr))))))
		# AT rewrites what the events of an end satisfy but that of `exit`
		(define (needs c in at)
			(let ((at `(!! mBeta x (oreqd ,at (Lsyl Teqeq1 (bi2i mSetEq))))))
				`(exp (Lsyl (!! eximi h (anim2 (!! eximi e (anim1 (bi1i ,at)))))
					(!! lkNeeds h e e1 k1 j1 ,(only c `(Lsyl (bi2i ,at) (orld ,in)) (λ (p) `(Lsyl (bi2i ,at) (orrd ,p)))))))))
		(define is-at '(Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F pub lke_exit0 ((H class) (g set) (bound h e set))
			#"g ec. lm_linux H -> io_exits g mz -> E. h (h ec. H /\ E. e ((e = lm_ok \/ e = lm_exit mz) /\ io_has h e))"
			(needs 0 (fst 'anr) is-at))
		(theorem F pub lke_exit1 ((H class) (g set) (bound h e m set))
			#"g ec. lm_linux H -> io_exits g u1 -> E. h (h ec. H /\ E. e ((E. m e = lm_err m \/ e = lm_exit u1) /\ io_has h e))"
			(needs 1 `(!! xPut m (! xSetS o) ,(tr (down (fst (fst 'anr))) `(Lsyl xEq2 ,(sym 'anr)))) `(!! exeqd m ,is-at)))
		(theorem F pub lke_exit2 ((H class) (g set) (bound h e set))
			#"g ec. lm_linux H -> io_exits g u2 -> E. h (h ec. H /\ E. e ((e = lm_gaveUp \/ e = lm_exit u2) /\ io_has h e))"
			(needs 2 (fst (fst 'anr)) is-at))))
