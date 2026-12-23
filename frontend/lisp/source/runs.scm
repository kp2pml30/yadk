# Runs of eval.scm as proofs: each step that it takes is one of machine.mm0, so a wrong step has no proof. Only that a value is
# given, not that it is the only one
(define-library (frontend lisp source runs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (logic word lia) lia-add lia-mul)
		(only (frontend lisp source numbers) value is-diff is-num fraction)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp source reader) read-text expression text->chars)
		(only (frontend lisp source eval) step calm)
		(only (frontend lisp tests cases) text expressions failures)
		(only (frontend lisp source steps) wits make unnamed from-next invert)
		(only (frontend lisp source primitives) flat)
		(prefix (only (frontend sx source forms) F) frontend/sx/source/forms:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:)
		(prefix (only (frontend lisp source numbers) F) frontend/lisp/source/numbers:)
		(prefix (only (frontend lisp source example) F) frontend/lisp/source/example:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/runs"))
		(import-unit F frontend/lisp/source/primitives:F)
		(import-unit F frontend/lisp/source/numbers:F)
		(import-unit F frontend/lisp/source/example:F)
		(import-unit F frontend/sx/source/forms:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define V 'xSetS)
		(define (the x h) (list 'the x h))
		(define (spares k) (map (λ (i) (string->symbol (str "d" i))) (iota 1 1 (+ k 1))))
		(define (closed p) `(ax_mp tru ,p))

		# -- Steps, forward only
		(theorem F lmrStep ((P S T class) (s t set) (bound e set) (h #"s = S /\ (e = mz /\ t = T) -> lm_go P s e t"))
			#"s = S /\ t = T -> iterEdge s t (lm_quiet P)"
			`(Lsyl (bi2i (!! lmQuietAt e)) (!! xPut e ,(num-set 0) (iand anr (Lsyl h (iand ,(fst 'anl) (iand anr ,(snd 'anl))))))))
		(theorem F lmrBack ((P S T class) (y set) (bound e s t set) (hs #"xSet S") (ht #"xSet T")
				(h #"s = S /\ (e = mz /\ t = T) -> lm_go P s e t"))
			#"sm_ends (lm_quiet P) T y -> sm_ends (lm_quiet P) S y"
			(el 'Lid (el-ex '(t) (leaf
				(wits '((s hs)) `(Lsyl (!! iex s) @ iand anr @ Lsyl io_chainCons @ iand (Lsyl (!! lmrStep e h) (iand anr ,(fst (at 2 1)))) ,(snd (at 2 1))))))))
		(theorem F lmrHere ((R T class) (y set) (hs #"xSet T")) #"y = T -> sm_ends R T y"
			(wits '((s hs)) '(Lsyl (!! iex s) (iand anr (Lsyl ioR0 (mEqTrd anl (opsSym anr)))))))
		(theorem F lmrGives ((bound s t n set) (P E V class) (hv #"xSet V")
				(h #"t = lm_rt (lm_one V) mz -> sm_ends (lm_quiet P) (lm_ev E mz mz) t"))
			#"lm_gives P E V"
			(closed (wits `((t ,(tset `(1 (2 ,(the 'V 'hv) 0 . 0) . 0))))
				(el '(Lsyl h anr)
					(el-ex '(s) (leaf (el (snd 'anr) (el-ex '(n) (leaf (ex '(s t n) `(iand (iand ,(fst (at 2 1)) ,(snd (up 2))) anr)))))))))))
		# E gets to a state that is not the end and has no step, which by `lm_step` is an error, without an event before
		(def F local lmrFail ((P E class) (dummy s t n set)) wff
			#"E. s E. t E. n (((s = lm_ev E mz mz /\ foldVal s (lm_quiet P) n t) /\ ~ t = mz) /\ ~ lmGoes P t)")
		(theorem F lmrFails ((bound s t n set) (P E T class) (ht #"xSet T") (h #"t = T -> sm_ends (lm_quiet P) (lm_ev E mz mz) t")
				(ne #"T = mz -> mz = u1") (bad #"t = T -> ~ lmGoes P t"))
			#"lmrFail P E"
			(closed (wits '((t ht))
				(el '(Lsyl h anr)
					(el-ex '(s) (leaf (el (snd 'anr) (el-ex '(n) (leaf (ex '(s t n)
						`(iand (iand (iand ,(fst (at 2 1)) anr) (mtbird (Lsyl Teqeq1 ,(at 3 1)) (La1i (mt ne ,(ne 0 1))))) (Lsyl bad ,(at 3 1)))))))))))))
		# the rule KEY, its names as M says, to NEXT; BODY proves what it asks
		(define (rule key m body) (with-dummies ,(unnamed key) (make key m body)))
		(define (hyps . l) (map (λ (x) (cons (car x) (the (cadr x) (caddr x)))) l))
		(define (plain key m next) (rule key m (λ (place u=) (from-next next place u=))))
		(define (back place) (λ (x) (sym (place x))))
		(define hk '(k K hk))
		(theorem F lmrVar ((P X G K A class) (s e u set) (hx #"xSet X") (hg #"xSet G") (hk #"xSet K") (ha #"xSet A") (h #"pr X A e. G"))
			#"s = lm_ev (lm_var X) G K /\ (e = mz /\ u = lm_rt (lm_one A) K) -> lm_go P s e u"
			(rule 'var (hyps '(x X hx) '(a A ha) '(g G hg) hk)
				(λ (place u=)
					`(iand (sylc xElR ,(sym (place 'g)) (sylc xElL (sylc xPairEq ,(sym (place 'x)) ,(sym (place 'a))) (La1i h)))
						,(from-next '(1 (2 a 0 . 0) . k) place u=)))))
		(theorem F lmrClo ((P Q B R G A H K class) (s e u set) (hq #"xSet Q") (hb #"xSet B") (hr #"xSet R") (hg #"xSet G") (ha #"xSet A")
				(hh #"xSet H") (hk #"xSet K") (m #"lm_binds Q A (lm_recEnv R G) H"))
			#"s = lm_ap (lm_clo Q B R G) A K /\ (e = mz /\ u = lm_ev B H K) -> lm_go P s e u"
			(rule 'clo (hyps '(q Q hq) '(b B hb) '(r R hr) '(g G hg) '(h H hh) '(a A ha) hk)
				(λ (place u=)
					(let ((is (back place)))
						`(iand (mpbid (Lsyl lmBindsC (iand (iand ,(is 'q) ,(is 'a)) (iand (Lsyl lmRecC (iand ,(is 'r) ,(is 'g))) ,(is 'h)))) (La1i m))
							,(from-next '(0 b h . k) place u=))))))
		(theorem F lmrValues ((P A K class) (s e u set) (ha #"xSet A") (hk #"xSet K"))
			#"s = lm_ap lm_values A K /\ (e = mz /\ u = lm_rt A K) -> lm_go P s e u" (plain 'values (hyps '(a A ha) hk) '(1 a . k)))
		(theorem F lmrCwv ((P E B K class) (s e u set) (hf #"xSet E") (hb #"xSet B") (hk #"xSet K"))
			#"s = lm_ap lm_cwv (lm_pair E (lm_one B)) K /\ (e = mz /\ u = lm_ap E lm_nil (pr (lm_kRecv B) K)) -> lm_go P s e u"
			(plain 'cwv (cons '(a . 0) (hyps '(f E hf) '(b B hb) hk)) '(2 f (0 . 0) (4 . b) . k)))
		(theorem F lmrRecv ((P A E K class) (s e u set) (hv #"xSet A") (hf #"xSet E") (hk #"xSet K"))
			#"s = lm_rt A (pr (lm_kRecv E) K) /\ (e = mz /\ u = lm_ap E A K) -> lm_go P s e u"
			(plain 'rrecv (hyps '(v A hv) '(f E hf) hk) '(2 f v . k)))
		(theorem F lmrListC ((A B class)) #"A = B -> (lm_isList A <-> lm_isList B)" 'sx_indCong)
		(theorem F lmrApply ((P E A K class) (s e u set) (hf #"xSet E") (ha #"xSet A") (hk #"xSet K") (h #"lm_isList A"))
			#"s = lm_ap lm_apply (lm_pair E (lm_one A)) K /\ (e = mz /\ u = lm_ap E A K) -> lm_go P s e u"
			(rule 'apply (hyps '(f E hf) '(a A ha) hk)
				(λ (place u=) `(iand (mpbid (Lsyl lmrListC ,(sym (place 'a))) (La1i h)) ,(from-next '(2 f a . k) place u=)))))

		(theorem F lmrPureC ((N A W M B U class)) #"(N = M /\ A = B) /\ W = U -> (lp_pure N A W <-> lp_pure M B U)" (proof (by congr)))
		(theorem F lmrRowAt ((N A W class) (hn #"xSet N") (ha #"xSet A") (hw #"xSet W")) #"lp_pure N A W -> pr N (pr A (pr mz (lm_one W))) e. lp_table"
			(lets ((a (the 'A 'ha)) (w (the 'W 'hw)))
				(wits `((n1 hn) (y1 ,(tset `(,a 0 2 ,w 0 . 0))) (a1 ha) (e1 ,(num-set 0)) (v1 ,(tset `(2 ,w 0 . 0))) (w1 hw))
					`(Lsyl (!! xRelI n1 y1 hn ,(tset `(,a 0 2 ,w 0 . 0)))
						,(ex '(n1 y1) `(iand (iand ,(at 6 1) ,(at 6 2))
							,(ex '(a1 e1 v1) `(iand ,(tr (at 6 2) `(sylc xPairEq ,(sym (at 6 3)) (sylc xPairEq ,(sym (at 6 4)) ,(sym (at 6 5)))))
								(orld (iand ,(at 6 4)
									,(ex '(w1) `(iand ,(tr (at 6 5) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 6 6)) ,refl)))
										(mpbird (Lsyl lmrPureC (iand (iand ,(at 6 1) ,(at 6 3)) ,(at 6 6))) ,(up 6))))))))))))))
		(theorem F lmrPrim ((N A W K class) (s e u set) (hn #"xSet N") (ha #"xSet A") (hw #"xSet W") (hk #"xSet K") (h #"lp_pure N A W"))
			#"s = lm_ap (lm_prim N) A K /\ (e = mz /\ u = lm_rt (lm_one W) K) -> lm_go lp_table s e u"
			(let ((is (λ (i) (sym (at 4 i)))))
				`(orrd
					,(wits `((n1 hn) (a1 ha) (v1 ,(tset `(2 ,(the 'W 'hw) 0 . 0))) (k1 hk))
						(ex '(n1 a1 v1 k1)
							`(iand
								(iand ,(tr (fst (up 4)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(is 1)) (sylc xPairEq ,(is 2) ,(is 4)))))
									(sylc xElL (sylc xPairEq ,(is 1) (sylc xPairEq ,(is 2) (sylc xPairEq ,(sym (fst (snd (up 4)))) ,(is 3))))
										(La1i (ax_mp h (lmrRowAt hn ha hw)))))
								(orrd (iand (mtbird (Lsyl Teqeq1 ,(at 4 3)) (La1i (xPairNe ,(num-set 2))))
									,(tr (snd (snd (up 4))) `(sylc xPairEq ,refl (sylc xPairEq ,(is 3) ,(is 4))))))))))))

		# -- Environments. That X has the value A in one
		(theorem F lmrHit ((X A G class) (hx #"xSet X") (ha #"xSet A")) #"pr X A e. yb_set G X A"
			(closed `(Lsyl (bi2i (smSetAt hx ha)) (orld (iand ,refl ,refl)))))
		(theorem F lmrMiss ((X Y W G A class) (hx #"xSet X") (ha #"xSet A") (hn #"~ X = Y") (h #"pr X A e. G")) #"pr X A e. yb_set G Y W"
			(closed '(Lsyl (bi2i (smSetAt hx ha)) (orrd (iand (La1i hn) (La1i h))))))
		# that the map R does not have the name X
		(def F local lmrNot ((X R class) (dummy p set)) wff #"~ E. p pr X p e. R")
		(theorem F lmrNot0 ((X class)) #"lmrNot X mz" `(!! nexi p (mt (Lsyl xNone (iand ,refl Lid)) ,(ne 0 1))))
		(theorem F lmrNotSet ((X Y W R class) (hx #"xSet X") (hn #"~ X = Y") (h #"lmrNot X R")) #"lmrNot X (yb_set R Y W)"
			'(mt (!! eximi p (Lsyl (eori (sylc absurd (La1i hn) anl) anr) (bi1i (smSetAt hx xSetS)))) h))
		(theorem F lmrRecHit ((X Q B R G class) (hx #"xSet X") (hq #"xSet Q") (hb #"xSet B") (hc #"xSet (lm_clo Q B R G)") (h #"pr X (pr Q B) e. R"))
			#"pr X (lm_clo Q B R G) e. lm_recEnv R G"
			(with-dummies (d1) (closed
				(wits '((x1 hx) (v1 hc) (q1 hq) (b1 hb))
					`(Lsyl (!! xRelI x1 v1 hx hc)
						,(ex '(x1 v1) `(iand (iand ,(at 4 1) ,(at 4 2)) (orld
							,(ex '(q1 b1)
								`(iand (sylc xElL (sylc xPairEq ,(sym (at 4 1)) (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))) (La1i h))
									,(tr (at 4 2) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4))) ,refl)))))))))))))
		(theorem F lmrRecMiss ((X A R G class) (hx #"xSet X") (ha #"xSet A") (hn #"lmrNot X R") (h #"pr X A e. G")) #"pr X A e. lm_recEnv R G"
			(with-dummies (d1 d2) (closed
				(wits '((x1 hx) (v1 ha))
					`(Lsyl (!! xRelI x1 v1 hx ha)
						,(ex '(x1 v1) `(iand (iand ,(at 2 1) ,(at 2 2)) (orrd
							(iand (mtbird (!! exeqd p (Lsyl lmInC (sylc xPairEq ,(at 2 1) ,refl))) (La1i hn))
								(sylc xElL (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) (La1i h)))))))))))

		# Such an environment is a set: 1 definition after the other, S being those that are looked at yet
		(def F local lmrPartP ((S R G class) (x v set) (dummy q b p set)) wff
			#"E. q E. b (pr x (pr q b) e. S /\ v = lm_clo q b R G) \/ ~ E. p pr x p e. S /\ pr x v e. G")
		(def F local lmrPart ((S R G class) (dummy x v set)) class #"relationClass x v (lmrPartP S R G x v)")
		(theorem F lmrPartC ((S R G class) (x v y w set)) #"x = y /\ v = w -> (lmrPartP S R G x v <-> lmrPartP S R G y w)" (proof (by congr)))
		(theorem F lmrPartAt ((S R G class) (x v set)) #"pr x v e. lmrPart S R G <-> lmrPartP S R G x v"
			(let ((edge `(!! relationAt a b (exp (Lsyl lmrPartC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
				`(ibii (Lsyl (bi1i ,edge) (bi2i xEdge)) (Lsyl (bi1i xEdge) (bi2i ,edge)))))
		(theorem F lmrPart0 ((R G class) (hg #"xSet G")) #"xSet (lmrPart mz R G)"
			(with-dummies (d1) (closed
				`(!! opsUse g (La1i hg) (Lsyl (!! bsSep s t) (!! iald t (exp (Lsyl (bi1i mMember)
					,(el '(Lsyl (bi1i (!! relationBit x v)) anr)
						(el-ex '(x v) (leaf
							`(Lsyl sx_elAt (mpbird (Lsyl smElC ,(at 3 1)) (mpbird (Lsyl lmInC (Lsyl (bi1i xOp) ,(fst 'anr)))
								,(open (snd 'anr) (list '(q b) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl xNone (iand ,refl ,(fst 'anr))))) (list '() (snd 'anr)))))))))))))))))
		(theorem F lmrOff ((X W S A class) (x set) (ha #"xSet A")) #"~ x = X -> (pr x A e. yb_set S X W <-> pr x A e. S)"
			`(ibid (exp ,(cases* '(Lsyl (bi1i (smSetAt xSetS ha)) anr) `(sylc absurd ,(up 2) ,(fst 'anr)) (snd 'anr)))
				(exp (Lsyl (bi2i (smSetAt xSetS ha)) (orrd Lid)))))
		(theorem F lmrHas ((bound p set) (x set) (S X Q B class) (hq #"xSet Q") (hb #"xSet B")) #"x = X -> E. p pr x p e. yb_set S X (pr Q B)"
			'(!! xPut p (xSetP hq hb) (Lsyl (bi2i (smSetAt xSetS xSetS)) (orld Lid))))
		(theorem F lmrPartSet ((S X Q B R G class) (hq #"xSet Q") (hb #"xSet B"))
			#"lmrPart (yb_set S X (pr Q B)) R G = yb_set (lmrPart S R G) X (lm_clo Q B R G)"
			(lets ((at-pair '(smSetAt xSetS (xSetP xSetS xSetS)))
					(miss
						`(bitrd
							(oreqd (!! exeqd q (!! exeqd b (aneq1d (Lsyl (lmrOff (xSetP xSetS xSetS)) anr)))) (aneq1d (noteqd (!! exeqd p (Lsyl (lmrOff xSetS) anr)))))
							(ibid (exp (orrd (iand ,(at 2 1) (Lsyl (bi2i lmrPartAt) anr))))
								(exp ,(cases* 'anr `(sylc absurd ,(at 3 1) ,(fst 'anr)) '(Lsyl (bi1i lmrPartAt) (Lsyl anr anr)))))))
					(hit
						`(ibid
							(exp ,(open 'anr
								(list '(q b)
									(cases* `(Lsyl (bi1i ,at-pair) ,(fst 'anr))
										(let ((i `(xInjD xSetS xSetS hq hb ,(snd 'anr))))
											`(orld (iand ,(fst 'anr) ,(tr (snd (at 4 3)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(fst i) ,(snd i)) ,refl))))))
										`(sylc absurd ,(fst 'anr) ,(at 4 1))))
								(list '() `(sylc absurd ,(fst 'anr) (Lsyl (!! lmrHas p hq hb) ,(at 3 1))))))
							(exp ,(cases* 'anr
								`(orld (!! xPut q hq (!! xPut b hb
									(iand (Lsyl (bi2i ,at-pair) (orld (iand ,(fst (at 5 3)) (sylc xPairEq ,(at 2 1) ,(at 2 2)))))
										,(tr (snd (at 5 3)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,refl)))))))
								`(sylc absurd ,(fst 'anr) ,(at 3 1)))))))
				(with-dummies (d1) `(ax_mp tru @ !! mAbsCond p1 @ !! exeqd x @ !! exeqd v @ aneq2d
					,(cases* '(La1i em) hit miss)))))
		(theorem F lmrPartS ((S X Q B R G class) (hx #"xSet X") (hq #"xSet Q") (hb #"xSet B") (hr #"xSet R") (hg #"xSet G") (hs #"xSet (lmrPart S R G)"))
			#"xSet (lmrPart (yb_set S X (pr Q B)) R G)"
			`(lmSetEq (lmrPartSet hq hb) (smSetSet hs ,(tset `(,(the 'X 'hx) 3 (,(the 'Q 'hq) . ,(the 'B 'hb)) ,(the 'R 'hr) . ,(the 'G 'hg))))))
		(theorem F lmrRecSet ((R G class) (h #"xSet (lmrPart R R G)")) #"xSet (lm_recEnv R G)" 'h)

		# -- Parameters and lists
		(define rule-at '(!! lmRuleAt x1 q1 v1 a1 g1 h1))
		(theorem F lmrBind0 ((G class) (hg #"xSet G")) #"lm_binds lm_qEnd lm_nil G G"
			(closed `(!! opsUse h (La1i hg) (mpbid (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,refl anr))) (Lsyl (lmEndI hg) anr)))))
		(theorem F lmrBindR ((bound y set) (X A G class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet G")) #"lm_binds (lm_qRest X) A G (yb_set G X A)"
			(lets ((x (the 'X 'hx)) (a (the 'A 'ha)) (g (the 'G 'hg)) (is (λ (i) (sym (at 4 i)))))
				(closed `(Lmpd (La1i ,(tset `(((1 . ,x) . ,a) ,g . ,(the 'E '(smSetSet hg (xSetP hx ha))))))
					(!! sx_indI0c y @ exp
						,(wits '((x1 hx) (a1 ha) (g1 hg))
							`(!! iald i @ Lsyl (bi2i ,rule-at)
								,(nth-or 1 3 (ex '(x1 a1 g1)
									(tr (at 4 1) `(sylc xPairEq (sylc xPairEq (sylc xPairEq ,refl ,(is 2)) ,(is 3))
										(sylc xPairEq ,(is 4) (Lsyl smSetC (iand (iand ,(is 4) ,(is 2)) ,(is 3)))))))))))))))
		(theorem F lmrBindA ((bound x y set) (X V Q A G H class) (hx #"xSet X") (hv #"xSet V") (hq #"xSet Q") (ha #"xSet A") (hg #"xSet G") (hh #"xSet H")
				(m #"lm_binds Q A (yb_set G X V) H"))
			#"lm_binds (lm_qArg X Q) (lm_pair V A) G H"
			(closed `(Lmpd (La1i ,(tset `(((2 ,(the 'X 'hx) . ,(the 'Q 'hq)) . (2 ,(the 'V 'hv) . ,(the 'A 'ha))) ,(the 'G 'hg) . ,(the 'H 'hh))))
				(Lmpd (La1i m) (!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
					,(wits '((x1 hx) (q1 hq) (v1 hv) (a1 ha) (g1 hg) (h1 hh))
						(let ((is (λ (i) (sym (at 9 i)))))
							`(Lsyl (bi2i ,rule-at)
								,(nth-or 2 3 (ex '(x1 q1 v1 a1 g1 h1)
									`(iand
										(sylc xElL (sylc xPairEq (sylc xPairEq ,(is 5) ,(is 7))
												(sylc xPairEq (Lsyl smSetC (iand (iand ,(is 8) ,(is 4)) ,(is 6))) ,(is 9)))
											(Lsyl smMem (iand ,(at 9 1) ,(at 9 3))))
										,(tr (at 9 2)
											`(sylc xPairEq (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(is 4) ,(is 5))) (sylc xPairEq ,refl (sylc xPairEq ,(is 6) ,(is 7))))
												(sylc xPairEq ,(is 8) ,(is 9)))))))))))))))
		(theorem F lmrListAt ((bound v a set) (i y set)) #"iterEdge i y lm_listRule <-> (y = lm_nil \/ E. v E. a (a es. i /\ y = lm_pair v a))"
			`(!! relationAt i1 y1 @ exp @ oreqd (Lsyl Teqeq1 ,(eqs 'anr)) (!! exeqd v @ !! exeqd a @ aneqd (Lsyl memREq anl) (Lsyl Teqeq1 ,(eqs 'anr)))))
		(theorem F lmrList0 () #"lm_isList lm_nil"
			(closed `(Lmpd (La1i ,(tset '(0 . 0))) (!! sx_indI0c y @ exp @ !! iald i @ Lsyl (bi2i (!! lmrListAt v1 a1)) (orld anr)))))
		(theorem F lmrListP ((bound x y set) (V A class) (hv #"xSet V") (ha #"xSet A") (m #"lm_isList A")) #"lm_isList (lm_pair V A)"
			(closed `(Lmpd (La1i ,(tset `(2 ,(the 'V 'hv) . ,(the 'A 'ha)))) (Lmpd (La1i m) (!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
				,(wits '((v1 hv) (a1 ha))
					`(Lsyl (bi2i (!! lmrListAt v1 a1))
						(orrd ,(ex '(v1 a1)
							`(iand (Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL ,(sym (at 5 5)) (Lsyl smMem (iand ,(at 5 1) ,(at 5 3))))))
								,(tr (at 5 2) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 5 4)) ,(sym (at 5 5)))))))))))))))

		# -- Primitives
		(theorem F lmrUnaryC ((N X Y V class)) #"X = Y -> (lp_unary N X V <-> lp_unary N Y V)" (proof (by congr)))
		(theorem F lmrUnary ((N X V class) (hx #"xSet X") (h #"lp_unary N X V")) #"lp_pure N (lm_one X) V"
			(with-dummies (d1) (closed (wits '((x1 hx))
				(nth-or 0 3 (ex '(x1) `(iand (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) (mpbird (Lsyl lmrUnaryC anr) (La1i h)))))))))
		# the rows of 1 argument
		(theorem F lmrCar ((A D class) (hd #"xSet D")) #"lp_unary lp_car (lm_pair A D) A"
			(with-dummies (d1) (closed (nth-or 0 8 `(iand ,refl (!! xPut y hd (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))))))))
		(theorem F lmrCdr ((A D class) (ha #"xSet A")) #"lp_unary lp_cdr (lm_pair A D) D"
			(with-dummies (d1) (closed (nth-or 1 8 `(iand ,refl (!! xPut y ha (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl))))))))
		(theorem F lmrNull ((X V class) (h #"lp_says V (X = lm_nil)")) #"lp_unary lp_isNull X V"
			(with-dummies (d1 d2) (closed (nth-or 2 8 `(iand ,refl (La1i h))))))
		(theorem F lmrPair ((bound y n set) (X V class) (h #"lp_says V (E. y E. n X = lm_pair y n)")) #"lp_unary lp_isPair X V"
			(closed (nth-or 3 8 `(iand ,refl (La1i h)))))
		(theorem F lmrInt ((X V class) (h #"lp_says V (lp_isInt X)")) #"lp_unary lp_isInteger X V"
			(with-dummies (d1 d2) (closed (nth-or 4 8 `(iand ,refl (La1i h))))))
		(theorem F lmrSymbol ((bound n set) (X V class) (h #"lp_says V (E. n X = lp_sym n)")) #"lp_unary lp_isSymbol X V"
			(with-dummies (d1) (closed (nth-or 5 8 `(iand ,refl (La1i h))))))
		(theorem F lmrBoolean ((X V class) (h #"lp_says V (X = lp_true \/ X = lm_false)")) #"lp_unary lp_isBoolean X V"
			(with-dummies (d1 d2) (closed (nth-or 6 8 `(iand ,refl (La1i h))))))
		(theorem F lmrProcedure ((X V class) (h #"lp_says V (lp_isProc X)")) #"lp_unary lp_isProcedure X V"
			(with-dummies (d1 d2) (closed (nth-or 7 8 `(iand ,refl (La1i h))))))
		(theorem F lmrIsInt ((X A B class) (ha #"xSet A") (hb #"xSet B") (h #"lp_diff X A B")) #"lp_isInt X"
			(closed (wits '((a1 ha) (b1 hb)) (ex '(a1 b1) `(mpbird (Lsyl lmnDiffC (iand ,(at 2 1) ,(at 2 2))) (La1i h))))))
		(theorem F lmrNoInt ((bound n set) (X class) (hp #"X = lp_nat n -> mz = u1") (hn #"X = lp_neg n -> mz = u1")) #"~ lp_isInt X"
			`(mt (!! eex a @ !! eex b ,(el 'anr (el-ex '(n) (leaf (cases* (snd 'anr) (list 'Lsyl 'hp (fst 'anr)) (list 'Lsyl 'hn (fst 'anr))))))) ,(ne 0 1)))
		(theorem F lmrTwoC ((N X Y Z W V class))
			#"X = Z /\ Y = W -> (lp_binary N X Y V \/ lp_arith N X Y V <-> lp_binary N Z W V \/ lp_arith N Z W V)" (proof (by congr)))
		(theorem F lmrTwo ((N X Y V class) (hx #"xSet X") (hy #"xSet Y") (h #"lp_binary N X Y V \/ lp_arith N X Y V")) #"lp_pure N (lp_two X Y) V"
			(closed (wits '((x1 hx) (y1 hy))
				(nth-or 1 3 (ex '(x1 y1) `(iand (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 2)) ,refl))))
					(mpbird (Lsyl lmrTwoC (iand ,(at 2 1) ,(at 2 2))) (La1i h))))))))
		(def F local lmrOp ((N X Y V A B M C D K class)) wff
			#"(((N = lp_add /\ lp_num V (pAdd (pMul A K) (pMul C M)) (pAdd (pMul B K) (pMul D M)) (pMul M K) \/ N = lp_sub /\ lp_num V (pAdd (pMul A K) (pMul D M)) (pAdd (pMul B K) (pMul C M)) (pMul M K)) \/ N = lp_mul /\ lp_num V (pAdd (pMul A C) (pMul B D)) (pAdd (pMul A D) (pMul B C)) (pMul M K)) \/ N = lp_equal /\ lp_says V (X = Y)) \/ N = lp_less /\ lp_says V (paLT (pAdd (pMul A K) (pMul D M)) (pAdd (pMul B K) (pMul C M)))")
		(define (op-at i) (closed (nth-or i 5 `(iand ,refl (La1i h)))))
		(theorem F lmrAdd ((X Y V A B M C D K class) (h #"lp_num V (pAdd (pMul A K) (pMul C M)) (pAdd (pMul B K) (pMul D M)) (pMul M K)")) #"lmrOp lp_add X Y V A B M C D K" (op-at 0))
		(theorem F lmrSub ((X Y V A B M C D K class) (h #"lp_num V (pAdd (pMul A K) (pMul D M)) (pAdd (pMul B K) (pMul C M)) (pMul M K)")) #"lmrOp lp_sub X Y V A B M C D K" (op-at 1))
		(theorem F lmrMul ((X Y V A B M C D K class) (h #"lp_num V (pAdd (pMul A C) (pMul B D)) (pAdd (pMul A D) (pMul B C)) (pMul M K)")) #"lmrOp lp_mul X Y V A B M C D K" (op-at 2))
		(theorem F lmrEqual ((X Y V A B M C D K class) (h #"lp_says V (X = Y)")) #"lmrOp lp_equal X Y V A B M C D K" (op-at 3))
		(theorem F lmrLess ((X Y V A B M C D K class) (h #"lp_says V (paLT (pAdd (pMul A K) (pMul D M)) (pAdd (pMul B K) (pMul C M)))")) #"lmrOp lp_less X Y V A B M C D K" (op-at 4))
		(def F local lmrDiv ((Q R X Y A B M P O K S class)) wff
			#"((lp_diff X A B /\ (A = mz \/ B = mz)) /\ (A = pAdd (pMul M P) K /\ B = pAdd (pMul M O) S)) /\ (((paLT K M /\ paLT S M) /\ lp_diff R K S) /\ (lp_diff Y M mz /\ lp_diff Q P O \/ lp_diff Y mz M /\ lp_diff Q O P))")
		(theorem F lmrDivC ((Q R X Y A B M P O K S a b m p o k s class))
			#"(((A = a /\ B = b) /\ (M = m /\ P = p)) /\ ((O = o /\ K = k) /\ S = s)) -> (lmrDiv Q R X Y A B M P O K S <-> lmrDiv Q R X Y a b m p o k s)"
			(proof (by congr)))
		(theorem F lmrDivides ((Q R X Y A B M P O K S class) (ha #"xSet A") (hb #"xSet B") (hm #"xSet M") (hp #"xSet P") (ho #"xSet O") (hk #"xSet K") (hs #"xSet S")
				(h #"lmrDiv Q R X Y A B M P O K S"))
			#"lp_divides Q R X Y"
			(closed (wits '((a1 ha) (b1 hb) (m1 hm) (p1 hp) (q1 ho) (r1 hk) (s1 hs))
				(ex '(a1 b1 m1 p1 q1 r1 s1)
					`(mpbird (Lsyl lmrDivC (iand (iand (iand ,(at 7 1) ,(at 7 2)) (iand ,(at 7 3) ,(at 7 4))) (iand (iand ,(at 7 5) ,(at 7 6)) ,(at 7 7)))) (La1i h))))))
		(theorem F lmrDividesC ((Q R X Y U V class)) #"Q = U /\ R = V -> (lp_divides Q R X Y <-> lp_divides U V X Y)" (proof (by congr)))
		(theorem F lmrQuotient ((X Y V R class) (hr #"xSet R") (h #"lp_divides V R X Y")) #"lp_binary lp_quotient X Y V \/ lp_arith lp_quotient X Y V"
			(with-dummies ,(spares 6)
				(closed (wits '((r1 hr)) (list 'orrd (list 'orrd (ex '(r1) `(orld (iand ,refl (mpbird (Lsyl lmrDividesC (iand ,refl anr)) (La1i h)))))))))))
		(theorem F lmrRemainder ((X Y V Q class) (hq #"xSet Q") (h #"lp_divides Q V X Y")) #"lp_binary lp_remainder X Y V \/ lp_arith lp_remainder X Y V"
			(with-dummies ,(spares 6)
				(closed (wits '((r1 hq)) (list 'orrd (list 'orrd (ex '(r1) `(orrd (iand ,refl (mpbird (Lsyl lmrDividesC (iand anr ,refl)) (La1i h)))))))))))
		(theorem F lmrNotLt ((A B class) (hb #"pNat B") (h #"paLT B A")) #"~ paLT A B" '(mt (ax_mp h (ax_mp hb ordTrans)) (ordIrrefl hb)))
		(theorem F lmrOpC ((N X Y V A B M C D K E I J O P L class))
			#"((A = E /\ B = I) /\ M = J) /\ ((C = O /\ D = P) /\ K = L) -> (lmrOp N X Y V A B M C D K <-> lmrOp N X Y V E I J O P L)" (proof (by congr)))
		(theorem F lmrArith ((N X Y V A B M C D K class) (ha #"xSet A") (hb #"xSet B") (hm #"xSet M") (hc #"xSet C") (hd #"xSet D") (hk #"xSet K")
				(hx #"lp_num X A B M") (hy #"lp_num Y C D K") (h #"lmrOp N X Y V A B M C D K"))
			#"lp_binary N X Y V \/ lp_arith N X Y V"
			(with-dummies (d2) (closed (wits '((a1 ha) (b1 hb) (m1 hm) (c1 hc) (d1 hd) (n1 hk))
				(list 'orrd (list 'orld (ex '(a1 b1 m1 c1 d1 n1)
					(let ((x `(iand (iand ,(at 6 1) ,(at 6 2)) ,(at 6 3))) (y `(iand (iand ,(at 6 4) ,(at 6 5)) ,(at 6 6))))
						`(iand (iand (mpbird (Lsyl lmnSwap ,x) (La1i hx)) (mpbird (Lsyl lmnSwap ,y) (La1i hy)))
							(mpbird (Lsyl lmrOpC (iand ,x ,y)) (La1i h)))))))))))
		(theorem F lmrLtC ((A B C D class) (ha #"A = C") (hb #"B = D")) #"paLT A B <-> paLT C D"
			'(bitr (ax_mp ha word_ltCongL) (ax_mp hb ordLtCongR)))

		# the proof that V is not W, 2 tuples
		(define (differ v w) `(mt ,(clashed (meet v w 'Lid)) ,(ne 0 1)))
		(define (says yes? p) (closed (list (if yes? 'orld 'orrd) `(iand ,refl (La1i ,p)))))
		# that S < T or not, sums and products of literals
		(define (below s t)
			(lets ((s (value s)) (t (value t)) (x (car s)) (y (car t)) (same `(lmrLtC ,(cdr s) ,(cdr t))))
				(cond
					((< x y) `(ax_mp ,(lt x y) (bi2i ,same)))
					((= x y) `(mt (bi1i ,same) (ordIrrefl ,(nat x))))
					(else `(mt (bi1i ,same) (lmrNotLt ,(nat y) ,(lt y x)))))))
		# that X is A - B, Y is C - D, Q their quotient and R the remainder
		(define (divides q r x y a b c d)
			(lets ((m (+ c d)) (p (quotient a m)) (o (quotient b m)) (k (remainder a m)) (s (remainder b m))
					(split (λ (t u v) `(Teqcom (Teqtr (Taddeq1 ,(lia-mul m u)) ,(lia-add (* m u) v)))))
					(pick (λ (left? p) `(ax_mp ,p ,(if left? 'orl 'orr)))))
				`(lmrDivides ,@(map num-set (list a b m p o k s))
					(iani (iani (iani ,(is-diff x a b) ,(pick (= a 0) 'mEqId)) (iani ,(split a p k) ,(split b o s)))
						(iani (iani (iani ,(lt k m) ,(lt s m)) ,(is-diff r k s))
							,(pick (= d 0) `(iani ,(is-diff y c d) ,(if (= d 0) (is-diff q p o) (is-diff q o p)))))))))
		(define (int->value n) (if (< n 0) (cons 9 (- -1 n)) (cons 8 n)))
		(define true '(7 . 0))
		(define (arith n x y v)
			(lets ((yes? (equal? v true)) (i (fraction x)) (j (fraction y)) (a (car i)) (b (cadr i)) (m (cddr i)) (c (car j)) (d (cadr j)) (k (cddr j)))
				(define (sum p q r s) `(+ (* ,p ,q) (* ,r ,s)))
				(define (gives s t)
					(lets ((s (value s)) (t (value t)) (n (value `(* ,m ,k)))) `(lmnNumE ,(cdr s) ,(cdr t) ,(cdr n) ,(is-num v (car s) (car t) (car n)))))
				(define (row p) `(lmrArith ,@(map num-set (list a b m c d k)) ,(is-num x a b m) ,(is-num y c d k) ,p))
				(case n
					((7) (row `(lmrAdd ,(gives (sum a k c m) (sum b k d m)))))
					((8) (row `(lmrSub ,(gives (sum a k d m) (sum b k c m)))))
					((9) (row `(lmrMul ,(gives (sum a c b d) (sum a d b c)))))
					((10) (let ((r (int->value (remainder (- a b) (- c d))))) `(lmrQuotient ,(tset r) ,(divides v r x y a b c d))))
					((11) (let ((q (int->value (quotient (- a b) (- c d))))) `(lmrRemainder ,(tset q) ,(divides q v x y a b c d))))
					((12) (row `(lmrEqual ,(says yes? (if yes? 'mEqId (differ x y))))))
					(else (row `(lmrLess ,(says yes? (below (sum a k d m) (sum b k c m)))))))))
		(define (unary n x v)
			(lets ((yes? (equal? v true)) (pair? (= (car x) 2)))
				`(lmrUnary ,(tset x)
					,(case n
						((1) `(lmrCar ,(tset (cddr x))))
						((2) `(lmrCdr ,(tset (cadr x))))
						((3) `(lmrNull ,(says yes? (if yes? 'mEqId (differ x '(0 . 0))))))
						((14)
							`(lmrInt ,(says yes?
								(if yes?
									(let ((l (fraction x))) `(lmrIsInt ,(num-set (car l)) ,(num-set (cadr l)) ,(is-diff x (car l) (cadr l))))
									`(!! lmrNoInt n ,(clashed (meet x '(8 . n) 'Lid)) ,(clashed (meet x '(9 . n) 'Lid)))))))
						((15)
							`(!! lmrSymbol n ,(says yes?
								(if yes? (closed `(!! xPut n ,(tset (cdr x)) (sylc xPairEq ,refl ,(sym 'anr)))) `(!! nexi n ,(differ x '(10 . n)))))))
						((16)
							`(lmrBoolean ,(says yes?
								(if yes? `(ax_mp mEqId ,(if (= (car x) 7) 'orl 'orr))
									`(mt (eori ,(clashed (meet x '(7 . 0) 'Lid)) ,(clashed (meet x '(1 . 0) 'Lid))) ,(ne 0 1))))))
						((17)
							`(lmrProcedure ,(says yes?
								(if yes?
									(closed `(!! xPut x1 ,(tset (cdr x))
										,(let ((is `(sylc xPairEq ,refl ,(sym 'anr))))
											(case (car x) ((3) `(orld (orld ,is))) ((4) `(orld (orrd ,is))) ((5) `(orrd (orld ,is))) (else `(orrd (orrd ,is)))))))
									`(!! nexi x1 (mt (eori (eori ,@(map (λ (t) (clashed (meet x (cons t 'x1) 'Lid))) '(3 4)))
										(eori ,@(map (λ (t) (clashed (meet x (cons t 'x1) 'Lid))) '(5 6)))) ,(ne 0 1)))))))
						(else
							`(!! lmrPair y n ,(says yes?
								(if yes?
									(closed `(!! xPut y ,(tset (cadr x)) (!! xPut n ,(tset (cddr x))
										(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))))))
									`(!! nexi y (!! nexi n ,(differ x '(2 y . n))))))))))))
		(define (primitive n as v)
			(let ((x (cadr as)))
				(cond
					((memv n '(1 2 3 4 14 15 16 17)) (unary n x v))
					((memv n '(5 6))
						(let ((y (cadr (cddr as))))
							`(lmrTwo ,(tset x) ,(tset y) ,(closed (nth-or 0 2 (nth-or (- n 4) 3
								`(iand ,refl ,(if (equal? v true) `(orld (iand ,refl ,refl)) `(orrd (iand ,refl (La1i (mt anl ,(differ x y)))))))))))))
					((= n 0) `(lmrTwo ,(tset x) ,(tset (cadr (cddr as))) ,(closed (nth-or 0 2 (nth-or 0 3 `(iand ,refl ,refl))))))
					(else (let ((y (cadr (cddr as)))) `(lmrTwo ,(tset x) ,(tset y) ,(arith n x y v)))))))

		# -- The states of eval.scm with the proofs that their maps are sets
		(define (part-set s r g)
			(if (equal? s 0) `(lmrPart0 ,(tset g))
				(lets ((e (cadr s)) (f (cadddr e)))
					`(lmrPartS ,(tset (caddr e)) ,(tset (car f)) ,(tset (cdr f)) ,(tset r) ,(tset g) ,(part-set (cadr e) r g)))))
		(define (known t)
			(cond
				((not (pair? t)) t)
				((eq? (car t) 'set)
					(lets ((g (known (cadr t))) (x (caddr t)) (v (known (cadddr t)))) (the (list 'set g x v) `(smSetSet ,(tset g) ,(tset (cons x v))))))
				((eq? (car t) 'rec) (let ((r (known (cadr t))) (g (known (caddr t)))) (the (list 'rec r g) `(lmrRecSet ,(part-set r r g)))))
				(else (cons (known (car t)) (known (cdr t))))))
		(define (absent r x) (if (equal? r 0) 'lmrNot0 (let ((e (cadr r))) `(lmrNotSet ,(tset x) ,(differ x (caddr e)) ,(absent (cadr e) x)))))
		# the value of X in the map G with the proof that it has it, #f without one
		(define (lookup g x)
			(if (equal? g 0) #false
				(let ((e (cadr g)))
					(if (eq? (car e) 'set)
						(if (equal? (caddr e) x) (cons (cadddr e) `(lmrHit ,(tset x) ,(tset (cadddr e))))
							(let ((r (lookup (cadr e) x))) (and r (cons (car r) `(lmrMiss ,(tset x) ,(tset (car r)) ,(differ x (caddr e)) ,(cdr r))))))
						(lets ((r (cadr e)) (g (caddr e)) (f (lookup r x)))
							(if f
								(let ((v `(3 ,(car f) ,r . ,g))) (cons v `(lmrRecHit ,@(map tset (list x (caar f) (cdar f) v)) ,(cdr f))))
								(let ((v (lookup g x))) (and v (cons (car v) `(lmrRecMiss ,(tset x) ,(tset (car v)) ,(absent r x) ,(cdr v)))))))))))
		(define (bound-by q a g h)
			(case (car q)
				((0) `(lmrBind0 ,(tset g)))
				((1) `(!! lmrBindR y1 ,(tset (cdr q)) ,(tset a) ,(tset g)))
				(else
					(lets ((x (cadr q)) (v (cadr a)))
						`(!! lmrBindA x1 y1 ,@(map tset (list x v (cddr q) (cddr a) g h))
							,(bound-by (cddr q) (cddr a) (the (list 'set g x v) `(smSetSet ,(tset g) ,(tset (cons x v)))) h))))))
		(define (listed a) (if (= (car a) 0) 'lmrList0 `(!! lmrListP x1 y1 ,(tset (cadr a)) ,(tset (cddr a)) ,(listed (cddr a)))))

		# -- The step from S to T
		(define (both name . ts) `(mpbird (Lsyl (,name ,@(map tset ts)) anl) anr))
		(define (rule-for s t)
			(lets ((a (cadr s)) (b (caddr s)) (k (cdddr s)) (x (cdr a)))
				(case (car s)
					((0)
						(case (car a)
							((0) (let ((r (lookup b x))) `(lmrVar ,@(map tset (list x b k (car r))) ,(cdr r))))
							((1) (both 'lmConst x b k))
							((2) (both 'lmLam (car x) (cdr x) b k))
							((3) (both 'lmRec (car x) (cdr x) b k))
							((4) (both 'lmIf (car x) (cadr x) (cddr x) b k))
							((5) (both 'lmCall x b k))
							((6) (both 'lmEnd b k))
							(else (both 'lmArg (car x) (cdr x) b k))))
					((1)
						(lets ((c (car b)) (y (cdr b)))
							(if (= c 4)
								`(lmrRecv ,@(map tset (list a y k)))
								(let ((v (cadr a)))
									(case c
										((0) (both 'lmRtCall (cadr v) (cddr v) k))
										((1)
											(if (equal? v '(1 . 0))
												(both 'lmFalse (car y) (cadr y) (cddr y) k)
												`(mpbird (Lsyl (lmTrue ,@(map tset (list v (car y) (cadr y) (cddr y) k)) ,(differ v '(1 . 0))) anl) anr)))
										((2) (both 'lmRtArg v (car y) (cdr y) k))
										(else (both 'lmRtRest y v k)))))))
					(else
						(case (car a)
							((3)
								(lets ((q (caar x)) (e (cdar x)) (r (cadr x)) (g (cddr x)) (h (caddr t)) (env (the (list 'rec r g) `(lmrRecSet ,(part-set r r g)))))
									`(lmrClo ,@(map tset (list q e r g b h k)) ,(bound-by q b env h))))
							((4) (both 'lmCont x b k))
							((5)
								(case x
									((0) `(lmrValues ,(tset b) ,(tset k)))
									((1) (both 'lmCallcc (cadr b) k))
									((2) `(lmrCwv ,@(map tset (list (cadr b) (cadr (cddr b)) k))))
									(else (let ((l (cadr (cddr b)))) `(lmrApply ,@(map tset (list (cadr b) l k)) ,(listed l))))))
							(else
								(let ((w (cadr (cadr t)))) `(lmrPrim ,@(map tset (list x b w k)) ,(primitive x b w)))))))))
		(define (final? s) (and (= (car s) 1) (equal? (cddr s) 0)))
		# the states from S to the last, #f where the proofs do not reach: an event, or more than LEFT steps
		(define (trace s left)
			(cond
				((= left 0) #false)
				((step s calm) =>
					(λ (r)
						(and (equal? (car r) 0) (pair? (cadr r))
							(let ((l (trace (cadr r) (- left 1)))) (and l (cons s l))))))
				(else (list s))))
		# whether no rule has the form of the last state S: the others need more than its form to see that they do not apply
		(define (formless? s)
			(not (or (final? s) (and (= (car s) 2) (or (memv (caadr s) '(3 6)) (equal? (cadr s) '(5 . 3)))))))
		(define (run l)
			(if (null? (cdr l))
				`(lmrHere ,(tset (car l)))
				`(Lsyl (!! lmrBack e1 s1 t1 ,(tset (car l)) ,(tset (cadr l)) ,(rule-for (car l) (cadr l))) ,(run (cdr l)))))
		(define (gives l) (let ((l (map known l))) `(!! lmrGives s t n ,(tset (cadr (cadr (last l 0)))) ,(run l))))
		(define (fails l)
			(lets ((l (map known l)) (t (last l 0)))
				`(!! lmrFails s t n ,(tset t) ,(run l) ,(clashed (meet t 0 'Lid))
					(Lsyl inot (Lcom12 ,(el-ex '(w1 w2) `(Lcom12 (exp ,(invert t #false)))))))))

		# a tuple as the text of a term
		(define (show t)
			(cond
				((equal? t 0) "mz")
				((number? t) (str (if (even? t) "(Tb0 " "(Tb1 ") (show (quotient t 2)) ")"))
				((eq? (car t) 'set) (str "(yb_set " (show (cadr t)) " " (show (caddr t)) " " (show (cadddr t)) ")"))
				((eq? (car t) 'rec) (str "(lm_recEnv " (show (cadr t)) " " (show (caddr t)) ")"))
				(else (str "(pr " (show (car t)) " " (show (cdr t)) ")"))))
		(define (start e) `(0 ,e 0 . 0))
		(define limit 60)
		(define (run-of e) (gives (trace (start e) 1000)))
		(define (call . es) (cons 5 (foldr (λ (e l) `(7 ,e . ,l)) '(6 . 0) es)))
		(define (lam xs end b) (ilist 2 (foldr (λ (x q) `(2 ,x . ,q)) end xs) b))
		(define (int n) `(1 8 . ,n))
		(define (prim n) `(1 6 . ,n))
		(def F lmr_call ((F A class)) class #"lm_call (lm_arg F (lm_arg A lm_end))")
		(def F lmr_call2 ((F A B class)) class #"lm_call (lm_arg F (lm_arg A (lm_arg B lm_end)))")
		(def F lmr_lam ((X B class)) class #"lm_lam (lm_qArg X lm_qEnd) B")
		(def F lmr_lam2 ((X Y B class)) class #"lm_lam (lm_qArg X (lm_qArg Y lm_qEnd)) B")
		(def F lmr_nat ((N class)) class #"lm_const (lp_nat N)")
		(theorem F pub lmr_rest ()
			#"lm_gives lp_table (lm_call (lm_arg (lm_lam (lm_qArg mz (lm_qArg u1 (lm_qRest u2))) (lm_var u2)) (lm_arg (lmr_nat u1) (lm_arg (lmr_nat u2) (lm_arg (lmr_nat (Tb1 u1)) lm_end))))) (lm_one (lp_nat (Tb1 u1)))"
			(run-of (call (lam '(0 1) '(1 . 2) '(0 . 2)) (int 1) (int 2) (int 3))))
		(theorem F pub lmr_values ()
			#"lm_gives lp_table (lmr_call2 (lm_const lm_cwv) (lm_lam lm_qEnd (lmr_call2 (lm_const lm_values) (lmr_nat u1) (lmr_nat u2))) (lmr_lam2 mz u1 (lmr_call2 (lm_const (lm_prim lp_add)) (lm_var mz) (lm_var u1)))) (lp_nat (Tb1 u1))"
			(run-of (call '(1 5 . 2) (lam '() '(0 . 0) (call '(1 5 . 0) (int 1) (int 2))) (lam '(0 1) '(0 . 0) (call (prim 7) '(0 . 0) '(0 . 1))))))
		(theorem F pub lmr_again ()
			(flat #"lm_gives lp_table (lmr_call
				(lmr_lam mz (lm_if (lmr_call (lm_const (lm_prim lp_isPair)) (lm_var mz))
					(lmr_call (lmr_call (lm_const (lm_prim lp_car)) (lm_var mz)) (lmr_call (lm_const (lm_prim lp_cdr)) (lm_var mz)))
					(lm_var mz)))
				(lmr_call (lm_const lm_callcc) (lmr_lam mz
					(lmr_call2 (lm_const (lm_prim lp_cons)) (lm_var mz) (lmr_call2 (lm_const (lm_prim lp_cons)) (lm_var mz) (lmr_nat (Tb1 u2)))))))
				(lp_nat (Tb1 u2))")
			(let ((x '(0 . 0)))
				(run-of
					(call (lam '(0) '(0 . 0) `(4 ,(call (prim 4) x) ,(call (call (prim 1) x) (call (prim 2) x)) . ,x))
						(call '(1 5 . 1) (lam '(0) '(0 . 0) (call (prim 0) x (call (prim 0) x (int 5)))))))))
		# -- The rows with an event
		(theorem F lmrEffectC ((N A E V M B D U class)) #"(N = M /\ A = B) /\ (E = D /\ V = U) -> (lp_effect N A E V <-> lp_effect M B D U)" (proof (by congr)))
		(theorem F lmrEffect ((N A E V class) (hn #"xSet N") (ha #"xSet A") (he #"xSet E") (hv #"xSet V"))
			#"lp_effect N A E V -> pr N (pr A (pr E V)) e. lp_table"
			(let ((y (tset `(,(the 'A 'ha) ,(the 'E 'he) . ,(the 'V 'hv)))))
				(with-dummies (d1)
					(wits `((n1 hn) (y1 ,y) (a1 ha) (e1 he) (v1 hv))
						`(Lsyl (!! xRelI n1 y1 hn ,y)
							,(ex '(n1 y1) `(iand (iand ,(at 5 1) ,(at 5 2))
								,(ex '(a1 e1 v1) `(iand ,(tr (at 5 2) `(sylc xPairEq ,(sym (at 5 3)) (sylc xPairEq ,(sym (at 5 4)) ,(sym (at 5 5)))))
									(orrd (mpbird (Lsyl lmrEffectC (iand (iand ,(at 5 1) ,(at 5 3)) (iand ,(at 5 4) ,(at 5 5)))) ,(up 5))))))))))))
		(define (effect n a e v body) `(Lsyl (lmrEffect ,@(map tset (list n a e v))) ,body))
		(define (pair a b) (list 'sylc 'xPairEq a b))
		# `(sys X)` is it with the value that IS says is X
		(define (two-sys is) (pair refl (pair refl (pair refl (pair (sym is) refl)))))
		(theorem F lmrOctetsC ((L S M T class)) #"L = M /\ S = T -> (lp_octets L S <-> lp_octets M T)" (proof (by congr)))
		(define (octets-of l s p) `(mpbird (Lsyl lmrOctetsC (iand ,l ,s)) ,p))

		(def F local lmrOctetsP ((i y set) (dummy b l s set)) wff
			#"y = pr lm_nil bytes_empty \/ E. b E. l E. s ((pr l s e. i /\ word_below word_mod8 b) /\ y = pr (lm_pair (lp_nat b) l) (seq_cons b s))")
		(theorem F lmrOctetsPC ((i y j z set)) #"i = j /\ y = z -> (lmrOctetsP i y <-> lmrOctetsP j z)" (proof (by congr)))
		(theorem F lmrOctetsAt ((i y set)) #"iterEdge i y lp_octetsRule <-> lmrOctetsP i y"
			(with-dummies ,(spares 3) `(!! relationAt i1 y1 (exp (Lsyl lmrOctetsPC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lmrOctetC ((b c set)) #"b = c -> (word_below word_mod8 b <-> word_below word_mod8 c)"
			'(aneqd (Lsyl opsFiniteEq (Lsyl (bi1i mSetEq) Lid)) word_ltCongL))
		(theorem F lmrConsC ((X S Y T class)) #"X = Y /\ S = T -> seq_cons X S = seq_cons Y T" (proof (by congr)))
		(theorem F lmrBytesSet ((S N class)) #"bytes_seq S N -> xSet S" '(Lsyl (!! seq_materialize s) (bi1i seq_bytes)))
		(theorem F pub lmr_octetsEnd () #"lp_octets lm_nil bytes_empty"
			(with-dummies ,(spares 3)
				(closed `(Lmpd (La1i ,(tset '((0 . 0) . 0))) (!! sx_indI0c y1 @ exp @ !! iald i1 @ Lsyl (bi2i lmrOctetsAt) (orld anr))))))
		(theorem F lmrConsSeq ((S N class) (b set)) #"word_below word_mod8 b /\ bytes_seq S N -> bytes_seq (seq_cons b S) (pAdd (ms mz) N)"
			`(sylc bytes_catSeq (sylc bytes_oneSeq anl ,refl) anr))
		(theorem F lmrPairSet ((A B class)) #"xSet A /\ xSet B -> xSet (pr A B)"
			`(!! opsUse a1 anl @ !! opsUse b1 ,(snd (up 1)) @ Lmpd (La1i (xSetP xSetS xSetS)) @ !! eximd p @ exp ,(tr 'anr (pair (at 3 1) (at 3 2)))))
		(theorem F pub lmr_octetsCons ((b l s k set)) #"word_below word_mod8 b /\ (lp_octets l s /\ bytes_seq s k) -> lp_octets (lm_pair (lp_nat b) l) (seq_cons b s)"
			`(Lmpd (Lsyl lmrPairSet (iand (La1i ,(tset '(2 (8 . b) . l))) (Lsyl lmrBytesSet (Lsyl lmrConsSeq (iand anl ,(snd 'anr))))))
				(Lmpd ,(fst 'anr) (!! sx_indI1c x1 y1 @ exp @ exp @ !! iald i1 @ exp
					,(wits '((b1 xSetS) (l1 xSetS) (s1 xSetS))
						`(Lsyl (bi2i lmrOctetsAt) (orrd ,(ex '(b1 l1 s1)
							`(iand
								(iand (sylc xElL ,(pair (sym (at 6 5)) (sym (at 6 6))) (Lsyl smMem (iand ,(at 6 1) ,(at 6 3))))
									(mpbird (Lsyl lmrOctetC ,(at 6 4)) ,(fst (up 6))))
								,(tr (at 6 2) (pair (pair refl (pair (pair refl (sym (at 6 4))) (sym (at 6 5)))) `(Lsyl lmrConsC (iand ,(sym (at 6 4)) ,(sym (at 6 6)))))))))))))))
		(theorem F lmrDecodesC ((O L M N class)) #"O = M /\ L = N -> (lp_decodes O L <-> lp_decodes M N)" (proof (by congr)))
		(theorem F pub lmr_error ((l o s set)) #"lp_decodes o l /\ lp_octets o s -> pr lp_error (pr (lm_one (lp_str l)) (pr (lm_err s) mz)) e. lp_table"
			(with-dummies ,(spares 4)
				(wits '((x1 xSetS) (o1 xSetS) (s1 xSetS))
					(effect 18 '(2 (13 . l) 0 . 0) '(1 . s) 0
						(nth-or 0 4 `(iand (iand ,refl ,refl)
							,(ex '(x1 o1 s1)
								`(iand (iand ,(pair refl (pair (pair refl (sym (at 3 1))) refl))
										(iand (mpbird (Lsyl lmrDecodesC (iand ,(at 3 2) ,(at 3 1))) ,(fst (up 3))) ,(octets-of (at 3 2) (at 3 3) (snd (up 3)))))
									,(pair refl (sym (at 3 3)))))))))))
		# -- Records: for the arguments A the primitive N gives V, by the row I of `lp_fields`; the names XS are bound in it, T1 before
		(define (record n a v xs i body)
			(wits (map (λ (x) (list x 'xSetS)) (cons 't1 xs))
				`(Lsyl (lmrRowAt ,@(map tset (list n a v))) ,(nth-or 2 3 (ex '(t1) (nth-or i 3 (ex xs body)))))))
		(theorem F pub lmr_make ((t q a g set)) #"lm_binds q a mz g -> pr (lp_maker t q) (pr a (pr mz (lm_one (lp_record t g)))) e. lp_table"
			(with-dummies ,(spares 3)
				(record '(1 t . q) 'a '(15 t . g) '(q1 g1) 0
					`(iand ,(pair refl (pair (sym (at 3 1)) (sym (at 3 2))))
						(iand (mpbird (Lsyl lmBindsC (iand (iand ,(at 3 2) ,refl) (iand ,refl ,(at 3 3)))) ,(up 3)) ,(pair refl (pair (sym (at 3 1)) (sym (at 3 3)))))))))
		(theorem F pub lmr_isOf ((t g set)) #"pr (lp_tester t) (pr (lm_one (lp_record t g)) (pr mz (lm_one lp_true))) e. lp_table"
			(with-dummies ,(spares 3) (closed
				(wits `((t1 xSetS) (x1 ,(tset '(15 t . g))) (g1 xSetS))
					`(Lsyl (lmrRowAt ,@(map tset '((2 t . 0) (2 (15 t . g) 0 . 0) (7 . 0)))) ,(nth-or 2 3 (ex '(t1) (nth-or 1 3 (ex '(x1)
						`(iand ,(pair refl (pair (sym (at 3 1)) refl)) (iand ,(pair refl (pair (sym (at 3 2)) refl))
							(orld (iand ,refl ,(ex '(g1) (tr (at 3 2) (pair refl (pair (sym (at 3 1)) (sym (at 3 3)))))))))))))))))))
		(theorem F pub lmr_isNotOf ((t u g set)) #"~ u = t -> pr (lp_tester t) (pr (lm_one (lp_record u g)) (pr mz (lm_one lm_false))) e. lp_table"
			(with-dummies ,(spares 3)
				(wits `((t1 xSetS) (x1 ,(tset '(15 u . g))))
					`(Lsyl (lmrRowAt ,@(map tset '((2 t . 0) (2 (15 u . g) 0 . 0) (1 . 0)))) ,(nth-or 2 3 (ex '(t1) (nth-or 1 3 (ex '(x1)
						`(iand ,(pair refl (pair (sym (at 2 1)) refl)) (iand ,(pair refl (pair (sym (at 2 2)) refl))
							(orrd (iand ,refl (!! nexd g1 (mtand ,(up 2)
								,(tr (cdr (assq 'u (meet '(15 u . g) '(15 t1 . g1) (tr (sym (at 3 2)) 'anr)))) (at 3 1))))))))))))))))
		(theorem F pub lmr_get ((t x v g set)) #"pr x v e. g -> pr (lp_getter t x) (pr (lm_one (lp_record t g)) (pr mz (lm_one v))) e. lp_table"
			(with-dummies ,(spares 3)
				(record '(3 t . x) '(2 (15 t . g) 0 . 0) 'v '(x1 g1) 2
					`(iand ,(pair refl (pair (sym (at 3 1)) (sym (at 3 2))))
						(iand ,(pair refl (pair (pair refl (pair (sym (at 3 1)) (sym (at 3 3)))) refl))
							(sylc xElL ,(pair (sym (at 3 2)) refl) (sylc xElR ,(sym (at 3 3)) ,(up 3))))))))
		(theorem F lmrFin ((y set) (bound n set)) #"pNat y -> finiteNat y" '(!! eex n @ mpbid (Lsyl opsFiniteEq (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F lmrOctet0 ((n set)) #"n = mz -> word_below word_mod8 n"
			`(iand (Lsyl (!! lmrFin m) (mpbird bNatCong (La1i ,(nat 0)))) (mpbird word_ltCongL (La1i ,(lt 0 256)))))
		(theorem F pub lmr_exit ()#"pr lp_exit (pr (lp_two lp_sys (lp_nat mz)) (pr lm_ok mz)) e. lp_table"
			(with-dummies ,(spares 6)
				(closed
					(wits `((n1 ,(num-set 0)))
						(effect 19 '(2 (11 . 0) 2 (8 . 0) 0 . 0) '(0 . 0) 0
							(nth-or 1 4 `(iand (iand ,refl ,refl)
								,(ex '(n1) `(iand (iand ,(two-sys (pair refl (at 1 1))) (Lsyl lmrOctet0 ,(at 1 1))) (orld (iand ,(at 1 1) ,refl)))))))))))
		(theorem F pub lmr_exitFailed ((n set)) #"word_below word_mod8 n /\ ~ n = mz -> pr lp_exit (pr (lp_two lp_sys (lp_nat n)) (pr lm_failed mz)) e. lp_table"
			(with-dummies ,(spares 6)
				(wits '((n1 xSetS))
					(effect 19 '(2 (11 . 0) 2 (8 . n) 0 . 0) '(6 . 0) 0
						(nth-or 1 4 `(iand (iand ,refl ,refl)
							,(ex '(n1)
								`(iand (iand ,(two-sys (pair refl (at 1 1))) (mpbird (Lsyl lmrOctetC ,(at 1 1)) ,(fst (up 1))))
									(orrd (iand (mtbird (Lsyl Teqeq1 ,(at 1 1)) ,(snd (up 1))) ,refl))))))))))
		(theorem F lmrStartsC ((S A T B class)) #"S = T /\ A = B -> (io_starts S A <-> io_starts T B)" (proof (by congr)))
		# the row of `write` where T of S is written, with the answer W; SAYS that it is right, OCTETS and STARTS from the hypothesis
		(define (writes t w octets starts says)
			(wits `((x1 xSetS) (s1 xSetS) (t1 xSetS) (w1 ,(tset w)))
				(effect 20 '(2 (11 . 0) 2 l 0 . 0) (ilist 2 's t) (ilist 2 w '(0 . 0))
					(nth-or 2 4 `(iand ,refl
						,(ex '(x1 s1 t1 w1)
							`(iand
								(iand (iand ,(two-sys (at 4 1)) ,(octets-of (at 4 1) (at 4 2) octets))
									(iand ,(pair refl (pair (sym (at 4 2)) (sym (at 4 3)))) (mpbird (Lsyl lmrStartsC (iand ,(at 4 2) ,(at 4 3))) ,starts)))
								(iand ,(pair refl (pair (sym (at 4 4)) refl)) ,says))))))))
		(theorem F pub lmr_writeAll ((l s set)) #"lp_octets l s /\ io_starts s s -> pr lp_write (pr (lp_two lp_sys l) (pr (lm_out s s) (lm_one lp_true))) e. lp_table"
			(with-dummies ,(spares 3)
				(writes 's '(7 . 0) (fst (up 4)) (snd (up 4)) `(orld (iand ,(at 4 4) ,(tr (at 4 3) (sym (at 4 2))))))))
		(theorem F pub lmr_writeSome ((l s t set))
			#"(lp_octets l s /\ io_starts s t) /\ ~ t = s -> pr lp_write (pr (lp_two lp_sys l) (pr (lm_out s t) (lm_one lm_false))) e. lp_table"
			(with-dummies ,(spares 3)
				(writes 't '(1 . 0) (fst (fst (up 4))) (snd (fst (up 4)))
					`(orrd (iand ,(at 4 4) (mtbird (bitrd (Lsyl Teqeq1 ,(at 4 3)) (Lsyl Teqeq2 ,(at 4 2))) ,(snd (up 4))))))))
		(theorem F lmrSeqC ((S K T L class)) #"S = T /\ K = L -> (bytes_seq S K <-> bytes_seq T L)" (proof (by congr)))
		(theorem F lmrFitsC ((n m k j set)) #"n = m /\ k = j -> (finiteNat n /\ ~ paLT n k <-> finiteNat m /\ ~ paLT m j)"
			'(aneqd (Lsyl opsFiniteEq (Lsyl (bi1i mSetEq) anl)) (noteqd (bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR anr)))))
		(theorem F pub lmr_read ((n k l s set))
			#"(lp_octets l s /\ bytes_seq s k) /\ (paLT mz n /\ (finiteNat n /\ ~ paLT n k)) -> pr lp_read (pr (lp_two lp_sys (lp_nat n)) (pr (lm_in s) (lm_one l))) e. lp_table"
			(with-dummies ,(spares 3)
				(wits '((n1 xSetS) (x1 xSetS) (s1 xSetS) (k1 xSetS))
					(effect 21 '(2 (11 . 0) 2 (8 . n) 0 . 0) '(3 . s) '(2 l 0 . 0)
						(nth-or 3 4 `(iand ,refl
							,(ex '(n1)
								`(iand (iand ,(pair refl (pair refl (pair refl (pair (pair refl (sym (at 4 1))) refl)))) (mpbird (Lsyl ordLtCongR ,(at 4 1)) ,(fst (snd (up 4)))))
									(orrd ,(ex '(x1 s1 k1)
										`(iand
											(iand (mpbird (Lsyl lmrSeqC (iand ,(at 4 3) ,(at 4 4))) ,(snd (fst (up 4)))) (mpbird (Lsyl lmrFitsC (iand ,(at 4 1) ,(at 4 4))) ,(snd (snd (up 4)))))
											(iand (iand ,(pair refl (sym (at 4 3))) ,(pair refl (pair (sym (at 4 2)) refl))) ,(octets-of (at 4 2) (at 4 3) (fst (fst (up 4))))))))))))))))
		(theorem F pub lmr_readFailed ((n set)) #"paLT mz n -> pr lp_read (pr (lp_two lp_sys (lp_nat n)) (pr lm_inFailed (lm_one lm_false))) e. lp_table"
			(with-dummies ,(spares 6)
				(wits '((n1 xSetS))
					(effect 21 '(2 (11 . 0) 2 (8 . n) 0 . 0) '(5 . 0) '(2 (1 . 0) 0 . 0)
						(nth-or 3 4 `(iand ,refl
							,(ex '(n1)
								`(iand (iand ,(pair refl (pair refl (pair refl (pair (pair refl (sym (at 1 1))) refl)))) (mpbird (Lsyl ordLtCongR ,(at 1 1)) ,(up 1)))
									(orld (iand ,refl ,refl))))))))))
		# the theorem NAMEi of the case Ci of CASES, by its states L, when OK? takes the last
		(define (add-runs u name cases ok? stmt proof)
			(cdr
				(fold
					(λ (n+u c)
						(lets ((n (car n+u)) (u (cdr n+u)) (e (expression (cadr (read-text (string->bytes (text (cadr c))))))) (l (and (not (eq? (car e) 'no)) (trace (start e) limit))))
							(cons (+ n 1)
								(if (and l (ok? (last l 0)))
									(let ((name (string->symbol (str name n))))
										(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name '() (stmt e (last l 0))) (list (proof l))) (get u 'decls '()))))
									u))))
					(cons 0 u) cases)))
		(define F (add-runs F "lmrRun" expressions final? (λ (e t) (str "lm_gives lp_table " (show e) " " (show (cadr (cadr t))))) gives))
		(define F (add-runs F "lmrFail" failures formless? (λ (e t) (str "lmrFail lp_table " (show e))) fails))))
