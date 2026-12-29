# Runs of eval.scm as proofs: each step that it takes is one of machine.mm0, so a wrong step has no proof. Only that a value is
# given, not that it is the only one
(define-library (frontend lisp source runs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (logic word lia) lia-add lia-mul)
		(only (frontend lisp source numbers) value is-diff)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(only (frontend lisp source reader) program)
		(only (frontend lisp source eval) step calm value->int)
		(only (frontend lisp source bits) bits-literal)
		(only (frontend lisp expand program) expand-files)
		(only (frontend lisp expand print) print-program)
		(only (frontend lisp tests cases) written expressions failures differences)
		(only (frontend lisp source steps) wits make unnamed from-next invert)
		(prefix (only (frontend sx source forms) F) frontend/sx/source/forms:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:)
		(prefix (only (frontend lisp source bits) F) frontend/lisp/source/bits:)
		(prefix (only (frontend lisp source numbers) F) frontend/lisp/source/numbers:)
		(prefix (only (frontend lisp source example) F) frontend/lisp/source/example:)
		(prefix (only (frontend lisp source rec-env) F) frontend/lisp/source/rec-env:)
		(prefix (only (frontend lisp source text-example) F) frontend/lisp/source/text-example:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/runs"))
		(import-unit F frontend/lisp/source/primitives:F)
		(import-unit F frontend/lisp/source/bits:F)
		(import-unit F frontend/lisp/source/numbers:F)
		(import-unit F frontend/lisp/source/example:F)
		(import-unit F frontend/lisp/source/rec-env:F)
		(import-unit F frontend/lisp/source/text-example:F)
		(import-unit F frontend/sx/source/forms:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define V 'xSetS)
		(define (the x h) (list 'the x h))
		(define (closed p) `(ax_mp tru ,p))

		# -- Steps, forward only
		(theorem F lmrStep ((P S T class) (s t set) (bound e set) (h #"s = S /\ (e = mz /\ t = T) -> lm_go P mz s e t"))
			#"s = S /\ t = T -> iterEdge s t (lm_quiet P)"
			`(Lsyl (bi2i (!! lmQuietAt e)) (!! xPut e ,(num-set 0) (iand anr (Lsyl h (iand ,(fst 'anl) (iand anr ,(snd 'anl))))))))
		(theorem F lmrBack ((P S T class) (y set) (bound e s t set) (hs #"xSet S") (ht #"xSet T")
				(h #"s = S /\ (e = mz /\ t = T) -> lm_go P mz s e t"))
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
			#"E. s E. t E. n (((s = lm_ev E mz mz /\ foldVal s (lm_quiet P) n t) /\ ~ t = mz) /\ ~ lmGoes P mz t)")
		(theorem F lmrFails ((bound s t n set) (P E T class) (ht #"xSet T") (h #"t = T -> sm_ends (lm_quiet P) (lm_ev E mz mz) t")
				(ne #"T = mz -> mz = u1") (bad #"t = T -> ~ lmGoes P mz t"))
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
			#"s = lm_ev (lm_var X) G K /\ (e = mz /\ u = lm_rt (lm_one A) K) -> lm_go P mz s e u"
			(rule 'var (hyps '(x X hx) '(a A ha) '(g G hg) hk)
				(λ (place u=)
					`(iand (sylc xElR ,(sym (place 'g)) (sylc xElL (sylc xPairEq ,(sym (place 'x)) ,(sym (place 'a))) (La1i h)))
						,(from-next '(1 (2 a 0 . 0) . k) place u=)))))
		(theorem F lmrClo ((P Q B R G A H K class) (s e u set) (hq #"xSet Q") (hb #"xSet B") (hr #"xSet R") (hg #"xSet G") (ha #"xSet A")
				(hh #"xSet H") (hk #"xSet K") (m #"lm_binds Q A (lm_recEnv R G) H"))
			#"s = lm_ap (lm_clo Q B R G) A K /\ (e = mz /\ u = lm_ev B H K) -> lm_go P mz s e u"
			(rule 'clo (hyps '(q Q hq) '(b B hb) '(r R hr) '(g G hg) '(h H hh) '(a A ha) hk)
				(λ (place u=)
					(let ((is (back place)))
						`(iand (mpbid (Lsyl lmBindsC (iand (iand ,(is 'q) ,(is 'a)) (iand (Lsyl lmRecC (iand ,(is 'r) ,(is 'g))) ,(is 'h)))) (La1i m))
							,(from-next '(0 b h . k) place u=))))))
		(theorem F lmrValues ((P A K class) (s e u set) (ha #"xSet A") (hk #"xSet K"))
			#"s = lm_ap lm_values A K /\ (e = mz /\ u = lm_rt A K) -> lm_go P mz s e u" (plain 'values (hyps '(a A ha) hk) '(1 a . k)))
		(theorem F lmrCwv ((P E B K class) (s e u set) (hf #"xSet E") (hb #"xSet B") (hk #"xSet K"))
			#"s = lm_ap lm_cwv (lm_pair E (lm_one B)) K /\ (e = mz /\ u = lm_ap E lm_nil (pr (lm_kRecv B) K)) -> lm_go P mz s e u"
			(plain 'cwv (cons '(a . 0) (hyps '(f E hf) '(b B hb) hk)) '(2 f (0 . 0) (4 . b) . k)))
		(theorem F lmrRecv ((P A E K class) (s e u set) (hv #"xSet A") (hf #"xSet E") (hk #"xSet K"))
			#"s = lm_rt A (pr (lm_kRecv E) K) /\ (e = mz /\ u = lm_ap E A K) -> lm_go P mz s e u"
			(plain 'rrecv (hyps '(v A hv) '(f E hf) hk) '(2 f v . k)))
		(theorem F lmrListC ((A B class)) #"A = B -> (lm_isList A <-> lm_isList B)" 'sx_indCong)
		(theorem F lmrApply ((P E A K class) (s e u set) (hf #"xSet E") (ha #"xSet A") (hk #"xSet K") (h #"lm_isList A"))
			#"s = lm_ap lm_apply (lm_pair E (lm_one A)) K /\ (e = mz /\ u = lm_ap E A K) -> lm_go P mz s e u"
			(rule 'apply (hyps '(f E hf) '(a A ha) hk)
				(λ (place u=) `(iand (mpbid (Lsyl lmrListC ,(sym (place 'a))) (La1i h)) ,(from-next '(2 f a . k) place u=)))))

		(theorem F lmrPureC ((N A W M B U class)) #"(N = M /\ A = B) /\ W = U -> (lp_pure N A W <-> lp_pure M B U)" (proof (by congr)))
		(theorem F lmrRowAt ((N A W class) (hn #"xSet N") (ha #"xSet A") (hw #"xSet W")) #"lp_pure N A W -> pr N (pr A (pr mz (lm_one W))) e. lp_table"
			(lets ((a (the 'A 'ha)) (w (the 'W 'hw)))
				(with-dummies (d1 d2)
					(wits `((n1 hn) (y1 ,(tset `(,a 0 2 ,w 0 . 0))) (a1 ha) (e1 ,(num-set 0)) (v1 ,(tset `(2 ,w 0 . 0))) (w1 hw))
						`(Lsyl (!! xRelI n1 y1 hn ,(tset `(,a 0 2 ,w 0 . 0)))
							,(ex '(n1 y1) `(iand (iand ,(at 6 1) ,(at 6 2))
								,(ex '(a1 e1 v1) `(iand ,(tr (at 6 2) `(sylc xPairEq ,(sym (at 6 3)) (sylc xPairEq ,(sym (at 6 4)) ,(sym (at 6 5)))))
									(orld (iand ,(at 6 4)
										,(ex '(w1) `(iand ,(tr (at 6 5) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 6 6)) ,refl)))
											(mpbird (Lsyl lmrPureC (iand (iand ,(at 6 1) ,(at 6 3)) ,(at 6 6))) ,(up 6)))))))))))))))
		(theorem F lmrPrim ((N A W K class) (s e u set) (hn #"xSet N") (ha #"xSet A") (hw #"xSet W") (hk #"xSet K") (h #"lp_pure N A W"))
			#"s = lm_ap (lm_prim N) A K /\ (e = mz /\ u = lm_rt (lm_one W) K) -> lm_go lp_table mz s e u"
			(let ((is (λ (i) (sym (at 4 i)))))
				`(orld (orrd
					,(wits `((n1 hn) (a1 ha) (v1 ,(tset `(2 ,(the 'W 'hw) 0 . 0))) (k1 hk))
						(ex '(n1 a1 v1 k1)
							`(iand
								(iand ,(tr (fst (up 4)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(is 1)) (sylc xPairEq ,(is 2) ,(is 4)))))
									(sylc xElL (sylc xPairEq ,(is 1) (sylc xPairEq ,(is 2) (sylc xPairEq ,(sym (fst (snd (up 4)))) ,(is 3))))
										(La1i (ax_mp h (lmrRowAt hn ha hw)))))
								(orrd (iand (mtbird (Lsyl Teqeq1 ,(at 4 3)) (La1i (xPairNe ,(num-set 2))))
									,(tr (snd (snd (up 4))) `(sylc xPairEq ,refl (sylc xPairEq ,(is 3) ,(is 4)))))))))))))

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

		# -- Primitives of 1 argument
		(theorem F lmrUnaryC ((N X Y V class)) #"X = Y -> (lp_unary N X V <-> lp_unary N Y V)" (proof (by congr)))
		(theorem F lmrUnary ((N X V class) (hx #"xSet X") (h #"lp_unary N X V")) #"lp_pure N (lm_one X) V"
			(with-dummies (d1) (closed (wits '((x1 hx))
				(nth-or 0 2 (ex '(x1) `(iand (sylc xPairEq ,refl (sylc xPairEq ,(sym 'anr) ,refl)) (mpbird (Lsyl lmrUnaryC anr) (La1i h)))))))))
		# the row I; `row1` where it leaves 1 bound name without a use, `row2` where 2
		(define (row i p) (closed (nth-or i 14 `(iand ,refl ,p))))
		(define (row1 i p) (with-dummies (d1) (row i p)))
		(define (row2 i p) (with-dummies (d1 d2) (row i p)))
		(define (part p) `(sylc xPairEq ,refl ,p))
		(theorem F lmrCar ((A D class) (hd #"xSet D")) #"lp_unary lp_car (lm_pair A D) A" (row1 0 `(!! xPut y hd ,(part (part (sym 'anr))))))
		(theorem F lmrCdr ((A D class) (ha #"xSet A")) #"lp_unary lp_cdr (lm_pair A D) D" (row1 1 `(!! xPut y ha ,(part `(sylc xPairEq ,(sym 'anr) ,refl)))))
		(theorem F lmrName ((A D class) (hd #"xSet D")) #"lp_unary lp_typeName (lp_typed A D) A" (row1 12 `(!! xPut y hd ,(part (part (sym 'anr))))))
		(theorem F lmrInner ((A D class) (ha #"xSet A")) #"lp_unary lp_inner (lp_typed A D) D" (row1 13 `(!! xPut y ha ,(part `(sylc xPairEq ,(sym 'anr) ,refl)))))
		(theorem F lmrNull ((X V class) (h #"lp_says V (X = lm_nil)")) #"lp_unary lp_isNull X V" (row2 2 '(La1i h)))
		(theorem F lmrPair ((bound y n set) (X V class) (h #"lp_says V (E. y E. n X = lm_pair y n)")) #"lp_unary lp_isPair X V" (row 3 '(La1i h)))
		(theorem F lmrInt ((X V class) (h #"lp_says V (lp_isInt X)")) #"lp_unary lp_isInteger X V" (row2 4 '(La1i h)))
		(theorem F lmrSymbol ((bound n set) (X V class) (h #"lp_says V (E. n X = lp_sym n)")) #"lp_unary lp_isSymbol X V" (row1 5 '(La1i h)))
		(theorem F lmrBoolean ((X V class) (h #"lp_says V (X = lp_true \/ X = lm_false)")) #"lp_unary lp_isBoolean X V" (row2 6 '(La1i h)))
		(theorem F lmrProcedure ((X V class) (h #"lp_says V (lp_isProc X)")) #"lp_unary lp_isProcedure X V" (row2 7 '(La1i h)))
		(theorem F lmrBytes ((bound n set) (X V class) (h #"lp_says V (E. n X = lp_bytes n)")) #"lp_unary lp_isBytes X V" (row1 8 '(La1i h)))
		(theorem F lmrTyped ((bound y n set) (X V class) (h #"lp_says V (E. y E. n X = lp_typed y n)")) #"lp_unary lp_isTyped X V" (row 11 '(La1i h)))
		(theorem F lmrOfList ((X S class) (hs #"xSet S") (h #"lp_octets X S")) #"lp_unary lp_ofList X (lp_bytes S)"
			(row1 9 `(!! xPut y hs (iand (mpbird (Lsyl lteOctetsC (iand ,refl anr)) (La1i h)) ,(part (sym 'anr))))))
		(theorem F lmrLength ((S N class) (hs #"xSet S") (hn #"xSet N") (h #"bytes_seq S N")) #"lp_unary lp_length (lp_bytes S) (lp_nat N)"
			(row 10 `(!! xPut y hs (!! xPut n hn
				(iand ,(part (sym (at 2 1))) (iand (mpbird (Lsyl lmSeqC (iand ,(at 2 1) ,(at 2 2))) (La1i h)) ,(part (sym (at 2 2)))))))))
		(theorem F lmrIsInt ((X A B class) (ha #"xSet A") (hb #"xSet B") (h #"lp_diff X A B")) #"lp_isInt X"
			(closed (wits '((a1 ha) (b1 hb)) (ex '(a1 b1) `(mpbird (Lsyl lmnDiffC (iand ,(at 2 1) ,(at 2 2))) (La1i h))))))
		(theorem F lmrNoInt ((bound n set) (X class) (hp #"X = lp_nat n -> mz = u1") (hn #"X = lp_neg n -> mz = u1")) #"~ lp_isInt X"
			`(mt (!! eex a @ !! eex b ,(el 'anr (el-ex '(n) (leaf (cases* (snd 'anr) (list 'Lsyl 'hp (fst 'anr)) (list 'Lsyl 'hn (fst 'anr))))))) ,(ne 0 1)))

		# -- Of 2 arguments
		(theorem F lmrTwoC ((N X Y Z W V class))
			#"X = Z /\ Y = W -> (lp_binary N X Y V \/ lp_arith N X Y V \/ lp_bits N X Y V <-> lp_binary N Z W V \/ lp_arith N Z W V \/ lp_bits N Z W V)" (proof (by congr)))
		(theorem F lmrTwo ((N X Y V class) (hx #"xSet X") (hy #"xSet Y") (h #"lp_binary N X Y V \/ lp_arith N X Y V \/ lp_bits N X Y V")) #"lp_pure N (lp_two X Y) V"
			(closed (wits '((x1 hx) (y1 hy))
				(nth-or 1 2 (ex '(x1 y1) `(iand (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 2)) ,refl))))
					(mpbird (Lsyl lmrTwoC (iand ,(at 2 1) ,(at 2 2))) (La1i h))))))))
		(define (two i p) (closed (nth-or i 4 `(iand ,refl ,p))))
		(theorem F lmrCons ((X Y class)) #"lp_binary lp_cons X Y (lm_pair X Y)" (with-dummies (d1 d2 d3) (two 0 refl)))
		(theorem F lmrEq ((X Y V class) (h #"lp_says V (X = Y /\ lp_small X)")) #"lp_binary lp_eq X Y V" (with-dummies (d1 d2 d3) (two 1 '(La1i h))))
		(theorem F lmrType ((S Y class) (hs #"xSet S")) #"lp_binary lp_type (lp_sym S) Y (lp_typed (lp_sym S) Y)"
			(with-dummies (d1 d2) (two 3 `(!! xPut n hs (iand ,(part (sym 'anr)) ,refl)))))
		(theorem F lmrAtC ((S T class) (n b set)) #"S = T -> (bytes_at S n b <-> bytes_at T n b)" 'seq_edgeCong)
		(theorem F lmrSeqViewC ((S T class)) #"S = T -> (x_seq S <-> x_seq T)" (proof (by congr)))
		(theorem F lmrAt ((bound n b set) (S N B class) (hs #"xSet S") (hn #"xSet N") (hb #"xSet B") (q #"x_seq S") (h #"n = N /\ b = B -> bytes_at S n b"))
			#"lp_binary lp_at (lp_bytes S) (lp_nat N) (lp_nat B)"
			(two 2 `(!! xPut y hs (!! xPut n hn (!! xPut b hb
				(iand (iand ,(part (sym (at 3 1))) ,(part (sym (at 3 2))))
					(iand (iand (mpbird (Lsyl lmrSeqViewC ,(at 3 1)) (La1i q)) (mpbird (Lsyl lmrAtC ,(at 3 1)) (Lsyl h (iand ,(at 3 2) ,(at 3 3)))))
						,(part (sym (at 3 3))))))))))
		(theorem F lmrAt0 ((X S class) (n b set)) #"n = mz /\ b = X -> bytes_at (seq_cons X S) n b" '(Lsyl bytes_catL (bi2i bytes_oneAt)))
		(theorem F lmrAtS ((bound j set) (X S M N V class) (n b set) (hm #"xSet M") (e #"pAdd (ms mz) M = N") (h #"j = M /\ b = V -> bytes_at S j b"))
			#"n = N /\ b = V -> bytes_at (seq_cons X S) n b"
			`(Lsyl (bi2i (!! bytes_catAt j)) (orrd (!! xPut j hm
				(iand (Lsyl h (iand anr ,(snd (up 1)))) ,(tr '(Lsyl Taddeq2 anr) (tr '(La1i e) (sym (fst (up 1))))))))))
		(theorem F lmrSeqS ((C S N M class) (nc #"pNat C") (lc #"paLT C word_mod8") (h #"bytes_seq S N") (e #"pAdd (ms mz) N = M")) #"bytes_seq (seq_cons C S) M"
			'(ax_mp (ax_mp h (ax_mp (lteOne nc lc) bytes_catSeq)) (bi1i (ax_mp (iani mEqId e) lmSeqC))))

		# of 2 integers, A - B and C - D
		(def F local lmrOp ((N X Y V A B C D class)) wff
			#"(((N = lp_add /\ lp_diff V (pAdd A C) (pAdd B D) \/ N = lp_sub /\ lp_diff V (pAdd A D) (pAdd B C)) \/ N = lp_mul /\ lp_diff V (pAdd (pMul A C) (pMul B D)) (pAdd (pMul A D) (pMul B C))) \/ N = lp_equal /\ lp_says V (X = Y)) \/ N = lp_less /\ lp_says V (paLT (pAdd A D) (pAdd B C))")
		(define (op-at i) (closed (nth-or i 5 `(iand ,refl (La1i h)))))
		(theorem F lmrAdd ((X Y V A B C D class) (h #"lp_diff V (pAdd A C) (pAdd B D)")) #"lmrOp lp_add X Y V A B C D" (op-at 0))
		(theorem F lmrSub ((X Y V A B C D class) (h #"lp_diff V (pAdd A D) (pAdd B C)")) #"lmrOp lp_sub X Y V A B C D" (op-at 1))
		(theorem F lmrMul ((X Y V A B C D class) (h #"lp_diff V (pAdd (pMul A C) (pMul B D)) (pAdd (pMul A D) (pMul B C))")) #"lmrOp lp_mul X Y V A B C D" (op-at 2))
		(theorem F lmrEqual ((X Y V A B C D class) (h #"lp_says V (X = Y)")) #"lmrOp lp_equal X Y V A B C D" (op-at 3))
		(theorem F lmrLess ((X Y V A B C D class) (h #"lp_says V (paLT (pAdd A D) (pAdd B C))")) #"lmrOp lp_less X Y V A B C D" (op-at 4))
		(theorem F lmrOpC ((N X Y V A B C D E I J O class)) #"(A = E /\ B = I) /\ (C = J /\ D = O) -> (lmrOp N X Y V A B C D <-> lmrOp N X Y V E I J O)" (proof (by congr)))
		(theorem F lmrArith ((N X Y V A B C D class) (ha #"xSet A") (hb #"xSet B") (hc #"xSet C") (hd #"xSet D")
				(hx #"lp_diff X A B") (hy #"lp_diff Y C D") (h #"lmrOp N X Y V A B C D"))
			#"lp_binary N X Y V \/ lp_arith N X Y V"
			(with-dummies (r1) (closed (wits '((a1 ha) (b1 hb) (c1 hc) (d1 hd))
				(list 'orrd (list 'orld (ex '(a1 b1 c1 d1)
					(let ((x `(iand ,(at 4 1) ,(at 4 2))) (y `(iand ,(at 4 3) ,(at 4 4))))
						`(iand (iand (mpbird (Lsyl lmnDiffC ,x) (La1i hx)) (mpbird (Lsyl lmnDiffC ,y) (La1i hy)))
							(mpbird (Lsyl lmrOpC (iand ,x ,y)) (La1i h)))))))))))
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
			(with-dummies (d1 d2 d3 d4)
				(closed (wits '((r1 hr)) (list 'orrd (list 'orrd (ex '(r1) `(orld (iand ,refl (mpbird (Lsyl lmrDividesC (iand ,refl anr)) (La1i h)))))))))))
		(theorem F lmrRemainder ((X Y V Q class) (hq #"xSet Q") (h #"lp_divides Q V X Y")) #"lp_binary lp_remainder X Y V \/ lp_arith lp_remainder X Y V"
			(with-dummies (d1 d2 d3 d4)
				(closed (wits '((r1 hq)) (list 'orrd (list 'orrd (ex '(r1) `(orrd (iand ,refl (mpbird (Lsyl lmrDividesC (iand anr ,refl)) (La1i h)))))))))))
		(theorem F lmrNotLt ((A B class) (hb #"pNat B") (h #"paLT B A")) #"~ paLT A B" '(mt (ax_mp h (ax_mp hb ordTrans)) (ordIrrefl hb)))
		(theorem F lmrLtC ((A B C D class) (ha #"A = C") (hb #"B = D")) #"paLT A B <-> paLT C D"
			'(bitr (ax_mp ha word_ltCongL) (ax_mp hb ordLtCongR)))

		# the proof that V is not W, 2 tuples
		(define (differ v w) `(mt ,(clashed (meet v w 'Lid)) ,(ne 0 1)))
		(define (says yes? p) (closed (list (if yes? 'orld 'orrd) `(iand ,refl (La1i ,p)))))
		(define (not-below x y) (if (= x y) `(ordIrrefl ,(nat x)) `(lmrNotLt ,(nat y) ,(lt y x))))
		# that S < T or not, and that V is S - T, for sums and products of literals
		(define (below s t)
			(lets ((s (value s)) (t (value t)) (x (car s)) (y (car t)) (same `(lmrLtC ,(cdr s) ,(cdr t))))
				(if (< x y) `(ax_mp ,(lt x y) (bi2i ,same)) `(mt (bi1i ,same) ,(not-below x y)))))
		(define (difference v s t)
			(lets ((s (value s)) (t (value t))) `(ax_mp ,(is-diff v (car s) (car t)) (bi2i (ax_mp (iani ,(cdr s) ,(cdr t)) lmnDiffC)))))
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
		(define (int? x) (memv (car x) '(8 9)))
		(define (parts x) (if (= (car x) 8) (cons (cdr x) 0) (cons 0 (+ 1 (cdr x)))))
		(define (arith n x y v)
			(lets ((yes? (equal? v true)) (i (parts x)) (j (parts y)) (a (car i)) (b (cdr i)) (c (car j)) (d (cdr j)))
				(define (row p) `(lmrArith ,@(map num-set (list a b c d)) ,(is-diff x a b) ,(is-diff y c d) ,p))
				(define (cross p q r s) `(+ (* ,p ,q) (* ,r ,s)))
				(case n
					((6) (row `(lmrAdd ,(difference v `(+ ,a ,c) `(+ ,b ,d)))))
					((7) (row `(lmrSub ,(difference v `(+ ,a ,d) `(+ ,b ,c)))))
					((8) (row `(lmrMul ,(difference v (cross a c b d) (cross a d b c)))))
					((9) (let ((r (int->value (remainder (- a b) (- c d))))) `(lmrQuotient ,(tset r) ,(divides v r x y a b c d))))
					((10) (let ((q (int->value (quotient (- a b) (- c d))))) `(lmrRemainder ,(tset q) ,(divides q v x y a b c d))))
					((11) (row `(lmrEqual ,(says yes? (if yes? 'mEqId (differ x y))))))
					(else (row `(lmrLess ,(says yes? (below `(+ ,a ,d) `(+ ,b ,c)))))))))

		# -- What `eq?` compares, for a literal X
		(define small-end 536870912)
		(define (small? x) (or (member x '((0 . 0) (1 . 0) (7 . 0))) (= (car x) 10) (and (int? x) (< (cdr x) small-end))))
		(define (small x)
			(closed
				(case (car x)
					((0) `(orld (orld (orld ,refl))))
					((1) `(orld (orld (orrd (orld ,refl)))))
					((7) `(orld (orld (orrd (orrd ,refl)))))
					((10) `(orld (orrd (!! xPut n1 ,(tset (cdr x)) ,(part (sym 'anr))))))
					(else
						`(orrd (!! xPut n1 ,(num-set (cdr x))
							(iand (mpbird (Lsyl word_ltCongL anr) (La1i ,(lt (cdr x) small-end))) (,(if (= (car x) 8) 'orld 'orrd) ,(part (sym 'anr))))))))))
		(define (not-small x)
			(define (no v) (clashed (meet x v 'Lid)))
			(define (no-int tag)
				(let ((l (meet x (cons tag 'n1) 'anr)))
					(or (clashed l) `(sylc absurd (La1i ,(not-below (cdr x) small-end)) (mpbid (Lsyl word_ltCongL ,(cdr (assq 'n1 l))) ,(fst (up 1)))))))
			`(mt (eori (eori (eori ,(no '(0 . 0)) (eori ,(no '(1 . 0)) ,(no '(7 . 0)))) (!! eex n1 ,(no '(10 . n1)))) (!! eex n1 ,(cases* 'anr (no-int 8) (no-int 9)))) ,(ne 0 1)))

		# -- Octets, a list of them, are `(the (octets . L) SET)` in a state
		(define (one-more n) `(Teqtr (Taddeq1 ,(suc 0)) ,(lia-add 1 n)))
		(define (sequence l) (if (null? l) 'bytes_emptySeq `(lmrSeqS ,(nat (car l)) ,(lt (car l) 256) ,(sequence (cdr l)) ,(one-more (length (cdr l))))))
		(define (octets l) (if (null? l) 0 (the (cons 'octets l) `(lteSet ,(sequence l)))))
		(define (octets-of v) (if (equal? (cdr v) 0) '() (cdr (cadr (cdr v)))))
		(define (list-of l) (foldr (λ (c r) `(2 (8 . ,c) . ,r)) '(0 . 0) l))
		(define (listing l)
			(if (null? l) 'lteNil
				`(lteRule ,(nat (car l)) ,(lt (car l) 256) ,(tset (list-of (cdr l))) (lteSet ,(sequence (cdr l))) (lteSet ,(sequence l)) ,(listing (cdr l)))))
		(define (octet-at l k)
			(if (= k 0) 'lmrAt0 `(!! lmrAtS ,(string->symbol (str "j" k)) ,(num-set (- k 1)) ,(one-more (- k 1)) ,(octet-at (cdr l) (- k 1)))))

		(define (unary n x v)
			(lets ((yes? (equal? v true)) (no (λ (tag) (clashed (meet x (cons tag 'x1) 'Lid)))))
				# whether X is `(TAG . n)`, or `(TAG y . n)`
				(define (tagged tag) (says yes? (if yes? (closed `(!! xPut n ,(tset (cdr x)) ,(part (sym 'anr)))) `(!! nexi n ,(differ x (cons tag 'n))))))
				(define (tagged2 tag)
					(says yes?
						(if yes?
							(closed `(!! xPut y ,(tset (cadr x)) (!! xPut n ,(tset (cddr x)) ,(part `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))))))
							`(!! nexi y (!! nexi n ,(differ x (ilist tag 'y 'n)))))))
				`(lmrUnary ,(tset x)
					,(case n
						((1) `(lmrCar ,(tset (cddr x))))
						((2) `(lmrCdr ,(tset (cadr x))))
						((3) `(lmrNull ,(says yes? (if yes? 'mEqId (differ x '(0 . 0))))))
						((4) `(!! lmrPair y n ,(tagged2 2)))
						((13)
							`(lmrInt ,(says yes?
								(if yes?
									(let ((p (parts x))) `(lmrIsInt ,(num-set (car p)) ,(num-set (cdr p)) ,(is-diff x (car p) (cdr p))))
									`(!! lmrNoInt x1 ,(no 8) ,(no 9))))))
						((14) `(!! lmrSymbol n ,(tagged 10)))
						((15)
							`(lmrBoolean ,(says yes?
								(if yes? `(ax_mp mEqId ,(if (= (car x) 7) 'orl 'orr))
									`(mt (eori ,(clashed (meet x '(7 . 0) 'Lid)) ,(clashed (meet x '(1 . 0) 'Lid))) ,(ne 0 1))))))
						((16)
							`(lmrProcedure ,(says yes?
								(if yes?
									(closed `(!! xPut x1 ,(tset (cdr x)) ,(nth-or (cdr (assv (car x) '((3 . 0) (5 . 1) (6 . 2)))) 3 (part (sym 'anr)))))
									`(!! nexi x1 (mt (eori (eori ,(no 3) ,(no 5)) ,(no 6)) ,(ne 0 1)))))))
						((17) `(!! lmrBytes n ,(tagged 4)))
						((18) (let ((l (octets-of v))) `(lmrOfList (lteSet ,(sequence l)) ,(listing l))))
						((19) (let ((l (octets-of x))) `(lmrLength (lteSet ,(sequence l)) ,(num-set (length l)) ,(sequence l))))
						((21) `(!! lmrTyped y n ,(tagged2 11)))
						((23) `(lmrName ,(tset (cddr x))))
						(else `(lmrInner ,(tset (cadr x))))))))
		(define (binary n x y v)
			(define (row p) `(ax_mp ,p orl))
			(case n
				((0) (row 'lmrCons))
				((5)
					(row `(lmrEq ,(says (equal? v true)
						(cond ((equal? v true) `(iani mEqId ,(small x))) ((small? x) `(mt anl ,(differ x y))) (else `(mt anr ,(not-small x))))))))
				((20)
					(let ((l (octets-of x)) (k (cdr y)))
						(row `(!! lmrAt n1 b1 (lteSet ,(sequence l)) ,(num-set k) ,(num-set (cdr v)) (ax_mp ,(sequence l) x_seqView) ,(octet-at l k)))))
				((22) (row `(lmrType ,(tset (cdr x)))))
				(else (arith n x y v))))
		(define (primitive n as v)
			(lets ((x (cadr as)) (more (cddr as)))
				(if (equal? more '(0 . 0)) (unary n x v)
					(let ((y (cadr more)))
						`(lmrTwo ,(tset x) ,(tset y)
							,(if (< n 26) `(ax_mp ,(binary n x y v) orl) `(ax_mp ,(bits-literal (- n 26) (value->int x) (value->int y) (value->int v)) orr)))))))

		# -- The states of eval.scm with the proofs that their maps and octets are sets
		(define (part-set s r g)
			(if (equal? s 0) `(lmrPart0 ,(tset g))
				(lets ((e (cadr s)) (f (cadddr e)))
					`(lmrPartS ,(tset (caddr e)) ,(tset (car f)) ,(tset (cdr f)) ,(tset r) ,(tset g) ,(part-set (cadr e) r g)))))
		(define (known t)
			(cond
				((not (pair? t)) t)
				((eq? (car t) 'seq) (octets (cdr t)))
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
							((7) (both 'lmArg (car x) (cdr x) b k))
							(else (both 'lmSeq (car x) (cdr x) b k))))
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
										((3) (both 'lmRtRest y v k))
										(else (both 'lmRtSeq v (car y) (cdr y) k)))))))
					(else
						(case (car a)
							((3)
								(lets ((q (caar x)) (e (cdar x)) (r (cadr x)) (g (cddr x)) (h (caddr t)) (env (the (list 'rec r g) `(lmrRecSet ,(part-set r r g)))))
									`(lmrClo ,@(map tset (list q e r g b h k)) ,(bound-by q b env h))))
							((5)
								(case x
									((0) `(lmrValues ,(tset b) ,(tset k)))
									((1) `(lmrCwv ,@(map tset (list (cadr b) (cadr (cddr b)) k))))
									(else (let ((l (cadr (cddr b)))) `(lmrApply ,@(map tset (list (cadr b) l k)) ,(listed l))))))
							(else
								(let ((w (cadr (cadr t)))) `(lmrPrim ,@(map tset (list x b w k)) ,(primitive x b w)))))))))
		(define (final? s) (and (= (car s) 1) (equal? (cddr s) 0) (= (car (cadr s)) 2) (equal? (cddr (cadr s)) '(0 . 0))))
		# the states from S to the last, #f where the proofs do not reach: an event, or more than LEFT steps
		(define (trace s left)
			(cond
				((= left 0) #false)
				((final? s) (list s))
				((step s calm) =>
					(λ (r)
						(and (equal? (car r) 0) (pair? (cdr r))
							(let ((l (trace (cdr r) (- left 1)))) (and l (cons s l))))))
				(else (list s))))
		# whether no rule has the form of the last state S: the others need more than its form to see that they do not apply
		(define (formless? s)
			(not (or (final? s) (and (= (car s) 2) (or (memv (caadr s) '(3 6)) (equal? (cadr s) '(5 . 2)))))))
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
				((eq? (car t) 'seq) (foldr (λ (c l) (str "(seq_cons " (show c) " " l ")")) "mz" (cdr t)))
				((eq? (car t) 'set) (str "(yb_set " (show (cadr t)) " " (show (caddr t)) " " (show (cadddr t)) ")"))
				((eq? (car t) 'rec) (str "(lm_recEnv " (show (cadr t)) " " (show (caddr t)) ")"))
				(else (str "(pr " (show (car t)) " " (show (cdr t)) ")"))))
		(define (start e) `(0 ,e 0 . 0))
		(define limit 40)
		(define (run-of e) (gives (trace (start e) 1000)))
		(define (call . es) (cons 5 (foldr (λ (e l) `(7 ,e . ,l)) '(6 . 0) es)))
		(define (lam xs end b) (ilist 2 (foldr (λ (x q) `(2 ,x . ,q)) end xs) b))
		(define (int n) `(1 . ,(int->value n)))
		(define (prim n) `(1 6 . ,n))
		(def F lmr_call2 ((F A B class)) class #"lm_call (lm_arg F (lm_arg A (lm_arg B lm_end)))")
		(def F lmr_lam2 ((X Y B class)) class #"lm_lam (lm_qArg X (lm_qArg Y lm_qEnd)) B")
		(def F lmr_nat ((N class)) class #"lm_const (lp_nat N)")
		(theorem F pub lmr_rest ()
			#"lm_gives lp_table (lm_call (lm_arg (lm_lam (lm_qArg mz (lm_qArg u1 (lm_qRest u2))) (lm_var u2)) (lm_arg (lmr_nat u1) (lm_arg (lmr_nat u2) (lm_arg (lmr_nat (Tb1 u1)) lm_end))))) (lm_one (lp_nat (Tb1 u1)))"
			(run-of (call (lam '(0 1) '(1 . 2) '(0 . 2)) (int 1) (int 2) (int 3))))
		(theorem F pub lmr_values ()
			#"lm_gives lp_table (lmr_call2 (lm_const lm_cwv) (lm_lam lm_qEnd (lmr_call2 (lm_const lm_values) (lmr_nat u1) (lmr_nat u2))) (lmr_lam2 mz u1 (lmr_call2 (lm_const (lm_prim lp_add)) (lm_var mz) (lm_var u1)))) (lp_nat (Tb1 u1))"
			(run-of (call '(1 5 . 1) (lam '() '(0 . 0) (call '(1 5 . 0) (int 1) (int 2))) (lam '(0 1) '(0 . 0) (call (prim 6) '(0 . 0) '(0 . 1))))))
		(theorem F pub lmr_quotient ()
			#"lm_gives lp_table (lmr_call2 (lm_const (lm_prim lp_quotient)) (lm_const (lp_neg (Tb0 (Tb1 u1)))) (lmr_nat u2)) (lp_neg u2)"
			(run-of (call (prim 9) (int -7) (int 2))))
		(theorem F pub lmr_octet ()
			#"lm_gives lp_table (lmr_call2 (lm_const (lm_prim lp_at)) (lm_const (lp_bytes (seq_cons (Tb1 (Tb1 u1)) (seq_cons (Tb1 u4) mz)))) (lmr_nat u1)) (lp_nat (Tb1 u4))"
			(run-of (call (prim 20) '(1 4 seq 7 9) (int 1))))

		# -- The cases of the tests, each with what it needs of the library
		(define library '((list . "(define (list . l) l)") (map . "(define (map f l) (if (null? l) '() (cons (f (car l)) (map f (cdr l)))))")))
		(define (names? d x) (or (eq? d x) (and (pair? d) (or (names? (car d) x) (names? (cdr d) x)))))
		(define (core-of case)
			(lets
				((of (λ (d) (str (written d) "\n"))) (text (foldr (λ (d l) (str (of d) l)) (of (list 'define 'main (car case))) (cdr case)))
					# a definition that no step needs would only make every state larger
					(used (foldr (λ (p l) (if (names? case (car p)) (str (cdr p) l) l)) "\n" library)))
				(program (string->bytes (print-program (expand-files (list (cons "library" (string->bytes used)) (cons "case" (string->bytes text)))) #true)))))
		# the theorem NAMEi of the case Ci of CASES, by its states L, when OK? takes the last
		(define (add-runs u name cases ok? stmt proof)
			(cdr
				(fold
					(λ (n+u c)
						(lets ((n (car n+u)) (u (cdr n+u)) (e (core-of c)) (l (and (not (eq? (car e) 'no)) (trace (start e) limit))))
							(cons (+ n 1)
								(if (and l (ok? (last l 0)))
									(let ((name (string->symbol (str name n))))
										(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name '() (stmt e (last l 0))) (list (proof l))) (get u 'decls '()))))
									u))))
					(cons 0 u) cases)))
		(define others (map cddddr differences))
		# each test of a kind on each kind of value, and what the cases have only in long runs
		(define short
			(foldr
				(λ (test l) (foldr (λ (v l) (cons (list (list test v)) l)) l '('() '(1) 5 -5 'a #t #f car (lambda (x) x) #u8(1) (typed 'a 1))))
				(map (λ (e) (cons e '()))
					'((cdr '(1 . 2)) (eq? -536870913 -536870913) (eq? '(1) 1) (cons 1 2) (type-name (typed 'a 1)) (inner (typed 'a 1)) (bytevector-length #u8(7 9))
						(bytevector-u8-ref #u8(7 9) 0) (= 2 2) (= 2 -2) (< 1 2) (< 2 1) (< -3 -2) (< -2 -2) (< -1 0)))
				'(null? pair? integer? symbol? boolean? procedure? bytevector? typed?)))
		(define F (add-runs F "lmrRun" (append (map cdr expressions) (append others short)) final? (λ (e t) (str "lm_gives lp_table " (show e) " " (show (cadr (cadr t))))) gives))
		(define F (add-runs F "lmrFail" (append (map cdr failures) others) formless? (λ (e t) (str "lmrFail lp_table " (show e))) fails))))
