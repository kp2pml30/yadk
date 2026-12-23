# What an expression of a decoded program gives, a rule per form: the steps of the source machine put together. Each class is a
# set by a hypothesis, as those that programs make are whatever their variables stand for
(define-library (frontend sx link rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset tcong the)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend sx source det) F) frontend/sx/source/det:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/rules"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F frontend/sx/source/det:F)
		(define (str . l) (foldr string-append "" l))
		(define (puts xs body) (foldr (λ (x b) `(!! xPut ,(car x) ,(cadr x) ,b)) body xs))
		(define (wits xs body) (foldr (λ (x b) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,b)) body xs))
		(define (prm a b) `(sylc xPairEq ,a ,b))
		(define S 'xSetS)

		# -- A run from the state `S` to the state `T`
		(def F local slk_to ((P S T class) (dummy s t set)) wff #"E. s E. t ((s = S /\ t = T) /\ sxm_to P s t)")
		(theorem F slkToIs ((P S T class) (bound s t set)) #"slk_to P S T <-> E. s E. t ((s = S /\ t = T) /\ sxm_to P s t)" '(ibii Lid Lid))
		(theorem F slkEvStepC ((S T A B class)) #"S = A /\ T = B -> (sxm_evStep S T <-> sxm_evStep A B)" '(:steps (by congr)))
		(theorem F slkRtStepC ((P S T A B class)) #"S = A /\ T = B -> (sxm_rtStep P S T <-> sxm_rtStep P A B)" '(:steps (by congr)))
		(theorem F slkEdge ((P S T class) (s t set)) #"(s = S /\ t = T) /\ (sxm_evStep S T \/ sxm_rtStep P S T) -> iterEdge s t (sxm_step P)"
			(let ((eqs `(iand ,(tr '(Lsyl anr anl) `(Lsyl anl (Lsyl anl (Lsyl anl anl)))) ,(tr 'anr '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))))
				`(Lsyl (bi2i xEdge) (Lsyl (!! xRelI d1 d2 ,S ,S)
						,(puts '((d1 xSetS) (d2 xSetS))
							`(iand (iand (Lsyl anr anl) anr)
								(mpbird (oreqd (Lsyl slkEvStepC ,eqs) (Lsyl slkRtStepC ,eqs)) (Lsyl anr (Lsyl anl anl)))))))))
		(theorem F slkRunStep ((G wff) (P S T class) (hs #"xSet S") (ht #"xSet T") (h #"G -> sxm_evStep S T \/ sxm_rtStep P S T")) #"G -> slk_to P S T"
			`(Lsyl (bi2i (!! slkToIs s t))
				,(puts '((s hs) (t ht))
					`(iand (iand (Lsyl anr anl) anr)
						(Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0)) (Lsyl slkEdge (iand (iand (Lsyl anr anl) anr) (Lsyl h (Lsyl anl anl))))))))))
		(theorem F slkTrans ((P class) (s t u set)) #"sxm_to P s t /\ sxm_to P t u -> sxm_to P s u"
			'(Lsyl (bi1i ioCAt) (Lsyl (!! ioInd q1 q2 ioCS) (iand (iand (La1i tru) (Lsyl (bi2i ioCAt) anl)) anr))))
		(theorem F slkToC ((P class) (s t u v set)) #"s = u /\ t = v -> (sxm_to P s t <-> sxm_to P u v)"
			'(!! exeqd q1 (bitrd (Lsyl foldInit (Lsyl (bi1i mSetEq) anl)) (Lsyl foldR (Lsyl (bi1i mSetEq) anr)))))
		(theorem F slkTo ((G wff) (P S T U class) (h1 #"G -> slk_to P S T") (h2 #"G -> slk_to P T U")) #"G -> slk_to P S U"
			(open '(Lsyl (bi1i (!! slkToIs s t)) h1)
				(list '(s t)
					(open '(Lsyl (bi1i (!! slkToIs t1 u)) (Lsyl h2 anl))
						(list '(t1 u)
							`(Lsyl (bi2i (!! slkToIs s u)) ,(ex '(s u)
									`(iand (iand ,(fst (fst (at 2 1))) ,(snd (fst 'anr)))
										(Lsyl slkTrans (iand ,(snd (at 2 1))
												(mpbid (Lsyl slkToC (iand ,(to (fst (fst 'anr)) (snd (fst (at 2 1)))) ,refl)) ,(snd 'anr))))))))))))

		# -- The rules of the machine, each a run of 1 step
		(theorem F slkEvIs ((S T class) (bound x a b r g k set))
			#"sxm_evStep S T <-> E. g E. k (E. x (S = sxm_ev (sxm_var x) g k /\ E. a (pr x a e. g /\ T = sxm_rt a k)) \/ E. x E. a E. b (S = sxm_ev (sxm_let x a b) g k /\ T = sxm_ev a g (pr (sxm_kLet x b g) k)) \/ E. x E. a (S = sxm_ev (sxm_con x a) g k /\ T = sxm_ev a g (pr (sxm_kCon x) k)) \/ E. x E. a (S = sxm_ev (sxm_call x a) g k /\ T = sxm_ev a g (pr (sxm_kCall x) k)) \/ E. a E. r E. b (S = sxm_ev (sxm_match a r b) g k /\ T = sxm_ev a g (pr (sxm_kMatch r b g) k)) \/ S = sxm_ev sxm_nil g k /\ T = sxm_rt mz k \/ E. a E. b (S = sxm_ev (sxm_arg a b) g k /\ T = sxm_ev a g (pr (sxm_kArg b g) k)))"
			'(ibii Lid Lid))
		(theorem F slkRtIs ((P S T class) (bound x a b r g h j v k set))
			#"sxm_rtStep P S T <-> E. v E. k (E. x E. b E. g (S = sxm_rt v (pr (sxm_kLet x b g) k) /\ T = sxm_ev b (yb_set g x v) k) \/ E. x (S = sxm_rt v (pr (sxm_kCon x) k) /\ T = sxm_rt (pr x v) k) \/ E. x E. a E. b E. h ((S = sxm_rt v (pr (sxm_kCall x) k) /\ pr x (pr a b) e. P) /\ (sxm_binds a v mz h /\ T = sxm_ev b h k)) \/ E. r E. b E. g E. j E. h E. a (S = sxm_rt v (pr (sxm_kMatch r b g) k) /\ ((sxm_first r v g j h /\ sxm_nth j b a) /\ T = sxm_ev a h k)) \/ E. b E. g (S = sxm_rt v (pr (sxm_kArg b g) k) /\ T = sxm_ev b g (pr (sxm_kRest v) k)) \/ E. x (S = sxm_rt v (pr (sxm_kRest x) k) /\ T = sxm_rt (pr x v) k))"
			'(ibii Lid Lid))
		# the rule I of its 7 or 6 at the names NS, from the state S to T, tuples of names, each the class of its name by a
		# hypothesis: BODY proves the rule from PLACE of a name, the equation of it, the number of facts above, and both states
		(define (hyp x) (string->symbol (string-append "h" (symbol->string x))))
		(define (closed t) (cond ((pair? t) (if (eq? (car t) 'the) t (cons (closed (car t)) (closed (cdr t))))) ((symbol? t) (the t (hyp t))) (else t)))
		(define (step ev? i ns s t body)
			(lets ((all (append (if ev? '(g k) '(v k)) ns)) (n (length all))
					(place (λ (x) (let loop ((l all) (i 1)) (cond ((null? l) #f) ((eq? (car l) x) (at n i)) (else (loop (cdr l) (+ i 1)))))))
					(is (λ (t) (sym (tcong (closed t) (λ (x) (if (eq? x 'e) `(Lsyl smSetC (iand (iand ,(place 'g) ,(place 'x)) ,(place 'v))) (place x)))))))
					(p (wits (map (λ (x) (list x (hyp x))) all)
							((if ev? (λ (p) `(orld (Lsyl (bi2i (!! slkEvIs x a b r g k)) ,p))) (λ (p) `(orrd (Lsyl (bi2i (!! slkRtIs x a b r g h j v k)) ,p))))
								(ex (if ev? '(g k) '(v k)) (nth-or i (if ev? 7 6) (ex ns (body place n (is s) (is t)))))))))
				`(slkRunStep ,(tset (closed s)) ,(tset (closed t)) ,p)))
		(define (both place n s-is t-is) `(iand ,s-is ,t-is))
		(theorem F slkVar ((G wff) (P X A M K class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet M") (hk #"xSet K") (h #"G -> pr X A e. M"))
			#"G -> slk_to P (sxm_ev (sxm_var X) M K) (sxm_rt A K)"
			(step #true 0 '(x) '(0 (0 . x) g . k) '(1 a . k)
				(λ (place n s-is t-is)
					`(iand ,s-is
						(!! xPut a ha (iand (sylc xElR ,(sym (down (place 'g))) (sylc xElL ,(prm (sym (down (place 'x))) (sym 'anr)) (Lsyl h ,(up (+ n 1)))))
							,(sym (prm refl (prm 'anr (down (place 'k)))))))))))
		(theorem F slkLet ((G wff) (P X A B M K class) (hx #"xSet X") (ha #"xSet A") (hb #"xSet B") (hg #"xSet M") (hk #"xSet K"))
			#"G -> slk_to P (sxm_ev (sxm_let X A B) M K) (sxm_ev A M (pr (sxm_kLet X B M) K))"
			(step #true 1 '(x a b) '(0 (1 x a . b) g . k) '(0 a g (0 x b . g) . k) both))
		(theorem F slkCon ((G wff) (P X A M K class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet M") (hk #"xSet K"))
			#"G -> slk_to P (sxm_ev (sxm_con X A) M K) (sxm_ev A M (pr (sxm_kCon X) K))"
			(step #true 2 '(x a) '(0 (2 x . a) g . k) '(0 a g (1 . x) . k) both))
		(theorem F slkCall ((G wff) (P X A M K class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet M") (hk #"xSet K"))
			#"G -> slk_to P (sxm_ev (sxm_call X A) M K) (sxm_ev A M (pr (sxm_kCall X) K))"
			(step #true 3 '(x a) '(0 (3 x . a) g . k) '(0 a g (2 . x) . k) both))
		(theorem F slkMatch ((G wff) (P A R B M K class) (ha #"xSet A") (hr #"xSet R") (hb #"xSet B") (hg #"xSet M") (hk #"xSet K"))
			#"G -> slk_to P (sxm_ev (sxm_match A R B) M K) (sxm_ev A M (pr (sxm_kMatch R B M) K))"
			(step #true 4 '(a r b) '(0 (4 a r . b) g . k) '(0 a g (3 r b . g) . k) both))
		(theorem F slkNil ((G wff) (P M K class) (hg #"xSet M") (hk #"xSet K")) #"G -> slk_to P (sxm_ev sxm_nil M K) (sxm_rt mz K)"
			(step #true 5 '() '(0 (5 . 0) g . k) '(1 0 . k) both))
		(theorem F slkArg ((G wff) (P A B M K class) (ha #"xSet A") (hb #"xSet B") (hg #"xSet M") (hk #"xSet K"))
			#"G -> slk_to P (sxm_ev (sxm_arg A B) M K) (sxm_ev A M (pr (sxm_kArg B M) K))"
			(step #true 6 '(a b) '(0 (6 a . b) g . k) '(0 a g (4 b . g) . k) both))
		(theorem F slkGiveLet ((G wff) (P X B M V K class) (hx #"xSet X") (hb #"xSet B") (hg #"xSet M") (hv #"xSet V") (hk #"xSet K"))
			#"G -> slk_to P (sxm_rt V (pr (sxm_kLet X B M) K)) (sxm_ev B (yb_set M X V) K)"
			(step #false 0 '(x b g) '(1 v (0 x b . g) . k) `(0 b ,(the 'e '(smSetSet hg (xSetP hx hv))) . k) both))
		(theorem F slkGiveCon ((G wff) (P X V K class) (hx #"xSet X") (hv #"xSet V") (hk #"xSet K"))
			#"G -> slk_to P (sxm_rt V (pr (sxm_kCon X) K)) (sxm_rt (pr X V) K)"
			(step #false 1 '(x) '(1 v (1 . x) . k) '(1 (x . v) . k) both))
		(theorem F slkGiveCall ((G wff) (P X A B V H K class) (hx #"xSet X") (ha #"xSet A") (hb #"xSet B") (hv #"xSet V") (hh #"xSet H") (hk #"xSet K")
				(h #"G -> pr X (pr A B) e. P /\ sxm_binds A V mz H"))
			#"G -> slk_to P (sxm_rt V (pr (sxm_kCall X) K)) (sxm_ev B H K)"
			(step #false 2 '(x a b h) '(1 v (2 . x) . k) '(0 b h . k)
				(λ (place n s-is t-is)
					`(iand (iand ,s-is (sylc xElL ,(prm (sym (place 'x)) (prm (sym (place 'a)) (sym (place 'b)))) (Lsyl anl (Lsyl h ,(up n)))))
						(iand (mpbird (Lsyl smBindC (iand (iand ,(place 'a) ,(place 'v)) (iand ,refl ,(place 'h)))) (Lsyl anr (Lsyl h ,(up n)))) ,t-is)))))
		(theorem F slkFirstC ((R S V W M N J I H K class))
			#"((R = S /\ V = W) /\ M = N) /\ (J = I /\ H = K) -> (sxm_first R V M J H <-> sxm_first S W N I K)" '(:steps (by congr)))
		(theorem F slkGiveMatch
			((G wff) (P R B M V J H A K class) (hr #"xSet R") (hb #"xSet B") (hg #"xSet M") (hv #"xSet V") (hj #"xSet J") (hh #"xSet H")
				(ha #"xSet A") (hk #"xSet K") (h #"G -> sxm_first R V M J H /\ sxm_nth J B A"))
			#"G -> slk_to P (sxm_rt V (pr (sxm_kMatch R B M) K)) (sxm_ev A H K)"
			(step #false 3 '(r b g j h a) '(1 v (3 r b . g) . k) '(0 a h . k)
				(λ (place n s-is t-is)
					`(iand ,s-is
						(iand
							(iand (mpbird (Lsyl slkFirstC (iand (iand (iand ,(place 'r) ,(place 'v)) ,(place 'g)) (iand ,(place 'j) ,(place 'h)))) (Lsyl anl (Lsyl h ,(up n))))
								(mpbird (Lsyl smNthC (iand (iand ,(place 'j) ,(place 'b)) ,(place 'a))) (Lsyl anr (Lsyl h ,(up n)))))
							,t-is)))))
		(theorem F slkGiveArg ((G wff) (P B M V K class) (hb #"xSet B") (hg #"xSet M") (hv #"xSet V") (hk #"xSet K"))
			#"G -> slk_to P (sxm_rt V (pr (sxm_kArg B M) K)) (sxm_ev B M (pr (sxm_kRest V) K))"
			(step #false 4 '(b g) '(1 v (4 b . g) . k) '(0 b g (5 . v) . k) both))
		(theorem F slkGiveRest ((G wff) (P X V K class) (hx #"xSet X") (hv #"xSet V") (hk #"xSet K"))
			#"G -> slk_to P (sxm_rt V (pr (sxm_kRest X) K)) (sxm_rt (pr X V) K)"
			(step #false 5 '(x) '(1 v (5 . x) . k) '(1 (x . v) . k) both))

		# -- What an expression gives in an environment, and a function for an argument, whatever waits
		(def F local slk_ev ((P E M V class) (dummy k set)) wff #"A. k slk_to P (sxm_ev E M k) (sxm_rt V k)")
		(def F local slk_fn ((P N V W class) (dummy k set)) wff #"A. k slk_to P (sxm_rt V (pr (sxm_kCall N) k)) (sxm_rt W k)")
		(theorem F slkEvAll ((P E M V class) (bound k set)) #"slk_ev P E M V <-> A. k slk_to P (sxm_ev E M k) (sxm_rt V k)" '(ibii Lid Lid))
		(theorem F slkFnAll ((P N V W class) (bound k set)) #"slk_fn P N V W <-> A. k slk_to P (sxm_rt V (pr (sxm_kCall N) k)) (sxm_rt W k)" '(ibii Lid Lid))
		(theorem F slkEvC ((P E M V K J class)) #"K = J -> (slk_to P (sxm_ev E M K) (sxm_rt V K) <-> slk_to P (sxm_ev E M J) (sxm_rt V J))" '(:steps (by congr)))
		(theorem F slkEvAt ((G wff) (P E M V K class) (hk #"xSet K") (h #"G -> slk_ev P E M V")) #"G -> slk_to P (sxm_ev E M K) (sxm_rt V K)"
			'(!! opsUse k (La1i hk) (mpbid (Lsyl slkEvC anr) (Lsyl (!! eal k) (Lsyl (bi1i (!! slkEvAll k)) (Lsyl h anl))))))
		(define (runs all . ps) `(Lsyl (bi2i (!! ,all k)) (!! iald k ,(let loop ((ps ps)) (if (null? (cdr ps)) (car ps) `(slkTo ,(car ps) ,(loop (cdr ps))))))))
		(define k S)
		(theorem F slk_evVar ((G wff) (P X A M class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet M") (h #"G -> pr X A e. M")) #"G -> slk_ev P (sxm_var X) M A"
			(runs 'slkEvAll `(slkVar hx ha hg ,k h)))
		(theorem F slk_evNil ((G wff) (P M class) (hg #"xSet M")) #"G -> slk_ev P sxm_nil M mz" (runs 'slkEvAll `(slkNil hg ,k)))
		(theorem F slk_evCon ((G wff) (P X A M V class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet M") (hv #"xSet V") (h #"G -> slk_ev P A M V"))
			#"G -> slk_ev P (sxm_con X A) M (pr X V)"
			(runs 'slkEvAll `(slkCon hx ha hg ,k) `(slkEvAt ,(tset (closed `((1 . x) . ,(the 'k S)))) h) `(slkGiveCon hx hv ,k)))
		(theorem F slk_evArg ((G wff) (P A B M V W class) (ha #"xSet A") (hb #"xSet B") (hg #"xSet M") (hv #"xSet V") (hw #"xSet W")
				(h1 #"G -> slk_ev P A M V") (h2 #"G -> slk_ev P B M W"))
			#"G -> slk_ev P (sxm_arg A B) M (pr V W)"
			(runs 'slkEvAll `(slkArg ha hb hg ,k) `(slkEvAt ,(tset (closed `((4 b . g) . ,(the 'k S)))) h1) `(slkGiveArg hb hg hv ,k)
				`(slkEvAt ,(tset (closed `((5 . v) . ,(the 'k S)))) h2) `(slkGiveRest hv hw ,k)))
		(theorem F slk_evLet ((G wff) (P X A B M V W class) (hx #"xSet X") (ha #"xSet A") (hb #"xSet B") (hg #"xSet M") (hv #"xSet V")
				(h1 #"G -> slk_ev P A M V") (h2 #"G -> slk_ev P B (yb_set M X V) W"))
			#"G -> slk_ev P (sxm_let X A B) M W"
			(runs 'slkEvAll `(slkLet hx ha hb hg ,k) `(slkEvAt ,(tset (closed `((0 x b . g) . ,(the 'k S)))) h1) `(slkGiveLet hx hb hg hv ,k) `(slkEvAt ,k h2)))
		(theorem F slk_evCall ((G wff) (P X A M V W class) (hx #"xSet X") (ha #"xSet A") (hg #"xSet M")
				(h1 #"G -> slk_ev P A M V") (h2 #"G -> slk_fn P X V W"))
			#"G -> slk_ev P (sxm_call X A) M W"
			(runs 'slkEvAll `(slkCall hx ha hg ,k) `(slkEvAt ,(tset (closed `((2 . x) . ,(the 'k S)))) h1) '(Lsyl (!! eal k) (Lsyl (bi1i (!! slkFnAll k)) h2))))
		(theorem F slk_evMatch
			((G wff) (P A R B M V J H E W class) (ha #"xSet A") (hr #"xSet R") (hb #"xSet B") (hg #"xSet M") (hv #"xSet V") (hj #"xSet J") (hh #"xSet H")
				(he #"xSet E") (h1 #"G -> slk_ev P A M V") (h2 #"G -> sxm_first R V M J H /\ sxm_nth J B E") (h3 #"G -> slk_ev P E H W"))
			#"G -> slk_ev P (sxm_match A R B) M W"
			(runs 'slkEvAll `(slkMatch ha hr hb hg ,k) `(slkEvAt ,(tset (closed `((3 r b . g) . ,(the 'k S)))) h1) `(slkGiveMatch hr hb hg hv hj hh he ,k h2)
				`(slkEvAt ,k h3)))
		(theorem F slk_fnI ((G wff) (P X A B V H W class) (hx #"xSet X") (ha #"xSet A") (hb #"xSet B") (hv #"xSet V") (hh #"xSet H")
				(h1 #"G -> pr X (pr A B) e. P /\ sxm_binds A V mz H") (h2 #"G -> slk_ev P B H W"))
			#"G -> slk_fn P X V W"
			(runs 'slkFnAll `(slkGiveCall hx ha hb hv hh ,k h1) `(slkEvAt ,k h2)))))
