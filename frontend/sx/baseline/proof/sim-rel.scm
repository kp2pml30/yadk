# The relations of sim.mm0 and of the stack backwards and forwards, a theorem per form of the compiler's side
(define-library (frontend sx baseline proof sim-rel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx source tac) the meet at-of all*)
		(only (frontend sx source good) rule-at rule-mono)
		(only (frontend sx text rules) intro)
		(only (frontend sx text terms) open sym num-set)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts)
		(prefix (only (frontend sx baseline proof tac) renamed with-sets) tac-)
		(except (frontend sx baseline proof tac) renamed with-sets)
		(prefix (only (frontend sx source det) F) frontend/sx/source/det:)
		(prefix (only (frontend sx source match) F) frontend/sx/source/match:)
		(prefix (only (frontend sx baseline proof placed) F) frontend/sx/baseline/proof/placed:))
	(export F renamed with-sets term leaf-cong leaf-set closed any anys rule-in spec for-classes by-number val-set field-parts)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-rel"))
		(import-unit F frontend/sx/baseline/proof/placed:F)
		(import-unit F frontend/sx/source/det:F)
		(import-unit F frontend/sx/source/match:F)
		# those of tac.scm, by the lemma that natv has under its own name
		(define (by-natvEq p) (cond ((pair? p) (cons (by-natvEq (car p)) (by-natvEq (cdr p)))) ((eq? p 'congr_natv) 'natvEq) (else p)))
		(define (renamed given k) (by-natvEq (tac-renamed given k)))
		(define (with-sets specs body) (by-natvEq (tac-with-sets specs body)))
		(define any '(La1i xSetS))
		(define (anys names) (map (λ (x) (list x any)) names))
		(define (closed thm . ps) (fold (λ (t p) `(ax_mp ,p ,t)) thm ps))

		# -- A rule is a list of cases `(NAMES PREMISE? TUPLE)`. A leaf of a tuple that is a term of names is `(the NAME SET CONG)`,
		# CONG of the proofs that its names are equal
		# With OF-SET, of the proofs that the names are sets, they may be classes in `rule-in`
		(define (term name set cong . of-set) (cons 'the (cons name (cons set (cons cong of-set)))))
		(define (leaf-cong t is)
			(cond
				((number? t) refl)
				((symbol? t) (is t))
				((eq? (car t) 'the) ((cadddr t) is))
				(else `(sylc xPairEq ,(leaf-cong (car t) is) ,(leaf-cong (cdr t) is)))))
		(define (leaf-set t of)
			(cond
				((number? t) `(La1i ,(num-set t)))
				((symbol? t) (of t))
				((eq? (car t) 'the) (if (null? (cddddr t)) `(La1i ,(caddr t)) ((lref t 4) of)))
				(else `(sylc sxd_prSet ,(leaf-set (car t) of) ,(leaf-set (cdr t) of)))))
		# G -> sx_ind R T for case I of the rule, from the PREMS, G -> sx_ind R .., the SETS of its names, and `(MORE is mem g)` for
		# the conditions: IS that a name is what it stands for, `(mem 1 T)` that the 1st premise is in the set by its tuple T
		(define (rule-in at cases i prems sets more)
			(let ((tuple (caddr (lref cases i))))
				(intro i (length cases) at prems (leaf-set tuple (λ (x) (cadr (assq x sets)))) sets
					(λ (is mem y g)
						(let ((c (more is (λ (k t) (mem k (sym (leaf-cong t is)))) g)) (e (y (leaf-cong tuple is))))
							(if c `(iand ,c ,e) e))))))
		# Q from sx_ind R T: a HANDLER for each case, of the equations of the names of T, and of the premises' part
		(define (back mono at cases t . handlers)
			`(!! srdInv y j z ,mono
				,(apply open (cons `(Lsyl (bi1i ,at) (Lsyl anr anl))
					(zip (λ (c h) (list (car c) (h (at-of (meet t (caddr c) (tr2 '(Lsyl anr anl) (if (cadr c) (snd 'anr) 'anr)))) (fst 'anr)))) cases handlers)))))
		(define (derived p) `(Lsyl (!! smAllIn z) (iand (Lsyl anl (Lsyl anl anl)) ,p)))
		(define F (congr-lemmas F '((sks_env 3 #t) (skd_drop 3 #t) (skd_push 4 #t) (skd_val 1 #f))))

		# -- The variables

		(define has (term 'c (closed 'sx_vHas_set 'xSetS 'xSetS) (λ (is) `(sylc sx_vHas_eq ,(is 'x1) ,(is 'v1)))))
		(define anon (term 'c (closed 'sx_vAnon_set 'xSetS) (λ (is) `(Lsyl sx_vAnon_eq ,(is 'v1)))))
		(define none (term 'c 'sx_vNone_set (λ (is) refl)))
		(define (bound-eq g x u) `(Lsyl smSetC (iand (iand ,g (Lsyl natvEq ,x)) ,u)))
		(define bound (term 'e '(smSetSet xSetS (xSetP sxd_natvSet xSetS)) (λ (is) (bound-eq (is 'g1) (is 'x1) (is 'u1)))))
		(define envs `(((z1) #false (,none 0 . z1)) ((x1 v1 u1 g1 z1) m (,has ,bound (1 . u1) . z1)) ((v1 e1 g1 z1) m (,anon g1 e1 . z1))))
		(theorem F sksEnvAt ((bound x1 v1 u1 g1 z1 e1 set) (i y set))
			#"iterEdge i y sks_envRule <-> E. z1 y = pr sx_vNone (pr mz z1) \/ E. x1 E. v1 E. u1 E. g1 E. z1 (pr v1 (pr g1 z1) e. i /\ y = pr (sx_vHas x1 v1) (pr (yb_set g1 (natv x1) u1) (pr (skd_val u1) z1))) \/ E. v1 E. e1 E. g1 E. z1 (pr v1 (pr g1 z1) e. i /\ y = pr (sx_vAnon v1) (pr g1 (pr e1 z1)))"
			(rule-at envs))
		(define env-at '(!! sksEnvAt x1 v1 u1 g1 z1 e1))
		(theorem F sksEnvMono () #"sx_mono sks_envRule" (rule-mono env-at envs))
		(theorem F sksEnvNoneI ((s set)) #"sks_env sx_vNone mz s"
			`(ax_mp tru ,(rule-in env-at envs 0 '() (anys '(z1)) (λ (is mem g) #false))))
		(theorem F sksEnvHasI ((n v u g s set)) #"sks_env v g s -> sks_env (sx_vHas n v) (yb_set g (natv n) u) (pr (skd_val u) s)"
			(rule-in env-at envs 1 '(Lid) (anys '(x1 v1 u1 g1 z1)) (λ (is mem g) (mem 1 '(v1 g1 . z1)))))
		(theorem F sksEnvAnonI ((E class) (v g s set) (he #"xSet E")) #"sks_env v g s -> sks_env (sx_vAnon v) g (pr E s)"
			(rule-in env-at envs 2 '(Lid) `((v1 ,any) (e1 (La1i he)) ,@(anys '(g1 z1))) (λ (is mem g) (mem 1 '(v1 g1 . z1)))))
		(define (no a b) (λ (f p) (clash-nodes a b (f 'v))))
		(theorem F sksEnvNone ((g s set)) #"sks_env sx_vNone g s -> g = mz"
			(back 'sksEnvMono env-at envs `(,(the 'v 'sx_vNone_set) g . s) (λ (f p) (f 'g)) (no 'vNone 'vHas) (no 'vNone 'vAnon)))
		(theorem F sksEnvAnon ((v g s set) (bound e r set)) #"sks_env (sx_vAnon v) g s -> E. e E. r (sks_env v g r /\ s = pr e r)"
			(back 'sksEnvMono env-at envs `(,(the 'v (closed 'sx_vAnon_set 'xSetS)) g . s) (no 'vAnon 'vNone) (no 'vAnon 'vHas)
				(λ (f p)
					`(!! xPut e (! xSetS e1) @ !! xPut r (! xSetS z1)
						,(renamed `((e . ,(at 2 1)) (r . ,(at 2 2)) (v . (Lsyl (Lsyl sx_vAnon_inj1 ,(f 'v)) ,(up 2))) (g . (Lsyl ,(f 'g) ,(up 2))))
							(λ (lf rl eq) `(iand ,(rl '(sks_env v g r) `(Lsyl ,(derived p) ,(up 2))) (mEqTrd (Lsyl ,(f 's) ,(up 2)) ,(eq '(pr e r))))))))))
		(theorem F sksEnvHas ((n v g s set) (bound u h r set))
			#"sks_env (sx_vHas n v) g s -> E. u E. h E. r (sks_env v h r /\ (g = yb_set h (natv n) u /\ s = pr (skd_val u) r))"
			(back 'sksEnvMono env-at envs `(,(the 'v (closed 'sx_vHas_set 'xSetS 'xSetS)) g . s) (no 'vHas 'vNone)
				(λ (f p)
					(let ((n-is `(Lsyl (Lsyl sx_vHas_inj1 ,(f 'v)) ,(up 3))))
						`(!! xPut u (! xSetS u1) @ !! xPut h (! xSetS g1) @ !! xPut r (! xSetS z1)
							,(renamed `((u . ,(at 3 1)) (h . ,(at 3 2)) (r . ,(at 3 3)) (v . (Lsyl (Lsyl sx_vHas_inj2 ,(f 'v)) ,(up 3))))
								(λ (lf rl eq)
									`(iand ,(rl '(sks_env v h r) `(Lsyl ,(derived p) ,(up 3)))
										(iand ,(to `(Lsyl ,(f 'g) ,(up 3)) (bound-eq (at 3 2) n-is (at 3 1)))
											(mEqTrd (Lsyl ,(f 's) ,(up 3)) ,(eq '(pr (skd_val u) r))))))))))
				(no 'vHas 'vAnon)))

		# -- The stack without its first slots

		(theorem F sksMsSet ((K class)) #"xSet K -> xSet (ms K)"
			(named (with-sets '((q1 Lid)) (λ (d lf rl eq) (lf '(xSet (ms q1)) '(La1i smMsSet))))))
		(define next (λ (n) (term 'm 'smMsSet (λ (is) `(Lsyl Tsuceq ,(is n))) (λ (of) `(Lsyl sksMsSet ,(of n))))))
		(define drops `(((z1) #false (0 z1 . z1)) ((n1 e1 z1 r1) m (,(next 'n1) (e1 . z1) . r1))))
		(theorem F sksDropAt ((bound n1 e1 z1 r1 set) (i y set))
			#"iterEdge i y skd_dropRule <-> E. z1 y = pr mz (pr z1 z1) \/ E. n1 E. e1 E. z1 E. r1 (pr n1 (pr z1 r1) e. i /\ y = pr (ms n1) (pr (pr e1 z1) r1))"
			(rule-at drops))
		(define drop-at '(!! sksDropAt n1 e1 z1 r1))
		(theorem F sksDropMono () #"sx_mono skd_dropRule" (rule-mono drop-at drops))
		(theorem F sksDrop0I ((S class) (hs #"xSet S")) #"skd_drop mz S S"
			`(ax_mp tru ,(rule-in drop-at drops 0 '() '((z1 (La1i hs))) (λ (is mem g) #false))))
		(theorem F sksDropSI ((K E S R class) (hk #"xSet K") (he #"xSet E") (hs #"xSet S") (hr #"xSet R")) #"skd_drop K S R -> skd_drop (ms K) (pr E S) R"
			(rule-in drop-at drops 1 '(Lid) '((n1 (La1i hk)) (e1 (La1i he)) (z1 (La1i hs)) (r1 (La1i hr))) (λ (is mem g) (mem 1 '(n1 z1 . r1)))))
		(define zero-set '(xSetN pZeroNat))
		(define (zero-next e) `(sylc absurd (La1i smMsNe) ,e))
		(theorem F sksDrop01 ((s r set)) #"skd_drop mz s r -> s = r"
			(back 'sksDropMono drop-at drops `(,(the 'k zero-set) s . r) (λ (f p) (to (f 's) (f 'r))) (λ (f p) (zero-next (f 'k)))))
		(theorem F sksDrop0 ((S R class) (hs #"xSet S") (hr #"xSet R")) #"skd_drop mz S R -> S = R"
			(named (with-sets '((q1 (La1i hs)) (q2 (La1i hr))) (λ (d lf rl eq) (lf '(= q1 q2) `(Lsyl sksDrop01 ,(rl '(skd_drop mz q1 q2) (up d))))))))
		(theorem F sksDropS1 ((k s r set) (bound e t set)) #"skd_drop (ms k) s r -> E. e E. t (s = pr e t /\ skd_drop k t r)"
			(back 'sksDropMono drop-at drops `(,(the 'k 'smMsSet) s . r) (λ (f p) (zero-next (sym (f 'k))))
				(λ (f p)
					`(!! xPut e (! xSetS e1) @ !! xPut t (! xSetS z1)
						,(renamed `((e . ,(at 2 1)) (t . ,(at 2 2)) (k . (Lsyl (Lsyl srdMsInj ,(f 'k)) ,(up 2))) (r . (Lsyl ,(f 'r) ,(up 2))))
							(λ (lf rl eq) `(iand (mEqTrd (Lsyl ,(f 's) ,(up 2)) ,(eq '(pr e t))) ,(rl '(skd_drop k t r) `(Lsyl ,(derived p) ,(up 2))))))))))
		# FACT -> E. NAMES GOAL for the classes of SPECS, from that theorem THM of sets
		(define (for-classes specs names fact thm goal)
			(named (with-sets specs (λ (d lf rl eq)
				(map-ex names `(Lsyl ,thm ,(rl fact (up d))) (renamed (sets-given specs 1) (λ (lf rl eq) (lf goal 'anr))))))))
		(define F (congr-lemmas F '((sks_done 5 #t) (skd_ret 1 #f) (skd_len 2 #t) (sks_kont 6 #t) (sks_fields 5 #t))))
		(theorem F sksDropS ((K S R class) (bound e t set) (hk #"xSet K") (hs #"xSet S") (hr #"xSet R")) #"skd_drop (ms K) S R -> E. e E. t (S = pr e t /\ skd_drop K t R)"
			(for-classes '((q1 (La1i hk)) (q2 (La1i hs)) (q3 (La1i hr))) '(e t) '(skd_drop (ms q1) q2 q3) '(!! sksDropS1 e t) '(and (= q2 (pr e t)) (skd_drop q1 t q3))))
		# induction over a number: P of any, from that of 0 and that of the next
		(define (by-number cong zero suc) `(ax_mp tru (!! interpIndD n1 n2 ,cong ,cong ,cong ,cong (La1i ,zero) (Lsyl ,suc anr))))
		(define snoc "((skd_drop (ms K) s r -> E. e skd_drop K s (pr e r)) /\\ A. e (skd_drop K s (pr e r) -> skd_drop (ms K) s r))")
		(def F local sksSnoc ((K class) (dummy s r e set)) wff (string-append "A. s A. r " snoc))
		(theorem F sksSnocC ((J K class)) #"J = K -> (sksSnoc J <-> sksSnoc K)" (proof (by congr)))
		(define (snoc-of s r)
			(string-append "((skd_drop (ms K) " s " " r " -> E. e skd_drop K " s " (pr e " r ")) /\\ A. e (skd_drop K " s " (pr e " r ") -> skd_drop (ms K) " s " " r "))"))
		(theorem F sksSnocAtC ((K S R T Q class) (bound e set)) (string-append "S = T /\\ R = Q -> (" (snoc-of "S" "R") " <-> " (snoc-of "T" "Q") ")") (proof (by congr)))
		(theorem F sksSnocE ((K S R class) (bound e s2 r2 set) (hs #"xSet S") (hr #"xSet R")) (string-append "sksSnoc K -> " (snoc-of "S" "R"))
			`(sylc (!! skqSpec r2 (Lsyl sksSnocAtC (iand ,refl Lid))) (La1i hr)
				(sylc (!! skqSpec s2 (!! aleqd r2 (Lsyl sksSnocAtC (iand Lid ,refl)))) (La1i hs) Lid)))
		(define V 'xSetS)
		(define VV '(xSetP xSetS xSetS))
		(theorem F sksSnocZ ((bound s r e a t set)) "sksSnoc mz"
			`(!! ax_gen s @ !! ax_gen r @ iani
				,(open `(!! sksDropS a t ,zero-set ,V ,V) (list '(a t) `(!! xPut e (! xSetS a)
					(mpbird (Lsyl congr_skd_drop (iand ,refl (iand (mEqTrd (Lsyl (Lsyl anl anr) anl) (sylc xPairEq (opsSym anr) (Lsyl (Lsyl (sksDrop0 ,V ,V) (Lsyl anr anr)) anl))) ,refl)))
						(La1i (sksDrop0I ,VV))))))
				(!! ax_gen e (mpbird (Lsyl congr_skd_drop (iand ,refl (iand (sksDrop0 ,V ,VV) ,refl))) (La1i (ax_mp (sksDrop0I ,V) (sksDropSI ,zero-set ,V ,V ,V)))))))
		(define (drop-is s) `(mpbird (Lsyl congr_skd_drop (iand ,refl (iand ,s ,refl)))))
		(theorem F sksSnocS ((bound s r e a t e2 s2 r2 set) (m set)) "sksSnoc m -> sksSnoc (ms m)"
			(let ((ih `(Lsyl (!! sksSnocE e s2 r2 ,V ,V) ,(up 2))))
				`(!! iald s @ !! iald r @ iand
					(exp ,(open `(Lsyl (!! sksDropS a t smMsSet ,V ,V) anr) (list '(a t)
						(map-ex '(e) `(Lmpd ,(snd 'anr) (Lsyl anl ,ih))
							`(,@(drop-is (fst '(Lsyl anr anl))) (Lsyl (sksDropSI ,V ,V ,V ,VV) anr))))))
					(!! iald e @ exp ,(open `(Lsyl (!! sksDropS a t ,V ,V ,VV) anr) (list '(a t)
						`(,@(drop-is (fst 'anr)) (Lsyl (sksDropSI smMsSet ,V ,V ,V) (Lmpd ,(snd 'anr) (Lsyl (!! eal e) (Lsyl anr ,ih)))))))))))
		(theorem F sksSnocAll1 ((K class) (bound s r e a t e2 s2 r2 set)) #"pNat K -> sksSnoc K"
			(by-number 'sksSnocC '(!! sksSnocZ s r e a t) '(La1i (!! sksSnocS s r e a t e2 s2 r2))))
		(theorem F sksSnocAll ((K class)) #"pNat K -> sksSnoc K" (named 'sksSnocAll1))
		(theorem F sksDropLast ((K S R class) (bound e s2 r2 e2 set) (hs #"xSet S") (hr #"xSet R")) #"pNat K /\ skd_drop (ms K) S R -> E. e skd_drop K S (pr e R)"
			`(Lmpd anr (Lsyl anl (Lsyl (!! sksSnocE e s2 r2 hs hr) (Lsyl sksSnocAll anl)))))
		(theorem F sksDropMore1 ((K E S R class) (bound e s2 r2 set) (he #"xSet E") (hs #"xSet S") (hr #"xSet R")) #"pNat K /\ skd_drop K S (pr E R) -> skd_drop (ms K) S R"
			`(Lmpd anr (sylc (!! skqSpec e (imeq1d (Lsyl congr_skd_drop (iand ,refl (iand ,refl (sylc xPairEq Lid ,refl)))))) (La1i he)
				(Lsyl anr (Lsyl (!! sksSnocE e s2 r2 hs hr) (Lsyl sksSnocAll anl))))))
		(theorem F sksDropMore ((K E S R class) (he #"xSet E") (hs #"xSet S") (hr #"xSet R")) #"pNat K /\ skd_drop K S (pr E R) -> skd_drop (ms K) S R"
			(named '(sksDropMore1 he hs hr)))

		# -- Pushes, and the length of a list

		(define pushes `(((z1) #false (0 0 z1 . z1)) ((k1 l1 v1 w1 z1) m (,(next 'k1) (v1 . l1) z1 . w1))))
		(theorem F sksPushAt ((bound k1 l1 v1 w1 z1 set) (i y set))
			#"iterEdge i y skd_pushRule <-> E. z1 y = pr mz (pr mz (pr z1 z1)) \/ E. k1 E. l1 E. v1 E. w1 E. z1 (pr k1 (pr l1 (pr (pr (skd_val v1) z1) w1)) e. i /\ y = pr (ms k1) (pr (pr v1 l1) (pr z1 w1)))"
			(rule-at pushes))
		(define push-at '(!! sksPushAt k1 l1 v1 w1 z1))
		(theorem F sksPushMono () #"sx_mono skd_pushRule" (rule-mono push-at pushes))
		(theorem F sksPush0I ((S class) (hs #"xSet S")) #"skd_push mz mz S S"
			`(ax_mp tru ,(rule-in push-at pushes 0 '() '((z1 (La1i hs))) (λ (is mem g) #false))))
		(theorem F sksPushSI ((K V L S R class) (hk #"xSet K") (hv #"xSet V") (hl #"xSet L") (hs #"xSet S") (hr #"xSet R"))
			#"skd_push K L (pr (skd_val V) S) R -> skd_push (ms K) (pr V L) S R"
			(rule-in push-at pushes 1 '(Lid) '((k1 (La1i hk)) (l1 (La1i hl)) (v1 (La1i hv)) (w1 (La1i hr)) (z1 (La1i hs)))
				(λ (is mem g) (mem 1 '(k1 l1 ((1 . v1) . z1) . w1)))))
		(theorem F sksPush0 ((l s r set)) #"skd_push mz l s r -> l = mz /\ s = r"
			(back 'sksPushMono push-at pushes `(,(the 'k zero-set) l s . r) (λ (f p) `(iand ,(f 'l) ,(to (f 's) (f 'r)))) (λ (f p) (zero-next (f 'k)))))
		(theorem F sksPushS1 ((k l s r set) (bound v m set)) #"skd_push (ms k) l s r -> E. v E. m (l = pr v m /\ skd_push k m (pr (skd_val v) s) r)"
			(back 'sksPushMono push-at pushes `(,(the 'k 'smMsSet) l s . r) (λ (f p) (zero-next (sym (f 'k))))
				(λ (f p)
					`(!! xPut v (! xSetS v1) @ !! xPut m (! xSetS l1)
						,(renamed `((v . ,(at 2 1)) (m . ,(at 2 2)) (k . (Lsyl (Lsyl srdMsInj ,(f 'k)) ,(up 2))) (s . (Lsyl ,(f 's) ,(up 2))) (r . (Lsyl ,(f 'r) ,(up 2))))
							(λ (lf rl eq) `(iand (mEqTrd (Lsyl ,(f 'l) ,(up 2)) ,(eq '(pr v m))) ,(rl '(skd_push k m (pr (skd_val v) s) r) `(Lsyl ,(derived p) ,(up 2))))))))))
		(theorem F sksPushS ((K L S R class) (bound v m set) (hk #"xSet K") (hl #"xSet L") (hs #"xSet S") (hr #"xSet R"))
			#"skd_push (ms K) L S R -> E. v E. m (L = pr v m /\ skd_push K m (pr (skd_val v) S) R)"
			(for-classes '((q1 (La1i hk)) (q2 (La1i hl)) (q3 (La1i hs)) (q4 (La1i hr))) '(v m) '(skd_push (ms q1) q2 q3 q4) '(!! sksPushS1 v m)
				'(and (= q2 (pr v m)) (skd_push q1 m (pr (skd_val v) q3) q4))))
		# P of the classes in place of NAMES from A. NAMES P, CONG that it is of equal ones
		(define (spec names cong sets p)
			(let ((n (length names)))
				(let loop ((k 0) (names names) (sets sets) (p p))
					(if (null? names) p
						(loop (+ k 1) (cdr names) (cdr sets)
							`(sylc (!! skqSpec ,(car names) ,(all* (cdr names) `(Lsyl ,cong ,(apply facts (map (λ (i) (if (= i k) 'Lid refl)) (iota 0 1 n)))))) ,(car sets) ,p))))))
		(define (base k l s w r) (string-append "(skd_push " k " " l " " s " " w " -> E. q skd_push " k " " l " " r " q)"))
		(def F local sksBase ((K class) (dummy l s w r q set)) wff (string-append "A. l A. s A. w A. r " (base "K" "l" "s" "w" "r")))
		(theorem F sksBaseC ((J K class)) #"J = K -> (sksBase J <-> sksBase K)" (proof (by congr)))
		(theorem F sksBaseAtC ((K L S W R M T U Q class) (bound q set))
			(string-append "((L = M /\\ S = T) /\\ W = U) /\\ R = Q -> (" (base "K" "L" "S" "W" "R") " <-> " (base "K" "M" "T" "U" "Q") ")") (proof (by congr)))
		(theorem F sksBaseE ((K L S W R class) (bound l2 s2 w2 r2 q set) (hl #"xSet L") (hs #"xSet S") (hw #"xSet W") (hr #"xSet R"))
			(string-append "sksBase K -> " (base "K" "L" "S" "W" "R"))
			(spec '(l2 s2 w2 r2) '(!! sksBaseAtC q) '((La1i hl) (La1i hs) (La1i hw) (La1i hr)) 'Lid))
		(theorem F sksBaseZ ((bound l s w r q set)) "sksBase mz"
			`(!! ax_gen l @ !! ax_gen s @ !! ax_gen w @ !! ax_gen r @ Lsyl (!! skqWith q (Lsyl congr_skd_push (iand ,refl (iand ,refl (iand ,refl Lid)))))
				(iand ,any (mpbird (Lsyl congr_skd_push (iand ,refl (iand (Lsyl anl sksPush0) (iand ,refl ,refl)))) (La1i (sksPush0I ,V))))))
		(define (val-set v) `(xSetP ,(num 1) ,v))
		(define (on-val s) `(xSetP ,(val-set V) ,s))
		(theorem F sksBaseS ((bound l s w r q v m l2 s2 w2 r2 set) (k set)) "sksBase k -> sksBase (ms k)"
			`(!! iald l @ !! iald s @ !! iald w @ !! iald r @ exp
				,(open '(Lsyl (!! sksPushS1 v m) anr) (list '(v m)
					(map-ex '(q) `(Lmpd ,(snd 'anr) (Lsyl (!! sksBaseE l2 s2 w2 r2 q ,V ,(on-val V) ,V ,(on-val V)) ,(up 2)))
						`(mpbird (Lsyl congr_skd_push (iand ,refl (iand ,(fst 'anlr) (iand ,refl ,refl)))) (Lsyl (sksPushSI ,V ,V ,V ,V ,V) anr)))))))
		(theorem F sksBaseAll1 ((K class) (bound l s w r q v m l2 s2 w2 r2 set)) #"pNat K -> sksBase K"
			(by-number 'sksBaseC '(!! sksBaseZ l s w r q) '(La1i (!! sksBaseS l s w r q v m l2 s2 w2 r2))))
		(theorem F sksBaseAll ((K class)) #"pNat K -> sksBase K" (named 'sksBaseAll1))
		(theorem F sksPushAny ((K L S W R class) (bound l2 s2 w2 r2 q set) (hl #"xSet L") (hs #"xSet S") (hw #"xSet W") (hr #"xSet R"))
			#"pNat K /\ skd_push K L S W -> E. q skd_push K L R q"
			'(Lmpd anr (Lsyl (!! sksBaseE l2 s2 w2 r2 q hl hs hw hr) (Lsyl sksBaseAll anl))))
		(theorem F sksLen0 ((l set) (bound q set)) #"skd_len mz l -> l = mz" 
			(named `(!! eex q ,(with-sets `((q1 (La1i ,zero-set))) (λ (d lf rl eq) `(Lsyl (Lsyl anl sksPush0) ,(rl '(skd_push (mz) l q1 q) (up d))))))))
		(theorem F sksLen0I ((bound q set)) #"skd_len mz mz"
			`(ax_mp ,zero-set (!! eximi q (mpbird (Lsyl congr_skd_push (iand ,refl (iand ,refl (iand ,refl Lid)))) (La1i (sksPush0I ,zero-set))))))
		(theorem F sksLenS1 ((K class) (l set) (bound v m l2 s2 w2 r2 q w set) (hk #"xSet K")) #"pNat K /\ skd_len (ms K) l -> E. v E. m (l = pr v m /\ skd_len K m)"
			(uses '(w) 'anr (map-ex '(v m) `(Lsyl (!! sksPushS v m hk ,V ,zero-set ,V) anr)
				`(iand ,(fst 'anr) (Lsyl (!! sksPushAny l2 s2 w2 r2 q ,V ,(on-val zero-set) ,V ,zero-set) (iand (Lsyl (Lsyl anl anl) anl) ,(snd 'anr)))))))
		(theorem F sksLenSI1 ((K V class) (m set) (bound l2 s2 w2 r2 q w set) (hk #"xSet K") (hv #"xSet V")) #"pNat K /\ skd_len K m -> skd_len (ms K) (pr V m)"
			(uses '(w) 'anr (map-ex '(q) `(Lsyl (!! sksPushAny l2 s2 w2 r2 q ,V ,zero-set ,V (xSetP ,(val-set 'hv) ,zero-set)) (iand (Lsyl anl anl) anr))
				`(Lsyl (sksPushSI hk hv ,V ,zero-set ,V) anr))))

		# -- The patterns left

		(theorem F congr_srd_pat ((A1 B1 class)) #"A1 = B1 -> srd_pat A1 = srd_pat B1" 'sxb_trEq)
		(theorem F congr_sk_count ((A1 B1 class)) #"A1 = B1 -> sk_count A1 = sk_count B1" 'sk_countEq)
		(define F (congr-lemmas F '((sxm_pArg 2 #f))))
		(define nil (term 'c 'sx_Nil_set (λ (is) refl)))
		(define fields-set (closed 'sx_Cons_set (closed 'sx_fields_set 'xSetS 'xSetS 'xSetS) 'xSetS))
		(define fields-cons
			(term 'c fields-set (λ (is) `(sylc sx_Cons_eq (sxn_syl3 sx_fields_eq ,(is 'q1) ,(is 'm1) ,(is 'f1)) ,(is 'l1)))
				(λ (of) `(sylc sx_Cons_set (sxn_syl3 sx_fields_set ,(of 'q1) ,(of 'm1) ,(of 'f1)) ,(of 'l1)))))
		(define pat (term 'p 'srd_patSet (λ (is) `(Lsyl sxb_trEq ,(is 'q1)))))
		(define field-names '(q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1))
		(define fieldss `((() #false (,nil (3 . 0) . 0)) (,field-names ((m . 0) . 0) (,fields-cons (4 ,pat . s1) b1 . w1))))
		(define (field-parts size q m f d t a b x)
			(string-append "(" size " = pAdd (ms (natv " m ")) " d " /\\ skd_drop " d " Z (pr (skd_val (pr " t " " a ")) " x "))) /\\ (skd_drop (natv " f ") " a " " b " /\\ skd_len (natv (sk_count " q ")) " b "))"))
		(theorem F sksFieldsAt ((V Z class) (bound q1 m1 f1 l1 s1 w1 d1 t1 a1 b1 x1 set) (i y set))
			(string-append #"iterEdge i y (sks_fieldsRule V Z) <-> y = pr sx_Nil (pr sxm_pNil mz) \/ E. q1 E. m1 E. f1 E. l1 E. s1 E. w1 E. d1 E. t1 E. a1 E. b1 E. x1 (((pr l1 (pr s1 w1) e. i /\ "
				(field-parts "natv (sk_size V)" "q1" "m1" "f1" "d1" "t1" "a1" "b1" "x1") #" /\ y = pr (sx_Cons (sx_fields q1 m1 f1) l1) (pr (sxm_pArg (srd_pat q1) s1) (pr b1 w1)))")
			(rule-at fieldss))
		(define fields-at `(!! sksFieldsAt ,@field-names))
		(theorem F sksFieldsMono ((V Z class)) #"sx_mono (sks_fieldsRule V Z)" (rule-mono fields-at fieldss))
		(theorem F sksFields0I ((V Z class)) #"sks_fields V Z sx_Nil sxm_pNil mz"
			`(ax_mp tru ,(rule-in fields-at fieldss 0 '() '() (λ (is mem g) #false))))
		(theorem F sksFieldsNil ((V Z class) (s w set)) #"sks_fields V Z sx_Nil s w -> s = sxm_pNil /\ w = mz"
			(back 'sksFieldsMono fields-at fieldss `(,(the 'v 'sx_Nil_set) s . w) (λ (f p) `(iand ,(f 's) ,(f 'w))) (no 'Nil 'Cons)))
		(theorem F sksFieldsBad ((V Z class) (q l s w set) (Q wff)) #"sks_fields V Z (sx_Cons (sx_at q) l) s w -> Q"
			(back 'sksFieldsMono fields-at fieldss `(,(the 'v (closed 'sx_Cons_set (closed 'sx_at_set 'xSetS) 'xSetS)) s . w)
				(no 'Cons 'Nil) (λ (f p) (clash-nodes 'at 'fields `(Lsyl sx_Cons_inj1 ,(f 'v))))))
		(theorem F sksFieldsCons ((V Z class) (q m f l s w set) (bound r c d t a b h set))
			(string-append #"sks_fields V Z (sx_Cons (sx_fields q m f) l) s w -> E. r E. c E. d E. t E. a E. b E. h (((sks_fields V Z l r c /\ "
				(field-parts "natv (sk_size V)" "q" "m" "f" "d" "t" "a" "b" "h") #" /\ (s = sxm_pArg (srd_pat q) r /\ w = pr b c))")
			(back 'sksFieldsMono fields-at fieldss `(,(the 'v fields-set) s . w) (no 'Cons 'Nil)
				(λ (f p)
					(lets ((eq (f 'v)) (field `(Lsyl sx_Cons_inj1 ,eq)) (down (λ (p) `(Lsyl ,p ,(up 7))))
							(puts '((r . s1) (c . w1) (d . d1) (t . t1) (a . a1) (b . b1) (h . x1))))
						(foldr (λ (x body) `(!! xPut ,(car x) (! xSetS ,(cdr x)) ,body))
							(renamed
								(append (zip (λ (x i) (cons (car x) (at 7 i))) puts (iota 1 1 8))
									`((q . ,(down `(Lsyl sx_fields_inj1 ,field))) (m . ,(down `(Lsyl sx_fields_inj2 ,field)))
										(f . ,(down `(Lsyl sx_fields_inj3 ,field))) (l . ,(down `(Lsyl sx_Cons_inj2 ,eq)))))
								(λ (lf rl eq)
									`(iand
										,(rl '(and (and (sks_fields V Z l r c) (and (= (natv (sk_size V)) (pAdd (ms (natv m)) d)) (skd_drop d Z (pr (skd_val (pr t a)) h))))
													(and (skd_drop (natv f) a b) (skd_len (natv (sk_count q)) b)))
											(down `(iand (iand ,(derived (fst (fst p))) ,(snd (fst p))) ,(snd p))))
										(iand (mEqTrd ,(down (f 's)) ,(eq '(sxm_pArg (srd_pat q) r))) (mEqTrd ,(down (f 'w)) ,(eq '(pr b c)))))))
							puts)))))
		# the conditions of a case for the names of the rule, from those of what they stand for
		(define (conditions names is k) (renamed (map (λ (x) (cons x (is x))) names) (λ (lf rl eq) (k rl))))
		(theorem F sksFieldsI ((V Z Q M F D T B class) (l s w a h set) (hq #"xSet Q") (hm #"xSet M") (hf #"xSet F") (hd #"xSet D") (ht #"xSet T") (hb #"xSet B"))
			(string-append #"((sks_fields V Z l s w /\ " (field-parts "natv (sk_size V)" "Q" "M" "F" "D" "T" "a" "B" "h")
				" -> sks_fields V Z (sx_Cons (sx_fields Q M F) l) (sxm_pArg (srd_pat Q) s) (pr B w)")
			(rule-in fields-at fieldss 1 '((Lsyl anl anl))
				`((q1 (La1i hq)) (m1 (La1i hm)) (f1 (La1i hf)) (l1 ,any) (s1 ,any) (w1 ,any) (d1 (La1i hd)) (t1 (La1i ht)) (a1 ,any) (b1 (La1i hb)) (x1 ,any))
				(λ (is mem g) (conditions field-names is (λ (rl)
					`(iand (iand ,(mem 1 '(l1 s1 . w1)) ,(rl '(and (= (natv (sk_size V)) (pAdd (ms (natv m1)) d1)) (skd_drop d1 Z (pr (skd_val (pr t1 a1)) x1))) (g '(Lsyl anr anl))))
						,(rl '(and (skd_drop (natv f1) a1 b1) (skd_len (natv (sk_count q1)) b1)) (g 'anr))))))))
		(define at-names '(q2 l2 s2 w2 u2 x2))
		(theorem F sksAsksNil1 ((V Z class) (s w set) (bound q l r c u h set)) #"sks_asks V Z sx_Nil s w -> s = sxm_pNil /\ w = mz"
			`(Lmpd Lid (eord (La1i sksFieldsNil) (La1i ,(foldr (λ (x k) `(!! eex ,x ,k)) (clash-nodes 'Nil 'Cons '(Lsyl anl anl)) '(q l r c u h))))))
		(theorem F sksAsksFields1 ((V Z class) (q m f l s w set) (bound q2 l2 r c u h set))
			#"sks_asks V Z (sx_Cons (sx_fields q m f) l) s w -> sks_fields V Z (sx_Cons (sx_fields q m f) l) s w"
			`(Lmpd Lid (eord (La1i Lid) (La1i ,(foldr (λ (x k) `(!! eex ,x ,k)) (clash-nodes 'fields 'at '(Lsyl sx_Cons_inj1 (Lsyl anl anl))) '(q2 l2 r c u h))))))
		(theorem F sksAsksAt1 ((V Z class) (q l s w set) (bound q2 l2 r c u h set))
			#"sks_asks V Z (sx_Cons (sx_at q) l) s w -> E. r E. c E. u E. h (sks_fields V Z l r c /\ (Z = pr (skd_val u) h /\ (s = sxm_pArg (srd_pat q) r /\ w = pr u c)))"
			`(Lmpd Lid (eord (La1i sksFieldsBad) (La1i (!! eex q2 @ !! eex l2 ,(foldr (λ (x k) `(!! eximi ,x ,k))
				(renamed '((q . (Lsyl sx_at_inj1 (Lsyl sx_Cons_inj1 (Lsyl anl anl)))) (l . (Lsyl sx_Cons_inj2 (Lsyl anl anl)))) (λ (lf rl eq)
					`(iand ,(rl '(sks_fields V Z l r c) '(Lsyl anr anl)) (iand (Lsyl anl anr)
						(iand (mEqTrd ,(pth 'Lid 'anr 'anr 'anl) ,(eq '(sxm_pArg (srd_pat q) r))) ,(pth 'Lid 'anr 'anr 'anr))))))
				'(r c u h)))))))))
