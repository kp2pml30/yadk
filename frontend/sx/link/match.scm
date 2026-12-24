# Which row of a match is taken: how a pattern fits a value or misses it, form by form, and the rows from one on
(define-library (frontend sx link match)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) inst)
		(prefix (only (frontend sx link rules) F) frontend/sx/link/rules:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/match"))
		(import-unit F frontend/sx/link/rules:F)
		(define S 'xSetS)
		(define (wits xs body) (foldr (λ (x b) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,b)) body xs))
		(define (prm a b) `(sylc xPairEq ,a ,b))

		# -- A pattern that fits, and the environment it leaves
		(define env= `(Lsyl smBindC (iand (iand ,refl ,refl) (iand ,refl anr))))
		# G -> sxm_binds Q V M H from the rule for a set h = H, BODY its conditions
		(define (fits set rule body) (wits `((h ,set)) `(mpbid ,env= (Lsyl (bi2i ,rule) ,body))))
		(theorem F slk_bindAny ((G wff) (V M class) (hv #"xSet V") (hg #"xSet M")) #"G -> sxm_binds sxm_pAny V M M"
			`(Lmpd (La1i (xSetP (xSetP (xSetP ,(num-set 0) ,(num-set 0)) hv) (xSetP hg hg)))
				(!! sx_indI0c y @ exp
					,(wits '((v1 hv) (g1 hg))
						`(!! iald i @ Lsyl (bi2i (!! smRuleAt q1 r1 v1 w1 g1 h1 k1 t1 x1))
							,(nth-or 0 5 (ex '(v1 g1) (to (at 3 1) (prm (prm refl (at 3 2)) (prm 'anr 'anr))))))))))
		(theorem F slk_bindVar ((G wff) (X V M class) (hx #"xSet X") (hv #"xSet V") (hg #"xSet M")) #"G -> sxm_binds (sxm_pVar X) V M (yb_set M X V)"
			(fits '(smSetSet hg (xSetP hx hv)) '(smBindVar hx hv hg) 'anr))
		(theorem F slk_bindNil ((G wff) (M class) (hg #"xSet M")) #"G -> sxm_binds sxm_pNil mz M M"
			(fits 'hg `(smBindNil ,(num-set 0) hg) `(iand ,refl anr)))
		(theorem F slk_bindCon
			((G wff) (T Q V M H class) (ht #"xSet T") (hq #"xSet Q") (hv #"xSet V") (hg #"xSet M") (hh #"xSet H") (h #"G -> sxm_binds Q V M H"))
			#"G -> sxm_binds (sxm_pCon T Q) (pr T V) M H"
			(fits 'hh '(!! smBindCon v ht hq (xSetP ht hv) hg)
				`(!! xPut v hv (iand ,(prm refl (sym 'anr)) (mpbird (Lsyl smBindC (iand (iand ,refl anr) (iand ,refl anlr))) (Lsyl h anll))))))
		(theorem F slk_bindArg
			((G wff) (Q R V W M K H class) (hq #"xSet Q") (hr #"xSet R") (hv #"xSet V") (hw #"xSet W") (hg #"xSet M") (hk #"xSet K") (hh #"xSet H")
				(h1 #"G -> sxm_binds Q V M K") (h2 #"G -> sxm_binds R W K H"))
			#"G -> sxm_binds (sxm_pArg Q R) (pr V W) M H"
			(fits 'hh '(!! smBindArg v w k hq hr (xSetP hv hw) hg)
				`(!! xPut v hv (!! xPut w hw (!! xPut k hk
					(iand ,(prm (sym (at 4 2)) (sym (at 4 3)))
						(iand (mpbird (Lsyl smBindC (iand (iand ,refl ,(at 4 2)) (iand ,refl ,(at 4 4)))) (Lsyl h1 ,(up 4)))
							(mpbird (Lsyl smBindC (iand (iand ,refl ,(at 4 3)) (iand ,(at 4 4) ,(at 4 1)))) (Lsyl h2 ,(up 4))))))))))

		# -- A pattern that fits in no environment
		(def F local slk_miss ((Q V class) (dummy g h set)) wff #"A. g A. h ~ sxm_binds Q V g h")
		(theorem F slkMissAll ((Q V class) (bound g h set)) #"slk_miss Q V <-> A. g A. h ~ sxm_binds Q V g h" '(ibii Lid Lid))
		(theorem F slkMissAt ((Q V M class) (h set) (hg #"xSet M")) #"slk_miss Q V -> ~ sxm_binds Q V M h"
			(wits '((g1 hg) (h1 (! xSetS h)))
				`(mpbid (noteqd (Lsyl smBindC (iand (iand ,refl ,refl) (iand ,(at 2 1) ,(at 2 2)))))
					(Lsyl (!! eal h1) (Lsyl (!! eal g1) (Lsyl (bi1i (!! slkMissAll g1 h1)) ,(up 2)))))))
		(theorem F slkMissC ((Q V W class)) #"V = W -> (slk_miss Q V <-> slk_miss Q W)"
			`(!! aleqd g (!! aleqd h (noteqd (Lsyl smBindC (iand (iand ,refl Lid) (iand ,refl ,refl)))))))
		# from a fit by the rule, its names NS, to one that H excludes or to 2 constructors
		(define (misses rule ns body)
			`(Lsyl (bi2i (!! slkMissAll g h)) (!! iald g (!! iald h (inotda ,(open `(Lsyl (bi1i ,rule) anr) (list ns body)))))))
		(define (excluded h fit) `(sylc absurd (Lsyl (slkMissAt xSetS) (Lsyl ,h (Lsyl anl anl))) ,fit))
		(define (part v fit) `(mpbird (Lsyl smBindC (iand (iand ,refl ,v) (iand ,refl ,refl))) ,fit))
		(define con-rule '(!! smBindCon v ht hq (xSetP hs hv) xSetS))
		(define arg-rule '(!! smBindArg v w k hq hr (xSetP hv hw) xSetS))
		(define arg-parts '(xInjD hv hw xSetS xSetS (Lsyl anl anr)))
		(theorem F slk_missCon ((G wff) (T Q S V class) (ht #"xSet T") (hq #"xSet Q") (hs #"xSet S") (hv #"xSet V") (h #"G -> ~ S = T"))
			#"G -> slk_miss (sxm_pCon T Q) (pr S V)"
			(misses con-rule '(v) `(sylc absurd (Lsyl h (Lsyl anl anl)) ,(fst `(xInjD hs hv ht xSetS ,(fst 'anr))))))
		(theorem F slk_missIn ((G wff) (T Q S V class) (ht #"xSet T") (hq #"xSet Q") (hs #"xSet S") (hv #"xSet V") (h #"G -> slk_miss Q V"))
			#"G -> slk_miss (sxm_pCon T Q) (pr S V)"
			(misses con-rule '(v) (excluded 'h (part (snd `(xInjD hs hv ht xSetS ,(fst 'anr))) (snd 'anr)))))
		(theorem F slk_missLeft ((G wff) (Q R V W class) (hq #"xSet Q") (hr #"xSet R") (hv #"xSet V") (hw #"xSet W") (h #"G -> slk_miss Q V"))
			#"G -> slk_miss (sxm_pArg Q R) (pr V W)"
			(misses arg-rule '(v w k) (excluded 'h (part (fst arg-parts) (fst (snd 'anr))))))
		(theorem F slk_missRight ((G wff) (Q R V W class) (hq #"xSet Q") (hr #"xSet R") (hv #"xSet V") (hw #"xSet W") (h #"G -> slk_miss R W"))
			#"G -> slk_miss (sxm_pArg Q R) (pr V W)"
			(misses arg-rule '(v w k) (excluded 'h (part (snd arg-parts) (snd (snd 'anr))))))

		# -- The bodies of a spine by their numbers
		(theorem F slk_nth0 ((A B class) (ha #"xSet A") (hb #"xSet B")) #"sxm_nth mz (sxm_arg A B) A"
			`(ax_mp tru ,(wits '((a ha)) `(mpbid (Lsyl smNthC (iand (iand ,refl ,refl) anr)) (Lsyl (bi2i (smBody0 ha hb)) anr)))))
		(theorem F slk_nthS ((J K B C A class) (hj #"xSet J") (hk #"xSet K") (hb #"xSet B") (hc #"xSet C") (ha #"xSet A") (e #"ms J = K") (h #"sxm_nth J B A"))
			#"sxm_nth K (sxm_arg C B) A"
			`(ax_mp tru (Lmpd (La1i (xSetP hk (xSetP (xSetP ,(num-set 6) (xSetP hc hb)) ha))) (Lmpd (La1i h)
				(!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
					,(wits '((j1 hj) (a1 ha) (b1 hb) (c1 hc))
						`(Lsyl (bi2i (!! smBodyAt j1 a1 b1 c1))
							,(nth-or 1 2
									(ex '(j1 a1 b1 c1)
										`(iand
											(sylc xElL ,(prm (sym (at 7 4)) (prm (sym (at 7 6)) (sym (at 7 5)))) (Lsyl smMem (iand ,(at 7 1) ,(at 7 3))))
											,(to (at 7 2) (prm `(mEqTrd (Lsyl Tsuceq ,(at 7 4)) (La1i e)) (prm (prm refl (prm (at 7 7) (at 7 6))) (at 7 5))))))))))))))

		# -- The rows R from one on for the value V, B the spine of all bodies: the body of the first that fits gives W
		(theorem F slkCons0 ((V M class) (hv #"xSet V")) #"pr mz V e. sxd_cons V M"
			`(ax_mp tru ,(wits `((i ,(num-set 0)) (w hv))
					`(sylc xElL ,(prm (at 2 1) (at 2 2)) (Lsyl (bi2i (!! sxd_consAt j)) (orld (iand ,(at 2 1) ,(at 2 2))))))))
		(theorem F slkConsS ((V W M class) (i set) (hw #"xSet W")) #"pr i W e. M -> pr (ms i) W e. sxd_cons V M"
			(wits '((k smMsSet) (w hw))
				`(sylc xElL ,(prm (at 2 1) (at 2 2))
					(Lsyl (bi2i (!! sxd_consAt j)) (orrd (!! xPut j (! xSetS i)
						(iand (mEqTrd ,(at 3 1) (Lsyl Tsuceq ,(sym 'anr))) (sylc xElL ,(prm (sym 'anr) (sym (at 3 2))) ,(up 3)))))))))
		(theorem F slkConsE ((V W M class) (m set) (bound j set) (hw #"xSet W")) #"pr m W e. sxd_cons V M -> m = mz /\ W = V \/ E. j (m = ms j /\ pr j W e. M)"
			(wits '((w hw))
				`(mpbid (oreqd (aneqd ,'biidd (Lsyl Teqeq1 anr)) (!! exeqd j (aneqd biidd (ibid (exp (sylc xElL ,(prm refl (down 'anr)) anr)) (exp (sylc xElL ,(prm refl (sym (down 'anr))) anr))))))
					(Lsyl (bi1i (!! sxd_consAt j)) (sylc xElL ,(prm refl (sym 'anr)) anl)))))
		(theorem F slkFirstAt ((bound n q set) (R V G J H class))
			#"sxm_first R V G J H <-> E. n E. q (pr n (pr q J) e. R /\ (sxm_binds q V G H /\ srdNone R V G n))"
			'(ibii Lid Lid))
		(define first-at '(!! slkFirstAt n q))
		(theorem F slkNoneAt ((R V G class) (n m p k h set) (Q wff)) #"srdNone R V G n /\ ((paLT m n /\ pr m (pr p k) e. R) /\ sxm_binds p V G h) -> Q"
			(inst '(m1 p1 k1) '(m p k) 'anl
				(λ (no)
					(let ((e (λ (i) (sym (at 3 i)))))
						`(sylc absurd
							(Lmpd (sylc xElL ,(prm (e 1) (prm (e 2) (e 3))) ,(downs 3 (snd (fst 'anr)))) (Lmpd (mpbid (Lsyl word_ltCongL ,(e 1)) ,(downs 3 (fst (fst 'anr)))) ,no))
							(!! xPut h1 (! xSetS h) (mpbid (Lsyl smBindC (iand (iand ,(down (e 2)) ,refl) (iand ,refl ,(sym 'anr)))) ,(downs 4 (snd 'anr)))))))))
		(theorem F srdNoneIs ((R V G N class) (bound m p k h set))
			#"srdNone R V G N <-> A. m A. p A. k (paLT m N -> pr m (pr p k) e. R -> ~ E. h sxm_binds p V G h)" '(ibii Lid Lid))
		(define none-at '(!! srdNoneIs m p k h))
		(define (key set row) `(Lsyl (srdTableNat (xSetP xSetS ,set)) (iand ,(fst (fst (up 7))) ,row)))
		(theorem F slkFirst0 ((R Q V M J H class) (hq #"xSet Q") (hj #"xSet J"))
			#"srdTable R /\ sxm_binds Q V M H -> sxm_first (sxd_cons (pr Q J) R) V M J H"
			`(Lsyl (bi2i ,first-at)
				(!! xPut n ,(num-set 0) (!! xPut q hq
					(iand (sylc xElL ,(prm (sym (at 2 1)) (prm (sym (at 2 2)) refl)) (La1i (slkCons0 (xSetP hq hj))))
						(iand (mpbird (Lsyl smBindC (iand (iand ,(at 2 2) ,refl) (iand ,refl ,refl))) ,(snd (up 2)))
							(Lsyl (bi2i ,none-at) (!! iald m (!! iald p (!! iald k (exp (exp
								(sylc absurd (Lsyl ordZeroLeast (Lsyl (srdTableNat (xSetP xSetS xSetS)) (iand (Lsyl srdTableCons ,(fst (up 4))) anr)))
									(mpbid (Lsyl ordLtCongR ,(at 4 1)) ,(at 4 3)))))))))))))))
		(theorem F slkLtSuc ((M N class)) #"(pNat M /\ pNat N) /\ paLT (ms M) (ms N) -> paLT M N" '(mpbid (sylc ordSucc anll anlr) anr))
		(theorem F slkFirstS ((R Q V M J H I class) (hg #"xSet M") (hq #"xSet Q") (hi #"xSet I") (hj #"xSet J"))
			#"(srdTable R /\ slk_miss Q V) /\ sxm_first R V M J H -> sxm_first (sxd_cons (pr Q I) R) V M J H"
			(open `(Lsyl (bi1i (!! slkFirstAt n1 q1)) anr)
				(list '(n1 q1)
					`(Lsyl (bi2i ,first-at)
						(!! xPut n smMsSet (!! xPut q (! xSetS q1)
							(iand (sylc xElL ,(prm (sym (at 2 1)) (prm (sym (at 2 2)) refl)) (Lsyl (slkConsS (xSetP xSetS hj)) ,(fst (at 3 1))))
								(iand (mpbird (Lsyl smBindC (iand (iand ,(at 2 2) ,refl) (iand ,refl ,refl))) ,(fst (snd (at 3 1))))
									(Lsyl (bi2i ,none-at) (!! iald m (!! iald p (!! iald k (exp (exp
										,(open '(Lsyl (!! slkConsE j2 (xSetP xSetS xSetS)) anr)
											(list '() `(!! nexd h (inotda (sylc absurd (Lsyl (slkMissAt hg) ,(snd (fst (up 7))))
													(mpbid (Lsyl smBindC (iand (iand ,(down (fst `(xInjD xSetS xSetS hq hi ,(snd 'anr)))) ,refl) (iand ,refl ,refl))) anr)))))
											(list '(j2) `(!! nexd h (inotda (Lsyl slkNoneAt (iand ,(snd (snd (at 7 1)))
													(iand (iand (Lsyl slkLtSuc (iand (iand ,(key S (snd (at 7 6))) ,(key 'hj (fst (at 7 1))))
															(mpbid (Lsyl ordLtCongR ,(at 7 2)) (mpbid (Lsyl word_ltCongL ,(fst (at 7 6))) ,(at 7 4))))) ,(snd (at 7 6))) anr)))))))))))))))))))))
		(def F local slk_arms ((P R B V M W class) (dummy j h a set)) wff
			#"srdTable R /\ E. j E. h E. a ((sxm_first R V M j h /\ sxm_nth j B a) /\ slk_ev P a h W)")
		(theorem F slkArmsIs ((P R B V M W class) (bound j h a set))
			#"slk_arms P R B V M W <-> srdTable R /\ E. j E. h E. a ((sxm_first R V M j h /\ sxm_nth j B a) /\ slk_ev P a h W)" '(ibii Lid Lid))
		(theorem F slkFirstIs ((R V M J H K I class)) #"J = K /\ H = I -> (sxm_first R V M J H <-> sxm_first R V M K I)"
			`(Lsyl slkFirstC (iand (iand (iand ,refl ,refl) ,refl) Lid)))
		(theorem F slkEvInK ((P E D M N V class) (k set)) #"E = D /\ M = N -> (slk_to P (sxm_ev E M k) (sxm_rt V k) <-> slk_to P (sxm_ev D N k) (sxm_rt V k))"
			'(:steps (by congr)))
		(theorem F slkEvIn ((P E D M N V class)) #"E = D /\ M = N -> (slk_ev P E M V <-> slk_ev P D N V)" '(!! aleqd k slkEvInK))
		(theorem F slk_armHit
			((G wff) (P R B V M W Q J H A class) (hq #"xSet Q") (hj #"xSet J") (hh #"xSet H") (ha #"xSet A") (t #"G -> srdTable R")
				(f #"G -> sxm_binds Q V M H") (n #"sxm_nth J B A") (e #"G -> slk_ev P A H W"))
			#"G -> slk_arms P (sxd_cons (pr Q J) R) B V M W"
			`(Lsyl (bi2i (!! slkArmsIs j h a)) (iand (Lsyl srdTableCons t)
				(!! xPut j hj (!! xPut h hh (!! xPut a ha
					(iand (iand (mpbird (Lsyl slkFirstIs (iand ,(at 3 1) ,(at 3 2))) (Lsyl (slkFirst0 hq hj) (iand (Lsyl t ,(up 3)) (Lsyl f ,(up 3)))))
							(mpbird (Lsyl smNthC (iand (iand ,(at 3 1) ,refl) ,(at 3 3))) (La1i n)))
						(mpbird (Lsyl slkEvIn (iand ,(at 3 3) ,(at 3 2))) (Lsyl e ,(up 3))))))))))
		(theorem F slk_armMiss
			((G wff) (P R B V M W Q I class) (hq #"xSet Q") (hi #"xSet I") (hg #"xSet M") (m #"G -> slk_miss Q V") (r #"G -> slk_arms P R B V M W"))
			#"G -> slk_arms P (sxd_cons (pr Q I) R) B V M W"
			(let ((t '(Lsyl anl (Lsyl (bi1i (!! slkArmsIs j h a)) r))))
				(open '(Lsyl anr (Lsyl (bi1i (!! slkArmsIs j h a)) r))
					(list '(j h a)
						`(Lsyl (bi2i (!! slkArmsIs j h a)) (iand (Lsyl srdTableCons ,(down t))
							,(ex '(j h a)
								`(iand (iand (Lsyl (slkFirstS hg hq hi xSetS) (iand (iand ,(down t) ,(down 'm)) ,(fst (fst 'anr)))) ,(snd (fst 'anr)))
									,(snd 'anr)))))))))
		(theorem F slk_evArms
			((G wff) (P A R B M V W class) (ha #"xSet A") (hr #"xSet R") (hb #"xSet B") (hg #"xSet M") (hv #"xSet V") (h1 #"G -> slk_ev P A M V")
				(h2 #"G -> slk_arms P R B V M W"))
			#"G -> slk_ev P (sxm_match A R B) M W"
			(open '(Lsyl anr (Lsyl (bi1i (!! slkArmsIs j h a)) h2))
				(list '(j h a) `(slk_evMatch ha hr hb hg hv xSetS xSetS xSetS ,(down 'h1) ,(fst 'anr) ,(snd 'anr)))))))
