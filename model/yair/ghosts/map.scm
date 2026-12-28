(define-library (model yair ghosts map)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (model yair bottom access) ex pS sel pow2-num)
		(prefix (only (model yair ghosts rules) F) model/yair/ghosts/rules:)
		(prefix (only (model yair ghosts share) F) model/yair/ghosts/share:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/map"))
		(import-unit F model/yair/ghosts/rules:F)
		(import-unit F model/yair/ghosts/share:F)
		(define V 'yg_setS)
		(define (n k) (list 'yg_setN (bkM-nat k)))

		# A set with all pairs of the elements of `s` and with these too
		(def F local yg_closes ((s q set) (dummy a b t set)) wff
			#"A. a A. b A. t (a es. s /\ b es. s -> zOp a b t -> t es. q) /\ A. a (a es. s -> a es. q)")
		(theorem F yg_closesPair ((s q set) (bound a b t set)) #"yg_closes s q -> a es. s /\ b es. s -> zOp a b t -> t es. q"
			(named '(Lsyl (!! eal t) (Lsyl (!! eal b) (Lsyl (!! eal a) anl)))))
		(theorem F yg_closesSub ((s q set) (bound a set)) #"yg_closes s q -> a es. s -> a es. q" (named '(Lsyl (!! eal a) anr)))
		(theorem F yg_closesSome ((s set) (bound q set)) #"E. q yg_closes s q"
			(named `(ax_mp tru (!! opsUse p1 (La1i (!! powerBound p1)) (!! opsUse p2 (La1i (!! powerBound p2)) (Lmpd (La1i (!! yg_joinSet q)) (!! eximd q (exp (iand
				(!! iald a (!! iald b (!! iald t (exp (exp (mpbird (Lsyl (!! yg_joinAt t) ,(at 5 3)) (orrd (Lmpd anr
					(bsOp ,(at 5 1) ,(at 5 2) ,(fst (at 5 4)) ,(snd (at 5 4)))))))))))
				(!! iald a (exp (mpbird (Lsyl (!! yg_joinAt a) anlr) (orld anr)))))))))))))
		(def F local yg_tower ((o q r s set)) wff #"((yg_closes o q /\ yg_closes q r) /\ yg_closes r s) /\ zOmega o")
		(theorem F yg_mineIn ((o q r s set) (bound x u i b set))
			#"yg_tower o q r s /\ ((finiteNat u /\ (finiteNat i /\ finiteNat b)) /\ x = yg_mine u i b) -> x es. s"
			(lets
				((num (λ (v p) `(mpbird (Lsyl (!! omegaFinite ,v) ,(sel (up 3) 'anl 'anr)) ,p))) (nums (sel (up 3) 'anr 'anl))
					(oq (sel (up 3) 'anl 'anl 'anl 'anl)) (qr (sel (up 3) 'anl 'anl 'anl 'anr)) (rs (sel (up 3) 'anl 'anl 'anr)) (pair (λ (i) `(Lsyl (bi1i yg_op) ,(at 3 i))))
					(up1 (λ (v p) `(sylc (!! yg_closesSub ,v) ,oq ,p))))
				`(!! opsUse z (La1i emptySet) (!! opsUse p (La1i orderedPairExists) (!! opsUse w (La1i orderedPairExists)
					(Lmpd (Lsyl (bi2i yg_op) (mEqTrd ,(sel (up 3) 'anr 'anr) (sylc yg_prEq (opsSym (Lsyl mZeroBridge ,(at 3 1)))
							(opsSym (mEqTrd ,(pair 3) (Lsyl yg_prEq2 ,(pair 2)))))))
						(sylc (!! yg_closesPair z w x) ,rs (iand
							(sylc (!! yg_closesSub z) ,qr ,(up1 'z (num 'z `(Lsyl finiteZero ,(at 3 1)))))
							(Lmpd ,(at 3 3) (sylc (!! yg_closesPair u p w) ,qr (iand
								,(up1 'u (num 'u (fst nums)))
								(Lmpd ,(at 3 2) (sylc (!! yg_closesPair i b p) ,oq (iand ,(num 'i (fst (snd nums))) ,(num 'b (snd (snd nums)))))))))))))))))
		# So the atoms of any range are a set
		(theorem F yg_mapSome ((A K W class) (bound k set)) #"pNat A /\ bytes_seq W K -> E. k k ec. yg_range yg_all A K W"
			(named `(!! opsUse o (La1i (!! omegaExists o)) (!! opsUse q1 (La1i (!! yg_closesSome q1)) (!! opsUse q2 (La1i (!! yg_closesSome q2)) (!! opsUse q3 (La1i (!! yg_closesSome q3))
				(Lmpd (Lsyl (!! bsSep k t) (!! iald t (exp ,(uses '(u j i b) '(Lsyl (bi1i (!! yg_atomsAt u j i b)) anr)
						(let ((below (sel 'anr 'anl 'anr 'anl)) (base (up 6)))
							`(Lsyl (!! yg_mineIn t u i b) (iand
								(iand (iand (iand ,(at 6 2) ,(at 6 3)) ,(at 6 4)) ,(at 6 1))
								(iand (iand (Lsyl (bi1i (!! yg_allAt v)) ,(sel 'anr 'anl 'anl)) (iand
										(bytes_catFin (sylc pAddNat ,(fst base) (Lsyl indNatCv ,(fst below))) ,(sel 'anr 'anl 'anr 'anr))
										(Lsyl anl (anrd (sylc (!! bytes_bound j b) ,(snd base) ,(sel 'anr 'anr 'anl))))))
									,(sel 'anr 'anr 'anr)))))))))
					(!! eximd k (exp (Lsyl (bi2i yg_rangeHas) (Lsyl yg_hasEq anr)))))))))))

		# `c` is the new range, `h` the ghosts before and `k` both
		(def F local yg_unmapped ((M A K class) (dummy i b set)) wff #"A. i A. b (bytes_at M i b -> ~ seq_win A K i)")
		(theorem F yg_unmappedAt ((M A K class) (bound i b set)) #"yg_unmapped M A K -> bytes_at M i b -> ~ seq_win A K i" '(Lsyl (!! eal b) (!! eal i)))
		(def F local yg_fr ((M A K W class) (h c k set)) wff
			#"(((pNat A /\ bytes_seq W K) /\ (yg_mem M /\ yg_in M h)) /\ yg_unmapped M A K) /\ (c ec. yg_range yg_all A K W /\ yg_join k c h)")
		(define (fr p . path) (apply sel (cons p path)))
		(define (fr-nat p) (fr p 'anl 'anl 'anl 'anl))
		(define (fr-in p) (fr p 'anl 'anl 'anr 'anr))
		(theorem F yg_frC ((M A K W class) (h c k set) (bound x u i b set))
			#"yg_fr M A K W h c k /\ (x = yg_mine u i b /\ x es. c) -> (bytes_at (seq_write M A W K) i b /\ u ec. yg_all) /\ seq_win A K i"
			(uses '(v j t d) `(sylc (!! yg_rangeE x v j t d) ,(fr 'anl 'anr 'anl) (Lsyl anr anr))
				(let ((below (sel (at 2 1) 'anl 'anr 'anl)) (addr (sel (at 2 1) 'anl 'anr 'anr)))
					(note `(Lsyl yg_mineInj (iand (Lsyl anrr anr) ,(sel (up 1) 'anr 'anl)))
						`(iand
							(iand
								(mpbid (Lsyl edgeR (Lsyl anrr anr)) (mpbid (Lsyl edgeL (Lsyl anrl anr))
									(mpbird (Lmpd ,addr (sylc seq_writeIn ,(fr-nat (fst (up 2))) ,below)) ,(sel (at 2 1) 'anr 'anl))))
								(sylc ax_8b (Lsyl anl anr) ,(sel (at 2 1) 'anl 'anl)))
							(Lsyl (!! iex j) (iand ,below (mEqTrd ,addr (Lsyl (bi2i mSetEq) (Lsyl anrl anr))))))))))
		(theorem F yg_frM ((M A K W class) (h c k set) (bound x u i b set))
			#"yg_fr M A K W h c k /\ (x = yg_mine u i b /\ x es. h) -> (bytes_at (seq_write M A W K) i b /\ u ec. yg_all) /\ ~ seq_win A K i"
			(note `(sylc (!! yg_inM x u i b) ,(fr-in 'anl) anr) (note `(Lmpd (Lsyl anl anr) (Lsyl (!! yg_unmappedAt i b) ,(fr 'anl 'anl 'anl 'anr)))
				'(iand (iand (mpbird (Lsyl seq_writeOut anr) (Lsyl anl anlr)) (Lsyl anr anlr)) anr))))
		(theorem F yg_frF ((M A K W class) (h c k set) (bound x i b set))
			#"yg_fr M A K W h c k /\ (x = yg_frozen i b /\ x es. h) -> bytes_at (seq_write M A W K) i b"
			(note `(sylc (!! yg_inF x i b) ,(fr-in 'anl) anr) `(mpbird (Lsyl seq_writeOut (Lmpd anr (Lsyl (!! yg_unmappedAt i b) ,(fr 'anl 'anl 'anl 'anr)))) anr)))
		(theorem F yg_frOr ((M A K W class) (h c k set) (bound x set)) #"yg_fr M A K W h c k -> x es. k -> x es. c \/ x es. h"
			'(bi1d (Lsyl (!! yg_joinAt x) anrr)))
		(theorem F yg_frMine ((M A K W class) (h c k set) (bound x i b set) (q (wff x i b))) #"yg_fr M A K W h c k /\ (x = yg_frozen i b /\ x es. c) -> q"
			(uses '(v j t d) `(sylc (!! yg_rangeE x v j t d) ,(fr 'anl 'anr 'anl) (Lsyl anr anr)) '(Lsyl yg_mineFrozen (iand (Lsyl anrr anr) (Lsyl anl anlr)))))
		# The cases of an atom of `k`, of which P tells the kind
		(define (fr-split p-in c-case h-case) (split `(Lmpd ,p-in (Lsyl (!! yg_frOr x) anl)) c-case h-case))
		(define with-x '(iand (Lsyl anl anl) (iand (Lsyl anl anlr) anr)))
		(theorem F yg_frKM ((M A K W class) (h c k set) (bound x u i b set))
			#"yg_fr M A K W h c k /\ (x = yg_mine u i b /\ x es. k) -> bytes_at (seq_write M A W K) i b /\ u ec. yg_all"
			(fr-split 'anrr `(Lsyl anl (Lsyl (!! yg_frC x u i b) ,with-x)) `(Lsyl anl (Lsyl (!! yg_frM x u i b) ,with-x))))
		(theorem F yg_frKF ((M A K W class) (h c k set) (bound x i b set))
			#"yg_fr M A K W h c k /\ (x = yg_frozen i b /\ x es. k) -> bytes_at (seq_write M A W K) i b"
			(fr-split 'anrr `(Lsyl (!! yg_frMine x i b) ,with-x) `(Lsyl (!! yg_frF x i b) ,with-x)))
		(theorem F yg_frN ((M A K W class) (h c k set) (bound x y u i b d set) (q (wff x y u i b d)))
			#"yg_fr M A K W h c k /\ ((x = yg_mine u i b /\ x es. k) /\ (y = yg_frozen i d /\ y es. k)) -> q"
			(let ((is-x (λ (d) (sel (up d) 'anr 'anl 'anl))) (is-y (λ (d) (sel (up d) 'anr 'anr 'anl))) (f (λ (d) (sel (up d) 'anl))))
				(split `(Lmpd ,(sel 'anr 'anr 'anr) (Lsyl (!! yg_frOr y) anl))
					`(Lsyl (!! yg_frMine y i d) (iand ,(f 1) (iand ,(is-y 1) anr)))
					(split `(Lmpd ,(sel (up 1) 'anr 'anl 'anr) (Lsyl (!! yg_frOr x) ,(f 1)))
						`(sylc absurd
							(Lmpd (sylc (!! yg_inF y i d) ,(fr-in (f 2)) (iand ,(is-y 2) ,(at 2 1))) (Lsyl (!! yg_unmappedAt i d) ,(fr (f 2) 'anl 'anr)))
							(Lsyl anr (Lsyl (!! yg_frC x u i b) (iand ,(f 2) (iand ,(is-x 2) anr)))))
						`(sylc (!! yg_inN x y u i b d) ,(fr-in (f 2)) (iand (iand ,(is-x 2) anr) (iand ,(is-y 2) ,(at 2 1))))))))
		(theorem F yg_frIn ((M A K W class) (h c k set)) #"yg_fr M A K W h c k -> yg_in (seq_write M A W K) k"
			(named '(iand
				(!! iald u (!! iald i (!! iald b (iand
					(eord (!! yg_putEl x (Lsyl anl (!! yg_frKM x u i b))) (!! yg_putEl x (!! yg_frKF x i b)))
					(!! yg_putEl x (Lsyl anr (!! yg_frKM x u i b)))))))
				(!! iald u (!! iald i (!! iald b (!! iald d (Lsyl inot (impd
					(!! yg_putEl x (!! yg_putEl y (Lsyl (!! yg_frN x y u i b d) (iand anll (iand anlr anr))))))))))))))
		(theorem F yg_frShared ((M A K W class) (h c k set) (bound x set)) #"yg_fr M A K W h c k /\ (x es. c /\ x es. h) -> x ec. yg_shared"
			(uses '(u j i b) `(sylc (!! yg_rangeE x u j i b) ,(fr 'anl 'anr 'anl) (Lsyl anl anr))
				(let ((atom (λ (p) `(iand (Lsyl anl anl) (iand (Lsyl anrr anr) ,p)))))
					`(sylc absurd (Lsyl anr (Lsyl (!! yg_frM x u i b) ,(atom '(Lsyl anrr anl)))) (Lsyl anr (Lsyl (!! yg_frC x u i b) ,(atom '(Lsyl anrl anl))))))))
		(theorem F yg_frPart ((M A K W class) (h c k set)) #"yg_fr M A K W h c k -> sp_part yg_shared k c h"
			(named '(!! sp_partI x (!! yg_frOr x) (syl5 orl (bi2d (Lsyl (!! yg_joinAt x) anrr))) (syl5 orr (bi2d (Lsyl (!! yg_joinAt x) anrr))) (exp (!! yg_frShared x)))))
		(theorem F yg_frAll ((M A K W R class) (h c k set))
			#"yg_fr M A K W h c k /\ h ec. R -> yg_in (seq_write M A W K) k /\ k ec. yg_and (yg_range yg_all A K W) R"
			'(iand (Lsyl yg_frIn anl) (Lsyl sp_sepI2 (iand (Lsyl yg_frPart anl) (iand (Lsyl anrl anl) anr)))))
		(theorem F pub yg_freshRange ((M A K W R class) (h set) (bound i b k set))
			#"(pNat A /\ bytes_seq W K) /\ (yg_mem M /\ yg_in M h) -> A. i A. b (bytes_at M i b -> ~ seq_win A K i) -> h ec. R -> yg_mem (seq_write M A W K) /\ E. k (yg_in (seq_write M A W K) k /\ k ec. yg_and (yg_range yg_all A K W) R)"
			`(exp (exp (iand (Lsyl yg_writeMem (iand ,(fst (up 2)) (Lsyl anrl ,(up 2))))
				,(uses '(c) `(Lsyl (!! yg_mapSome c) ,(fst (up 2)))
					`(Lmpd (La1i (!! yg_joinSet k)) (!! eximd k (exp (Lsyl yg_frAll (iand (iand (iand ,(up 4) ,(at 4 1)) (iand ,(at 4 3) anr)) ,(at 4 2)))))))))))

		# An op with a value in front of the body J, and one without: what it does to a memory in which the ghosts Q are true
		(def F local yg_letCan ((P L F G class) (m set) (dummy e v u set)) wff #"E. e E. v E. u (yb_op P L F G m v u e /\ ~ v = mz)")
		(def F local yg_doCan ((P L F G class) (m set) (dummy e v u set)) wff #"E. e E. v E. u (yb_op P L F G m v u e /\ v = mz)")
		(theorem F yg_letCanI ((P L F G class) (m set) (bound e v u set)) #"yb_op P L F G m v u e /\ ~ v = mz -> yg_letCan P L F G m" (ex '(e v u) 'Lid))
		(theorem F yg_doCanI ((P L F G class) (m set) (bound e v u set)) #"yb_op P L F G m v u e /\ v = mz -> yg_doCan P L F G m" (ex '(e v u) 'Lid))
		(def F local yg_letRuns ((P L class) (k set) (Q G X F J class) (dummy m h e v u set)) wff
			#"A. m A. h ((yg_mem m /\ yg_in m h) /\ h ec. Q -> yg_letCan P L F G m /\ A. e A. v A. u (yb_op P L F G m v u e /\ ~ v = mz -> yg_safe P L k u (yb_set G X v) J))")
		(def F local yg_doRuns ((P L class) (k set) (Q G F J class) (dummy m h e v u set)) wff
			#"A. m A. h ((yg_mem m /\ yg_in m h) /\ h ec. Q -> yg_doCan P L F G m /\ A. e A. v A. u (yb_op P L F G m v u e /\ v = mz -> yg_safe P L k u G J))")
		(theorem F yg_letAt ((P L Q G X F J class) (k set) (bound m h e v u set))
			#"yg_letRuns P L k Q G X F J -> (yg_mem m /\ yg_in m h) /\ h ec. Q -> E. e E. v E. u (yb_op P L F G m v u e /\ ~ v = mz) /\ A. e A. v A. u (yb_op P L F G m v u e /\ ~ v = mz -> yg_safe P L k u (yb_set G X v) J)"
			'(Lsyl (!! eal h) (!! eal m)))
		(theorem F yg_doAt ((P L Q G F J class) (k set) (bound m h e v u set))
			#"yg_doRuns P L k Q G F J -> (yg_mem m /\ yg_in m h) /\ h ec. Q -> E. e E. v E. u (yb_op P L F G m v u e /\ v = mz) /\ A. e A. v A. u (yb_op P L F G m v u e /\ v = mz -> yg_safe P L k u G J)"
			'(Lsyl (!! eal h) (!! eal m)))
		(define (runs at-lem) `(sylc (!! ,at-lem m h e v u) (Lsyl anr anl) anr))
		(define (op-steps at-lem step state)
			`(!! yg_okBy k n m h e r q anl
				,(uses '(e v u) (fst (runs at-lem)) `(!! opsUse p (La1i ,(pS V state)) (Lsyl (!! yg_someP q yg_setS) (Lsyl (bi2i (!! ,@step e v u))
					,(ex '(e v u) `(iand anr ,(at 2 1)))))))
				,(uses '(d v u) `(Lsyl (bi1i (!! ,@step d v u)) anr)
					`(sylc yg_safeOf
						(Lmpd (Lsyl anr anr) (Lsyl (!! eal u) (Lsyl (!! eal v) (Lsyl (!! eal d) (Lsyl (Lsyl anr (sylc (!! ,at-lem m h d v u) (Lsyl anr anl) anr)) ,(up 3))))))
						(Lsyl (yg_second ,V ,state) (iand ,(at 3 1) (Lsyl anl anr)))))))
		(theorem F yg_letSets ((P L Q class) (bound k n g x f j set))
			#"(finiteNat k /\ zSucc k n) /\ yg_letRuns P L k Q g x f j -> yg_ok P L n Q g (yb_let x f j)"
			(op-steps 'yg_letAt '(yb_stepLet m g x f j) (pS V 'yg_putSet V)))
		(theorem F yg_doSets ((P L Q class) (bound k n g f j set))
			#"(finiteNat k /\ zSucc k n) /\ yg_doRuns P L k Q g f j -> yg_ok P L n Q g (yb_do f j)"
			(op-steps 'yg_doAt '(yb_stepDo m g f j) (pS V V V)))
		(theorem F yg_letRunsC ((P L Q class) (k set) (G X F J G2 X2 F2 J2 class))
			#"((G = G2 /\ X = X2) /\ F = F2) /\ J = J2 -> (yg_letRuns P L k Q G X F J <-> yg_letRuns P L k Q G2 X2 F2 J2)" (proof (by congr)))
		(theorem F yg_doRunsC ((P L Q class) (k set) (G F J G2 F2 J2 class))
			#"(G = G2 /\ F = F2) /\ J = J2 -> (yg_doRuns P L k Q G F J <-> yg_doRuns P L k Q G2 F2 J2)" (proof (by congr)))
		(theorem F yg_doOkC ((P L Q class) (n set) (G F J G2 F2 J2 class))
			#"(G = G2 /\ F = F2) /\ J = J2 -> (yg_ok P L n Q G (yb_do F J) <-> yg_ok P L n Q G2 (yb_do F2 J2))" (proof (by congr)))
		(theorem F yg_letBy ((P L Q G X F J class) (bound k n set))
			#"((yg_set G /\ yg_set X) /\ (yg_set F /\ yg_set J)) /\ ((finiteNat k /\ zSucc k n) /\ yg_letRuns P L k Q G X F J) -> yg_ok P L n Q G (yb_let X F J)"
			(let ((eqs `(iand (iand (iand ,(at 4 1) ,(at 4 2)) ,(at 4 3)) ,(at 4 4))))
				`(!! opsUse g ,(sel 'anl 'anl 'anl) (!! opsUse x ,(sel (up 1) 'anl 'anl 'anr) (!! opsUse f ,(sel (up 2) 'anl 'anr 'anl) (!! opsUse j ,(sel (up 3) 'anl 'anr 'anr)
					(mpbid (Lsyl yg_leOkC ,eqs) (Lsyl (!! yg_letSets k n g x f j) (iand ,(sel (up 4) 'anr 'anl) (mpbird (Lsyl yg_letRunsC ,eqs) ,(sel (up 4) 'anr 'anr)))))))))))
		(theorem F yg_doBy ((P L Q G F J class) (bound k n set))
			#"(yg_set G /\ (yg_set F /\ yg_set J)) /\ ((finiteNat k /\ zSucc k n) /\ yg_doRuns P L k Q G F J) -> yg_ok P L n Q G (yb_do F J)"
			(let ((eqs `(iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))))
				`(!! opsUse g ,(sel 'anl 'anl) (!! opsUse f ,(sel (up 1) 'anl 'anr 'anl) (!! opsUse j ,(sel (up 2) 'anl 'anr 'anr)
					(mpbid (Lsyl yg_doOkC ,eqs) (Lsyl (!! yg_doSets k n g f j) (iand ,(sel (up 3) 'anr 'anl) (mpbird (Lsyl yg_doRunsC ,eqs) ,(sel (up 3) 'anr 'anr))))))))))
		(theorem F yg_atSame ((G T X class) (a x set)) #"yg_set X /\ (yg_env G /\ (yb_at G a T x /\ yb_at G a T X)) -> x = X"
			'(!! opsUse y anl (mEqTrd (Lsyl yg_envU (iand (Lsyl anrl anl) (iand (Lsyl anl (Lsyl anrr anl)) (mpbird (Lsyl yg_atV anr) (Lsyl anr (Lsyl anrr anl)))))) anr)))
		(theorem F yg_atPut ((G A B T X Y class)) #"A = B /\ X = Y -> (yb_at G A T X <-> yb_at G B T Y)" (proof (by congr)))
		(theorem F yg_safeC ((P L M M2 G G2 J class) (k set)) #"M = M2 /\ G = G2 -> (yg_safe P L k M G J <-> yg_safe P L k M2 G2 J)" (proof (by congr)))

		# The map of new octets
		(theorem F yg_errSome ((bound r set)) #"E. r linux_amd64_error r"
			(let ((last (- (expt 2 64) 1)))
				(named `(ax_mp ,(n last) (!! eximi r (iand (mpbird bNatCong (La1i ,(bkM-nat last)))
					(Lmpd (La1i ,(n 1)) (!! eximd e (exp (iand (iand
						(iand (bytes_catFin (La1i ,(bkM-nat 1)) (opsSym anr)) (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 1 4096))))
						(mpbird (Lsyl ordLtCongR anr) (La1i ,(bkM-lt 0 1))))
						(mEqTrd (Lsyl Taddeq2 anr) (mEqTrd (Lsyl Taddeq1 anl) (La1i ,(bkM-add last 1))))))))))))))
		(theorem F yg_mapErr ((M C R N class)) #"linux_amd64_error R /\ N = M -> linux_amd64_mmapRel M C R N" (named 'orl))
		(theorem F yg_mapCases ((M C R N class))
			#"linux_amd64_mmapRel M C R N -> linux_amd64_error R /\ N = M \/ (pNat R /\ ~ paLT u800000000000 (pAdd R C)) /\ (yg_unmapped M R C /\ N = seq_write M R (seq_rep mz C) C)"
			(named 'Lid))
		(def F local yg_ifErr ((P L class) (k set) (R G V J class) (dummy r set)) wff
			#"A. r (linux_amd64_error r -> yg_ok P L k R (yb_set G V (pr (yb_bv u40) r)) J)")
		(def F local yg_ifNew ((P L class) (k set) (R G V C J class) (dummy r set)) wff
			#"A. r (pNat r /\ ~ paLT u800000000000 (pAdd r C) -> yg_ok P L k (yg_and (yg_range yg_all r C (seq_rep mz C)) R) (yb_set G V (pr (yb_bv u40) r)) J)")
		(theorem F yg_errLess ((P L R G V J class) (bound k n set)) #"finiteNat k /\ zSucc k n -> yg_ifErr P L n R G V J -> yg_ifErr P L k R G V J"
			(named '(exp (!! iald r (exp (sylc (!! yg_okLess k n) anll (Lmpd anr (Lsyl (!! eal r) anlr))))))))
		(theorem F yg_newLess ((P L R G V C J class) (bound k n set)) #"finiteNat k /\ zSucc k n -> yg_ifNew P L n R G V C J -> yg_ifNew P L k R G V C J"
			(named '(exp (!! iald r (exp (sylc (!! yg_okLess k n) anll (Lmpd anr (Lsyl (!! eal r) anlr))))))))
		(theorem F yg_repC ((X Y N class)) #"X = Y -> (bytes_seq (seq_rep X N) N <-> bytes_seq (seq_rep Y N) N)" (proof (by congr)))
		(theorem F yg_zeros ((N class)) #"pNat N -> bytes_seq (seq_rep mz N) N"
			`(!! opsUse z (La1i emptySet) (mpbid (Lsyl yg_repC (Lsyl mZeroBridge anr)) (Lsyl (bi2i seq_bytes) (sylc seq_repSeq anl (Lsyl (bi2i seq_octetsAt)
				(lit_belowRep (La1i pZeroNat) (La1i yw_pos8) (Lsyl mZeroBridge anr))))))))
		(def F local yg_mmH ((P L class) (k set) (R G V Y C J class)) wff
			#"((yg_env G /\ yg_set Y) /\ (yb_at G Y (yb_bv u40) C /\ pNat C)) /\ (yg_ifErr P L k R G V J /\ yg_ifNew P L k R G V C J)")
		(theorem F yg_mmErr ((P L R G V Y C J class) (k set) (bound r set)) #"yg_mmH P L k R G V Y C J -> linux_amd64_error r -> yg_ok P L k R (yb_set G V (pr (yb_bv u40) r)) J"
			(named '(Lsyl (!! eal r) anrl)))
		(theorem F yg_mmNew ((P L R G V Y C J class) (k set) (bound r set))
			#"yg_mmH P L k R G V Y C J -> pNat r /\ ~ paLT u800000000000 (pAdd r C) -> yg_ok P L k (yg_and (yg_range yg_all r C (seq_rep mz C)) R) (yb_set G V (pr (yb_bv u40) r)) J"
			(named '(Lsyl (!! eal r) anrr)))
		(theorem F yg_mmapC ((M C D R N class)) #"C = D -> (linux_amd64_mmapRel M C R N <-> linux_amd64_mmapRel M D R N)" (proof (by congr)))
		# BODY with what F says of a memory and with a piece `l` of it, for F of the form P /\ E. l Q
		(define (with-piece f body) (note (fst f) (uses '(l) `(Lsyl ,(snd f) anl) body)))
		(define any-word (pS (pS (n 0) (n 64)) V))
		(theorem F yg_mmRuns ((P L R G V Y C J class) (k set)) #"yg_mmH P L k R G V Y C J -> yg_letRuns P L k R G V (linux_amd64_mmap Y) J"
			(lets
				((env (λ (d) (sel (up d) 'anl 'anl 'anl 'anl))) (set-y (λ (d) (sel (up d) 'anl 'anl 'anl 'anr)))
					(at-y (λ (d) (sel (up d) 'anl 'anl 'anr 'anl))) (nat-c (λ (d) (sel (up d) 'anl 'anl 'anr 'anr)))
					(name (λ (d p) `(mpbid (Lsyl yg_opC (Lsyl yg_mmapEq ,(at d 1))) ,p)))
					(some `(!! opsUse y ,(set-y 0) (!! opsUse c (Lsyl yg_natSet ,(nat-c 1)) (!! opsUse r (La1i (!! yg_errSome r))
						(!! opsUse v (La1i ,any-word) (!! opsUse e (La1i ,(n 0)) (!! opsUse u (La1i yg_setS) (Lsyl (!! yg_letCanI e v u) (iand
							,(name 6 `(Lsyl (bi2i (!! yb_opMmap y c r)) (iand ,(at 6 5) ,(ex '(c r) `(iand
								(mpbird (Lsyl yg_atPut (iand ,(at 6 1) ,(at 6 2))) ,(at-y 6))
								(iand (Lsyl yg_mapErr (iand ,(at 6 3) ,(at 6 6))) ,(at 6 4)))))))
							(mpbird (noteqd (Lsyl Teqeq1 ,(at 6 4))) (La1i (ax_mp ,(pS (n 0) (n 64)) yg_prNe))))))))))))
					(ok (λ (d) (sel (up d) 'anl))) (mem (λ (d) (sel (up d) 'anr 'anl))) (true (λ (d) (sel (up d) 'anr 'anr)))
					# 1: the step, 2: y, 3: the parts of the op, 4: its relation for C, 5: the case
					(value `(Lsyl yg_setC ,(sel (at 5 3) 'anr 'anr)))
					(next (uses '(c r) `(Lsyl anr (Lsyl (bi1i (!! yb_opMmap y c r)) (mpbird (Lsyl yg_opC (Lsyl yg_mmapEq anr)) ,(fst (at 2 1)))))
						(note `(mpbid (Lsyl yg_mmapC (Lsyl yg_atSame (iand (Lsyl yg_natSet ,(nat-c 3)) (iand ,(env 3) (iand ,(fst 'anr)
								(mpbird (Lsyl yg_atPut (iand ,(at 3 2) (La1i mEqId))) ,(at-y 3))))))) ,(sel 'anr 'anr 'anl))
							(split '(Lsyl yg_mapCases anr)
								`(mpbird (Lsyl yg_safeC (iand ,(snd 'anr) ,value)) (sylc (!! yg_okAt m h) (Lmpd ,(fst 'anr) (Lsyl (!! yg_mmErr r) ,(ok 5))) (iand ,(mem 5) ,(true 5))))
								(with-piece `(Lmpd ,(true 5) (Lmpd ,(sel 'anr 'anr 'anl) (Lsyl (!! yg_freshRange i b l) (iand (iand ,(sel 'anr 'anl 'anl) (Lsyl yg_zeros ,(nat-c 5))) ,(mem 5)))))
									`(mpbird (Lsyl yg_safeC (iand (La1i mEqId) (Lsyl ,value ,(up 2)))) (sylc (!! yg_okAt u l)
										(Lmpd ,(fst (at 3 1)) (Lsyl (!! yg_mmNew r) ,(ok 7)))
										(iand (mpbird (Lsyl yg_afterC ,(sel (at 3 1) 'anr 'anr)) (iand ,(at 3 2) ,(fst 'anr))) ,(snd 'anr))))))))))
				(named `(!! iald m (!! iald h (exp (iand ,some (!! iald e (!! iald v (!! iald u (exp (!! opsUse y ,(set-y 1) ,next))))))))))))
		(theorem F yg_mmapSet ((A class)) #"yg_set A -> yg_set (linux_amd64_mmap A)" '(Lsyl yg_prSet yg_prSet))
		(theorem F yg_mmapOk ((P L R G V Y C J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set V /\ (yg_set Y /\ yg_set J)) -> yb_at G Y (yb_bv u40) C /\ pNat C -> yg_ifErr P L n R G V J -> yg_ifNew P L n R G V C J -> yg_ok P L n R G (yb_let V (linux_amd64_mmap Y) J)"
			(lets
				((sets (at 5 1)) (less (λ (i) `(sylc (,(if (= i 3) 'yg_errLess 'yg_newLess)) anr ,(at 5 i)))))
				`(exp (exp (exp (exp (!! yg_okPred n k an4l (Lsyl (!! yg_letBy k n) (iand
					(iand (iand (Lsyl yg_envIs ,(fst sets)) ,(sel sets 'anr 'anl)) (iand (Lsyl yg_mmapSet ,(sel sets 'anr 'anr 'anl)) ,(sel sets 'anr 'anr 'anr)))
					(iand anr (Lsyl yg_mmRuns (iand (iand (iand ,(fst sets) ,(sel sets 'anr 'anr 'anl)) ,(at 5 2)) (iand ,(less 3) ,(less 4))))))))))))))
		(theorem F pub yg_okMmap ((P L R G V Y C J class) (bound n r set))
			#"finiteNat n -> yg_env G /\ (yg_set V /\ (yg_set Y /\ yg_set J)) -> yb_at G Y (yb_bv u40) C /\ pNat C -> A. r (linux_amd64_error r -> yg_ok P L n R (yb_set G V (pr (yb_bv u40) r)) J) -> A. r (pNat r /\ ~ paLT u800000000000 (pAdd r C) -> yg_ok P L n (yg_and (yg_range yg_all r C (seq_rep mz C)) R) (yb_set G V (pr (yb_bv u40) r)) J) -> yg_ok P L n R G (yb_let V (linux_amd64_mmap Y) J)"
			'(!! yg_mmapOk n))

		# To forget a range
		(def F local yg_ifAny ((P L class) (k set) (R A K G J class) (dummy w set)) wff
			#"A. w (bytes_seq w K -> yg_ok P L k (yg_and (yg_range yg_all A K w) R) G J)")
		(theorem F yg_anyLess ((P L R A K G J class) (bound k n set)) #"finiteNat k /\ zSucc k n -> yg_ifAny P L n R A K G J -> yg_ifAny P L k R A K G J"
			(named '(exp (!! iald w (exp (sylc (!! yg_okLess k n) anll (Lmpd anr (Lsyl (!! eal w) anlr))))))))
		(def F local yg_fgH ((P L class) (k set) (R A K G Y Z J class)) wff
			#"((yg_env G /\ (yg_set Y /\ yg_set Z)) /\ ((yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv u40) K) /\ (pNat A /\ pNat K))) /\ yg_ifAny P L k R A K G J")
		(theorem F yg_fgOk ((P L R A K G Y Z J class) (k set) (bound w set)) #"yg_fgH P L k R A K G Y Z J -> bytes_seq w K -> yg_ok P L k (yg_and (yg_range yg_all A K w) R) G J"
			(named '(Lsyl (!! eal w) anr)))
		(theorem F yg_forgetC2 ((M A K N A2 K2 class)) #"A = A2 /\ K = K2 -> (mem_raw_forgetRel M A K N <-> mem_raw_forgetRel M A2 K2 N)" (proof (by congr)))
		(theorem F yg_seqC2 ((V W K class)) #"V = W -> (bytes_seq V K <-> bytes_seq W K)" (proof (by congr)))
		(theorem F yg_overC ((M A V W K class)) #"V = W -> seq_write M A V K = seq_write M A W K" (proof (by congr)))
		(theorem F yg_fgRuns ((P L R A K W G Y Z J class) (k set))
			#"bytes_seq W K /\ yg_fgH P L k R A K G Y Z J -> yg_doRuns P L k (yg_and (yg_range yg_all A K W) R) G (mem_raw_forget Y Z) J"
			(lets
				((all (λ (d) (sel (up d) 'anl 'anr))) (seq (λ (d) (sel (up d) 'anl 'anl))) (env (λ (d) (sel (all d) 'anl 'anl 'anl)))
					(set-y (λ (d) (sel (all d) 'anl 'anl 'anr 'anl))) (set-z (λ (d) (sel (all d) 'anl 'anl 'anr 'anr)))
					(at-y (λ (d) (sel (all d) 'anl 'anr 'anl 'anl))) (at-z (λ (d) (sel (all d) 'anl 'anr 'anl 'anr)))
					(nat-a (λ (d) (sel (all d) 'anl 'anr 'anr 'anl))) (nat-k (λ (d) (sel (all d) 'anl 'anr 'anr 'anr)))
					(mem (λ (d) (sel (up d) 'anr 'anl))) (true (λ (d) (sel (up d) 'anr 'anr)))
					(some `(!! opsUse y ,(set-y 0) (!! opsUse z ,(set-z 1) (!! opsUse a (Lsyl yg_natSet ,(nat-a 2)) (!! opsUse c (Lsyl yg_natSet ,(nat-k 3))
						(!! opsUse w (Lsyl bytes_materialize ,(seq 4)) ,(note `(mpbird (Lsyl yg_seqC2 anr) ,(seq 5))
							`(!! opsUse u (sylc yg_writeSet (La1i yg_setS) (iand ,(nat-a 6) anr)) (!! opsUse v (La1i ,(n 0)) (!! opsUse e (La1i ,(n 0)) (Lsyl (!! yg_doCanI e v u) (iand
								(mpbid (Lsyl yg_opC (Lsyl yg_forgetEq (iand ,(at 9 1) ,(at 9 2)))) (Lsyl (bi2i (!! yb_opForget y z a c)) (iand anr ,(ex '(a c) `(iand
									(mpbird (Lsyl yg_atPut (iand ,(at 9 1) ,(at 9 3))) ,(at-y 9)) (iand (mpbird (Lsyl yg_atPut (iand ,(at 9 2) ,(at 9 4))) ,(at-z 9)) (iand
										(mpbird (Lsyl yg_forgetC2 (iand ,(at 9 3) ,(at 9 4))) (iand
											(mpbird (Lsyl yg_seqC2 (Lmpd ,(true 9) (Lsyl yg_loadRange (iand (iand (iand ,(nat-a 9) (La1i yg_allShare)) ,(seq 9)) ,(mem 9))))) ,(seq 9))
											(Lsyl (!! iex w) (iand ,(at 9 6) ,(at 9 7)))))
										,(at 9 8))))))))
								,(at 9 8)))))))))))))
					# 1: the step, 2 and 3: the names, 4: the parts of the op, 5: its relation for A and K, 6: the octets
					(same (λ (i nat known) `(Lsyl yg_atSame (iand (Lsyl yg_natSet ,nat) (iand ,(env 4) (iand ,(if (= i 2) (fst 'anr) (sel 'anr 'anr 'anl)) (mpbird (Lsyl yg_atPut (iand ,(at 4 i) (La1i mEqId))) ,known)))))))
					(next (uses '(a c) `(Lsyl anr (Lsyl (bi1i (!! yb_opForget y z a c)) (mpbird (Lsyl yg_opC (Lsyl yg_forgetEq (iand anlr anr))) ,(fst (at 3 1)))))
						(note `(mpbid (Lsyl yg_forgetC2 (iand ,(same 2 (nat-a 4) (at-y 4)) ,(same 3 (nat-k 4) (at-z 4)))) ,(sel 'anr 'anr 'anr 'anl))
							(uses '(w) (snd 'anr) (with-piece `(Lmpd ,(true 6) (Lsyl (!! yg_storeRange l) (iand (iand ,(nat-a 6) (iand ,(seq 6) ,(fst 'anr))) ,(mem 6))))
								`(sylc (!! yg_okAt u l) (Lmpd ,(fst (at 3 1)) (Lsyl (!! yg_fgOk w) ,(all 8)))
									(iand (mpbird (Lsyl yg_afterC ,(snd (at 3 1))) (iand ,(at 3 2) ,(fst 'anr))) ,(snd 'anr)))))))))
				(named `(!! iald m (!! iald h (exp (iand ,some (!! iald e (!! iald v (!! iald u (exp (!! opsUse y ,(set-y 1) (!! opsUse z ,(set-z 2) ,next)))))))))))))
		(theorem F yg_forgetSet ((A B class)) #"yg_set A /\ yg_set B -> yg_set (mem_raw_forget A B)" '(Lsyl yg_prSet (Lsyl yg_prSet (!! yg_prSetS a b p))))
		(theorem F yg_forgetOk ((P L A K W R G Y Z J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set Y /\ (yg_set Z /\ yg_set J)) -> (yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv u40) K) /\ (pNat A /\ bytes_seq W K) -> yg_ifAny P L n R A K G J -> yg_ok P L n (yg_and (yg_range yg_all A K W) R) G (yb_do (mem_raw_forget Y Z) J)"
			(lets
				((sets (at 4 1)) (ats (at 4 2)) (names `(iand ,(sel sets 'anr 'anl) ,(sel sets 'anr 'anr 'anl))) (seq (sel ats 'anr 'anr)))
				`(exp (exp (exp (!! yg_okPred n k an3l (Lsyl (!! yg_doBy k n) (iand
					(iand (Lsyl yg_envIs ,(fst sets)) (iand (Lsyl yg_forgetSet ,names) ,(sel sets 'anr 'anr 'anr)))
					(iand anr (Lsyl yg_fgRuns (iand ,seq (iand
						(iand (iand ,(fst sets) ,names) (iand ,(fst ats) (iand ,(sel ats 'anr 'anl) (Lsyl bytes_nat ,seq))))
						(sylc yg_anyLess anr ,(at 4 3))))))))))))))
		(theorem F pub yg_okForgetRange ((P L A K W R G Y Z J class) (bound n w set))
			#"finiteNat n -> yg_env G /\ (yg_set Y /\ (yg_set Z /\ yg_set J)) -> (yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv u40) K) /\ (pNat A /\ bytes_seq W K) -> A. w (bytes_seq w K -> yg_ok P L n (yg_and (yg_range yg_all A K w) R) G J) -> yg_ok P L n (yg_and (yg_range yg_all A K W) R) G (yb_do (mem_raw_forget Y Z) J)"
			'(!! yg_forgetOk n))
		(theorem F yg_andLast ((P Q class)) #"sp_le (yg_and P Q) (yg_and Q P)" 'sp_comm)
		(theorem F pub yg_okForget ((P L A K W R G Y Z J class) (bound n set))
			#"finiteNat n -> yg_env G /\ (yg_set Y /\ (yg_set Z /\ yg_set J)) -> (yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv u40) K) /\ (pNat A /\ bytes_seq W K) -> yg_ok P L n R G J -> yg_ok P L n (yg_and (yg_range yg_all A K W) R) G (yb_do (mem_raw_forget Y Z) J)"
			(named `(exp (exp (exp (Lmpd (!! iald w (a1d (sylc yg_okLe (La1i yg_andLast) (Lsyl yg_okDrop anr)))) (Lmpd anlr (Lmpd ,(at 3 1) (Lsyl (!! yg_okForgetRange n w) an3l)))))))))

		# A comparison of 2 words
		(def F local yg_less ((X Y Z class)) wff #"paLT X Y /\ Z = u1 \/ ~ paLT X Y /\ Z = mz")
		(theorem F yg_lessIs ((X Y Z V class)) #"yg_less X Y Z -> (paLT X Y /\ V = pr (yb_bv u1) u1 \/ ~ paLT X Y /\ V = pr (yb_bv u1) mz <-> V = pr (yb_bv u1) Z)"
			(let ((same '(mEqTrd (Lsyl anr anr) (Lsyl yg_prEq2 (opsSym (Lsyl anr anlr))))) (back '(iand (Lsyl anl anr) (mEqTrd anlr (Lsyl yg_prEq2 (Lsyl anr anr))))))
				`(ibid
					(exp ,(split 'anr
						(split 'anll `(mEqTrd (Lsyl anr anlr) (Lsyl yg_prEq2 (opsSym (Lsyl anr anr)))) '(sylc absurd (Lsyl anl anr) (Lsyl anl anlr)))
						(split 'anll '(sylc absurd (Lsyl anl anlr) (Lsyl anl anr)) `(mEqTrd (Lsyl anr anlr) (Lsyl yg_prEq2 (opsSym (Lsyl anr anr)))))))
					(exp ,(split 'anl `(orld ,back) `(orrd ,back))))))
		(theorem F yg_lessSet ((X Y Z class)) #"yg_less X Y Z -> yg_set Z"
			`(eori (!! opsUse c (La1i ,(n 1)) (Lsyl (!! iex c) (mEqTrd anr (opsSym (Lsyl anr anl))))) (!! opsUse c (La1i ,(n 0)) (Lsyl (!! iex c) (mEqTrd anr (opsSym (Lsyl anr anl)))))))
		(theorem F yg_lessC ((X Y X2 Y2 V class)) #"X = X2 /\ Y = Y2 -> (paLT X Y /\ V = pr (yb_bv u1) u1 \/ ~ paLT X Y /\ V = pr (yb_bv u1) mz <-> paLT X2 Y2 /\ V = pr (yb_bv u1) u1 \/ ~ paLT X2 Y2 /\ V = pr (yb_bv u1) mz)"
			(proof (by congr)))
		# A name has 1 value, whatever width is asked for
		(theorem F yg_atAny ((G X class) (a w x set)) #"yg_set X /\ (yg_env G /\ (yb_at G a (yb_bv w) x /\ yb_at G a (yb_bv u40) X)) -> x = X"
			`(!! opsUse y anl (!! opsUse s (La1i ,(pS (pS (n 0) V) V)) (!! opsUse t (La1i ,any-word) (mEqTrd
				,(snd `(yg_prInjD ,(pS (n 0) V) ,V ,(pS (n 0) (n 64)) ,V (mEqTrd (opsSym ,(at 3 2)) (mEqTrd
					(Lmpd (sylc yg_elL (Lsyl yg_prEq2 (mEqTrd (Lsyl yg_prEq2 (opsSym ,(at 3 1))) (opsSym ,(at 3 3)))) ,(sel (up 3) 'anr 'anr 'anr))
						(Lmpd (sylc yg_elL (Lsyl yg_prEq2 (opsSym ,(at 3 2))) ,(sel (up 3) 'anr 'anr 'anl)) (Lsyl yg_envAt ,(sel (up 3) 'anr 'anl))))
					,(at 3 3)))))
				,(at 3 1))))))
		(theorem F yg_atWide ((G A W X Y class)) #"W = u40 /\ X = Y -> (yb_at G A (yb_bv W) X <-> yb_at G A (yb_bv u40) Y)" (proof (by congr)))
		(theorem F yg_ltusI ((G V class) (a b set) (bound w x y set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (paLT x y /\ V = pr (yb_bv u1) u1 \/ ~ paLT x y /\ V = pr (yb_bv u1) mz) -> yg_ltus G V a b"
			(ex '(w x y) 'Lid))
		(def F local yg_ltuH ((G X Y Z class) (a b set)) wff
			#"(yg_env G /\ (yg_set X /\ yg_set Y)) /\ ((yb_at G a (yb_bv u40) X /\ yb_at G b (yb_bv u40) Y) /\ yg_less X Y Z)")
		(theorem F yg_ltusOut ((G X Y Z V class) (a b set)) #"yg_ltuH G X Y Z a b /\ yg_ltus G V a b -> V = pr (yb_bv u1) Z"
			(let ((h '(Lsyl anl anl)))
				(uses '(w x y) 'anr `(mpbid (Lsyl yg_lessIs ,(sel h 'anr 'anr)) (mpbid (Lsyl yg_lessC (iand
					(Lsyl yg_atAny (iand ,(sel h 'anl 'anr 'anl) (iand ,(sel h 'anl 'anl) (iand ,(sel 'anr 'anl 'anl) ,(sel h 'anr 'anl 'anl)))))
					(Lsyl yg_atAny (iand ,(sel h 'anl 'anr 'anr) (iand ,(sel h 'anl 'anl) (iand ,(sel 'anr 'anl 'anr) ,(sel h 'anr 'anl 'anr)))))))
					,(snd 'anr))))))
		(theorem F yg_ltusIn ((G X Y Z V class) (a b set)) #"yg_ltuH G X Y Z a b /\ V = pr (yb_bv u1) Z -> yg_ltus G V a b"
			(let ((h (up 4)))
				`(!! opsUse w (La1i ,(n 64)) (!! opsUse x ,(sel (up 2) 'anl 'anr 'anl) (!! opsUse y ,(sel (up 3) 'anl 'anr 'anr) (Lsyl (!! yg_ltusI w x y) (iand
					(iand (mpbird (Lsyl yg_atWide (iand ,(at 3 1) ,(at 3 2))) ,(sel h 'anr 'anl 'anl)) (mpbird (Lsyl yg_atWide (iand ,(at 3 1) ,(at 3 3))) ,(sel h 'anr 'anl 'anr)))
					(mpbird (Lsyl yg_lessC (iand ,(at 3 2) ,(at 3 3))) (mpbird (Lsyl yg_lessIs ,(sel h 'anr 'anr)) ,(at 4 1))))))))))
		(theorem F yg_ltuSets ((P L G X Y Z class) (bound a b set)) #"yg_ltuH G X Y Z a b -> yg_gives P L G (yb_ltu a b) (yg_just (pr (yb_bv u1) Z))"
			(named `(iand (iand
					(!! opsUse w (Lsyl yg_prSet (Lsyl yg_lessSet anrr)) (!! put v (exp (Lsyl (bi2i yg_justAt) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr))))))
					(!! iald v (exp (mpbird (noteqd (Lsyl Teqeq1 (Lsyl (bi1i yg_justAt) anr))) (La1i (ax_mp ,(pS (n 0) (n 1)) yg_prNe))))))
				(!! iald m (!! iald v (!! iald u (!! iald e (bitrd (La1i (!! yb_opLtu a b w x y)) (aneq2d (aneq2d
					(ibid (exp (Lsyl (bi2i yg_justAt) yg_ltusOut)) (exp (Lsyl yg_ltusIn (iand anl (Lsyl (bi1i yg_justAt) anr)))))))))))))))
		(theorem F yg_ltuGoalC ((P L G A B A2 B2 Z class))
			#"A = A2 /\ B = B2 -> (yg_gives P L G (yb_ltu A B) (yg_just (pr (yb_bv u1) Z)) <-> yg_gives P L G (yb_ltu A2 B2) (yg_just (pr (yb_bv u1) Z)))" (proof (by congr)))
		(theorem F yg_atsC ((G A B A2 B2 X Y class)) #"A = A2 /\ B = B2 -> (yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y <-> yb_at G A2 (yb_bv u40) X /\ yb_at G B2 (yb_bv u40) Y)"
			(proof (by congr)))
		(theorem F pub yg_givesLtu ((P L G A B X Y Z class))
			#"yg_env G /\ ((yg_set A /\ yg_set B) /\ (yg_set X /\ yg_set Y)) -> yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> paLT X Y /\ Z = u1 \/ ~ paLT X Y /\ Z = mz -> yg_gives P L G (yb_ltu A B) (yg_just (pr (yb_bv u1) Z))"
			(let ((sets (sel (up 4) 'anl 'anl)) (eqs `(iand ,(at 2 1) ,(at 2 2))))
				`(exp (exp (!! opsUse a ,(sel (up 2) 'anr 'anl 'anl) (!! opsUse b ,(sel (up 3) 'anr 'anl 'anr) (mpbid (Lsyl yg_ltuGoalC ,eqs) (Lsyl (!! yg_ltuSets a b) (iand
					(iand ,(sel (up 4) 'anl) ,(sel (up 4) 'anr 'anr)) (iand (mpbird (Lsyl yg_atsC ,eqs) ,(at 4 1)) ,(at 4 2)))))))))))

		# Zeros
		(theorem F yg_remC ((Q R M B class)) #"Q = R -> (paRem Q M B <-> paRem R M B)" (proof (by congr)))
		(theorem F yg_zeroDiv ((i set) (bound z c p set)) #"(zEmpty z /\ (finiteNat c /\ word_power word_mod8 i c)) /\ p = z -> word_div z c p"
			(let ((zero `(mEqTrd anr (Lsyl mZeroBridge ,(sel 'anl 'anl 'anl)))) (p-zero `(mEqTrd ,(at 2 1) (Lsyl mZeroBridge ,(sel 'anl 'anl 'anl)))) (pow (sel 'anl 'anl 'anr)))
				(let ((fin-r `(bytes_catFin (La1i pZeroNat) (opsSym ,zero))))
					`(!! opsUse r (La1i yg_setS) (Lsyl (!! iex r) (iand (iand ,fin-r (mpbird (Lsyl word_ltCongL ,zero) (Lsyl yw_posPow ,(snd pow))))
						(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq1 ,p-zero) (Dmul01 (Lsyl indNatCv ,(fst pow))))) (mEqTrd (Dadd01 (Lsyl indNatCv ,fin-r)) anr))))))))
		(theorem F yg_zeroOctet ((bound i z set)) #"zEmpty z /\ finiteNat i -> word_octet z i z"
			(lets
				((zero (λ (d) `(Lsyl mZeroBridge ,(sel (up d) 'anl)))) (fin (λ (d) `(Lsyl finiteZero ,(sel (up d) 'anl))))
					(below '(lit_belowRep (La1i pZeroNat) (La1i yw_pos8) (Lsyl mZeroBridge anll))))
				`(casesd
					(exp (Lmpd ,below (Lsyl word_octetZero anr)))
					(exp ,(uses '(c) `(Lsyl (ax_mp word_mod8Nat word_powerFiniteTotal) ,(snd 'anl))
						(let ((zq (zero 3)))
							`(!! opsUse p (La1i yg_setS) (iand (iand (iand ,(fin 3) ,(snd (up 3))) ,(fin 3)) (orrd (iand ,(at 3 1) ,(ex '(c p) `(iand
								(iand (iand (iand ,(fst (at 3 2)) (bytes_catFin (La1i pZeroNat) (opsSym (mEqTrd anr ,zq)))) ,(snd (at 3 2)))
									(Lsyl yg_zeroDiv (iand (iand ,(sel (up 3) 'anl) ,(at 3 2)) anr)))
								(mpbird (Lsyl yg_remC anr) (Lmpd (Lsyl anr (lit_belowRep (La1i pZeroNat) (La1i yw_pos8) ,zq))
									(Lmpd (Lsyl indNatCv ,(fin 3)) (La1i (ax_mp word_mod8Nat word_remSmall)))))))))))))))))
		(theorem F yg_zeroLe ((K class)) #"mem_raw_size K -> seq_rep mz K = mem_raw_le K mz"
			(let ((is-zero '(Lsyl mZeroBridge anr)) (octet '(Lsyl (!! yg_zeroOctet i z) (iand (Lsyl anr anl) (Lsyl anl anrl)))))
				(named `(!! opsUse z (La1i emptySet) (Lmpd
					(!! iald i (!! iald b (bitrd (La1i seq_repAt) (bitrd
							(ibid
								(exp (iand anrl (mpbid (word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl ,is-zero anl) (opsSym anrr)))) ,octet)))
								(exp (iand anrl (mEqTrd (opsSym (Lsyl (bi2i mSetEq) (Lsyl yw_octetOne (iand ,octet anrr)))) (Lsyl ,is-zero anl)))))
						(bicomd (Lsyl yw_leAt ,is-zero))))))
					(sylc bytes_ext (Lsyl yg_zeros (Lsyl yw_sizeNat anl)) (Lsyl yw_leSeq (iand (iand (Lsyl yw_sizeNat anl) (Lsyl finiteZero anr)) ,is-zero))))))))
		(define (zero-bits k)
			`(iani (iani (iani ,(bkM-nat k) ,(bkM-lt 0 k)) ,(if (= k 64) `(ordIrrefl ,(bkM-nat 64)) `(mt (ax_mp ,(bkM-lt k 64) (ax_mp ,(bkM-nat k) ordTrans)) (ordIrrefl ,(bkM-nat k)))))
				(iani pZeroNat (mpbir (ordLtCongR ,(pow2-num k)) ,(bkM-lt 0 (expt 2 k))))))
		(theorem F yg_zeroBits ((K class)) #"mem_raw_size K -> yb_bits (pMul u8 K) mz"
			(let ((side (λ (k) `(mpbird (Lsyl yg_bitsEq (iand (mEqTrd (Lsyl Tmuleq2 Lid) (La1i ,(bkM-mul 8 k))) (La1i mEqId))) (La1i ,(zero-bits (* 8 k)))))))
				`(eori ,(side 1) ,(side 8))))
		(theorem F yg_catZero ((K N class) (bound i b set)) #"bytes_at (bytes_cat (seq_rep mz K) K (seq_rep mz N)) i b -> b = mz"
			(named '(Lsyl (eori (Lsyl anr (bi1i seq_repAt)) (!! eex j (Lsyl (Lsyl anr (bi1i seq_repAt)) anl))) (bi1i (!! bytes_catAt j)))))
		(theorem F yg_repCut ((K N class)) #"pNat K /\ pNat N -> seq_rep mz (pAdd K N) = bytes_cat (seq_rep mz K) K (seq_rep mz N)"
			(let ((seq '(sylc bytes_catSeq (Lsyl yg_zeros anl) (Lsyl yg_zeros anr))))
				(named `(Lmpd
					(!! iald i (!! iald b (ibid
						(exp ,(uses '(c) `(sylc (!! bytes_total i c) (Lsyl ,seq anl) (Lsyl anl (Lsyl (bi1i seq_repAt) anr)))
							'(mpbid (Lsyl edgeR (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl yg_catZero anr) (opsSym (Lsyl (Lsyl anr (bi1i seq_repAt)) anlr))))) anr)))
						(exp (Lsyl (bi2i seq_repAt) (iand (anld (sylc (!! bytes_bound i b) (Lsyl ,seq anl) anr)) (Lsyl yg_catZero anr)))))))
					(sylc bytes_ext (Lsyl yg_zeros (sylc pAddNat anl anr)) ,seq)))))
		(theorem F yg_rangeC ((Q A K V W class) (h set)) #"V = W -> (h ec. yg_range Q A K V <-> h ec. yg_range Q A K W)" (proof (by congr)))
		(theorem F yg_ownZero ((Q A K class)) #"(pNat A /\ ~ paLT word_mod64 (pAdd A K)) /\ mem_raw_size K -> sp_le (yg_range Q A K (seq_rep mz K)) (yg_own Q A K mz)"
			(named '(!! iald h (exp (Lsyl (bi2i yg_ownIs) (iand (Lsyl (iand anl (iand anr (Lsyl yg_zeroBits anr))) anl) (mpbid (Lsyl yg_rangeC (Lsyl yg_zeroLe anlr)) anr)))))))
		(theorem F pub yg_rangeWord ((Q A K N class))
			#"(pNat A /\ ~ paLT word_mod64 (pAdd A K)) /\ (mem_raw_size K /\ pNat N) -> sp_le (yg_range Q A (pAdd K N) (seq_rep mz (pAdd K N))) (yg_and (yg_own Q A K mz) (yg_range Q (pAdd A K) N (seq_rep mz N)))"
			(let ((nat-k '(Lsyl yw_sizeNat anrl)))
				(named `(!! iald h (exp (sylc yg_leIn (Lsyl (sylc sp_mono (Lsyl yg_ownZero (iand anl anrl)) (La1i sp_leId)) anl)
					(sylc yg_leIn (Lsyl (Lsyl yg_rangeCut (iand anll (iand (Lsyl yg_zeros ,nat-k) (Lsyl yg_zeros anrr)))) anl)
						(mpbid (Lsyl yg_rangeC (Lsyl (Lsyl yg_repCut (iand ,nat-k anrr)) anl)) anr))))))))
		(theorem F pub yg_wordRange ((Q A K X N W class))
			#"bytes_seq W N -> sp_le (yg_and (yg_own Q A K X) (yg_range Q (pAdd A K) N W)) (yg_range Q A (pAdd K N) (bytes_cat (mem_raw_le K X) K W))"
			(let ((word '(Lsyl yg_ownWord anr)))
				(named `(!! iald h (exp (sylc yg_leIn (Lsyl yg_rangeCat (iand (Lsyl anll ,word) (iand (Lsyl yg_wordSeq ,word) anl)))
					(sylc yg_leIn (La1i yg_ownLe) anr)))))))
))
