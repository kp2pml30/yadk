# The arguments that have their values: at the end of a spine the source collects them into the list that the stack has
(define-library (frontend sx baseline proof sim-done)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx source tac) the meet at-of ialds)
		(only (frontend sx source good) rule-at rule-mono)
		(only (frontend sx source match) ind-by hyp-in)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) term rule-in spec val-set)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-pats) F) frontend/sx/baseline/proof/sim-pats:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-done"))
		(import-unit F frontend/sx/baseline/proof/sim-pats:F)
		(define V 'xSetS)
		(define any `(La1i ,V))

		# -- The rule

		(define next (term 'm 'smMsSet (λ (is) `(Lsyl Tsuceq ,(is 'j1))) (λ (of) `(Lsyl sksMsSet ,(of 'j1)))))
		(define dones
			`((() #false (0 ,(term 'y 'hy (λ (is) refl)) . ,(term 'd 'hd (λ (is) refl))))
				((j1 v1 z1 c1) m (,next ((1 . v1) . z1) (5 . v1) . c1))))
		(theorem F sksDoneAt ((Y D class) (bound j1 v1 z1 c1 set) (i y set))
			#"iterEdge i y (sks_doneRule Y D) <-> y = pr mz (pr Y D) \/ E. j1 E. v1 E. z1 E. c1 (pr j1 (pr z1 c1) e. i /\ y = pr (ms j1) (pr (pr (skd_val v1) z1) (pr (sxm_kRest v1) c1)))"
			(rule-at dones))
		(define done-at '(!! sksDoneAt j1 v1 z1 c1))
		(theorem F sksDoneMono ((Y D class)) #"sx_mono (sks_doneRule Y D)" (rule-mono done-at dones))
		(theorem F sksDone0 ((Y D class) (hy #"xSet Y") (hd #"xSet D")) #"sks_done Y D mz Y D"
			`(ax_mp tru ,(rule-in done-at dones 0 '() '() (λ (is mem g) #false))))
		(theorem F sksDoneS ((Y D J U Z C class) (hj #"xSet J") (hu #"xSet U") (hz #"xSet Z") (hc #"xSet C"))
			#"sks_done Y D J Z C -> sks_done Y D (ms J) (pr (skd_val U) Z) (pr (sxm_kRest U) C)"
			(rule-in done-at dones 1 '(Lid) '((j1 (La1i hj)) (v1 (La1i hu)) (z1 (La1i hz)) (c1 (La1i hc))) (λ (is mem g) (mem 1 '(j1 z1 . c1)))))

		# -- With L of the values already in a list, which take the stack S to W

		(define (collected x n s k l m w)
			(string-append "(" x " = pr " n " (pr " s " " k ") /\\ ((pNat " m " /\\ skd_push " m " " l " " s " " w ") /\\ sksTo P T (sxm_rt " l " " k ")) -> "
				"E. q ((pNat " n " /\\ skd_push (pAdd " n " " m ") q Y " w ") /\\ sksTo P T (sxm_rt q D)))"))
		(define names '(n s k l m w))
		(define of-names (collected "X" "n" "s" "k" "l" "m" "w"))
		(def F local sksCollect ((P T Y D X class) (dummy n s k l m w q set)) wff (string-append "A. n A. s A. k A. l A. m A. w " of-names))
		(theorem F sksCollectC ((P T Y D X R class)) #"X = R -> (sksCollect P T Y D X <-> sksCollect P T Y D R)" (proof (by congr)))
		(theorem F sksCollectI ((P T Y D X class) (bound n s k l m w q set)) (string-append "A. n A. s A. k A. l A. m A. w " of-names " -> sksCollect P T Y D X") 'Lid)
		(theorem F sksCollectAtC ((P T Y D X N S K L M W B E F G H I class) (bound q set))
			(string-append "((((N = B /\\ S = E) /\\ K = F) /\\ L = G) /\\ M = H) /\\ W = I -> ("
				(collected "X" "N" "S" "K" "L" "M" "W") " <-> " (collected "X" "B" "E" "F" "G" "H" "I") ")") (proof (by congr)))
		(theorem F sksCollectE ((P T Y D X N S K L M W class) (bound n2 s2 k2 l2 m2 w2 q set)
				(hn #"xSet N") (hs #"xSet S") (hk #"xSet K") (hl #"xSet L") (hm #"xSet M") (hw #"xSet W"))
			(string-append "sksCollect P T Y D X -> " (collected "X" "N" "S" "K" "L" "M" "W"))
			(spec '(n2 s2 k2 l2 m2 w2) '(!! sksCollectAtC q) '((La1i hn) (La1i hs) (La1i hk) (La1i hl) (La1i hm) (La1i hw)) 'Lid))
		(theorem F sksCollectedC ((P T Y D N I Q R class))
			#"Q = R -> (((pNat N /\ skd_push I Q Y T) /\ sksTo P D (sxm_rt Q T)) <-> ((pNat N /\ skd_push I R Y T) /\ sksTo P D (sxm_rt R T)))" (proof (by congr)))
		(define (as-tuple t) (at-of (meet '(n s . k) t (tr2 '(Lsyl anl anr) '(Lsyl (Lsyl anr anr) anl)))))
		(theorem F sksCollectStep ((P T Y D class) (bound x z j1 v1 z1 c1 set) (i y set) (hy #"xSet Y") (hd #"xSet D"))
			#"A. z (z es. i -> z ec. {x | sksCollect P T Y D x}) /\ iterEdge i y (sks_doneRule Y D) -> sksCollect P T Y D y"
			(let ((nat (pth 'anr 'anr 'anl 'anl)) (push (pth 'anr 'anr 'anl 'anr)) (run (pth 'anr 'anr 'anr)))
				(open `(Lsyl (bi1i ,done-at) anr)
					(list '() `(Lsyl (!! sksCollectI ,@names q) ,(ialds names `(exp
						,(let ((is (at-of (meet '(n s . k) `(0 ,(the 'y 'hy) . ,(the 'd 'hd)) (tr2 '(Lsyl anl anr) '(Lsyl anr anl))))))
							`(!! xPut q ,V (iand
								(iand (mpbird (Lsyl bNatCong (Lsyl ,(is 'n) anl)) (La1i pZeroNat))
									(mpbird (Lsyl congr_skd_push (iand
											(mEqTrd (sylc pAddEq (Lsyl ,(is 'n) anl) ,refl) (Lsyl skqAdd0 (Lsyl ,nat anl)))
											(iand anr (iand ,(sym `(Lsyl ,(is 's) anl)) ,refl)))) (Lsyl ,push anl)))
								(mpbird (Lsyl congr_sksTo (iand ,refl (iand ,refl (Lsyl congr_sxm_rt (iand anr ,(sym `(Lsyl ,(is 'k) anl))))))) (Lsyl ,run anl)))))))))
					(list '(j1 v1 z1 c1) `(Lsyl (!! sksCollectI ,@names q) ,(ialds names `(exp
						,(let ((is (at-of (meet '(n s . k) `(,(the 'm 'smMsSet) ((1 . v1) . z1) (5 . v1) . c1) (tr2 '(Lsyl anl anr) '(Lsyl (Lsyl anr anr) anl))))))
							(map-ex '(q)
								`(Lmpd (iand ,refl (iand
										(iand (Lsyl pSuccNat ,nat) (Lsyl (sksPushSI ,V ,V ,V ,V ,V) (mpbid (Lsyl congr_skd_push (iand ,refl (iand ,refl (iand ,(is 's) ,refl)))) ,push)))
										(Lsyl (sksRtRest ,V ,V ,V) (mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl (Lsyl congr_sxm_rt (iand ,refl ,(is 'k)))))) ,run))))
									(Lsyl (!! sksCollectE n2 s2 k2 l2 m2 w2 q ,V ,V ,V (xSetP ,V ,V) smMsSet ,V)
										(Lsyl ,(hyp-in 'sksCollectC) (Lsyl (iand (Lsyl anl anl) (Lsyl anl anr)) anl))))
								`(iand (iand (mpbird (Lsyl bNatCong (Lsyl ,(is 'n) anl)) (Lsyl pSuccNat ,(pth 'anr 'anl 'anl)))
										(mpbird (Lsyl congr_skd_push (iand (mEqTrd (sylc pAddEq (Lsyl ,(is 'n) anl) ,refl) ,(sym `(sylc skqAddM ,(pth 'anr 'anl 'anl) (Lsyl ,nat anl))))
											(iand ,refl (iand ,refl ,refl)))) ,(pth 'anr 'anl 'anr)))
									(Lsyl anr anr)))))))))))
		(theorem F sksCollected ((P T Y D J class) (r c set) (bound q set) (hj #"xSet J") (hy #"xSet Y") (hd #"xSet D"))
			#"sks_done Y D J r c /\ sksTo P T (sxm_rt mz c) -> E. q ((pNat J /\ skd_push J q Y r) /\ sksTo P T (sxm_rt q D))"
			(map-ex '(q)
				`(Lmpd (iand ,refl (iand (La1i (iani pZeroNat (sksPush0I ,V))) anr))
					(Lsyl (!! sksCollectE n2 s2 k2 l2 m2 w2 q hj ,V ,V ,(num 0) ,(num 0) ,V) (Lsyl ,(ind-by 'sksCollectC '(!! sksCollectStep x z j1 v1 z1 c1 hy hd)) anl)))
				`(iand (iand ,(pth 'anr 'anl 'anl) (mpbid (Lsyl congr_skd_push (iand (Lsyl pAdd0 ,(pth 'anr 'anl 'anl)) (iand ,refl (iand ,refl ,refl)))) ,(pth 'anr 'anl 'anr)))
					(Lsyl anr anr))))))
