# All histories of a small program that reads a new octet and a new slot
(define-library (backend object proof zeroed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas congr-name)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(backend object proof tac)
		(only (backend object proof example) str setp value look op const word64 state after)
		(prefix (only (backend object proof example) F) backend/object/proof/example:)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/zeroed"))
		(import-unit F backend/object/proof/example:F)
		(import-unit F backend/object/proof/zeros:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define elC (congr-name 'wcel))
		(define (down p k) (if (= k 0) p (list 'Lsyl p (up k))))
		(define (tr a b) (list 'mEqTrd a b))
		(define (sym a) (list 'opsSym a))
		# What follows from P, a disjunction or E. NAMES T: the rest gets its parts as the last of the context
		(define (case body) `(exp ,body))
		(define (opens names k) (foldr (λ (x k) `(!! eex ,x ,k)) k names))
		(define (case-ex names body) `(Lcom12 ,(opens names `(Lcom12 (exp ,body)))))
		(define (split p l r) `(Lmpd ,p (eord ,l ,r)))
		(define (uses names p body) `(Lmpd ,p ,(case-ex names body)))
		# from P, E. NAMES (A /\ E. INNER B)
		(define (related names inner p body) `(Lmpd ,p (Lcom12 ,(opens names `(xAnd ,(opens inner `(Lcom12 (exp ,body))))))))
		(define (use x p body) `(!! opsUse ,x (La1i ,p) ,body))
		(define (at-all names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))

		# What a step of `run_step` can be
		(theorem F obz_ubC ((S class) (a b set)) #"a =s b -> (run_ub S a <-> run_ub S b)"
			(named
				`(aneqd (noteqd (Lsyl Teqeq1 (bi2i mSetEq)))
					(noteqd (!! exeqd p (Lsyl ,elC (iand (Lsyl xEq1 (bi2i mSetEq)) ,same)))))))
		(theorem F obz_runE
			((G Q wff) (S H class) (s w set) (bound e u set) (hH #"xSet H") (st #"G -> pr (pr s H) w e. run_step S")
				(goes #"G /\ (pr s (pr e u) e. S /\ (e = mz /\ w = pr u H \/ ~ e = mz /\ w = pr u (pr e H))) -> Q")
				(ub #"G /\ run_ub S s -> Q"))
			#"G -> Q"
			(lets ((inj `(xInjD xSetS hH xSetS xSetS (sylc Teqtr3 ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl))))
					(w-is (λ (j) (tr (sym (down (pth 'anl 'anr 'anr) 2)) (tr (down (pth 'anr 'anl 'anr) 2) `(Lsyl xEq2 ,j)))))
					(h-is (sym (down (snd inj) 2))))
				(named
					(related '(x y) '(r i e u j) `(Lsyl (!! xRelE x y (xSetP xSetS hH) xSetS) st)
							(split (snd 'anr)
								(case
									`(Lsyl goes
										(iand ,(up 3)
											(iand (sylc xElL (opsSym (Lsyl xEq1 ,(down (fst inj) 1))) ,(fst 'anr))
												,(split (snd 'anr)
													(case `(orld (iand ,(fst 'anr) ,(w-is (tr (snd 'anr) h-is)))))
													(case `(orrd (iand ,(fst 'anr) ,(w-is (tr (snd 'anr) `(Lsyl xEq2 ,h-is)))))))))))
								(case `(Lsyl ub (iand ,(up 3) (mpbird (Lsyl obz_ubC (Lsyl (bi1i mSetEq) ,(down (fst inj) 1))) ,(fst 'anr))))))))))
		(theorem F obz_noEnd ((P T class) (Q wff) (hT #"xSet T")) #"pr mz T e. yo_step P -> Q"
			(named
				(related '(s t) '(h m g k e r) `(!! xRelE s t ,Z hT)
					`(sylc absurd (La1i (xPairNe xSetS)) (sylc Teqtr3 ,(pth 'anr 'anl 'anl) ,(pth 'anl 'anr 'anl))))))

		# A history that has no event yet, or ended with the exit status 0 or 2; the machine is in S and has only such from there on
		(def F local obz_fine ((h set)) wff #"h = mz \/ (h = pr (linux_amd64_exitEvent mz) mz \/ h = pr (linux_amd64_exitEvent u2) mz)")
		(theorem F obz_fineC ((a b set)) #"a = b -> (obz_fine a <-> obz_fine b)" '(oreqd Teqeq1 (oreqd Teqeq1 Teqeq1)))
		(def F local obz_only ((P S class) (dummy x n y a h set)) wff
			#"A. x A. n A. y (x = pr S mz /\ foldVal x (run_step (yo_step P)) n y -> E. a E. h (y = pr a h /\ obz_fine h))")
		(define F (congr-lemmas F '((obz_only 2 #t))))
		# a step with the event C to the state U goes on so
		(def F local obz_next ((P class) (c u set)) wff
			#"c = mz /\ obz_only P u \/ u = mz /\ (c = linux_amd64_exitEvent mz \/ c = linux_amd64_exitEvent u2)")
		(def F local obz_inv ((P class) (s set) (dummy v u x n h set)) class
			#"{v | (v = pr s mz \/ E. u E. x E. n (obz_only P u /\ (x = pr u mz /\ foldVal x (run_step (yo_step P)) n v))) \/ E. h (v = pr mz h /\ obz_fine h)}")
		(theorem F obz_invAt ((P class) (s v set) (bound u x n h set))
			#"v ec. obz_inv P s <-> (v = pr s mz \/ E. u E. x E. n (obz_only P u /\ (x = pr u mz /\ foldVal x (run_step (yo_step P)) n v))) \/ E. h (v = pr mz h /\ obz_fine h)"
			(let ((e '(Lsyl Teqeq1 (bi2i mSetEq))))
				(named `(!! mBeta q (oreqd (oreqd ,e (!! exeqd u @ !! exeqd x @ !! exeqd n @ aneq2d @ aneq2d foldR)) (!! exeqd h @ aneq1d ,e))))))
		(theorem F obz_exitNe ((c set)) #"c = linux_amd64_exitEvent mz \/ c = linux_amd64_exitEvent u2 -> ~ c = mz"
			`(eori (mpbird (noteqd Teqeq1) (La1i (xPairNe ,(num 60)))) (mpbird (noteqd Teqeq1) (La1i (xPairNe ,(num 60))))))
		(define goes #"(E. p pr s p e. yo_step P /\ A. c A. u (pr s (pr c u) e. yo_step P -> obz_next P c u))")
		(theorem F obz_all ((P class) (s d v set) (bound c u set))
			#"A. c A. u (pr s (pr c u) e. yo_step P -> obz_next P c u) -> pr s (pr d v) e. yo_step P -> obz_next P d v"
			(lets ((c-is '(Lsyl (bi2i mSetEq) anr)) (u-is '(Lsyl (bi2i mSetEq) anll)) (eq (λ (p) `(Lsyl Teqeq1 ,p))))
				`(!! get c (Lcom12 (!! get u (exp (exp
					(mpbid
						(imeqd (Lsyl ,elC (iand (Lsyl xEq2 (sylc xPairEq ,c-is ,u-is)) ,same))
							(oreqd (aneqd ,(eq c-is) (Lsyl congr_obz_only (iand ,same ,u-is))) (aneqd ,(eq u-is) (oreqd ,(eq c-is) ,(eq c-is)))))
						anlr))))))))
		(theorem F obz_stable ((P class) (s set) (bound p c u v w set))
			(string-append "(" goes #" /\ v ec. obz_inv P s) /\ iterEdge v w (run_step (yo_step P)) -> w ec. obz_inv P s")
			(lets ((inv '(!! obz_invAt r x n h)) (in (λ (p) `(Lsyl (bi2i ,inv) ,p)))
					(can (pth 'anl 'anl 'anl)) (all (pth 'anl 'anl 'anr)) (edge '(Lsyl (bi1i xEdge) anr))
					(from (λ (k v-is) `(sylc xElL (Lsyl xEq1 ,v-is) ,(down edge k)))))
				(define clash `(sylc absurd ,(fst 'anr) ,(down (fst 'anr) 1)))
				(define silent
					(use 'n 'emptySet
						(use 'x (pS V Z)
							(in
								`(orld (orrd
									,(ex '(r x n)
										`(iand ,(down (snd 'anr) 3)
											(iand anr
												(mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) ,(tr (down (snd 'anr) 2) (sym 'anr)))) (Lsyl foldZero anlr)))))))))))
				(define ends
					(let ((status (tr '(Lsyl anr anl) '(Lsyl xEq1 anr))))
						(use 'h `(xSetP xSetS ,Z)
							(in
								`(orrd
									,(ex '(h)
										`(iand ,(tr (down (snd 'anr) 1) `(sylc xPairEq ,(down (fst 'anr) 2) ,(sym 'anr)))
											(orrd ,(split (down (snd 'anr) 2) (case `(orld ,status)) (case `(orrd ,status)))))))))))
				(define from-start
					`(!! obz_runE d r ,Z ,(from 1 'anr)
						,(split `(Lmpd ,(fst 'anr) (Lsyl obz_all ,(down all 2)))
							(case (split (snd (down 'anr 1)) (case silent) (case clash)))
							(case
								(split (snd (down 'anr 1))
									(case `(sylc absurd (Lsyl obz_exitNe ,(down (snd 'anr) 1)) ,(fst 'anr)))
									(case ends))))
						(sylc absurd ,(snd 'anr) ,(down can 2))))
				(define later
					(use 'm 'successorExists
						`(Lsyl (bi2i (!! obz_invAt r x m h))
							(orld (orrd
								,(ex '(r x m)
									`(iand ,(down (fst 'anr) 1)
										(iand ,(down (pth 'anr 'anr 'anl) 1)
											(Lmpd ,(down 'anr 2) (sylc foldSucc ,(down (pth 'anr 'anr 'anr) 1) anr))))))))))
				(named
					(split `(Lsyl (bi1i ,inv) (Lsyl anr anl))
						`(eord ,(case from-start) ,(case-ex '(r x n) later))
						(case-ex '(h)
							(use 'z Z
								`(!! obz_runE d r xSetS
									(sylc xElL (Lsyl xEq1 ,(tr (down (fst 'anr) 1) `(Lsyl xEq1 ,(sym 'anr)))) ,(down edge 2))
									(Lsyl (obz_noEnd (xSetP xSetS xSetS)) (sylc xElL (Lsyl xEq1 ,(down 'anr 1)) ,(fst 'anr)))
									(sylc absurd ,(fst 'anr) ,(down 'anr 1)))))))))
		(theorem F obz_back ((P class) (s set) (bound p c u set)) (string-append goes " -> obz_only P s")
			(lets ((inv '(!! obz_invAt r x2 n2 i)))
				(named
					`(!! iald x @ !! iald n @ !! iald y @ exp
						,(split
							`(Lsyl (bi1i ,inv) (Lsyl (!! xReach v w (!! obz_stable p c u v w))
								(iand (iand anl (Lsyl (bi2i ,inv) (orld (orld ,(fst 'anr))))) ,(snd 'anr))))
							`(eord
								,(case
									`(!! xPut a xSetS (!! xPut h ,Z
										(iand ,(tr (down 'anr 2) (sym `(sylc xPairEq ,(at 2 1) ,(at 2 2)))) (orld anr)))))
								,(case-ex '(r x2 n2) `(Lmpd ,(snd 'anr) ,(at-all '(x2 n2 y) (fst 'anr)))))
							(case-ex '(i)
								`(!! xPut a ,Z (!! xPut h xSetS
									(iand ,(tr (down (fst 'anr) 2) (sym `(sylc xPairEq ,(at 2 1) ,(at 2 2))))
										(mpbird (Lsyl obz_fineC anr) ,(down (snd 'anr) 2)))))))))))
		(theorem F obz_backC ((P S class) (bound p c u set) (hS #"xSet S"))
			#"E. p pr S p e. yo_step P /\ A. c A. u (pr S (pr c u) e. yo_step P -> obz_next P c u) -> obz_only P S"
			(of-names '((s hS))
				'(imp (and (ex p (wcel (pr s p) (yo_step P))) (al c (al u (imp (wcel (pr s (pr c u)) (yo_step P)) (obz_next P c u)))))
					(obz_only P s))
				'(!! obz_back p c u)))
		(theorem F obz_onlyC ((P A B class)) #"A = B -> obz_only P B -> obz_only P A"
			`(bi2d (Lsyl congr_obz_only (iand (La1i mEqId) Lid))))

		# What a step is, by the form of the body, on classes: the theorem TH on a set k is used for the body SET
		(define (at-body set th)
			(named
				(use 'k set
					`(sylc ,th anr
						(mpbird (Lsyl ,elC (iand (Lsyl xEq1 (Lsyl congr_yo_state (iand ,same (iand ,same (iand ,same anr))))) ,same)) anl)))))
		(define (step-of body) `(wcel (pr (yo_state h m g ,body) t) (yo_step P)))
		(define specs4 '((h hH) (m hM) (g hG) (t hT)))
		(theorem F obz_letE1 ((P class) (h m g x f j t set) (bound v n i e set))
			#"pr (yo_state h m g (yb_let x f j)) t e. yo_step P -> E. v E. n E. i E. e (yo_op P f h m g v i n e /\ (~ v = mz /\ t = pr e (yo_state i n (yb_set g x v) j)))"
			(at-body (pS (num 5) V V V) '(!! obp_letE v n i e)))
		(theorem F obz_letE
			((P H M G X F J T class) (bound v n i e set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hT #"xSet T")
				(hX #"xSet X") (hF #"xSet F") (hJ #"xSet J"))
			#"pr (yo_state H M G (yb_let X F J)) T e. yo_step P -> E. v E. n E. i E. e (yo_op P F H M G v i n e /\ (~ v = mz /\ T = pr e (yo_state i n (yb_set G X v) J)))"
			(of-names (append specs4 '((x hX) (f hF) (j hJ)))
				`(imp ,(step-of '(yb_let x f j))
					(ex v (ex n (ex i (ex e (and (yo_op P f h m g v i n e) (and (not (= v mz)) (= t (pr e (yo_state i n (yb_set g x v) j))))))))))
				'(!! obz_letE1 v n i e)))
		(theorem F obz_exitE1 ((P class) (h m g d t set) (bound w set))
			#"pr (yo_state h m g (linux_amd64_exit d)) t e. yo_step P -> E. w (yb_at g d (yb_bv u40) w /\ t = pr (linux_amd64_exitEvent w) mz)"
			(at-body (pS (num 4) (num 3) V) '(!! obp_exitE w)))
		(theorem F obz_exitE
			((P H M G C T class) (bound w set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hT #"xSet T") (hC #"xSet C"))
			#"pr (yo_state H M G (linux_amd64_exit C)) T e. yo_step P -> E. w (yb_at G C (yb_bv u40) w /\ T = pr (linux_amd64_exitEvent w) mz)"
			(of-names (append specs4 '((d hC)))
				`(imp ,(step-of '(linux_amd64_exit d)) (ex w (and (yb_at g d (yb_bv u40) w) (= t (pr (linux_amd64_exitEvent w) mz)))))
				'(!! obz_exitE1 w)))
		(theorem F obz_branchE1 ((P class) (h m g d i j t set))
			#"pr (yo_state h m g (yb_branch d i j)) t e. yo_step P -> yb_at g d (yb_bv u1) u1 /\ t = pr mz (yo_state h m g i) \/ yb_at g d (yb_bv u1) mz /\ t = pr mz (yo_state h m g j)"
			(at-body (pS (num 7) V V V) 'obp_branchE))
		(theorem F obz_branchE
			((P H M G C I J T class) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hT #"xSet T") (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"pr (yo_state H M G (yb_branch C I J)) T e. yo_step P -> yb_at G C (yb_bv u1) u1 /\ T = pr mz (yo_state H M G I) \/ yb_at G C (yb_bv u1) mz /\ T = pr mz (yo_state H M G J)"
			(of-names (append specs4 '((d hC) (i hI) (j hJ)))
				`(imp ,(step-of '(yb_branch d i j))
					(or (and (yb_at g d (yb_bv u1) u1) (= t (pr mz (yo_state h m g i)))) (and (yb_at g d (yb_bv u1) mz) (= t (pr mz (yo_state h m g j))))))
				'obz_branchE1))
		(theorem F obz_newE
			((P H M G R B U A C D T class) (bound u set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hT #"xSet T")
				(hR #"xSet R") (hB #"xSet B") (hU #"xSet U") (hA #"xSet A") (hC #"xSet C") (hD #"xSet D"))
			#"T. -> pr (yo_state H M G (yo_new R B U A C D)) T e. yo_step P -> E. u (T = pr mz u /\ yo_newStep P H M G (yo_new R B U A C D) u)"
			(with-names (append specs4 '((r hR) (b hB) (j hU) (a hA) (c hC) (d hD) (k (xSetP (xSetN (gd0 (gd0 (gd1 (gd1 pZeroNat))))) (xSetP hR (xSetP hB (xSetP (xSetP hU hA) (xSetP hC hD))))))))
				(λ (lf eq)
					(let ((state-is `(Lsyl congr_yo_state (iand ,(eq 'h #f) (iand ,(eq 'm #f) (iand ,(eq 'g #f) ,(eq 'k #f)))))))
						`(exp
							(mpbid
								(!! exeqd u
									(aneqd (Lsyl Teqeq1 (Lsyl ,(eq 't #f) anl))
										(Lsyl (Lsyl congr_yo_newStep
											(iand ,same (iand ,(eq 'h #f) (iand ,(eq 'm #f) (iand ,(eq 'g #f) (iand ,(eq 'k #f) ,same)))))) anl)))
								(sylc (!! obp_newE u) (Lsyl ,(eq 'k '(yo_new r b j a c d)) anl)
									(mpbird (Lsyl (Lsyl ,elC (iand (sylc xPairEq ,state-is ,(eq 't #f)) ,same)) anl) anr))))))))

		# Q and only fine histories after the step give only those before it, by the form of the body
		(define (exists set step) `(!! xPut p ,set (mpbird (Lsyl ,elC (iand (Lsyl xEq2 anr) ,same)) (Lsyl ,step anl))))
		(define (all-steps body) `(!! iald c @ !! iald u @ exp ,body))
		(define opens4 '(v n i e))
		(theorem F obz_let
			((Q wff) (P H M G X F J V class) (bound v n i e set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hX #"xSet X")
				(hF #"xSet F") (hJ #"xSet J") (hV #"xSet V")
				(can #"Q -> yo_op P F H M G V H M mz") (nz #"~ V = mz")
				(det #"Q /\ yo_op P F H M G v i n e -> v = V /\ (i = H /\ (n = M /\ e = mz))"))
			#"Q /\ obz_only P (yo_state H M (yb_set G X V) J) -> obz_only P (yo_state H M G (yb_let X F J))"
			(lets ((body '(xSetP (xSetN (gd1 (gd0 (gd1 pZeroNat)))) (xSetP hX (xSetP hF hJ)))) (S `(xSetP hH (xSetP hM (xSetP hG ,body))))
					(next (λ (hv hh hm) `(xSetP ,hh (xSetP ,hm (xSetP (abp_setSet hG (xSetP hX ,hv)) hJ)))))
					(is `(Lsyl det (iand ,(pth 'anl 'anl 'anl) ,(fst 'anr))))
					(parts `(xInjD xSetS xSetS xSetS ,(next V V V) ,(snd (snd 'anr)))))
				(named
					`(Lsyl (!! obz_backC p c u ,S)
						(iand
							,(exists `(xSetP ,Z ,(next 'hV 'hH 'hM)) `(Lsyl (obp_let hF hH hM hG hV hH hM ,Z hX hJ) (iand (Lsyl can anl) (La1i nz))))
							,(all-steps
								(uses opens4 `(Lsyl (!! obz_letE v n i e hH hM hG (xSetP xSetS xSetS) hX hF hJ) anr)
									`(orld (iand ,(tr (fst parts) (snd (snd (snd is))))
										(sylc obz_onlyC
											,(tr (snd parts)
												`(Lsyl congr_yo_state (iand ,(fst (snd is)) (iand ,(fst (snd (snd is)))
													(iand (Lsyl congr_yb_set (iand ,same (iand ,same ,(fst is)))) ,same)))))
											,(pth 'anl 'anl 'anr)))))))))))
		(theorem F obz_branch
			((P H M G C I J class) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J")
				(is #"yb_at G C (yb_bv u1) u1") (no #"~ yb_at G C (yb_bv u1) mz"))
			#"obz_only P (yo_state H M G I) -> obz_only P (yo_state H M G (yb_branch C I J))"
			(lets ((S '(xSetP hH (xSetP hM (xSetP hG (xSetP (xSetN (gd1 (gd1 (gd1 pZeroNat)))) (xSetP hC (xSetP hI hJ))))))) (next '(xSetP hH (xSetP hM (xSetP hG hI))))
					(parts `(xInjD xSetS xSetS ,Z ,next ,(snd 'anr))))
				(named
					`(Lsyl (!! obz_backC p c u ,S)
						(iand
							,(exists `(xSetP ,Z ,next) '(La1i (ax_mp is (obp_branch1 hH hM hG hC hI hJ))))
							,(all-steps
								(split '(Lsyl (obz_branchE hH hM hG (xSetP xSetS xSetS) hC hI hJ) anr)
									(case `(orld (iand ,(fst parts) (sylc obz_onlyC ,(snd parts) (Lsyl anl anl)))))
									(case `(sylc absurd (La1i no) ,(fst 'anr))))))))))
		(theorem F obz_exit
			((P H M G C W class) (bound w set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hC #"xSet C") (hW #"xSet W")
				(is #"yb_at G C (yb_bv u40) W") (det #"yb_at G C (yb_bv u40) w -> w = W") (ok #"W = mz \/ W = u2"))
			#"obz_only P (yo_state H M G (linux_amd64_exit C))"
			(lets ((S `(xSetP hH (xSetP hM (xSetP hG (xSetP ,(num 4) (xSetP ,(num 3) hC)))))) (event (λ (w) `(xSetP ,(num 60) ,w)))
					(parts `(xInjD xSetS xSetS ,(event V) ,Z ,(snd 'anr)))
					(status (tr (down (fst parts) 1) `(Lsyl xEq2 ,(tr (down `(Lsyl det ,(fst 'anr)) 1) 'anr)))))
				(named
					(list 'ax_mp 'tru
						`(Lsyl (!! obz_backC p c u ,S)
							(iand
								,(exists `(xSetP ,(event 'hW) ,Z) '(La1i (ax_mp is (obp_exit hH hM hG hC hW))))
								,(all-steps
									(uses '(w) '(Lsyl (!! obz_exitE w hH hM hG (xSetP xSetS xSetS) hC) anr)
										`(orrd (iand ,(snd parts) ,(split '(La1i ok) (case `(orld ,status)) (case `(orrd ,status)))))))))))))
		(theorem F obz_newParts ((A N B C E D G Q wff) (h #"D -> G /\ (A /\ B /\ C /\ E) -> Q"))
			#"(A /\ (N /\ B) /\ (C /\ E)) /\ D -> G -> Q"
			`(exp (sylc h (Lsyl anr anl)
				(iand anr
					(iand (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anl 'anr 'anr)) ,(pth 'anl 'anl 'anr 'anl))
						,(pth 'anl 'anl 'anr 'anr))))))
		# of a ref_new without arguments: O and I are 1 outcome of the maker
		(theorem F obz_new
			((Q wff) (P H M G R B U C X Y J L O I class) (bound o i x y k l set) (hH #"xSet H") (hM #"xSet M") (hG #"xSet G") (hR #"xSet R")
				(hB #"xSet B") (hU #"xSet U") (hC #"xSet C") (hX #"xSet X") (hY #"xSet Y") (hJ #"xSet J") (hL #"xSet L") (hO #"xSet O")
				(hI #"xSet I") (hN #"xSet (yo_newArgs G mz O)")
				(isR #"yb_at G R (yb_bv u40) X") (detR #"yb_at G R (yb_bv u40) x -> x = X")
				(isB #"yb_at G B (yb_bv u40) Y") (detB #"yb_at G B (yb_bv u40) y -> y = Y")
				(to #"yo_enters P U (yo_newArgs G mz mz) J") (detTo #"yo_enters P U (yo_newArgs G mz mz) k -> k = J")
				(full #"yo_enters P C (yb_args G mz) L") (detFull #"yo_enters P C (yb_args G mz) l -> l = L")
				(makes #"yo_makes H X Y O I")
				(made #"Q /\ yo_makes H X Y o i -> obz_only P (yo_state i M (yo_newArgs G mz o) J)")
				(fails #"Q /\ ~ (X = mz /\ Y = mz) -> obz_only P (yo_state H M (yb_args G mz) L)"))
			#"Q -> obz_only P (yo_state H M G (yo_new R B U mz C mz))"
			(lets ((set (foldr (λ (p s) (if s `(xSetP ,p ,s) p)) #f (list (num 12) 'hR 'hB `(xSetP hU ,Z) `(xSetP hC ,Z))))
					(S `(xSetP hH (xSetP hM (xSetP hG ,set))))
					# in ((Q /\ step) /\ pr c u = pr mz t) /\ the parts of the step but its outcome
					(parts `(xInjD xSetS xSetS ,Z xSetS (Lsyl anr anl)))
					(k-is (pth 'anr 'anl 'anl 'anl 'anl)) (vals (pth 'anr 'anl 'anl 'anl 'anr)) (tos (pth 'anr 'anl 'anl 'anr)) (fulls (pth 'anr 'anr))
					(e1 `(xInjD ,(num 12) (xSetP hR (xSetP hB (xSetP (xSetP hU ,Z) (xSetP hC ,Z)))) ,(num 12) ,(pS V V (pS V V) V V) ,k-is))
					(e2 `(xInjD hR (xSetP hB (xSetP (xSetP hU ,Z) (xSetP hC ,Z))) xSetS ,(pS V (pS V V) V V) ,(snd e1)))
					(e3 `(xInjD hB (xSetP (xSetP hU ,Z) (xSetP hC ,Z)) xSetS ,(pS (pS V V) V V) ,(snd e2)))
					(e4 `(xInjD (xSetP hU ,Z) (xSetP hC ,Z) ,(pS V V) ,(pS V V) ,(snd e3)))
					(e5 `(xInjD hU ,Z xSetS xSetS ,(fst e4))) (e6 `(xInjD hC ,Z xSetS xSetS ,(snd e4)))
					(x-is `(Lsyl detR (mpbird (Lsyl congr_yb_at (iand ,same (iand ,(fst e2) (iand ,same ,same)))) ,(fst vals))))
					(y-is `(Lsyl detB (mpbird (Lsyl congr_yb_at (iand ,same (iand ,(fst e3) (iand ,same ,same)))) ,(snd vals))))
					(k1-is `(Lsyl detTo (mpbird (Lsyl congr_yo_enters
						(iand ,same (iand ,(fst e5) (iand (Lsyl congr_yo_newArgs (iand ,same (iand ,(snd e5) ,same))) ,same)))) ,tos)))
					(l-is `(Lsyl detFull (mpbird (Lsyl congr_yo_enters
						(iand ,same (iand ,(fst e6) (iand (Lsyl congr_yb_args (iand ,same ,(snd e6))) ,same)))) ,fulls))))
				(define (goes-to state p) `(orld (iand ,(down (fst parts) 1) (sylc obz_onlyC ,(tr (down (snd parts) 1) (tr (snd 'anr) state)) ,p))))
				(define q (pth 'anl 'anl 'anl 'anl))
				(define made-by
					`(mpbid (Lsyl congr_yo_makes (iand ,same (iand ,(down x-is 1) (iand ,(down y-is 1) (iand ,same ,same))))) ,(fst 'anr)))
				(define made-step
					(goes-to
						`(Lsyl congr_yo_state (iand ,same (iand ,same
							(iand (Lsyl congr_yo_newArgs (iand ,same (iand ,(sym (down (snd e5) 1)) ,same))) ,(down k1-is 1)))))
						`(Lsyl made (iand ,q ,made-by))))
				(define fail-step
					(goes-to
						`(Lsyl congr_yo_state (iand ,same (iand ,same (iand (Lsyl congr_yb_args (iand ,same ,(sym (down (snd e6) 1)))) ,(down l-is 1)))))
						`(Lsyl fails (iand ,q (mpbid (noteqd (aneqd (Lsyl Teqeq1 ,(down x-is 1)) (Lsyl Teqeq1 ,(down y-is 1)))) ,(fst 'anr))))))
				(named
					`(Lsyl (!! obz_backC p c u ,S)
						(iand
							,(exists `(xSetP ,Z (xSetP hI (xSetP hM (xSetP hN hJ))))
								`(La1i (ax_mp
									(iani (iani (iani isR isB) (iani (iani (iani obx_ok0 (!! nexi o obx_no)) to) (iani obx_ok0 full))) makes)
									(!! obp_new o hH hM hG hR hB hU ,Z hC ,Z hX hY hJ hL hO hI hN))))
							,(all-steps
								`(Lmpd (sylc (!! obz_newE t hH hM hG (xSetP xSetS xSetS) hR hB hU ,Z hC ,Z) (La1i tru) anr)
									(Lcom12
										(!! eex t
											(xAnd
												,(opens '(r1 b1 j1 a1 c1 d1 x y k l)
													`(obz_newParts (eori ,(opens '(o i) `(Lcom12 (exp ,made-step))) (Lcom12 (exp ,fail-step)))))))))))))))

		# What the ops of the program ask for and give, on classes
		(theorem F obz_constE ((P H M G V H2 M2 E N X class) (hN #"xSet N") (hX #"xSet X"))
			#"yo_op P (yb_const N X) H M G V H2 M2 E -> (yb_bits N X /\ V = pr (yb_bv N) X) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(of-names '((n hN) (x hX))
				'(imp (yo_op P (yb_const n x) H M G V H2 M2 E) (and (and (yb_bits n x) (= V (pr (yb_bv n) x))) (and (= H2 H) (and (= M2 M) (= E mz)))))
				'obp_opConstE))
		(theorem F obz_eqE ((P H M G V H2 M2 E A C class) (bound x y z set) (hA #"xSet A") (hC #"xSet C"))
			#"yo_op P (yo_eq A C) H M G V H2 M2 E -> E. x E. y E. z ((yb_at G A yo_any x /\ yb_at G C yo_any y) /\ ((yo_comparable H x /\ yo_comparable H y) /\ (V = pr (yb_bv u1) z /\ (x = y /\ z = u1 \/ ~ x = y /\ z = mz)))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(of-names '((a hA) (c hC))
				'(imp (yo_op P (yo_eq a c) H M G V H2 M2 E)
					(and
						(ex x (ex y (ex z (and (and (yb_at G a yo_any x) (yb_at G c yo_any y))
							(and (and (yo_comparable H x) (yo_comparable H y))
								(and (= V (pr (yb_bv u1) z)) (or (and (= x y) (= z u1)) (and (not (= x y)) (= z mz)))))))))
						(and (= H2 H) (and (= M2 M) (= E mz)))))
				'(!! obp_opEqE x y z)))
		(theorem F obz_readSlotE ((P H M G V H2 M2 E A I class) (bound o k r b s d p x set) (hA #"xSet A") (hI #"xSet I"))
			#"yo_op P (yo_readSlot A I) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x ((yb_at G A yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G I (yb_bv u40) p /\ ((paLT p r /\ pr p x e. s) /\ V = pr yo_any x))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(of-names '((a hA) (i hI))
				'(imp (yo_op P (yo_readSlot a i) H M G V H2 M2 E)
					(and
						(ex o (ex k (ex r (ex b (ex s (ex d (ex p (ex x
							(and (and (yb_at G a yo_any (yo_ofObj o)) (yo_has H o k r b s d))
								(and (yb_at G i (yb_bv u40) p) (and (and (paLT p r) (wcel (pr p x) s)) (= V (pr yo_any x)))))))))))))
						(and (= H2 H) (and (= M2 M) (= E mz)))))
				'(!! obp_opReadSlotE o k r b s d p x)))
		(theorem F obz_readOctetsE ((P H M G V H2 M2 E N A I class) (bound o k r b s d p x set) (hN #"xSet N") (hA #"xSet A") (hI #"xSet I"))
			#"yo_op P (yo_readOctets N A I) H M G V H2 M2 E -> E. o E. k E. r E. b E. s E. d E. p E. x ((yb_at G A yo_any (yo_ofObj o) /\ yo_has H o k r b s d) /\ (yb_at G I (yb_bv u40) p /\ (mem_raw_loadRel d p N x /\ V = pr (yb_bv (pMul u8 N)) x))) /\ (H2 = H /\ (M2 = M /\ E = mz))"
			(of-names '((n hN) (a hA) (i hI))
				'(imp (yo_op P (yo_readOctets n a i) H M G V H2 M2 E)
					(and
						(ex o (ex k (ex r (ex b (ex s (ex d (ex p (ex x
							(and (and (yb_at G a yo_any (yo_ofObj o)) (yo_has H o k r b s d))
								(and (yb_at G i (yb_bv u40) p) (and (mem_raw_loadRel d p n x) (= V (pr (yb_bv (pMul u8 n)) x)))))))))))))
						(and (= H2 H) (and (= M2 M) (= E mz)))))
				'(!! obp_opReadOctetsE o k r b s d p x)))

		# A new slot holds the empty object, and new octets are the number 0
		(define nat bkM-nat)
		(define slots0 '(seq_rep (yo_ofObj 0) 1))
		(define octets0 '(seq_rep 0 8))
		(theorem F obz_repIn ((X N class) (i b set)) #"word_below N i /\ b = X -> pr i b e. seq_rep X N"
			'(Lsyl (bi1i xEdge) (bi2i seq_repAt)))
		(theorem F obz_repEl ((X N class) (i b set)) #"pr i b e. seq_rep X N -> b = X"
			'(Lsyl anr (Lsyl (bi1i seq_repAt) (bi2i xEdge))))
		(theorem F obz_slot0 () #"pr mz (yo_ofObj mz) e. seq_rep (yo_ofObj mz) u1"
			`(ax_mp tru
				,(with-names `((i ,Z) (b ,(pS (num 1) Z)))
					(λ (lf eq)
						`(sylc xElL (sylc xPairEq ,(eq 'i #f) ,(eq 'b #f))
							(Lsyl obz_repIn
								(iand
									(iand (Lsyl powFin (mpbird (Lsyl bNatCong ,(eq 'i #f)) (La1i ,(nat 0))))
										(mpbird (Lsyl word_ltCongL ,(eq 'i #f)) (La1i ,(bkM-lt 0 1))))
									,(eq 'b #f))))))))
		(theorem F obz_load0 () #"mem_raw_loadRel (seq_rep mz u8) mz u8 mz"
			`(ax_mp
				(iani (iani ,(nat 0) ,(nat 8))
					(iani (ax_mp obx_mapped anr)
						(ax_mp
							(iani (iani ,(nat 0) (iani ,(nat 8) ,(nat 8)))
								(ax_mp tru (mpbird (noteqd (La1i (ax_mp ,(bkM-add 0 8) ordLtCongR))) (La1i (ordIrrefl ,(nat 8))))))
							obl_repSlice)))
				obl_spaceLoad))

		# The program
		(define b0 '(yb_let 1 (yb_const 64 0) (yo_new 1 1 1 0 4 0)))
		(define b1 '(yb_let 2 (yb_const 64 1) (yb_let 3 (yb_const 64 8) (yo_new 2 3 3 0 2 0))))
		(define b2 '(yb_let 1 (yb_const 64 2) (linux_amd64_exit 1)))
		(define wrong '(yb_let 7 (yb_const 64 1) (linux_amd64_exit 7)))
		(define (reads wrong)
			`(yb_let 2 (yb_const 64 0) (yb_let 3 (yo_readOctets 8 1 2) (yb_let 4 (yo_readSlot 1 2) (yb_let 5 yo_refEmpty (yb_let 6 (yo_eq 4 5)
				(yb_branch 6 (linux_amd64_exit 3) ,wrong)))))))
		(define b3 (reads wrong))
		(define blocks `((0 0 ,b0) (1 obx_any1 ,b1) (2 0 ,b2) (3 obx_any1 ,b3) (4 0 ,wrong)))
		(define prog (foldr (λ (b g) `(yb_set ,g ,(car b) (pr ,(cadr b) ,(caddr b)))) 0 blocks))
		(def F obz_b0 () class (str b0))
		(def F obz_b1 () class (str b1))
		(def F obz_b4 () class (str wrong))
		(def F obz_b3 () class (str (reads 'obz_b4)))
		(def F obz_prog () class
			#"yb_set (yb_set (yb_set (yb_set (yb_set mz u4 (pr mz obz_b4)) (Tb1 u1) (pr obx_any1 obz_b3)) u2 (pr mz obx_b2)) u1 (pr obx_any1 obz_b1)) mz (pr mz obz_b0)")
		(define (block n) (cdr (assv n blocks)))
		(define (block-in n) (string-append "pr " (str n) " (pr " (str (car (block n))) " " (str (cadr (block n))) ") e. obz_prog"))
		(theorem F obz_p0 () (block-in 0) (look prog 0))
		(theorem F obz_p1 () (block-in 1) (look prog 1))
		(theorem F obz_p2 () (block-in 2) (look prog 2))
		(theorem F obz_p3 () (block-in 3) (look prog 3))
		(theorem F obz_p4 () (block-in 4) (look prog 4))
		# in a chain of `yb_set`: a set W, by WS, at A is the value there
		(define (only g a ws)
			(if (equal? (caddr g) a) (list 'obx_hereE (setp a) ws)
				(list 'obx_thereE (setp a) ws (ne a (caddr g)) (only (cadr g) a ws))))
		# the same of a content X without the type
		(define (is-value g a x)
			(let ((v (value g a)))
				(snd `(xInjD ,(setp (cadr v)) ,x ,(setp (cadr v)) ,(setp (caddr v)) ,(only g a `(xSetP ,(setp (cadr v)) ,x))))))
		(define (at-only g a) (is-value g a 'xSetS))

		# The states of its runs, each with only fine histories if the next one has only those; o is the new object
		(define (fine s) (string-append "obz_only obz_prog " (str s)))
		(define (sets s) (map setp (list (cadr s) 0 (cadddr s))))
		(define (body-of s) (list-ref s 4))
		(define h1 `(yb_set obx_start o (yo_object yo_refKind 1 8 ,slots0 ,octets0)))
		(define store-has #"pr mz (yo_object yo_refKind mz mz mz mz) e. yb_set obx_start o (yo_object yo_refKind u1 u8 (seq_rep (yo_ofObj mz) u1) (seq_rep mz u8)) -> ")
		(define (by-let s v can det next)
			(let ((k (body-of s)))
				`(Lsyl (!! obz_let v n i e ,@(sets s) ,(setp (cadr k)) ,(setp (caddr k)) ,(setp (cadddr k)) ,(setp v) ,can (xPairNe ,(setp (cadr v))) (Lsyl ,det anr))
					(iand Lid ,next))))
		(define (by-const s n next)
			(by-let s (word64 n) `(La1i ,(const n)) `(Lsyl (iand (Lsyl anr anl) anr) (obz_constE ,(num 64) ,(num n))) next))
		(define (by-exit s ok . wide)
			(lets ((g (cadddr s)) (a (cadr (body-of s))) (n (caddr (value g a))))
				`(!! obz_exit w ,@(sets s) ,(num a) ,(num n)
					,(if (null? wide) (look g a) `(mpbir obx_wide ,(look g a)))
					,(if (null? wide) (at-only g a) `(Lsyl ,(at-only g a) (bi1i obx_wide))) (ax_mp mEqId ,ok))))

		# Block 2 exits with 2
		(define s20 (state 'obx_start 0 b2))
		(define s21 (after s20 (word64 2) 'obx_start))
		(theorem F obz_s21 () (fine s21) (by-exit s21 'orr))
		(theorem F obz_s20 () (string-append "T. -> " (fine s20)) (by-const s20 2 '(La1i obz_s21)))

		# Block 3 with the object o
		(define env `(yb_set 0 1 (pr yo_any (yo_ofObj o))))
		(define word8 '(yb_bv (pMul 8 8)))
		(define s30 (state h1 env b3))
		(define s31 (after s30 (word64 0) h1))
		(define s32 (after s31 `(pr ,word8 0) h1))
		(define empty-any '(pr yo_any (yo_ofObj 0)))
		(define s33 (after s32 empty-any h1))
		(define s34 (after s33 empty-any h1))
		(define s35 (after s34 '(pr (yb_bv 1) 1) h1))
		(define s36 (state h1 (cadddr s35) '(linux_amd64_exit 3)))
		(define (with-object s) (string-append store-has (fine s)))
		(define object (cadddr h1))
		(define (at-object s) `(iani ,(look (cadddr s) 1) (obx_here xSetS ,(setp object))))
		# of a read: ((name 1 is the object o1 /\ the store has it) /\ the rest) /\ the end
		(define read-names '(o1 k r b s d p x))
		(define (peel n p)
			(let loop ((sets (map setp (cdr object))) (n n) (p p))
				(let ((q `(xInjD xSetS ,(apply pS (map (λ (_) V) (cdr sets))) ,(car sets) ,(apply pS (cdr sets)) ,p)))
					(cond ((= n 0) (fst q)) ((null? (cddr sets)) (snd q)) (else (loop (cdr sets) (- n 1) (snd q)))))))
		(define (read-parts g)
			(lets ((o-is (snd `(xInjD ,(num 1) xSetS ,(num 1) xSetS
							,(snd `(xInjD ,(setp 'yo_any) ,(pS (num 1) V) ,(setp 'yo_any) ,(pS (num 1) V)
								(Lsyl ,(only g 1 (pS (setp 'yo_any) (num 1) V)) ,(pth 'anl 'anl 'anl)))))))
					(is `(Lsyl (obx_hereE xSetS ,(pS V V V V V)) (sylc xElL (Lsyl xEq1 ,o-is) ,(pth 'anl 'anl 'anr)))))
				(list (peel 3 is) (peel 4 is) `(Lsyl ,(at-only g 2) ,(pth 'anl 'anr 'anl)))))
		(define (read-det inv body)
			`(Lsyl (imp ,(foldr (λ (x k) `(!! eex ,x ,k)) `(exp (iand ,body anr)) read-names)) ,inv))
		(theorem F obz_s36 ((o set)) (fine s36) (by-exit s36 'orl 'wide))
		(theorem F obz_s35 ((o set)) (fine s35)
			`(ax_mp obz_s36
				(obz_branch ,@(sets s35) ,(num 6) ,(setp '(linux_amd64_exit 3)) ,(setp wrong) ,(look (cadddr s35) 6)
					(mt ,(is-value (cadddr s35) 6 Z) (mt Teqcom ,(ne 1 0))))))
		(theorem F obz_s34 ((o set)) (with-object s34)
			(lets ((g (cadddr s34)) (cmp `(Lsyl (obp_kindObj ,@(map setp '(0 0 0 0 0))) Lid))
					(x-is (λ (a p) `(Lsyl ,(at-only g a) ,p))))
				(by-let s34 '(pr (yb_bv 1) 1)
					`(Lsyl (obp_opEq ,@(map setp '(4 5 (yo_ofObj 0) (yo_ofObj 0) 1)))
						(iand (La1i (iani ,(look g 4) ,(look g 5))) (iand (iand ,cmp ,cmp) (La1i (ax_mp (iani mEqId mEqId) orl)))))
					`(Lsyl
						(imp (!! eex x @ !! eex y @ !! eex z @ exp
							(iand
								,(tr (pth 'anl 'anr 'anr 'anl)
									`(Lsyl xEq2
										,(split (pth 'anl 'anr 'anr 'anr) (case 'anrr)
											(case `(sylc absurd ,(fst 'anr)
												,(tr (x-is 4 (down (pth 'anl 'anl 'anl) 1)) (sym (x-is 5 (down (pth 'anl 'anl 'anr) 1)))))))))
								anr)))
						(!! obz_eqE x y z ,(num 4) ,(num 5)))
					'(La1i obz_s35))))
		(theorem F obz_s33 ((o set)) (with-object s33)
			(by-let s33 empty-any '(La1i obp_opEmpty) 'obp_opEmptyE 'obz_s34))
		(theorem F obz_s32 ((o set)) (with-object s32)
			(lets ((g (cadddr s32)) (parts (read-parts g)))
				(by-let s32 empty-any
					`(La1i ,(op 'obp_opReadSlot `(1 o 1 8 ,slots0 ,octets0 2 0 (yo_ofObj 0)) (at-object s32) (look g 2) (bkM-lt 0 1) 'obz_slot0))
					(read-det `(!! obz_readSlotE o1 k r b s d p x ,(num 1) ,(num 2))
						(tr (pth 'anl 'anr 'anr 'anr)
							`(Lsyl xEq2 (Lsyl obz_repEl (sylc xElR ,(car parts) ,(pth 'anl 'anr 'anr 'anl 'anr))))))
					'obz_s33)))
		(theorem F obz_s31 ((o set)) (with-object s31)
			(lets ((g (cadddr s31)) (parts (read-parts g)))
				(by-let s31 `(pr ,word8 0)
					`(La1i ,(op 'obp_opReadOctets `(1 o 1 8 ,slots0 ,octets0 2 0 8 0) (at-object s31) (look g 2) 'obz_load0))
					(read-det `(!! obz_readOctetsE o1 k r b s d p x ,(num 8) ,(num 1) ,(num 2))
						(tr (pth 'anl 'anr 'anr 'anr)
							`(Lsyl xEq2
								(sylc abp_loadUniq
									(mpbid (Lsyl congr_mem_raw_loadRel (iand ,(cadr parts) (iand ,(caddr parts) (iand ,same ,same)))) ,(pth 'anl 'anr 'anr 'anl))
									(La1i obz_load0)))))
					'obz_s32)))
		(theorem F obz_s30 ((o set)) (with-object s30) (by-const s30 0 'obz_s31))

		# A ref_new without arguments, from the state S with X and Y, to block U with the first body, or C with the second
		(define types-none '(Teqtr (ax_mp obx_args0 congr_yb_types) obx_types0))
		(define (types-of o) `(Teqtr (ax_mp obx_newArgs congr_yb_types) (obx_types1 ,(setp 'yo_any) ,(pS (num 1) o))))
		(define (enters-only n eq)
			(lets ((ty (setp (car (block n)))) (ts `(obx_setC ,eq ,ty)))
				(snd `(xInjD ,ts xSetS ,ty ,(setp (cadr (block n))) ,(only prog n `(xSetP ,ts xSetS))))))
		(define (by-new s x y o h2 makes made fails)
			(lets ((g (cadddr s)) (k (body-of s)) (r (list-ref k 1)) (b (list-ref k 2)) (u (list-ref k 3)) (c (list-ref k 5))
					(to (types-of Z)) (full types-none))
				`(!! obz_new o i x y k l ,@(sets s) ,(num r) ,(num b) ,(num u) ,(num c) ,(num x) ,(num y)
					,(setp (cadr (block u))) ,(setp (cadr (block c))) ,(num o) ,(setp h2)
					(obx_setC obx_newArgs ,(setp `(yb_set 0 1 (pr yo_any (yo_ofObj ,o)))))
					,(look g r) ,(at-only g r) ,(look g b) ,(at-only g b)
					(obx_enter ,to ,(list-ref '(obz_p0 obz_p1 obz_p2 obz_p3 obz_p4) u)) ,(enters-only u to)
					(obx_enter ,full ,(list-ref '(obz_p0 obz_p1 obz_p2 obz_p3 obz_p4) c)) ,(enters-only c full)
					,makes ,made ,fails)))
		# the arguments of the new state, a chain with the object that E gives
		(define (made-args store e)
			`(Lsyl congr_yo_state (iand ,store (iand ,same (iand (mEqTrd (La1i obx_newArgs)
				(Lsyl congr_yb_set (iand ,same (iand ,same (Lsyl xEq2 (Lsyl xEq2 ,e)))))) ,same)))))

		# Block 1 with the object of nothing makes the object o
		(define env1 '(yb_set 0 1 (pr yo_any (yo_ofObj 0))))
		(define s10 (state 'obx_start env1 b1))
		(define s11 (after s10 (word64 1) 'obx_start))
		(define s12 (after s11 (word64 8) 'obx_start))
		(theorem F obz_there ((G A B X W class) (hA #"xSet A") (hW #"xSet W")) #"~ A = B /\ pr A W e. G -> pr A W e. yb_set G B X"
			(with-names '((a hA) (v hW))
				(λ (lf eq)
					`(Lsyl (!! xRelI a v hA hW)
						,(ex '(a v)
							`(iand (iand ,(eq 'a #f) ,(eq 'v #f))
								(orrd (iand (mpbird (noteqd (Lsyl Teqeq1 ,(eq 'a #f))) ,(pth 'anl 'anl 'anl)) ,(lf '(wcel (pr a v) G) 'anr)))))))))
		(define nothing (setp '(yo_object yo_refKind 0 0 0 0)))
		(theorem F obz_newNe ((o set) (bound e set)) #"~ E. e pr o e e. obx_start -> ~ mz = o"
			`(ax_mp
				(!! xPut e ,nothing
					(mpbird (Lsyl ,elC (iand (sylc xPairEq (opsSym anl) anr) ,same)) (La1i (obx_here ,Z ,nothing))))
				con3))
		(theorem F obz_makesE ((o h set) (bound e set))
			#"yo_makes obx_start u1 u8 o h -> ~ E. e pr o e e. obx_start /\ h = yb_set obx_start o (yo_object yo_refKind u1 u8 (seq_rep (yo_ofObj mz) u1) (seq_rep mz u8))"
			`(eori (sylc absurd (La1i ,(ne 1 0)) (Lsyl anl anl)) (iand (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr))))
		(theorem F obz_s12 () (string-append "T. -> " (fine s12))
			(let ((is `(Lsyl (!! obz_makesE e) anr)))
				(by-new s12 1 8 1 `(yb_set obx_start 1 ,object) 'obx_makes
					`(sylc obz_onlyC ,(made-args (snd is) same)
						(Lsyl obz_s30 (Lsyl (obz_there ,Z ,nothing) (iand (Lsyl (!! obz_newNe e) ,(fst is)) (La1i (obx_here ,Z ,nothing))))))
					`(sylc obz_onlyC (Lsyl congr_yo_state (iand ,same (iand ,same (iand (La1i obx_args0) ,same)))) (La1i (ax_mp tru obz_s20))))))
		(theorem F obz_s11 () (string-append "T. -> " (fine s11)) (by-const s11 8 'obz_s12))
		(theorem F obz_s10 () (string-append "T. -> " (fine s10)) (by-const s10 1 'obz_s11))

		# Block 0 makes the object of nothing, which can't fail
		(define s00 (state 'obx_start 0 b0))
		(define s01 (after s00 (word64 0) 'obx_start))
		(theorem F obz_s01 () (string-append "T. -> " (fine s01))
			(let ((zero '(iani mEqId mEqId)))
				(named
					(by-new s01 0 0 0 'obx_start `(ax_mp (iani ,zero ,zero) orl)
						`(sylc obz_onlyC
							,(let ((is `(Lsyl (eori anr (sylc absurd anl (La1i ,zero))) anr))) (made-args (snd is) (fst is)))
							(La1i (ax_mp tru obz_s10)))
						`(sylc absurd anr (La1i ,zero))))))
		(theorem F obz_s00 () (string-append "T. -> " (fine s00)) (by-const s00 0 'obz_s01))

		# All of its runs
		(theorem F obz_startAt ((P class) (s set) (bound k set))
			#"s ec. yo_start P <-> E. k (pr mz (pr mz k) e. P /\ s = yo_state obx_start mz mz k)"
			(named '(!! mBeta q (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F pub obz_exits0 ((h set))
			#"h ec. yo_traces obz_prog -> h = mz \/ (h = pr (linux_amd64_exitEvent mz) mz \/ h = pr (linux_amd64_exitEvent u2) mz)"
			(let ((k-is (snd `(xInjD ,Z xSetS ,Z ,(setp b0) ,(only prog 0 (pS Z V))))))
				(named
					(uses '(s t x y n) '(bi1i (!! xTracesAt s t x y n))
						`(Lmpd (Lsyl (bi1i (!! obz_startAt k)) ,(pth 'anr 'anl 'anl))
							,(case-ex '(k)
								(uses '(a i)
									`(Lmpd
										(iand
											,(tr (pth 'anl 'anr 'anl 'anr 'anl)
												`(Lsyl xEq1 ,(tr (snd 'anr) `(Lsyl congr_yo_state (iand ,same (iand ,same (iand ,same (Lsyl ,k-is ,(fst 'anr)))))))))
											,(pth 'anl 'anr 'anr))
										,(at-all '(x n y) '(La1i (ax_mp tru obz_s00))))
									`(mpbird
										(Lsyl obz_fineC
											,(snd `(xInjD xSetS xSetS xSetS xSetS (sylc Teqtr3 ,(pth 'anl 'anl 'anr 'anl 'anr 'anr) ,(fst 'anr)))))
										,(snd 'anr)))))))))
		))
