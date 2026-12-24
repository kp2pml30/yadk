# The places of the names: `bl_place` gives back the place that `bl_put` put at a name, and that of any other name as before.
# As (backend amd64-bootstrap proof sx trie), whose tree has another default
(define-library (backend amd64-baseline proof places)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (backend amd64-baseline proof export select) F) backend/amd64-baseline/proof/export/select:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/places"))
		(import-unit F backend/amd64-baseline/proof/export/select:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(define refl '(La1i mEqId))
		(define bi '(La1i biid))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define (arg-set k p) `(Lsyl sxx_fstSet ,(let loop ((k k) (p `(Lsyl sxx_sndSet ,p))) (if (= k 1) p (loop (- k 1) `(Lsyl sxx_sndSet ,p))))))
		(define (nat-s p) `(Lsyl sx_indSet ,p))
		(define no-s '(La1i sx_noPlace_set))
		(define q0-s '(La1i sx_pCell_set))
		(define (lab-s a b c) `(sxn_syl3 bl_putSet ,a ,b ,c))
		(define (lbl a b c) `(sxn_syl3 sx_place_eq ,a ,b ,c))
		(define (qa-l p) `(sylc bl_placeEq ,p ,refl))
		(define (if-c a b) `(sxn_syl3 ws_ifEq ,bi ,a ,b))
		(define if-hd '(Lsyl ws_ifT (La1i sx_headNode)))
		(define (exps k p) (if (= k 0) p `(exp ,(exps (- k 1) p))))

		# one step of each function
		(theorem F local abl_pqaStep ((L M class))
			#"ws_isSet L -> ws_isSet M -> sx_isNat M -> bl_place L M = ws_if (sx_head L = sym_noPlace) (sx_pCell) (ws_if (sx_head M = sym_Z) (sx_arg1 L) (ws_if (sx_head M = sym_B0) (bl_place (sx_arg2 L) (sx_arg1 M)) (bl_place (sx_arg3 L) (sx_arg1 M))))"
			(lets ((fx '(La1i ws_fstPr)) (sx '(La1i ws_sndPr))
					(nat '(mpbird (La1i (ax_mp ws_sndPr sx_indCong)) anr))
					(hl `(Lsyl Teqeq1 (Lsyl sx_headEq ,fx)))
					(hm `(Lsyl Teqeq1 (Lsyl sx_headEq ,sx)))
					(rc (λ (ar) (tr '(La1i bl_place__rc_app) `(sylc bl_placeEq (Lsyl ,ar ,fx) (Lsyl sxx_arg1Eq ,sx))))))
				(exps 2 (tr `(sylc bl_place_eq ,(h 1 3) ,(h 2 3)) `(Lsyl ws_ifT ,nat)
					`(sxn_syl3 ws_ifEq ,hl ,refl (sxn_syl3 ws_ifEq ,hm (Lsyl sxx_arg1Eq ,fx) (sxn_syl3 ws_ifEq ,hm ,(rc 'sxx_arg2Eq) ,(rc 'sxx_arg3Eq))))))))
		(theorem F local abl_plbStep ((L N Q class))
			#"ws_isSet L -> ws_isSet N -> ws_isSet Q -> sx_isNat N -> bl_put L N Q = ws_if (sx_head N = sym_Z) (ws_if (sx_head L = sym_noPlace) (sx_place Q sx_noPlace sx_noPlace) (sx_place Q (sx_arg2 L) (sx_arg3 L))) (ws_if (sx_head N = sym_B0) (ws_if (sx_head L = sym_noPlace) (sx_place (sx_pCell) (bl_put sx_noPlace (sx_arg1 N) Q) sx_noPlace) (sx_place (sx_arg1 L) (bl_put (sx_arg2 L) (sx_arg1 N) Q) (sx_arg3 L))) (ws_if (sx_head L = sym_noPlace) (sx_place (sx_pCell) sx_noPlace (bl_put sx_noPlace (sx_arg1 N) Q)) (sx_place (sx_arg1 L) (sx_arg2 L) (bl_put (sx_arg3 L) (sx_arg1 N) Q))))"
			(lets ((fx '(La1i ws_fstPr))
					(fs (tr '(Lsyl ws_fstEq (La1i ws_sndPr)) '(La1i ws_fstPr)))
					(ss (tr '(Lsyl ws_sndEq (La1i ws_sndPr)) '(La1i ws_sndPr)))
					(nat `(mpbird (Lsyl sx_indCong ,fs) anr))
					(hn `(Lsyl Teqeq1 (Lsyl sx_headEq ,fs)))
					(hl `(Lsyl Teqeq1 (Lsyl sx_headEq ,fx)))
					(a (λ (k) `(Lsyl ,(list-ref '(sxx_arg1Eq sxx_arg2Eq sxx_arg3Eq) (- k 1)) ,fx)))
					(rc (λ (lp) (tr '(La1i bl_put__rc_app) `(sxn_syl3 bl_putEq ,lp (Lsyl sxx_arg1Eq ,fs) ,ss)))))
				(exps 3 (tr `(sxn_syl3 bl_put_eq ,(h 1 4) ,(h 2 4) ,(h 3 4)) `(Lsyl ws_ifT ,nat)
					`(sxn_syl3 ws_ifEq ,hn (sxn_syl3 ws_ifEq ,hl ,(lbl ss refl refl) ,(lbl ss (a 2) (a 3)))
						(sxn_syl3 ws_ifEq ,hn (sxn_syl3 ws_ifEq ,hl ,(lbl refl (rc refl) refl) ,(lbl (a 1) (rc (a 2)) (a 3)))
							(sxn_syl3 ws_ifEq ,hl ,(lbl refl refl (rc refl)) ,(lbl (a 1) (a 2) (rc (a 3))))))))))

		# bl_put at each form of name
		(theorem F local abl_plbZ ((L Q class))
			#"ws_isSet L -> ws_isSet Q -> bl_put L sx_Z Q = ws_if (sx_head L = sym_noPlace) (sx_place Q sx_noPlace sx_noPlace) (sx_place Q (sx_arg2 L) (sx_arg3 L))"
			`(exp ,(tr (mp* 'abl_plbStep 'anl '(La1i sx_Z_set) 'anr '(La1i sx_isNat_Z)) if-hd)))
		(theorem F local abl_plb0 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> bl_put L (sx_B0 N) Q = ws_if (sx_head L = sym_noPlace) (sx_place (sx_pCell) (bl_put sx_noPlace N Q) sx_noPlace) (sx_place (sx_arg1 L) (bl_put (sx_arg2 L) N Q) (sx_arg3 L))"
			(lets ((nn (h 3 4)) (lb `(sxn_syl3 bl_putEq ,refl (La1i sx_arg1Node) ,refl)))
				(exps 3 (tr (mp* 'abl_plbStep (h 1 4) `(Lsyl sx_B0_set ,(nat-s nn)) (h 2 4) `(sylc sx_isNat_B0 ,nn ,(h 4 4)))
					`(Lsyl ws_ifF ,(ne 'B0 'Z)) if-hd (if-c (lbl refl lb refl) (lbl refl lb refl))))))
		(theorem F local abl_plb1 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> bl_put L (sx_B1 N) Q = ws_if (sx_head L = sym_noPlace) (sx_place (sx_pCell) sx_noPlace (bl_put sx_noPlace N Q)) (sx_place (sx_arg1 L) (sx_arg2 L) (bl_put (sx_arg3 L) N Q))"
			(lets ((lb `(sxn_syl3 bl_putEq ,refl (La1i sx_arg1Node) ,refl)))
				(exps 2 (tr (mp* 'abl_plbStep (h 1 3) `(Lsyl sx_B1_set ,(nat-s 'anr)) (h 2 3) '(Lsyl sx_isNat_B1 anr))
					`(Lsyl ws_ifF ,(ne 'B1 'Z)) `(Lsyl ws_ifF ,(ne 'B1 'B0)) (if-c (lbl refl refl lb) (lbl refl refl lb))))))

		# bl_place at each form of name, in any places and at a node
		(theorem F local abl_pqaLZ ((L class))
			#"ws_isSet L -> bl_place L sx_Z = ws_if (sx_head L = sym_noPlace) (sx_pCell) (sx_arg1 L)"
			(tr (mp* 'abl_pqaStep 'Lid '(La1i sx_Z_set) '(La1i sx_isNat_Z)) (if-c refl if-hd)))
		(theorem F local abl_pqaL0 ((L M class))
			#"ws_isSet L -> sx_isNat M -> ~ M = sx_Z -> bl_place L (sx_B0 M) = ws_if (sx_head L = sym_noPlace) (sx_pCell) (bl_place (sx_arg2 L) M)"
			(exps 2 (tr (mp* 'abl_pqaStep (h 1 3) `(Lsyl sx_B0_set ,(nat-s (h 2 3))) `(sylc sx_isNat_B0 ,(h 2 3) ,(h 3 3)))
				(if-c refl (tr `(Lsyl ws_ifF ,(ne 'B0 'Z)) if-hd `(sylc bl_placeEq ,refl (La1i sx_arg1Node)))))))
		(theorem F local abl_pqaL1 ((L M class))
			#"ws_isSet L -> sx_isNat M -> bl_place L (sx_B1 M) = ws_if (sx_head L = sym_noPlace) (sx_pCell) (bl_place (sx_arg3 L) M)"
			(exps 1 (tr (mp* 'abl_pqaStep 'anl `(Lsyl sx_B1_set ,(nat-s 'anr)) '(Lsyl sx_isNat_B1 anr))
				(if-c refl (tr `(Lsyl ws_ifF ,(ne 'B1 'Z)) `(Lsyl ws_ifF ,(ne 'B1 'B0)) `(sylc bl_placeEq ,refl (La1i sx_arg1Node)))))))
		(define (lab-n n) `(sxn_syl3 sx_place_set ,(h 1 n) ,(h 2 n) ,(h 3 n)))
		(theorem F local abl_pqaZ ((A B C class))
			#"ws_isSet A -> ws_isSet B -> ws_isSet C -> bl_place (sx_place A B C) sx_Z = A"
			(exps 2 (tr `(Lsyl abl_pqaLZ ,(lab-n 3)) `(Lsyl ws_ifF ,(ne 'place 'noPlace)) '(La1i sx_arg1Node))))
		(theorem F local abl_pqa0 ((A B C M class))
			#"ws_isSet A -> ws_isSet B -> ws_isSet C -> sx_isNat M -> ~ M = sx_Z -> bl_place (sx_place A B C) (sx_B0 M) = bl_place B M"
			(exps 4 (tr (mp* 'abl_pqaL0 (lab-n 5) (h 4 5) (h 5 5)) `(Lsyl ws_ifF ,(ne 'place 'noPlace)) (qa-l '(La1i sx_arg2Node)))))
		(theorem F local abl_pqa1 ((A B C M class))
			#"ws_isSet A -> ws_isSet B -> ws_isSet C -> sx_isNat M -> bl_place (sx_place A B C) (sx_B1 M) = bl_place C M"
			(exps 3 (tr (mp* 'abl_pqaL1 (lab-n 4) (h 4 4)) `(Lsyl ws_ifF ,(ne 'place 'noPlace)) (qa-l '(La1i sx_arg3Node)))))
		(theorem F local abl_pqaNo ((M class)) #"sx_isNat M -> bl_place sx_noPlace M = sx_pCell"
			(tr (mp* 'abl_pqaStep no-s (nat-s 'Lid) 'Lid) if-hd))
		(theorem F local abl_pqaIf ((G P wff) (X Y M R S class)
				(h1 #"G -> P -> bl_place X M = R") (h2 #"G -> ~ P -> bl_place Y M = S"))
			#"G -> bl_place (ws_if P X Y) M = ws_if P R S"
			(let ((side (λ (if-l hy) `(exp ,(tr (qa-l `(Lsyl ,if-l anr)) `(Lmpd anr (Lsyl ,hy anl)) (sym `(Lsyl ,if-l anr)))))))
				`(casesd ,(side 'ws_ifT 'h1) ,(side 'ws_ifF 'h2))))
		(theorem F local abl_pifId ((P wff) (A class)) #"ws_if P A A = A" '(cases ws_ifT ws_ifF))

		# the name put: induction on N for all places
		(theorem F local abl_patZ ((L Q class)) #"ws_isSet L -> ws_isSet Q -> bl_place (bl_put L sx_Z Q) sx_Z = Q"
			(exps 1 (tr (qa-l (mp* 'abl_plbZ 'anl 'anr))
				`(abl_pqaIf (a1d ,(mp* 'abl_pqaZ 'anr no-s no-s)) (a1d ,(mp* 'abl_pqaZ 'anr (arg-set 2 'anl) (arg-set 3 'anl))))
				'(La1i abl_pifId))))
		(theorem F local abl_pat0 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> bl_place (bl_put sx_noPlace N Q) N = Q -> bl_place (bl_put (sx_arg2 L) N Q) N = Q -> bl_place (bl_put L (sx_B0 N) Q) (sx_B0 N) = Q"
			(lets ((g (λ (i) (h i 6))) (sN (nat-s (g 3))))
				(exps 5 (tr (qa-l (mp* 'abl_plb0 (g 1) (g 2) (g 3) (g 4)))
					`(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa0 q0-s (lab-s no-s sN (g 2)) no-s (g 3) (g 4)) (g 5)))
						(a1d ,(tr (mp* 'abl_pqa0 (arg-set 1 (g 1)) (lab-s (arg-set 2 (g 1)) sN (g 2)) (arg-set 3 (g 1)) (g 3) (g 4)) (g 6))))
					'(La1i abl_pifId)))))
		(theorem F local abl_pat1 ((L N Q class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat N -> bl_place (bl_put sx_noPlace N Q) N = Q -> bl_place (bl_put (sx_arg3 L) N Q) N = Q -> bl_place (bl_put L (sx_B1 N) Q) (sx_B1 N) = Q"
			(lets ((g (λ (i) (h i 5))) (sN (nat-s (g 3))))
				(exps 4 (tr (qa-l (mp* 'abl_plb1 (g 1) (g 2) (g 3)))
					`(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa1 q0-s no-s (lab-s no-s sN (g 2)) (g 3)) (g 4)))
						(a1d ,(tr (mp* 'abl_pqa1 (arg-set 1 (g 1)) (arg-set 2 (g 1)) (lab-s (arg-set 3 (g 1)) sN (g 2)) (g 3)) (g 5))))
					'(La1i abl_pifId)))))
		(theorem F local abl_patCgL ((Q N X Y class))
			#"X = Y -> (bl_place (bl_put X N Q) N = Q <-> bl_place (bl_put Y N Q) N = Q)"
			`(Teqeqd (sylc bl_placeEq (sxn_syl3 bl_putEq Lid ,refl ,refl) ,refl) ,refl))
		(theorem F local abl_patCgN ((Q X Y class) (bound l set))
			#"X = Y -> (A. l bl_place (bl_put l X Q) X = Q <-> A. l bl_place (bl_put l Y Q) Y = Q)"
			`(!! aleqd l (Teqeqd (sylc bl_placeEq (sxn_syl3 bl_putEq ,refl Lid ,refl) Lid) ,refl)))
		(define (get-at cg) `(exp @ mpbid (Lsyl ,cg (Lsyl (bi2i mSetEq) anl)) anr))
		(theorem F local abl_patRen ((Q N class) (bound l k set))
			#"A. l bl_place (bl_put l N Q) N = Q -> A. k bl_place (bl_put k N Q) N = Q"
			`(!! iald k (!! get l ,(get-at 'abl_patCgL))))
		(theorem F local abl_patInst ((Q N L class) (bound k set))
			#"A. k bl_place (bl_put k N Q) N = Q -> ws_isSet L -> bl_place (bl_put L N Q) N = Q"
			`(exp @ !! opsUse a anr @ mpbid (Lsyl abl_patCgL anr) @ Lsyl (!! get k ,(get-at 'abl_patCgL)) anll))
		(define arg2-l '(La1i (ax_mp (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_sndSet) sxx_fstSet)))
		(define arg3-l '(La1i (ax_mp (ax_mp (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_sndSet) sxx_sndSet) sxx_fstSet)))
		# the step for all places, from the hypothesis renamed apart from the places it is used at
		(define (inst n s) `(sylc abl_patInst ,(h 1 n) ,s))
		(theorem F local abl_pat0All ((N Q class) (bound l k set))
			#"A. k bl_place (bl_put k N Q) N = Q -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> A. l bl_place (bl_put l (sx_B0 N) Q) (sx_B0 N) = Q"
			(exps 3 `(!! iald l ,(mp* 'abl_pat0 '(La1i ws_setSet) (h 2 4) (h 3 4) (h 4 4) (inst 4 no-s) (inst 4 arg2-l)))))
		(theorem F local abl_pat1All ((N Q class) (bound l k set))
			#"A. k bl_place (bl_put k N Q) N = Q -> ws_isSet Q -> sx_isNat N -> A. l bl_place (bl_put l (sx_B1 N) Q) (sx_B1 N) = Q"
			(exps 2 `(!! iald l ,(mp* 'abl_pat1 '(La1i ws_setSet) (h 2 3) (h 3 3) (inst 3 no-s) (inst 3 arg3-l)))))
		(theorem F pub abl_atName ((L N Q class))
			#"sx_isPlaces L -> sx_isNat N -> sx_isPlace Q -> bl_place (bl_put L N Q) N = Q"
			(lets ((K '(cab w (wal l (wceq (bl_place (bl_put (cv l) (cv w) Q) (cv w)) Q))))
					(abI '(!! sx_abI w v (!! abl_patCgN l))) (abE '(!! sx_abE w v (!! abl_patCgN l)))
					(ih (λ (n) `(Lsyl (!! abl_patRen l k) (Lsyl ,abE ,(h 3 n)))))
					(hz `(sylc ,abI (La1i sx_Z_set) (!! iald l (sylc abl_patZ (La1i ws_setSet) Lid))))
					(h0 (exps 3 `(sylc ,abI (Lsyl sx_B0_set ,(nat-s (h 2 4))) ,(mp* '(!! abl_pat0All l k) (ih 4) (h 1 4) (h 2 4) (h 4 4)))))
					(h1 (exps 2 `(sylc ,abI (Lsyl sx_B1_set ,(nat-s (h 2 3))) ,(mp* '(!! abl_pat1All l k) (ih 3) (h 1 3) (h 2 3)))))
					(ind `(! sxa_natIndD (ws_isSet Q) ,K N x ,hz ,h0 ,h1)))
				(exps 2 `(sylc abl_patInst (Lsyl (!! abl_patRen l k) (Lsyl ,abE (sylc ,ind ,(nat-s (h 3 3)) ,(h 2 3)))) ,(nat-s (h 1 3))))))

		# the other names: induction on N for all places and names M, as a pair; at each N, cases of M
		(theorem F local abl_pneCg ((Q N X A B class))
			#"ws_fst X = A -> ws_snd X = B -> ((sx_isNat (ws_snd X) -> ~ ws_snd X = N -> bl_place (bl_put (ws_fst X) N Q) (ws_snd X) = bl_place (ws_fst X) (ws_snd X)) <-> (sx_isNat B -> ~ B = N -> bl_place (bl_put A N Q) B = bl_place A B))"
			`(exp @ imeqd (Lsyl sx_indCong anr) @ imeqd (noteqd (Teqeqd anr ,refl))
				(Teqeqd (sylc bl_placeEq (sxn_syl3 bl_putEq anl ,refl ,refl) anr) (sylc bl_placeEq anl anr))))
		(theorem F local abl_pneCgP ((Q N X Y class))
			#"X = Y -> ((sx_isNat (ws_snd X) -> ~ ws_snd X = N -> bl_place (bl_put (ws_fst X) N Q) (ws_snd X) = bl_place (ws_fst X) (ws_snd X)) <-> (sx_isNat (ws_snd Y) -> ~ ws_snd Y = N -> bl_place (bl_put (ws_fst Y) N Q) (ws_snd Y) = bl_place (ws_fst Y) (ws_snd Y)))"
			'(sylc abl_pneCg ws_fstEq ws_sndEq))
		(theorem F local abl_pneCgN ((Q X Y class) (bound p set))
			#"X = Y -> (A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = X -> bl_place (bl_put (ws_fst p) X Q) (ws_snd p) = bl_place (ws_fst p) (ws_snd p)) <-> A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = Y -> bl_place (bl_put (ws_fst p) Y Q) (ws_snd p) = bl_place (ws_fst p) (ws_snd p)))"
			`(!! aleqd p (imeqd ,bi (imeqd (noteqd (Teqeqd ,refl Lid)) (Teqeqd (sylc bl_placeEq (sxn_syl3 bl_putEq ,refl Lid ,refl) ,refl) ,refl)))))
		(theorem F local abl_pneRen ((Q N class) (bound p q set))
			#"A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = N -> bl_place (bl_put (ws_fst p) N Q) (ws_snd p) = bl_place (ws_fst p) (ws_snd p)) -> A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> bl_place (bl_put (ws_fst q) N Q) (ws_snd q) = bl_place (ws_fst q) (ws_snd q))"
			`(!! iald q (!! get p ,(get-at 'abl_pneCgP))))
		(theorem F local abl_pneInst ((Q N A B class) (bound q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> bl_place (bl_put (ws_fst q) N Q) (ws_snd q) = bl_place (ws_fst q) (ws_snd q)) -> ws_isSet A -> ws_isSet B -> sx_isNat B -> ~ B = N -> bl_place (bl_put A N Q) B = bl_place A B"
			`(exp @ exp @ !! opsUse a (sylc ws_prSet ,(h 2 3) ,(h 3 3)) @
				mpbid (sylc abl_pneCg ,(tr '(Lsyl ws_fstEq anr) '(La1i ws_fstPr)) ,(tr '(Lsyl ws_sndEq anr) '(La1i ws_sndPr))) @
				Lsyl (!! get q ,(get-at 'abl_pneCgP)) ,(h 1 4)))
		(theorem F local abl_pneCgM ((Q L N X Y class))
			#"X = Y -> ((~ X = N -> bl_place (bl_put L N Q) X = bl_place L X) <-> (~ Y = N -> bl_place (bl_put L N Q) Y = bl_place L Y))"
			`(imeqd (noteqd (Teqeqd Lid ,refl)) (Teqeqd (sylc bl_placeEq ,refl Lid) (sylc bl_placeEq ,refl Lid))))
		(theorem F local abl_pneM ((G wff) (L N Q M class) (bound m set)
				(hz #"G -> ~ sx_Z = N -> bl_place (bl_put L N Q) sx_Z = bl_place L sx_Z")
				(h0 #"G -> sx_isNat m -> ~ m = sx_Z -> ~ sx_B0 m = N -> bl_place (bl_put L N Q) (sx_B0 m) = bl_place L (sx_B0 m)")
				(h1 #"G -> sx_isNat m -> ~ sx_B1 m = N -> bl_place (bl_put L N Q) (sx_B1 m) = bl_place L (sx_B1 m)"))
			#"G -> sx_isNat M -> ~ M = N -> bl_place (bl_put L N Q) M = bl_place L M"
			(lets ((K '(cab u (wi (wn (wceq (cv u) N)) (wceq (bl_place (bl_put L N Q) (cv u)) (bl_place L (cv u))))))
					(abI '(!! sx_abI u v abl_pneCgM)))
				`(exp @ Lsyl (!! sx_abE u v abl_pneCgM) @ sylc
					(! sxa_natIndD G ,K M m
						(sylc ,abI (La1i sx_Z_set) hz)
						,(exps 3 `(sylc ,abI (Lsyl sx_B0_set ,(nat-s (h 2 4))) ,(mp* 'h0 (h 1 4) (h 2 4) (h 4 4))))
						,(exps 2 `(sylc ,abI (Lsyl sx_B1_set ,(nat-s (h 2 3))) ,(mp* 'h1 (h 1 3) (h 2 3)))))
					anl anr)))
		(theorem F local abl_pneZ ((L Q M class))
			#"ws_isSet L -> ws_isSet Q -> sx_isNat M -> ~ M = sx_Z -> bl_place (bl_put L sx_Z Q) M = bl_place L M"
			(lets ((sL (λ (n) `(Lsyl anl ,(h 1 n)))) (sQ (λ (n) `(Lsyl anr ,(h 1 n))))
					(lb (λ (n) (qa-l (mp* 'abl_plbZ (sL n) (sQ n)))))
					(p0 (tr (lb 4) `(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa0 (sQ 4) no-s no-s (h 2 4) (h 3 4)) `(Lsyl abl_pqaNo ,(h 2 4))))
							(a1d ,(mp* 'abl_pqa0 (sQ 4) (arg-set 2 (sL 4)) (arg-set 3 (sL 4)) (h 2 4) (h 3 4))))
						(sym (mp* 'abl_pqaL0 (sL 4) (h 2 4) (h 3 4)))))
					(p1 (tr (lb 3) `(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa1 (sQ 3) no-s no-s (h 2 3)) `(Lsyl abl_pqaNo ,(h 2 3))))
							(a1d ,(mp* 'abl_pqa1 (sQ 3) (arg-set 2 (sL 3)) (arg-set 3 (sL 3)) (h 2 3))))
						(sym (mp* 'abl_pqaL1 (sL 3) (h 2 3))))))
				`(exp @ !! abl_pneM m (La1i (ax_mp mEqId (Lcom12 absurd))) ,(exps 3 p0) ,(exps 2 p1))))
		(theorem F local abl_pne0 ((L N Q M class) (bound q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> bl_place (bl_put (ws_fst q) N Q) (ws_snd q) = bl_place (ws_fst q) (ws_snd q)) -> ws_isSet L -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> sx_isNat M -> ~ M = sx_B0 N -> bl_place (bl_put L (sx_B0 N) Q) M = bl_place L M"
			(lets ((g (λ (i n) (if (= n 1) (h i 5) `(Lsyl ,(h i 5) ,(h 1 n)))))
					(sN (λ (n) (nat-s (g 4 n))))
					(lb (λ (n) (qa-l (mp* 'abl_plb0 (g 2 n) (g 3 n) (g 4 n) (g 5 n)))))
					(no-lb (λ (n) (lab-s no-s (sN n) (g 3 n))))
					(a-lb (λ (n) (lab-s (arg-set 2 (g 2 n)) (sN n) (g 3 n))))
					(a1 (λ (n) (arg-set 1 (g 2 n)))) (a3 (λ (n) (arg-set 3 (g 2 n))))
					(ih (λ (s) (mp* 'abl_pneInst (g 1 4) s (nat-s (h 2 4)) (h 2 4) `(mtd ,(h 4 4) (La1i sx_B0_eq)))))
					(pz (tr (lb 1) `(abl_pqaIf (a1d ,(mp* 'abl_pqaZ q0-s (no-lb 1) no-s)) (a1d ,(mp* 'abl_pqaZ (a1 1) (a-lb 1) (a3 1))))
						(sym `(Lsyl abl_pqaLZ ,(g 2 1)))))
					(p0 (tr (lb 4) `(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa0 q0-s (no-lb 4) no-s (h 2 4) (h 3 4)) (ih no-s) `(Lsyl abl_pqaNo ,(h 2 4))))
							(a1d ,(tr (mp* 'abl_pqa0 (a1 4) (a-lb 4) (a3 4) (h 2 4) (h 3 4)) (ih (arg-set 2 (g 2 4))))))
						(sym (mp* 'abl_pqaL0 (g 2 4) (h 2 4) (h 3 4)))))
					(p1 (tr (lb 3) `(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa1 q0-s (no-lb 3) no-s (h 2 3)) `(Lsyl abl_pqaNo ,(h 2 3))))
							(a1d ,(mp* 'abl_pqa1 (a1 3) (a-lb 3) (a3 3) (h 2 3))))
						(sym (mp* 'abl_pqaL1 (g 2 3) (h 2 3))))))
				(exps 4 `(!! abl_pneM m (a1d ,pz) ,(exps 3 p0) ,(exps 2 p1)))))
		(theorem F local abl_pne1 ((L N Q M class) (bound q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> bl_place (bl_put (ws_fst q) N Q) (ws_snd q) = bl_place (ws_fst q) (ws_snd q)) -> ws_isSet L -> ws_isSet Q -> sx_isNat N -> sx_isNat M -> ~ M = sx_B1 N -> bl_place (bl_put L (sx_B1 N) Q) M = bl_place L M"
			(lets ((g (λ (i n) (if (= n 1) (h i 4) `(Lsyl ,(h i 4) ,(h 1 n)))))
					(sN (λ (n) (nat-s (g 4 n))))
					(lb (λ (n) (qa-l (mp* 'abl_plb1 (g 2 n) (g 3 n) (g 4 n)))))
					(no-lb (λ (n) (lab-s no-s (sN n) (g 3 n))))
					(a-lb (λ (n) (lab-s (arg-set 3 (g 2 n)) (sN n) (g 3 n))))
					(a1 (λ (n) (arg-set 1 (g 2 n)))) (a2 (λ (n) (arg-set 2 (g 2 n))))
					(ih (λ (s) (mp* 'abl_pneInst (g 1 3) s (nat-s (h 2 3)) (h 2 3) `(mtd ,(h 3 3) (La1i sx_B1_eq)))))
					(pz (tr (lb 1) `(abl_pqaIf (a1d ,(mp* 'abl_pqaZ q0-s no-s (no-lb 1))) (a1d ,(mp* 'abl_pqaZ (a1 1) (a2 1) (a-lb 1))))
						(sym `(Lsyl abl_pqaLZ ,(g 2 1)))))
					(p0 (tr (lb 4) `(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa0 q0-s no-s (no-lb 4) (h 2 4) (h 3 4)) `(Lsyl abl_pqaNo ,(h 2 4))))
							(a1d ,(mp* 'abl_pqa0 (a1 4) (a2 4) (a-lb 4) (h 2 4) (h 3 4))))
						(sym (mp* 'abl_pqaL0 (g 2 4) (h 2 4) (h 3 4)))))
					(p1 (tr (lb 3) `(abl_pqaIf (a1d ,(tr (mp* 'abl_pqa1 q0-s no-s (no-lb 3) (h 2 3)) (ih no-s) `(Lsyl abl_pqaNo ,(h 2 3))))
							(a1d ,(tr (mp* 'abl_pqa1 (a1 3) (a2 3) (a-lb 3) (h 2 3)) (ih (arg-set 3 (g 2 3))))))
						(sym (mp* 'abl_pqaL1 (g 2 3) (h 2 3))))))
				(exps 3 `(!! abl_pneM m (a1d ,pz) ,(exps 3 p0) ,(exps 2 p1)))))
		(define fst-p '(La1i (ax_mp ws_setSet sxx_fstSet)))
		(theorem F local abl_pne0All ((N Q class) (bound p q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> bl_place (bl_put (ws_fst q) N Q) (ws_snd q) = bl_place (ws_fst q) (ws_snd q)) -> ws_isSet Q -> sx_isNat N -> ~ N = sx_Z -> A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = sx_B0 N -> bl_place (bl_put (ws_fst p) (sx_B0 N) Q) (ws_snd p) = bl_place (ws_fst p) (ws_snd p))"
			(exps 3 `(!! iald p ,(mp* 'abl_pne0 (h 1 4) fst-p (h 2 4) (h 3 4) (h 4 4)))))
		(theorem F local abl_pne1All ((N Q class) (bound p q set))
			#"A. q (sx_isNat (ws_snd q) -> ~ ws_snd q = N -> bl_place (bl_put (ws_fst q) N Q) (ws_snd q) = bl_place (ws_fst q) (ws_snd q)) -> ws_isSet Q -> sx_isNat N -> A. p (sx_isNat (ws_snd p) -> ~ ws_snd p = sx_B1 N -> bl_place (bl_put (ws_fst p) (sx_B1 N) Q) (ws_snd p) = bl_place (ws_fst p) (ws_snd p))"
			(exps 2 `(!! iald p ,(mp* 'abl_pne1 (h 1 3) fst-p (h 2 3) (h 3 3)))))
		(theorem F pub abl_atNameNe ((L N M Q class))
			#"sx_isPlaces L -> sx_isNat N -> sx_isNat M -> sx_isPlace Q -> ~ M = N -> bl_place (bl_put L N Q) M = bl_place L M"
			(lets ((K '(cab w (wal p (wi (sx_isNat (ws_snd (cv p))) (wi (wn (wceq (ws_snd (cv p)) (cv w)))
						(wceq (bl_place (bl_put (ws_fst (cv p)) (cv w) Q) (ws_snd (cv p))) (bl_place (ws_fst (cv p)) (ws_snd (cv p)))))))))
					(abI '(!! sx_abI w v (!! abl_pneCgN p))) (abE '(!! sx_abE w v (!! abl_pneCgN p)))
					(ih (λ (n) `(Lsyl (!! abl_pneRen p q) (Lsyl ,abE ,(h 3 n)))))
					(hz `(sylc ,abI (La1i sx_Z_set) (!! iald p (sylc abl_pneZ ,fst-p Lid))))
					(h0 (exps 3 `(sylc ,abI (Lsyl sx_B0_set ,(nat-s (h 2 4))) ,(mp* '(!! abl_pne0All p q) (ih 4) (h 1 4) (h 2 4) (h 4 4)))))
					(h1 (exps 2 `(sylc ,abI (Lsyl sx_B1_set ,(nat-s (h 2 3))) ,(mp* '(!! abl_pne1All p q) (ih 3) (h 1 3) (h 2 3)))))
					(ind `(! sxa_natIndD (ws_isSet Q) ,K N x ,hz ,h0 ,h1))
					(all `(Lsyl (!! abl_pneRen p q) (Lsyl ,abE (sylc ,ind ,(nat-s (h 4 5)) ,(h 2 5))))))
				(exps 4 (mp* 'abl_pneInst all (nat-s (h 1 5)) (nat-s (h 3 5)) (h 3 5) (h 5 5)))))))
