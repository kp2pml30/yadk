# A value of an exported function as one of the source machine: the names of its constructors become their numbers
(define-library (frontend sx link value)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) ne)
		(only (frontend sx text terms) open)
		(prefix (only (bootstrap sx rec size) F) bootstrap/sx/rec/size:)
		(prefix (only (bootstrap sx export base) F) bootstrap/sx/export/base:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/value"))
		(import-unit F bootstrap/sx/rec/size:F)
		(import-unit F bootstrap/sx/export/base:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(define refl '(La1i mEqId))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (fstq h) `(Lsyl ws_fstEq ,h))
		(define (sndq h) `(Lsyl ws_sndEq ,h))
		(define (prq a b) `(sylc ws_prEq ,a ,b))
		(define (ifq c a b) `(sxn_syl3 ws_ifEq ,c ,a ,b))
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define set0 '(La1i (ax_mp pZeroNat ws_natSet)))
		(define set1 '(La1i (ax_mp tu1 ws_natSet)))
		(define set2 '(La1i (ax_mp tu2 ws_natSet)))

		# -- Keys: `(0, node)`, `(1, list)` for a list that is not empty, and `(2, _)`, where the recursion stops
		(def F slk_key ((L class)) class #"ws_pr (ws_if (L = mz) u2 u1) L")
		(def F slk_R1v ((Y class)) class #"ws_if (ws_fst Y = mz) (ws_pr u2 mz) (ws_pr mz (ws_fst (ws_snd Y)))")
		(def F slk_R2v ((Y class)) class #"slk_key (ws_snd (ws_snd Y))")
		(def F slk_Kv ((C Y D class)) class #"pr (ws_if (ws_fst Y = mz) (sxb_ap C (ws_fst (ws_snd Y))) (ws_fst D)) (ws_snd D)")
		(def F slk_R1 ((dummy y set)) class #"sxb_fn y (slk_R1v y)")
		(def F slk_R2 ((dummy y set)) class #"sxb_fn y (slk_R2v y)")
		(def F slk_K ((C class) (dummy y d set)) class #"sxb_fn2 y d (slk_Kv C y d)")
		(def F slk_tr ((C K class)) class #"sxb_tr slk_R1 slk_R2 (slk_K C) u2 mz K")
		(def F slk_val ((C X class)) class #"slk_tr C (ws_pr mz X)")
		(def F slk_vals ((C L class)) class #"slk_tr C (slk_key L)")
		(theorem F slkKeyEq ((L M class)) #"L = M -> slk_key L = slk_key M" (prq (ifq '(Lsyl Teqeq1 Lid) refl refl) 'Lid))
		(theorem F slkR1vEq ((X Y class)) #"X = Y -> slk_R1v X = slk_R1v Y"
			(ifq `(Lsyl Teqeq1 ,(fstq 'Lid)) refl (prq refl (fstq (sndq 'Lid)))))
		(theorem F slkR2vEq ((X Y class)) #"X = Y -> slk_R2v X = slk_R2v Y" `(Lsyl slkKeyEq ,(sndq (sndq 'Lid))))
		(theorem F slkKvEq ((C X Y D E class)) #"X = Y -> D = E -> slk_Kv C X D = slk_Kv C Y E"
			`(exp (sylc xPairEq ,(ifq `(Lsyl Teqeq1 ,(fstq 'anl)) `(sylc sxb_apEq ,refl ,(fstq (sndq 'anl))) (fstq 'anr)) ,(sndq 'anr))))
		(theorem F slkTrEq ((C K J class)) #"K = J -> slk_tr C K = slk_tr C J" 'sxb_trEq)
		(theorem F pub slk_valEq ((C X Y class)) #"X = Y -> slk_val C X = slk_val C Y" `(Lsyl slkTrEq ,(prq refl 'Lid)))
		(theorem F pub slk_valsEq ((C L M class)) #"L = M -> slk_vals C L = slk_vals C M" '(Lsyl slkTrEq slkKeyEq))
		(theorem F slkTrSet ((C K class)) #"ws_isSet (slk_tr C K)" 'sxd_trSet)
		(theorem F pub slk_valSet ((C X class)) #"ws_isSet (slk_val C X)" 'slkTrSet)
		(theorem F pub slk_valsSet ((C L class)) #"ws_isSet (slk_vals C L)" 'slkTrSet)

		(theorem F slkKeySet ((L class)) #"ws_isSet L -> ws_isSet (slk_key L)" `(sylc ws_prSet (sylc sxx_ifSet ,set2 ,set1) Lid))
		(theorem F slkR1Set ((Y class)) #"ws_isSet Y -> ws_isSet (slk_R1v Y)"
			`(sylc sxx_ifSet (sylc ws_prSet ,set2 ,set0) (sylc ws_prSet ,set0 (Lsyl sxx_fstSet sxx_sndSet))))
		(theorem F slkR2Set ((Y class)) #"ws_isSet Y -> ws_isSet (slk_R2v Y)" '(Lsyl slkKeySet (Lsyl sxx_sndSet sxx_sndSet)))
		(theorem F slkR1At ((Y class)) #"ws_isSet Y -> sxb_ap slk_R1 Y = slk_R1v Y" (with-dummies (y) '(sylc (sxb_apFn slkR1vEq) Lid slkR1Set)))
		(theorem F slkR2At ((Y class)) #"ws_isSet Y -> sxb_ap slk_R2 Y = slk_R2v Y" (with-dummies (y) '(sylc (sxb_apFn slkR2vEq) Lid slkR2Set)))
		(theorem F slkKAt ((C Y D class)) #"ws_isSet Y -> ws_isSet D -> ws_isSet (slk_Kv C Y D) -> sxb_ap (slk_K C) (ws_pr Y D) = slk_Kv C Y D"
			(with-dummies (y d) '(sxb_apFn2 slkKvEq)))

		# -- `C` gives each name a set, and no 2 names the same one
		(def F slk_names ((C class) (dummy s t set)) wff #"A. s (ws_isSet (sxb_ap C s) /\ A. t (sxb_ap C s = sxb_ap C t -> s = t))")
		(theorem F slkNamesAt ((C class) (bound s t set)) #"slk_names C <-> A. s (ws_isSet (sxb_ap C s) /\ A. t (sxb_ap C s = sxb_ap C t -> s = t))"
			'(ibii Lid Lid))
		(theorem F slkNamesSet0 ((C S class) (bound s t set)) #"slk_names C /\ ws_isSet S -> ws_isSet (sxb_ap C S)"
			`(!! opsUse s anr @ sylc sxx_setEq (sylc sxb_apEq ,refl anr) (Lsyl anl (Lsyl (!! eal s) (Lsyl (bi1i (!! slkNamesAt s t)) (Lsyl anl anl))))))
		(theorem F slkNamesSet ((C S class)) #"slk_names C /\ ws_isSet S -> ws_isSet (sxb_ap C S)" (with-dummies (d1 d2) 'slkNamesSet0))

		# -- What the recursion reaches
		(def F local slk_has ((C K class)) wff #"sx_ind (sxbr_tr slk_R1 slk_R2 (slk_K C) u2 mz) (ws_pr K (slk_tr C K))")
		(theorem F slkHasC ((C K J class)) #"K = J -> (slk_has C K <-> slk_has C J)" `(Lsyl sx_indCong ,(prq 'Lid '(Lsyl slkTrEq Lid))))
		(define (mp* lem args) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem (car args)) (cdr args)))
		(define (str . l) (foldr string-append "" l))
		(define nset '(La1i (ax_mp ws_sndPr (ax_mp ws_sndPr ws_prEq))))
		(define G #"slk_names C /\ ((ws_isSet Y /\ ~ ws_fst Y = u2) /\ (slk_has C (slk_R1v Y) /\ slk_has C (slk_R2v Y)))")
		(define D "(ws_pr (slk_tr C (slk_R1v Y)) (slk_tr C (slk_R2v Y)))")
		(define D1 "(ws_pr (ws_snd (ws_pr (slk_R1v Y) (slk_tr C (slk_R1v Y)))) (ws_snd (ws_pr (slk_R2v Y) (slk_tr C (slk_R2v Y)))))")
		(theorem F slkStep ((C Y class)) (str G " -> slk_has C Y /\\ slk_tr C Y = slk_Kv C Y " D)
			(let ((y-set '(Lsyl anl (Lsyl anl anr))) (d-set '(sylc ws_prSet (La1i slkTrSet) (La1i slkTrSet))))
				`(:steps
					(k-set ,(str G " -> ws_isSet (slk_Kv C Y " D ")")
						(sylc sxd_prSet
							(sylc sxx_ifSet (Lsyl slkNamesSet (iand anl (Lsyl sxx_fstSet (Lsyl sxx_sndSet ,y-set)))) (Lsyl sxx_fstSet ,d-set))
							(Lsyl sxx_sndSet ,d-set)))
					(k-at ,(str G " -> sxb_ap (slk_K C) (ws_pr Y " D1 ") = slk_Kv C Y " D)
						,(tr `(sylc sxb_apEq ,refl ,(prq refl nset)) `(sxn_syl3 slkKAt ,y-set ,d-set k-set)))
					(in ,(str G " -> sx_ind (sxbr_tr slk_R1 slk_R2 (slk_K C) u2 mz) (ws_pr Y (slk_Kv C Y " D "))")
						(mpbid (Lsyl sx_indCong ,(prq refl 'k-at))
							,(mp* 'sxb_trI1
								(list y-set '(Lsyl anr (Lsyl anl anr)) (tr f1 (sym `(Lsyl slkR1At ,y-set))) (tr f1 (sym `(Lsyl slkR2At ,y-set)))
									`(sylc sxx_setEq ,(sym 'k-at) k-set) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))))))
					(val ,(str G " -> slk_tr C Y = slk_Kv C Y " D) (sylc sxb_trVal k-set in))
					(iand (mpbird (Lsyl sx_indCong ,(prq refl 'val)) in) val))))
		(theorem F slkStop ((C class)) #"slk_has C (ws_pr u2 mz) /\ slk_tr C (ws_pr u2 mz) = mz"
			(lets ((k '(ax_mp (ax_mp pZeroNat ws_natSet) (ax_mp (ax_mp tu2 ws_natSet) ws_prSet))) (z '(ax_mp pZeroNat ws_natSet))
					(v `(ax_mp ws_fstPr (ax_mp ,z (ax_mp ,k sxb_trZ)))))
				`(ax_mp ,v (ax_mp (mpbir (ax_mp (ax_mp ,v (ax_mp mEqId ws_prEq)) sx_indCong) (ax_mp ws_fstPr (ax_mp ,z (ax_mp ,k sxb_trI0)))) ian))))
		(theorem F slkKeyNil () #"slk_key mz = ws_pr u2 mz" '(ax_mp mEqId (ax_mp (ax_mp mEqId ws_ifT) ws_prEq)))
		(theorem F slkKeyCons ((X L class)) #"slk_key (ws_pr X L) = ws_pr u1 (ws_pr X L)" '(ax_mp mEqId (ax_mp (ax_mp ws_prNe ws_ifF) ws_prEq)))
		(theorem F slkHasNil ((C class)) #"slk_has C (slk_key mz)" '(mpbir (ax_mp slkKeyNil slkHasC) (ax_mp slkStop anl)))
		(theorem F pub slk_valsNil ((C class)) #"slk_vals C mz = mz" '(mEqTr (ax_mp slkKeyNil slkTrEq) (ax_mp slkStop anr)))
		(theorem F slkNode ((C S L class))
			#"slk_names C /\ ((ws_isSet S /\ ws_isSet L) /\ slk_has C (slk_key L)) -> slk_has C (ws_pr mz (sx_node S L)) /\ slk_val C (sx_node S L) = pr (sxb_ap C S) (slk_vals C L)"
			(lets ((set-l '(Lsyl anr (Lsyl anl anr))) (set-s '(Lsyl anl (Lsyl anl anr)))
					(l (tr (sndq s1) s1))
					(r1 '(La1i (ax_mp ws_fstPr ws_ifT))) (r2 `(Lsyl slkKeyEq ,l)))
				`(Lsyl (iand anl (mEqTrd anr (La1i (ax_mp (mEqTr ws_sndPr (ax_mp (ax_mp (mEqTr (ax_mp ws_sndPr ws_sndEq) ws_sndPr) slkKeyEq) slkTrEq))
								(ax_mp (mEqTr (ax_mp ws_fstPr ws_ifT) (ax_mp (mEqTr (ax_mp ws_sndPr ws_fstEq) ws_fstPr) (ax_mp mEqId sxb_apEq))) xPairEq)))))
					(Lsyl slkStep
						(iand anl
							(iand (iand (sylc ws_prSet ,set0 (sylc ws_prSet ,set-s ,set-l)) (La1i (mtbir (ax_mp ws_fstPr Teqeq1) ,(ne 0 2))))
								(iand (mpbird (Lsyl slkHasC ,r1) (La1i (ax_mp slkStop anl))) (mpbird (Lsyl slkHasC ,r2) (Lsyl anr anr)))))))))
		(theorem F slkCons ((C X L class))
			#"slk_names C /\ ((ws_isSet X /\ ws_isSet L) /\ (slk_has C (ws_pr mz X) /\ slk_has C (slk_key L))) -> slk_has C (slk_key (ws_pr X L)) /\ slk_vals C (ws_pr X L) = pr (slk_val C X) (slk_vals C L)"
			(lets ((set-l '(Lsyl anr (Lsyl anl anr))) (set-x '(Lsyl anl (Lsyl anl anr)))
					(no `(mtbir (ax_mp ws_fstPr Teqeq1) ,(ne 1 0)))
					(r1c `(mEqTr (ax_mp ,no ws_ifF) (ax_mp (mEqTr (ax_mp ws_sndPr ws_fstEq) ws_fstPr) (ax_mp mEqId ws_prEq))))
					(r2c '(ax_mp (mEqTr (ax_mp ws_sndPr ws_sndEq) ws_sndPr) slkKeyEq)))
				`(Lsyl
					(iand (mpbird (La1i (ax_mp slkKeyCons slkHasC)) anl)
						(mEqTrd (La1i (ax_mp slkKeyCons slkTrEq))
							(mEqTrd anr (La1i (ax_mp (mEqTr ws_sndPr (ax_mp ,r2c slkTrEq))
										(ax_mp (mEqTr (ax_mp ,no ws_ifF) (mEqTr ws_fstPr (ax_mp ,r1c slkTrEq))) xPairEq))))))
					(Lsyl slkStep
						(iand anl
							(iand (iand (sylc ws_prSet ,set1 (sylc ws_prSet ,set-x ,set-l)) (La1i (mtbir (ax_mp ws_fstPr Teqeq1) ,(ne 1 2))))
								(iand (mpbird (La1i (ax_mp ,r1c slkHasC)) (Lsyl anl (Lsyl anr anr)))
									(mpbird (La1i (ax_mp ,r2c slkHasC)) (Lsyl anr (Lsyl anr anr))))))))))

		# -- Values that end, and lists of them. Induction over both at once
		(def F slk_ok ((X class)) wff #"ws_isSet X /\ sx_sized X")
		(def F slk_oks ((L class)) wff #"ws_isSet L /\ sx_lsized L")
		(theorem F slkSetC ((X Y class)) #"X = Y -> (ws_isSet X <-> ws_isSet Y)" '(ibid sxx_setEq (Lsyl sxx_setEq Teqcom)))
		(theorem F pub slk_okC ((X Y class)) #"X = Y -> (slk_ok X <-> slk_ok Y)" '(aneqd slkSetC sx_sizedEq))
		(theorem F slkOksC ((X Y class)) #"X = Y -> (slk_oks X <-> slk_oks Y)" '(aneqd slkSetC sx_lsizedEq))
		(theorem F pub slk_oksNil () #"slk_oks mz" '(ax_mp sx_lsizedZ (ax_mp (ax_mp pZeroNat ws_natSet) ian)))
		(theorem F pub slk_oksCons ((X L class)) #"slk_ok X -> slk_oks L -> slk_oks (ws_pr X L)"
			`(exp (iand (sylc ws_prSet (Lsyl anl anl) (Lsyl anl anr))
					(Lsyl anl ,(mp* 'sx_lsizedCons '((Lsyl anl anl) (Lsyl anl anr) (Lsyl anr anl) (Lsyl anr anr)))))))
		(theorem F pub slk_okNode ((S L class) (h #"ws_isSet S")) #"slk_oks L -> slk_ok (sx_node S L)"
			`(iand (sylc ws_prSet (La1i h) anl) (Lsyl anl (sxn_syl3 sx_sizedNode (La1i h) anl anr))))
		(define (cj m k x) (let loop ((j 1) (p x)) (cond ((= j m) p) ((= j k) (list 'Lsyl 'anl p)) (else (loop (+ j 1) (list 'Lsyl 'anr p))))))
		(def F local slk_at ((P Q K class)) wff
			#"(ws_fst K = mz -> slk_ok (ws_snd K) /\ ws_snd K e. P) /\ (ws_fst K = ms mz -> slk_oks (ws_snd K) /\ ws_snd K e. Q)")
		(theorem F slkAtC ((P Q K J class)) #"K = J -> (slk_at P Q K <-> slk_at P Q J)"
			(let ((s (sndq 'Lid)))
				`(aneqd (imeqd (Lsyl Teqeq1 ws_fstEq) (aneqd (Lsyl slk_okC ,s) (Lsyl sxx_elEq ,s)))
					(imeqd (Lsyl Teqeq1 ws_fstEq) (aneqd (Lsyl slkOksC ,s) (Lsyl sxx_elEq ,s))))))
		(define one-ne '(pPeano1 pZeroNat))
		(theorem F slkAtNode ((P Q K X class)) #"K = ws_pr mz X /\ (slk_ok X /\ X e. P) -> slk_at P Q K"
			(let ((s `(mEqTrd ,(sndq '(Lsyl anl anl)) ,s1)))
				`(iand (exp (mpbird (aneqd (Lsyl slk_okC ,s) (Lsyl sxx_elEq ,s)) (Lsyl anr anl)))
					(exp (sylc absurd (La1i ,one-ne) ,(tr (sym 'anr) (fstq '(Lsyl anl anl)) f1))))))
		(theorem F slkAtList ((P Q K X class)) #"K = ws_pr (ms mz) X /\ (slk_oks X /\ X e. Q) -> slk_at P Q K"
			(let ((s `(mEqTrd ,(sndq '(Lsyl anl anl)) ,s1)))
				`(iand (exp (sylc absurd (La1i ,one-ne) ,(tr (sym `(mEqTrd ,(fstq '(Lsyl anl anl)) ,f1)) 'anr)))
					(exp (mpbird (aneqd (Lsyl slkOksC ,s) (Lsyl sxx_elEq ,s)) (Lsyl anr anl))))))
		(theorem F slkIndCons ((P Q X L class) (bound x l set) (hc #"(slk_ok x /\ x e. P) /\ (slk_oks l /\ l e. Q) -> ws_pr x l e. Q"))
			#"(slk_ok X /\ X e. P) /\ (slk_oks L /\ L e. Q) -> slk_oks (ws_pr X L) /\ ws_pr X L e. Q"
			`(iand (sylc slk_oksCons (Lsyl anl anl) (Lsyl anl anr))
				(!! opsUse x (Lsyl anl (Lsyl anl anl)) @ !! opsUse l (Lsyl anl (Lsyl anl (Lsyl anr anl))) @
					mpbid (Lsyl sxx_elEq ,(prq '(Lsyl anr anl) 'anr)) @ Lsyl hc @
					mpbird (aneqd (aneqd (Lsyl slk_okC (Lsyl anr anl)) (Lsyl sxx_elEq (Lsyl anr anl))) (aneqd (Lsyl slkOksC anr) (Lsyl sxx_elEq anr)))
						(Lsyl anl anl))))
		(theorem F slkIndNode ((P Q L class) (bound l s set) (hd #"slk_oks l /\ l e. Q -> sx_node s l e. P"))
			#"slk_oks L /\ L e. Q -> slk_ok (sx_node s L) /\ sx_node s L e. P"
			`(iand (Lsyl (slk_okNode ws_setSet) anl)
				(!! opsUse l (Lsyl anl anl) @ mpbid (Lsyl sxx_elEq ,(prq refl 'anr)) @ Lsyl hd @
					mpbird (aneqd (Lsyl slkOksC anr) (Lsyl sxx_elEq anr)) anl)))
		(theorem F slkPAt ((P Q class) (t set) (bound w set)) #"t ec. {w | slk_at P Q (ws_fst w)} <-> slk_at P Q (ws_fst t)"
			'(!! mBeta w @ Lsyl slkAtC (Lsyl ws_fstEq (bi2i mSetEq))))
		(theorem F slkInd ((P Q W class) (bound x l s i t w z p q r set) (hn #"mz e. Q")
				(hc #"(slk_ok x /\ x e. P) /\ (slk_oks l /\ l e. Q) -> ws_pr x l e. Q") (hd #"slk_oks l /\ l e. Q -> sx_node s l e. P"))
			#"sx_ind sxz_R W -> slk_at P Q (ws_fst W)"
			(lets ((ih (λ (m) `(Lsyl (bi1i (!! slkPAt w)) (sylc (!! sx_hypAt z) (Lsyl anl anl) ,m))))
					(of-node (λ (m e) `(Lmpd (mEqTrd ,(fstq e) ,f1) (Lsyl anl ,(ih m)))))
					(of-list (λ (m e) `(Lmpd (mEqTrd ,(fstq e) ,f1) (Lsyl anr ,(ih m)))))
					(key (λ (e) `(mEqTrd ,(fstq e) ,f1))))
				`(Lsyl (!! sx_abE w x (Lsyl slkAtC ws_fstEq)) @ !! sx_indInd2 i t z @ exp @ Lsyl (bi2i (!! slkPAt w)) @
					,@(open '(Lsyl (bi1i (!! sxz_RAt p r q s)) anr)
						(list '() `(Lsyl slkAtList (iand ,(key 'anr) (La1i (ax_mp hn (ax_mp slk_oksNil ian))))))
						(list '(p r)
							`(Lsyl slkAtList (iand ,(key (cj 7 7 'anr))
									(Lsyl (!! slkIndCons x l hc) (iand ,(of-node (cj 7 1 'anr) (cj 7 3 'anr)) ,(of-list (cj 7 2 'anr) (cj 7 4 'anr)))))))
						(list '(q s)
							`(Lsyl slkAtNode (iand ,(key (cj 4 4 'anr)) (Lsyl (!! slkIndNode l s hd) ,(of-list (cj 4 1 'anr) (cj 4 2 'anr))))))))))
		(theorem F slkIndBoth ((P Q X L class) (bound x l s set) (hn #"mz e. Q")
				(hc #"(slk_ok x /\ x e. P) /\ (slk_oks l /\ l e. Q) -> ws_pr x l e. Q") (hd #"slk_oks l /\ l e. Q -> sx_node s l e. P"))
			#"(sx_sized X -> X e. P) /\ (sx_lsized L -> L e. Q)"
			(let ((half (λ (side) `(mpbid (La1i (ax_mp ws_sndPr sxx_elEq)) (Lsyl anr (Lmpd ,f1 (Lsyl ,side
							(mpbid (La1i (ax_mp ws_fstPr slkAtC)) (!! slkInd x l s d1 d2 d3 d4 d5 d6 d7 hn hc hd)))))))))
				`(ax_mp ,(half 'anr) (ax_mp ,(half 'anl) ian))))

		# -- The equations
		(theorem F slkHasNodeC ((C X Y class)) #"X = Y -> (slk_has C (ws_pr mz X) <-> slk_has C (ws_pr mz Y))" `(Lsyl slkHasC ,(prq refl 'Lid)))
		(theorem F slkHasKeyC ((C X Y class)) #"X = Y -> (slk_has C (slk_key X) <-> slk_has C (slk_key Y))" '(Lsyl slkHasC slkKeyEq))
		(theorem F slkHasBoth ((C X L class) (bound x l s v a b set) (h #"slk_names C"))
			#"(sx_sized X -> X e. {a | slk_has C (ws_pr mz a)}) /\ (sx_lsized L -> L e. {b | slk_has C (slk_key b)})"
			(lets ((node '(!! sx_abE a v slkHasNodeC)) (key '(!! sx_abE b v slkHasKeyC))
					(node-in '(!! sx_abI a v slkHasNodeC)) (key-in '(!! sx_abI b v slkHasKeyC)) (oks-set '(Lsyl anl anl)))
				`(!! slkIndBoth x l s
					(ax_mp slkHasNil (ax_mp (ax_mp pZeroNat ws_natSet) ,key-in))
					(sylc ,key-in (sylc ws_prSet (Lsyl anl (Lsyl anl anl)) (Lsyl anl (Lsyl anl anr)))
						(Lsyl anl (Lsyl slkCons (iand (La1i h) (iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anl (Lsyl anl anr)))
										(iand (Lsyl ,node (Lsyl anr anl)) (Lsyl ,key (Lsyl anr anr))))))))
					(sylc ,node-in (sylc ws_prSet (La1i ws_setSet) ,oks-set)
						(Lsyl anl (Lsyl slkNode (iand (La1i h) (iand (iand (La1i ws_setSet) ,oks-set) (Lsyl ,key anr)))))))))
		(theorem F slkHas ((C X L class) (h #"slk_names C")) #"(sx_sized X -> slk_has C (ws_pr mz X)) /\ (sx_lsized L -> slk_has C (slk_key L))"
			'(ax_mp (!! slkHasBoth x l s v a b h)
				(iand (Lsyl (imim2i (!! sx_abE a v slkHasNodeC)) anl) (Lsyl (imim2i (!! sx_abE b v slkHasKeyC)) anr))))
		(theorem F pub slk_valNode ((C S L class) (h #"slk_names C") (hs #"ws_isSet S"))
			#"slk_oks L -> slk_val C (sx_node S L) = pr (sxb_ap C S) (slk_vals C L)"
			'(Lsyl anr (Lsyl slkNode (iand (La1i h) (iand (iand (La1i hs) anl) (Lsyl (ax_mp (! slkHas C mz L h) anr) anr))))))
		(theorem F pub slk_valsCons ((C X L class) (h #"slk_names C"))
			#"slk_ok X -> slk_oks L -> slk_vals C (ws_pr X L) = pr (slk_val C X) (slk_vals C L)"
			'(exp (Lsyl anr (Lsyl slkCons (iand (La1i h) (iand (iand (Lsyl anl anl) (Lsyl anl anr))
									(iand (Lsyl (ax_mp (! slkHas C X L h) anl) (Lsyl anr anl)) (Lsyl (ax_mp (! slkHas C X L h) anr) (Lsyl anr anr)))))))))

		# -- 2 values are not renamed to 1. First the parts of a value and of a list
		(def F local slk_node ((X class) (dummy s l set)) wff #"E. s E. l (X = sx_node s l /\ slk_oks l)")
		(def F local slk_list ((L class) (dummy x l set)) wff #"L = mz \/ E. x E. l (L = ws_pr x l /\ (slk_ok x /\ slk_oks l))")
		(theorem F slkNodeIs ((X class) (bound s l set)) #"slk_node X <-> E. s E. l (X = sx_node s l /\ slk_oks l)" '(ibii Lid Lid))
		(theorem F slkListIs ((L class) (bound x l set)) #"slk_list L <-> L = mz \/ E. x E. l (L = ws_pr x l /\ (slk_ok x /\ slk_oks l))" '(ibii Lid Lid))
		(theorem F slkNodeC ((X Y class)) #"X = Y -> (slk_node X <-> slk_node Y)" '(!! exeqd d1 (!! exeqd d2 (aneq1d Teqeq1))))
		(theorem F slkListC ((X Y class)) #"X = Y -> (slk_list X <-> slk_list Y)" '(oreqd Teqeq1 (!! exeqd d1 (!! exeqd d2 (aneq1d Teqeq1)))))
		(theorem F slkNodeI ((S L class)) #"ws_isSet S /\ slk_oks L -> slk_node (sx_node S L)"
			`(!! opsUse d1 anl @ !! opsUse d2 (Lsyl anl (Lsyl anr anl)) @ Lsyl (bi2i (!! slkNodeIs d1 d2)) @ Lsyl (!! iex d1) @ Lsyl (!! iex d2) @
				iand ,(prq '(Lsyl Teqcom (Lsyl anr anl)) '(Lsyl Teqcom anr)) (mpbird (Lsyl slkOksC anr) (Lsyl anr (Lsyl anl anl)))))
		(theorem F slkListI ((X L class)) #"slk_ok X /\ slk_oks L -> slk_list (ws_pr X L)"
			`(!! opsUse d1 (Lsyl anl anl) @ !! opsUse d2 (Lsyl anl (Lsyl anr anl)) @ Lsyl (bi2i (!! slkListIs d1 d2)) @ orrd @ Lsyl (!! iex d1) @
				Lsyl (!! iex d2) @ iand ,(prq '(Lsyl Teqcom (Lsyl anr anl)) '(Lsyl Teqcom anr))
					(mpbird (aneqd (Lsyl slk_okC (Lsyl anr anl)) (Lsyl slkOksC anr)) (Lsyl anl anl))))
		(theorem F slkParts0 ((X L class) (bound x l s v a b set))
			#"(sx_sized X -> X e. {a | slk_node a}) /\ (sx_lsized L -> L e. {b | slk_list b})"
			`(!! slkIndBoth x l s
				(ax_mp (ax_mp (orl mEqId) (bi2i (!! slkListIs x l))) (ax_mp (ax_mp pZeroNat ws_natSet) (!! sx_abI b v slkListC)))
				(sylc (!! sx_abI b v slkListC) (sylc ws_prSet (Lsyl anl (Lsyl anl anl)) (Lsyl anl (Lsyl anl anr)))
					(Lsyl slkListI (iand (Lsyl anl anl) (Lsyl anl anr))))
				(sylc (!! sx_abI a v slkNodeC) (sylc ws_prSet (La1i ws_setSet) (Lsyl anl anl))
					(Lsyl slkNodeI (iand (La1i ws_setSet) anl)))))
		(theorem F slkParts ((X L class)) #"(sx_sized X -> slk_node X) /\ (sx_lsized L -> slk_list L)"
			'(ax_mp (!! slkParts0 x l s v a b) (iand (Lsyl (imim2i (!! sx_abE a v slkNodeC)) anl) (Lsyl (imim2i (!! sx_abE b v slkListC)) anr))))
		(def F local slk_one ((C X class) (dummy y set)) wff #"A. y (sx_sized y -> slk_val C X = slk_val C y -> X = y)")
		(def F local slk_ones ((C L class) (dummy m set)) wff #"A. m (sx_lsized m -> slk_vals C L = slk_vals C m -> L = m)")
		(theorem F slkOneIs ((C X class) (bound y set)) #"slk_one C X <-> A. y (sx_sized y -> slk_val C X = slk_val C y -> X = y)" '(ibii Lid Lid))
		(theorem F slkOnesIs ((C L class) (bound m set)) #"slk_ones C L <-> A. m (sx_lsized m -> slk_vals C L = slk_vals C m -> L = m)" '(ibii Lid Lid))
		(theorem F slkOneC ((C X Y class)) #"X = Y -> (slk_one C X <-> slk_one C Y)"
			'(!! aleqd d1 (imeq2d (imeqd (Lsyl Teqeq1 slk_valEq) Teqeq1))))
		(theorem F slkOnesC ((C X Y class)) #"X = Y -> (slk_ones C X <-> slk_ones C Y)"
			'(!! aleqd d1 (imeq2d (imeqd (Lsyl Teqeq1 slk_valsEq) Teqeq1))))
		(theorem F slkNamesInj ((C class) (bound s t set) (h #"slk_names C")) #"sxb_ap C s = sxb_ap C t -> s = t"
			'(ax_mp (ax_mp h (bi1i (!! slkNamesAt s t))) (Lsyl (!! eal t) (Lsyl anr (!! eal s)))))
		(theorem F slkOneUse ((C X class) (bound y set)) #"slk_one C X -> sx_sized y -> slk_val C X = slk_val C y -> X = y"
			'(Lsyl (!! eal y) (bi1i (!! slkOneIs y))))
		(theorem F slkOnesUse ((C X class) (bound y set)) #"slk_ones C X -> sx_lsized y -> slk_vals C X = slk_vals C y -> X = y"
			'(Lsyl (!! eal y) (bi1i (!! slkOnesIs y))))
		(define VS '(ax_mp slk_valSet Lid))
		(define LS '(ax_mp slk_valsSet Lid))
		(define NS '(ax_mp (ax_mp (ax_mp ws_setSet (ax_mp h ian)) slkNamesSet) Lid))
		(define (parts names p) `(Lsyl (bi1i (!! slkListIs ,@names)) (Lsyl (ax_mp (! slkParts mz m) anr) ,p)))
		# the value of a list that is not empty, from its parts
		(define (vals p) `(sylc (slk_valsCons h) (Lsyl anl ,p) (Lsyl anr ,p)))
		(theorem F slkOnesNil ((C class) (bound m x l set) (h #"slk_names C")) #"slk_ones C mz"
			`(ax_mp
				(!! ax_gen m
					(exp ,(open (parts '(x l) 'anl)
							(list '() (sym 'anr))
							(list '(x l)
								`(sylc absurd (La1i (xPairNe ,VS))
									,(tr (sym (vals '(Lsyl anr anr))) '(Lsyl Teqcom (Lsyl slk_valsEq (Lsyl anl anr))) '(Lsyl Teqcom (Lsyl anr anl)) '(La1i slk_valsNil)))))))
				(bi2i (!! slkOnesIs m))))
		(theorem F slkOnesCons ((C class) (bound x l y k m set) (h #"slk_names C"))
			#"(slk_ok x /\ slk_one C x) /\ (slk_oks l /\ slk_ones C l) -> slk_ones C (ws_pr x l)"
			(lets ((base '(Lsyl anl (Lsyl anl anl))) (mine (sym (vals `(iand (Lsyl anl (Lsyl anl ,base)) (Lsyl anl (Lsyl anr ,base))))))
					(whole '(Lsyl anr anl)))
				`(Lsyl (bi2i (!! slkOnesIs m)) @ !! iald m @ exp @ exp @
					,@(open (parts '(y k) '(Lsyl anr anl))
						(list '() `(sylc absurd (La1i (xPairNe ,VS)) ,(tr mine whole '(Lsyl slk_valsEq anr) '(La1i slk_valsNil))))
						(list '(y k)
							(let ((i `(xInjD ,VS ,LS ,VS ,LS ,(tr mine whole '(Lsyl slk_valsEq (Lsyl anl anr)) (vals '(Lsyl anr anr))))))
								(tr
									(prq `(sxn_syl3 (!! slkOneUse y) (Lsyl anr (Lsyl anl ,base)) (Lsyl anr (Lsyl anl (Lsyl anr anr))) (Lsyl anl ,i))
										`(sxn_syl3 (!! slkOnesUse k) (Lsyl anr (Lsyl anr ,base)) (Lsyl anr (Lsyl anr (Lsyl anr anr))) (Lsyl anr ,i)))
									(sym '(Lsyl anl anr)))))))))
		(theorem F slkOneNode ((C class) (bound s l t k y set) (h #"slk_names C")) #"slk_oks l /\ slk_ones C l -> slk_one C (sx_node s l)"
			(let ((base '(Lsyl anl (Lsyl anl anl))) (val (λ (p) `(Lsyl (slk_valNode h ws_setSet) ,p))))
				`(Lsyl (bi2i (!! slkOneIs y)) @ !! iald y @ exp @ exp @
					,@(open '(Lsyl (bi1i (!! slkNodeIs t k)) (Lsyl (ax_mp (! slkParts y mz) anl) (Lsyl anr anl)))
						(list '(t k)
							(let ((i `(xInjD ,NS ,LS ,NS ,LS ,(tr (sym (val `(Lsyl anl ,base))) '(Lsyl anr anl) '(Lsyl slk_valEq (Lsyl anl anr)) (val '(Lsyl anr anr))))))
								(tr
									(prq `(Lsyl (!! slkNamesInj s t h) (Lsyl anl ,i))
										`(sxn_syl3 (!! slkOnesUse k) (Lsyl anr ,base) (Lsyl anr (Lsyl anr anr)) (Lsyl anr ,i)))
									(sym '(Lsyl anl anr)))))))))
		(theorem F slkOneBoth ((C X L class) (bound x l s v a b set) (h #"slk_names C"))
			#"(sx_sized X -> X e. {a | slk_one C a}) /\ (sx_lsized L -> L e. {b | slk_ones C b})"
			(lets ((node '(!! sx_abE a v slkOneC)) (list '(!! sx_abE b v slkOnesC)))
				`(!! slkIndBoth x l s
					(ax_mp (!! slkOnesNil d1 d2 d3 h) (ax_mp (ax_mp pZeroNat ws_natSet) (!! sx_abI b v slkOnesC)))
					(sylc (!! sx_abI b v slkOnesC) (sylc ws_prSet (Lsyl anl (Lsyl anl anl)) (Lsyl anl (Lsyl anl anr)))
						(Lsyl (!! slkOnesCons x l d1 d2 d3 h) (iand (iand (Lsyl anl anl) (Lsyl ,node (Lsyl anr anl))) (iand (Lsyl anl anr) (Lsyl ,list (Lsyl anr anr))))))
					(sylc (!! sx_abI a v slkOneC) (sylc ws_prSet (La1i ws_setSet) (Lsyl anl anl))
						(Lsyl (!! slkOneNode s l d1 d2 d3 h) (iand anl (Lsyl ,list anr)))))))
		(theorem F slkOne ((C X class) (h #"slk_names C")) #"sx_sized X -> slk_one C X"
			'(Lsyl (!! sx_abE a v slkOneC) (ax_mp (! slkOneBoth C X mz x l s v a b h) anl)))
		(theorem F pub slk_valInj ((C X Y class) (h #"slk_names C")) #"slk_ok X -> slk_ok Y -> slk_val C X = slk_val C Y -> X = Y"
			`(exp (exp (!! opsUse d1 (Lsyl anl (Lsyl anr anl))
				,(tr `(sxn_syl3 (!! slkOneUse d1) (Lsyl (slkOne h) (Lsyl anr (Lsyl anl (Lsyl anl anl))))
							(mpbird (Lsyl sx_sizedEq anr) (Lsyl anr (Lsyl anr (Lsyl anl anl)))) ,(tr '(Lsyl anr anl) (sym '(Lsyl slk_valEq anr))))
						'anr)))))))

