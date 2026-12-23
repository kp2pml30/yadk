# What the generator of links (gen.scm) puts together besides the rules of source.scm: environments, cases, and what the head
# of a value says of its fields
(define-library (frontend sx link walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(frontend sx text terms)
		(prefix (only (frontend sx link source) F) frontend/sx/link/source:)
		(prefix (only (frontend sx link table) F) frontend/sx/link/table:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/walk"))
		(import-unit F frontend/sx/link/source:F)
		(import-unit F frontend/sx/link/table:F)
		(define num '(ax_mp sxd_natvSet Lid))
		(define valS '(ax_mp slk_valSet Lid))

		# -- Environments
		(theorem F slk_envS ((C N X M class) (h #"xSet M")) #"xSet (yb_set M (natv N) (slk_val C X))" `(smSetSet h (xSetP ,num ,valS)))
		(theorem F slk_here ((C N X M class)) #"pr (natv N) (slk_val C X) e. yb_set M (natv N) (slk_val C X)"
			`(ax_mp (ax_mp (ax_mp mEqId (ax_mp mEqId ian)) orl) (bi2i (smSetAt ,num ,valS))))
		(theorem F slk_past ((C N J X Y M class) (n #"~ natv N = natv J") (h #"pr (natv N) (slk_val C X) e. M"))
			#"pr (natv N) (slk_val C X) e. yb_set M (natv J) (slk_val C Y)"
			`(ax_mp (ax_mp (ax_mp h (ax_mp n ian)) orr) (bi2i (smSetAt ,num ,valS))))
		(theorem F slk_apart ((X Y A B class) (hx #"sx_isNat X /\ natv X = A") (hy #"sx_isNat Y /\ natv Y = B") (n #"~ A = B")) #"~ natv X = natv Y"
			'(mt (mEqTrd (opsSym (La1i (ax_mp hx anr))) (mEqTrd Lid (La1i (ax_mp hy anr)))) n))

		# -- The value of a `let` and of a scrutinee is fine where it is used
		(theorem F slk_gvLetIn
			((G wff) (C L N A B M X Y class) (he #"sx_isSExp (sx_eLet N A B)") (hg #"xSet M") (h1 #"G -> slk_gv C L A M X")
				(h2 #"G /\ slk_ok X -> slk_gv C L B (yb_set M (natv N) (slk_val C X)) Y"))
			#"G -> slk_gv C L (sx_eLet N A B) M Y" '(slk_gvLet he hg h1 (Lmpd (Lsyl anl h1) (exp h2))))
		(theorem F slk_gvMatchIn
			((G wff) (C L A R B M V X class) (he #"sx_isSExp (sx_eMatch A R B)") (hg #"xSet M") (h1 #"G -> slk_gv C L A M V")
				(h2 #"G /\ slk_ok V -> slk_sel C L R B V M X"))
			#"G -> slk_gv C L (sx_eMatch A R B) M X" '(slk_gvMatch he hg h1 (Lmpd (Lsyl anl h1) (exp h2))))

		(theorem F slk_gvCallTo
			((G wff) (C L N A M X Y class) (he #"sx_isSExp (sx_eCall N A)") (hg #"xSet M") (h1 #"G -> slk_gvs C L A M Y")
				(h2 #"G -> slk_oks Y -> slk_run C L N Y X"))
			#"G -> slk_gv C L (sx_eCall N A) M X" '(slk_gvCall he hg h1 (Lmpd (Lsyl anl h1) h2)))

		# -- Cases of `ws_if`
		(define (by-cases yes no) `(Lmpd (La1i em) (eord (exp ,yes) (exp ,no))))
		(theorem F slkSelAs ((C L R B V M X Y class)) #"X = Y -> (slk_sel C L R B V M X <-> slk_sel C L R B V M Y)" '(:steps (by congr)))
		(theorem F slk_selIf
			((G p wff) (C L R B V M X Y class) (h1 #"G /\ p -> slk_sel C L R B V M X") (h2 #"G /\ ~ p -> slk_sel C L R B V M Y"))
			#"G -> slk_sel C L R B V M (ws_if p X Y)"
			(by-cases '(mpbird (Lsyl slkSelAs (Lsyl ws_ifT anr)) h1) '(mpbird (Lsyl slkSelAs (Lsyl ws_ifF anr)) h2)))
		(theorem F slk_okIf ((G p wff) (X Y class) (h1 #"G /\ p -> slk_ok X") (h2 #"G /\ ~ p -> slk_ok Y")) #"G -> slk_ok (ws_if p X Y)"
			(by-cases '(mpbird (Lsyl slk_okC (Lsyl ws_ifT anr)) h1) '(mpbird (Lsyl slk_okC (Lsyl ws_ifF anr)) h2)))
		(theorem F slk_either ((G p Q wff) (h1 #"G /\ p -> Q") (h2 #"G /\ ~ p -> Q")) #"G -> Q" (by-cases 'h1 'h2))

		# -- A run, of equal arguments and results
		(theorem F slkGvC ((C L E M X Y class)) #"X = Y -> (slk_gv C L E M X <-> slk_gv C L E M Y)" '(:steps (by congr)))
		(theorem F slk_gvAs ((G wff) (C L E M X Y class) (e #"G -> X = Y") (h #"G -> slk_gv C L E M Y")) #"G -> slk_gv C L E M X" '(mpbird (Lsyl slkGvC e) h))
		(theorem F slkRunC2 ((C L N X Y V W class)) #"X = Y /\ V = W -> (slk_run C L N X V <-> slk_run C L N Y W)" '(:steps (by congr)))
		(theorem F slk_runC ((C L N X Y V W class)) #"X = Y -> V = W -> (slk_run C L N X V <-> slk_run C L N Y W)" '(exp slkRunC2))

		# -- Values by parts
		(theorem F slk_okArgs ((X S L class)) #"X = sx_node S L -> slk_ok X -> slk_oks L"
			`(exp ,(open '(Lsyl (bi1i (!! slkNodeIs s l)) (Lsyl (ax_mp (! slkParts X mz) anl) (Lsyl anr anr)))
				(list '(s l) '(mpbird (Lsyl slkOksC (Lsyl anr (Lsyl (bi1i sx_nodeInj) (mEqTrd (opsSym (Lsyl anl anl)) (Lsyl anl anr))))) (Lsyl anr anr))))))
		(theorem F slk_oksPr ((X L class)) #"slk_oks (ws_pr X L) -> slk_ok X /\ slk_oks L"
			(let ((is '(Lsyl ws_prInj (Lsyl anl anr))))
				(open '(Lsyl (bi1i (!! slkListIs x l)) (Lsyl (ax_mp (! slkParts mz (ws_pr X L)) anr) anr))
					(list '() '(sylc absurd (La1i ws_prNe) anr))
					(list '(x l) `(iand (mpbird (Lsyl slk_okC (Lsyl anl ,is)) (Lsyl anl (Lsyl anr anr))) (mpbird (Lsyl slkOksC (Lsyl anr ,is)) (Lsyl anr (Lsyl anr anr))))))))
		(theorem F slk_fitAs ((C Q X M H K class)) #"H = K -> slk_fit C Q X M H -> slk_fit C Q X M K" `(bi1d (Lsyl smBindC (iand (La1i (ax_mp mEqId (ax_mp mEqId ian))) (iand ,refl Lid)))))
		(theorem F slkSetAs ((M N V W class)) #"V = W -> yb_set M N V = yb_set M N W" '(:steps (by congr)))
		(theorem F slk_fitVarAs ((G wff) (C N X Y M class) (he #"sx_isSPat (sx_pVar N)") (hg #"xSet M") (e #"G -> X = Y"))
			#"G -> slk_fit C (sx_pVar N) X M (yb_set M (natv N) (slk_val C Y))"
			'(Lmpd (slk_fitVar he hg) (Lsyl slk_fitAs (Lsyl slkSetAs (Lsyl slk_valEq e)))))

		# -- The values that have the fields A x where their head is S
		(def F local slk_cut ((bound x set) (S class) (A (class x))) class #"{x | sx_head x = S -> x = sx_node S A}")
		(theorem F slkCutC ((S X Y A B class)) #"X = Y /\ A = B -> ((sx_head X = S -> X = sx_node S A) <-> (sx_head Y = S -> Y = sx_node S B))"
			`(imeqd (Lsyl Teqeq1 (Lsyl sx_headEq anl)) (Teqeqd anl (sylc sx_nodeEq ,refl anr))))
		(define cut '(Lsyl slkCutC (iand Lid e)))
		(theorem F slk_cutIn ((bound x set) (S L class) (A (class x)) (h #"ws_isSet (sx_node S L)") (e #"x = sx_node S L -> A = L"))
			#"sx_node S L e. slk_cut x S A" `(ax_mp (La1i mEqId) (ax_mp h (!! sx_abI x v ,cut))))
		(theorem F slk_cutNo ((bound x set) (S T L B class) (A (class x)) (h #"ws_isSet (sx_node T L)") (n #"~ T = S") (e #"x = sx_node T L -> A = B"))
			#"sx_node T L e. slk_cut x S A" `(ax_mp (syl (ax_mp n absurd) (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) Lid)) (ax_mp h (!! sx_abI x v ,cut))))
		(theorem F slk_cutAt ((bound x set) (S X B class) (A (class x)) (e #"x = X -> A = B")) #"X e. slk_cut x S A -> sx_head X = S -> X = sx_node S B"
			`(!! sx_abE x v ,cut))

		# -- The functions of a program
		(theorem F slkProgCons ((H L class)) #"sx_isList sxt_SFun (sx_Cons H L) -> srd_prog (sx_Cons H L) = sxd_cons (srd_fun H) (srd_prog L)"
			(open 'sx_isListInv
				(list '() '(sylc absurd (La1i sym_Cons_ne_Nil) (mEqTrd (opsSym (La1i sx_headNode)) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))))
				(list '()
					`(sylc srd_progCons (Lsyl sx_isSFun_elE (mpbid (La1i (ax_mp sx_arg1Node sxx_elEq)) ,(fst (snd 'anr))))
						(mpbid (La1i (ax_mp sx_arg2Node sx_indCong)) ,(snd (snd 'anr)))))))
		(theorem F slk_at0 ((H L class) (h #"sx_isList sxt_SFun (sx_Cons H L)")) #"pr mz (srd_fun H) e. srd_prog (sx_Cons H L)"
			'(ax_mp (slkCons0 (ax_mp srd_funSet Lid)) (ax_mp (ax_mp (ax_mp h slkProgCons) Teqcom) xElR)))
		(theorem F slkAtS1 ((V W M I J class) (i set) (hw #"xSet W") (e #"ms I = J") (h #"pr I W e. M")) #"i = I -> pr J W e. sxd_cons V M"
			`(Lmpd (Lsyl (slkConsS hw) (Lmpd (La1i h) (Lsyl xElL (sylc xPairEq (opsSym Lid) ,refl))))
				(Lsyl xElL (sylc xPairEq (mEqTrd (Lsyl Tsuceq Lid) (La1i e)) ,refl))))
		(theorem F slk_atS ((H G L I J class) (h #"sx_isList sxt_SFun (sx_Cons H L)") (hi #"xSet I") (e #"ms I = J") (p #"pr I (srd_fun G) e. srd_prog L"))
			#"pr J (srd_fun G) e. srd_prog (sx_Cons H L)"
			'(ax_mp (ax_mp tru (!! opsUse i (La1i hi) (Lsyl (slkAtS1 (ax_mp srd_funSet Lid) e p) anr))) (ax_mp (ax_mp (ax_mp h slkProgCons) Teqcom) xElR)))
		(theorem F slk_atN ((N J W M class) (n #"sx_isNat N /\ natv N = J") (p #"pr J W e. M")) #"pr (natv N) W e. M"
			'(ax_mp p (ax_mp (ax_mp mEqId (ax_mp (ax_mp (ax_mp n anr) Teqcom) xPairEq)) xElL)))

		# -- Tables: the number N of the name S is behind that of T
		(theorem F slk_nameTo ((S T M N C class) (hs #"ws_isSet S") (hn #"ws_isSet N") (n #"~ S = T") (h #"sxb_ap C S = N")) #"sxb_ap (slk_name T M C) S = N"
			'(mEqTr (slkNamePast hs (ax_mp (ax_mp hn (ax_mp (ax_mp h Teqcom) sxx_setEq)) Lid) n) h))
		(theorem F slk_nameNat ((X N C S class) (h #"sx_isNat X /\ natv X = N") (e #"sxb_ap C S = N")) #"sxb_ap C S = natv X" '(mEqTr e (ax_mp (ax_mp h anr) Teqcom)))

		# -- A program at its input, by its function 0
		(theorem F slkFnCk ((P N J V U W class) (k set)) #"N = J /\ V = U -> (slk_to P (sxm_rt V (pr (sxm_kCall N) k)) (sxm_rt W k) <-> slk_to P (sxm_rt U (pr (sxm_kCall J) k)) (sxm_rt W k))"
			'(:steps (by congr)))
		(theorem F slkFnC ((P N J V U W class)) #"N = J /\ V = U -> (slk_fn P N V W <-> slk_fn P J U W)" '(!! aleqd k slkFnCk))
		(theorem F slkGivesIs ((P W V class) (bound s t set))
			#"sxm_gives P W V <-> E. s E. t ((s = sxm_ev (sxm_call mz (sxm_arg (sxm_var mz) sxm_nil)) (yb_set mz mz W) mz /\ t = sxm_rt V mz) /\ sxm_to P s t)"
			'(ibii Lid Lid))
		(theorem F slk_gives ((G wff) (C P X Y class) (h #"slk_names C") (o #"G -> slk_ok X") (r #"G -> slk_run C P sx_Z (ws_pr X mz) Y"))
			#"G -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C Y)"
			(lets ((zero (num-set 0)) (var `(xSetP ,zero ,zero)) (nil `(xSetP ,(num-set 5) ,zero)) (env `(smSetSet ,zero (xSetP ,zero ,valS)))
					(at `(La1i (ax_mp (ax_mp (ax_mp mEqId (ax_mp mEqId ian)) orl) (bi2i (smSetAt ,zero ,valS)))))
					(vals `(mEqTrd (sylc (slk_valsCons h) o (La1i slk_oksNil)) (La1i (ax_mp slk_valsNil (ax_mp mEqId xPairEq))))))
				`(Lsyl (bi2i (!! slkGivesIs s t)) @ Lsyl (bi1i (!! slkToIs s t))
					(slkEvAt ,zero
						(slk_evCall ,zero (xSetP ,(num-set 6) (xSetP ,var ,nil)) ,env
							(slk_evArg ,var ,nil ,env ,valS ,zero (slk_evVar ,zero ,valS ,env ,at) (slk_evNil ,env))
							(mpbid (Lsyl slkFnC (iand (La1i natv_Z) ,vals)) (Lsyl anr r)))))))
		(theorem F slk_givesIs ((G wff) (C P X Y class) (v set) (t #"sx_isList sxt_SFun P") (g #"G -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C Y)"))
			#"G -> (sxm_gives (srd_prog P) (slk_val C X) v <-> v = slk_val C Y)"
			(let ((as (λ (x y) `(Lsyl srdGivesC (iand ,x ,y)))))
				`(!! opsUse w (La1i ,valS) (!! opsUse u (La1i ,valS) (ibid
					(exp ,(tr `(sylc (ax_mp t srd_givesFun) (mpbird ,(as (at 3 1) refl) anr) (mpbird ,(as (at 3 1) (at 3 2)) (Lsyl g ,(up 3)))) (at 3 2)))
					(exp (mpbird ,(as refl 'anr) (Lsyl g ,(up 3)))))))))))
