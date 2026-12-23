# The reader is sound: from the end of the text to its start, each state says what completes the text (step.scm)
(define-library (frontend sx text sound)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx text literal) num)
		(prefix (only (frontend sx text start) set differ plain inner-tree) frontend/sx/text/start:)
		(prefix (only (frontend sx text step) F) frontend/sx/text/step:)
		(prefix (only (backend amd64-bootstrap proof sx oct) F) backend/amd64-bootstrap/proof/sx/oct:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/sound"))
		(import-unit F frontend/sx/text/step:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/oct:F)
		(define set frontend/sx/text/start:set)
		(define differ frontend/sx/text/start:differ)
		(define plain frontend/sx/text/start:plain)
		(define inner-tree frontend/sx/text/start:inner-tree)
		(define node '(La1i sx_headNode))
		(define nil '(La1i (ax_mp sx_dNil_set Lid)))
		(define empty '(La1i (ax_mp sxrSeq0 sxrSeqSet)))

		# -- The octet in front of a text

		(theorem F sxqLineCons ((C I class)) #"(sx_isNat C /\ sxrSeq I) /\ sxt_lineEnd (natv C) -> sxsLine (seq_cons (natv C) I) I"
			(lets ((c (fst 'anl)) (c-set `(Lsyl sxzNatSet ,c)) (seq (snd 'anl)))
				`(Lsyl (bi2i (!! sxsLineAt e1 j1)) (iand
					(iand
						(iand (sylc sxrSeqCons ,c-set ,seq)
							(Lsyl sxsStopCons (iand ,seq (Lsyl inot (exp ,(clash '(or (= 10) (= 13)) inner-tree (down 'anr) 'anr `(Lsyl natvNat ,(down c))))))))
						(sxrNoteStart ,seq (orrd anr) (sxrNoteLine ,c-set ,seq anr)))
					(!! iald e1 (!! iald j1 (exp (sxrBlank ,(down c-set) ,(down seq) (La1i xSetS) (La1i xSetS) (orrd (orrd ,(down 'anr))) anr))))))))
		(theorem F sxqNoLine ((C Q class)) #"sxoPlain C Q -> ~ sx_head Q = sym_cLine" (plain 'Lid (λ (c head fact) (differ head c 'cLine))))
		(theorem F sxqOctet ((C I class)) #"sx_isNat C /\ sxrSeq I -> sxsOctet C (rd_class C) (seq_cons (natv C) I) I"
			(cases* '(Lsyl sxoClass anl)
				`(iand (a1d (Lsyl sxqLineCons (iand anl ,(snd 'anr)))) (exp (sylc absurd anr ,(fst (down 'anr)))))
				`(iand (exp (sylc absurd (Lsyl sxqNoLine ,(down 'anr)) anr)) (a1d (iand ,refl anr)))))

		# -- The end of the text, which is read as the end of a line

		(theorem F sxqEmpty () #"sxsLine bytes_empty bytes_empty"
			'(ax_mp tru (Lsyl (bi2i (!! sxsLineAt e1 j1)) (iand
				(iand
					(iand (La1i sxrSeq0) (La1i (ax_mp (!! nexi c (!! nexi k (mt (opsSym anl) (sxrConsNe xSetS)))) (bi2i (!! sxuStopAt c k)))))
					(La1i sxrNoteEmpty))
				(La1i (!! ax_gen e1 (!! ax_gen j1 Lid)))))))
		(def F local sxqLast ((D R class)) wff
			#"(sx_head R = sym_rAt /\ (sx_head (sx_arg1 R) = sym_tNone /\ sx_head (sx_arg3 R) = sym_oTop)) /\ D = rd_rev (sx_arg2 R) sx_dNil")
		(def F local sxqEnd ((D S class)) wff
			#"sx_head S = sym_rAt /\ sxqLast D (rd_step (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) sx_cLine (sx_arg1 S) (sx_arg2 S) (sx_arg3 S))")
		(theorem F sxqEndC ((D S R class)) #"S = R -> (sxqEnd D S <-> sxqEnd D R)"
			(lets ((step `(Lmpd sx_arg3Eq (Lmpd sx_arg2Eq (Lmpd sx_arg1Eq (sylc rd_stepEq ,refl ,refl))))) (head (λ (p) `(Lsyl Teqeq1 (Lsyl sx_headEq ,p)))))
				`(aneqd ,(head 'Lid) (aneqd
					(aneqd ,(head step) (aneqd ,(head `(Lsyl sx_arg1Eq ,step)) ,(head `(Lsyl sx_arg3Eq ,step))))
					(Lsyl Teqeq2 (sylc rd_revEq (Lsyl sx_arg2Eq ,step) ,refl))))))
		(theorem F sxqTop ((K class)) #"sx_isOpen K -> sx_head K = sym_oTop -> K = sx_oTop"
			(let ((no (λ (s) `(exp (sylc absurd ,(differ (fst 'anl) s 'oTop) anr))))) `(Lsyl (eori (eori ax_1 ,(no 'oList)) ,(no 'oMark)) sx_isOpenInv)))
		(theorem F sxqLastLive ((D R class)) #"sx_isReadState R /\ sxqLast D R -> sxsLive D R bytes_empty"
			(lets ((heads (fst 'anr)) (types `(Lmpd ,(fst heads) (Lsyl sxsReadTy anl)))
					(no (λ (s) `(exp (sylc absurd ,(differ (down (fst (snd heads))) 'tNone s) anr)))))
				`(iand ,(fst heads) (iand (iand
					(iand
						(a1d (!! opsUse e1 ,nil (!! opsUse j1 ,empty (Lsyl (bi2i (!! sxzNextAt e1 j1)) ,(ex '(e1 j1) `(iand
							(mpbird (Lsyl sx_indCong ,(pair refl (pair (at 2 1) 'anr))) (sxrNone (La1i sxrSeq0)))
							(mpbird
								(Lsyl sx_indCong ,(pair (pair refl `(Lmpd ,(snd (snd (downs 2 heads))) (Lsyl sxqTop ,(snd (snd (downs 2 types))))))
									(pair (at 2 1) 'anr)))
								(sxwTop ,(set (fst (snd (downs 2 types)))) ,nil ,(snd (snd (up 2)))))))))))
						,(no 'tNote))
					(iand ,(no 'tHash) ,(no 'tHex)))
					(iand ,(no 'tName) ,(no 'tNumber))))))
		(theorem F sxqEndLive ((D S class)) #"sx_isReadState S /\ sxqEnd D S -> sxsLive D S bytes_empty"
			(lets ((head (fst 'anr)) (types `(Lmpd ,head (Lsyl sxsReadTy anl))) (ten `(La1i (ax_mp ,(num 10) anl))) (line '(La1i sx_isClass_cLine)))
				`(iand ,head
					(Lmpd
						(Lsyl sxqLastLive (iand
							(Lmpd ,(snd (snd types)) (Lmpd ,(fst (snd types)) (Lmpd ,(fst types) (sylc rd_stepTy ,ten ,line))))
							,(snd 'anr)))
						(Lsyl sxsStep (iand (iand (iand ,ten (La1i sxrSeq0)) ,types)
							(iand (a1d (La1i sxqEmpty)) (exp (sylc absurd anr ,node)))))))))

		# -- The loop

		(theorem F sxqNoteT ((D A K I J class)) #"I = J -> (sxsNote D A K I <-> sxsNote D A K J)"
			(all '(i) `(aneq1d (Lsyl sx_indCong ,(pair 'Lid refl)))))
		(theorem F sxqLiveT ((D S I J class)) #"I = J -> (sxsLive D S I <-> sxsLive D S J)"
			(let ((next (λ (p) `(imeq2d (Lsyl sxzNextC (iand (iand ,refl ,refl) ,p))))) (hash (λ (p) `(Lsyl seq_consCong ,p))))
				`(aneq2d (aneqd
					(aneqd (aneqd ,(next 'Lid) (imeq2d sxqNoteT)) (aneqd ,(next (hash 'Lid)) ,(next (hash (hash 'Lid)))))
					(aneqd (imeq2d sxsNameT) (imeq2d (imeq2d sxsNumberT)))))))
		(define nat-sized '(ax_mp sxt_NatSized sx_isListSized))
		(define (all-of list is-set s) `(Lsyl sxsAll (iand (Lsyl ,nat-sized ,list) (iand ,is-set ,s))))
		(theorem F sxqAllNil ((S class)) #"ws_isSet S -> rd_all sx_Nil S = S"
			(tr (all-of '(La1i sx_isList_Nil) '(La1i sx_Nil_set) 'Lid) `(Lsyl ws_ifT ,node)))
		(theorem F sxqAllCons ((X L S class))
			#"(sx_isNat X /\ sx_isList sxt_Nat L) /\ ws_isSet S -> rd_all (sx_Cons X L) S = ws_if (sx_head S = sym_rAt) (rd_all L (rd_step X (rd_class X) (sx_arg1 S) (sx_arg2 S) (sx_arg3 S))) sx_rBad"
			(lets ((x '(La1i sx_arg1Node)) (list `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(fst 'anl)) ,(snd 'anl))))
				(tr (all-of list (set list) 'anr)
					(tr `(Lsyl ws_ifF ,(differ node 'Cons 'Nil))
						`(sxn_syl3 ws_ifEq (La1i biid)
							(sylc rd_allEq (La1i sx_arg2Node) (Lmpd ,refl (Lmpd ,refl (Lmpd ,refl (sylc rd_stepEq ,x (Lsyl rd_classEq ,x))))))
							,refl)))))
		(def F local sxqGoes ((D X class) (dummy s set)) wff
			#"A. s (sx_isReadState s -> sxqEnd D (rd_all X s) -> sxsLive D s (sxd_bytes X))")
		(theorem F sxqGoesAt ((bound s set) (D X class))
			#"sxqGoes D X <-> A. s (sx_isReadState s -> sxqEnd D (rd_all X s) -> sxsLive D s (sxd_bytes X))" 'biid)
		(theorem F sxqGoesC ((D X Y class)) #"X = Y -> (sxqGoes D X <-> sxqGoes D Y)"
			`(!! aleqd s (imeq2d (imeqd (Lsyl sxqEndC (sylc rd_allEq Lid ,refl)) (Lsyl sxqLiveT sxd_bytesEq)))))
		(theorem F sxqGoesOf ((D X R class)) #"sxqGoes D X /\ sx_isReadState R -> sxqEnd D (rd_all X R) -> sxsLive D R (sxd_bytes X)"
			`(!! opsUse r1 ,(set 'anr)
				(mpbid (imeqd (Lsyl sxqEndC (sylc rd_allEq ,refl anr)) (Lsyl sxsLiveC anr))
					(Lmpd (mpbird (Lsyl sx_indCong anr) ,(snd 'anl)) (Lsyl (!! eal r1) (Lsyl (bi1i (!! sxqGoesAt r1)) ,(fst 'anl)))))))
		(theorem F sxqGoesNil ((D class)) #"sxqGoes D sx_Nil"
			`(ax_mp tru (Lsyl (bi2i (!! sxqGoesAt s1)) (!! iald s1 (exp (exp (mpbird (La1i (ax_mp sxd_bytesNil sxqLiveT))
				(Lsyl sxqEndLive (iand ,(snd 'anl) (mpbid (Lsyl sxqEndC (La1i (ax_mp ws_setSet sxqAllNil))) anr))))))))))
		(theorem F sxqGoesCons ((D X L class)) #"(sx_isNat X /\ sx_isList sxt_Nat L) /\ sxqGoes D L -> sxqGoes D (sx_Cons X L)"
			(lets ((h (up 3)) (x (fst (fst h))) (goes (snd h)) (seq `(Lsyl (!! sxd_bytesSeq n1) ,(snd (fst h))))
					(all `(Lsyl sxqAllCons (iand ,(fst h) (La1i ws_setSet))))
					(end (λ (p) `(mpbid (Lsyl sxqEndC ,p) ,(at 2 1))))
					(types `(Lmpd anr (Lsyl sxsReadTy ,(snd (up 2))))))
				`(Lsyl (bi2i (!! sxqGoesAt s1)) (!! iald s1 (exp (exp
					(mpbird (Lsyl sxqLiveT (sylc sxd_bytesCons ,(fst (fst (up 2))) ,(snd (fst (up 2)))))
						(casesda
							(iand anr
								(Lmpd
									(Lmpd ,(end (tr all '(Lsyl ws_ifT anr)))
										(Lsyl sxqGoesOf (iand ,goes
											(Lmpd ,(snd (snd types)) (Lmpd ,(fst (snd types)) (Lmpd ,(fst types) (sylc rd_stepTy ,x (Lsyl rd_classTy ,x))))))))
									(Lsyl sxsStep (iand (iand (iand ,x ,seq) ,types) (Lsyl sxqOctet (iand ,x ,seq))))))
							(sylc absurd (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq ,(tr all '(Lsyl ws_ifF anr))) ,node)) (La1i sym_rBad_ne_rAt))
								,(fst (at 2 1)))))))))))
		(theorem F sxqGoesAll ((D X class)) #"sx_isList sxt_Nat X -> sxqGoes D X"
			(let ((in '(!! sx_abI q v sxqGoesC)) (of '(!! sx_abE q v sxqGoesC)))
				`(Lsyl ,of (!! sx_isListInd x l
					(ax_mp sxqGoesNil (ax_mp sx_Nil_set ,in))
					(exp (exp (sylc ,in (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
						(Lsyl sxqGoesCons (iand (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(fst 'anl))) ,(snd 'anl)) (Lsyl ,of (Lsyl sx_elOf anr)))))))))))

		# -- The text

		(theorem F sxqTextIs ((I D class)) #"rd_text I = sx_Some D -> sxqEnd D (rd_all I (sx_rAt sx_tNone sx_dNil sx_oTop))"
			(lets ((none (λ (d is) `(sylc absurd ,(differ node 'None 'Some) (mEqTrd (Lsyl sx_headEq ,(tr2 is (up d))) ,node))))
					(first `(Lsyl ws_ifT ,(at 2 1))) (some (tr2 (tr first '(Lsyl ws_ifT anr)) (up 2))))
				`(casesda
					(casesda
						(iand ,(at 2 1) (iand (iand ,(fst (fst 'anr)) (iand ,(snd (fst 'anr)) ,(snd 'anr)))
							,(tr2 (tr `(Lsyl sx_arg1Eq ,some) '(La1i sx_arg1Node)) '(La1i sx_arg1Node))))
						,(none 2 (tr first '(Lsyl ws_ifF anr))))
					,(none 1 '(Lsyl ws_ifF anr)))))
		(theorem F sxqDone ((D I class)) #"sxzNext D sx_dNil sx_oTop I -> sxt_text I D"
			(open '(Lsyl (bi1i (!! sxzNextAt e1 j1)) Lid)
				(list '(e1 j1)
					(lets ((ends `(Lsyl sxwTopInv ,(snd 'anr))))
						`(mpbird (Lsyl sx_indCong ,(pair refl (pair (tr (fst ends) '(La1i (ax_mp xSetS sxzRevNil))) (sym (snd ends))))) ,(fst 'anr))))))
		(theorem F pub sxt_textSound ((I D class)) #"sx_isList abs_byte I -> rd_text I = sx_Some D -> sxt_text (sxd_bytes I) D"
			(let ((start '(La1i (ax_mp sx_isOpen_oTop (ax_mp sx_isDatum_dNil (ax_mp sx_isToken_tNone sx_isReadState_rAt))))))
				`(exp (Lsyl sxqDone (Lsyl sxsIsNone
					(Lmpd (Lmpd (Lsyl sxqTextIs anr) (Lsyl sxqGoesOf (iand (Lsyl sxqGoesAll ,(fst '(Lsyl abs_octSeq anl))) ,start)))
						(Lsyl sxsAt ,refl)))))))
))
