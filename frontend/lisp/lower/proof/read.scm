# What a program finds in the object of a value, an environment, a list
(define-library (frontend lisp lower proof read)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset meet clashed at-of)
		(only (frontend sx text terms) open)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp dialect drop) F) frontend/lisp/dialect/drop:)
		(prefix (only (frontend lisp lower proof open) F) frontend/lisp/lower/proof/open:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/read"))
		(import-unit F frontend/lisp/lower/proof/open:F)
		(import-unit F frontend/lisp/dialect/drop:F)
		(import-unit F logic/word/lia:F)
		(define V 'xSetS)

		(def F lz_repIn ((Y C H X P V class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_rep Y C H a V)")
		(def F lz_envIn ((Y C H X P G class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_env Y C H a G)")
		(def F lz_codeIn ((C H X P B class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_code C B a)")
		# the same for the members of a class
		(def F local lzHas ((I H X P V class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_mValue a V e. I)")
		(def F local lzHasEnv ((I H X P G class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_mEnv a G e. I)")
		(theorem F lzHasRep ((Y C H X P V class)) #"lzHas (lz_known Y C H) H X P V -> lz_repIn Y C H X P V" '(!! eximi a (ax_mp lz_knownAt anim2)))
		(theorem F lzHasEnvRep ((Y C H X P G class)) #"lzHasEnv (lz_known Y C H) H X P G -> lz_envIn Y C H X P G" '(!! eximi a (ax_mp lz_knownAt anim2)))
		(theorem F lzListOpened ((Y C H class) (x p a set)) #"lz_mList x p a e. lz_known Y C H -> lz_partRow H (lz_known Y C H) (lz_mList x p a)" '(Lsyl lzListOpen lz_knownAt))
		(define F (fold (over-classes '(Y C H)) F
			(list
				(list 'lz_repOpen '(x v) "lz_rep Y C H x v -> lz_valueRow Y C H (lz_known Y C H) (lz_mValue x v)")
				(list 'lz_envOpen '(x g) "lz_env Y C H x g -> lz_envRow C H (lz_known Y C H) (lz_mEnv x g)")
				(list 'lzListOpened '(x p a) "lz_mList x p a e. lz_known Y C H -> lz_partRow H (lz_known Y C H) (lz_mList x p a)"))))
		(define F (fold (over-classes '()) F
			(list (list 'll_dropZero '(a t) "ll_drop a mz t -> t = a") (list 'll_dropNat '(a n t) "ll_drop a n t -> pNat n") (list 'ldrRestOf '(a n t) "pNat n /\\ ll_drop a (ms n) t -> ldrRest a n t"))))

		(theorem F lzWordC ((H I X Y W V class)) #"H = I /\ (X = Y /\ W = V) -> (lz_word H X W <-> lz_word I Y V)" (proof (by congr)))
		(theorem F lzSlotC ((H I X Y P Q Z W class)) #"H = I /\ (X = Y /\ (P = Q /\ Z = W)) -> (lz_slot H X P Z <-> lz_slot I Y Q W)" (proof (by congr)))
		(theorem F lzOctetsC ((H I X Y S T N M class)) #"H = I /\ (X = Y /\ (S = T /\ N = M)) -> (lz_octets H X S N <-> lz_octets I Y T M)" (proof (by congr)))
		(theorem F lzCodeC ((C D A B Z W class)) #"C = D /\ (A = B /\ Z = W) -> (lz_code C A Z <-> lz_code D B W)" (proof (by congr)))
		(theorem F lzWithinC ((R S G H J K class)) #"R = S /\ (G = H /\ J = K) -> (ll_within R G J <-> ll_within S H K)" (proof (by congr)))
		(theorem F lzMemberC ((C D H I X Y J K N M A B class))
			#"C = D /\ (H = I /\ (X = Y /\ (J = K /\ (N = M /\ A = B)))) -> (lz_member C H X J N A <-> lz_member D I Y K M B)" (proof (by congr)))
		(theorem F lzClosureC ((N M class)) #"N = M -> lz_isClosure N = lz_isClosure M" (proof (by congr)))
		(theorem F lzBytesC ((N M class)) #"N = M -> lz_isBytes N = lz_isBytes M" (proof (by congr)))
		(theorem F lzArgsC ((N M class)) #"N = M -> lz_isArgs N = lz_isArgs M" (proof (by congr)))
		(theorem F lzBlockC ((N M class)) #"N = M -> lz_ofBlock N = lz_ofBlock M" (proof (by congr)))

		# -- A value

		(define shut
			'(:steps (by decide lz_word lz_slot lz_octets lz_code ll_within ll_drop lz_member
				(same lzWordC lzSlotC lzOctetsC lzCodeC lzWithinC lzMemberC ldrDropC lzClosureC lzBytesC lzArgsC lzBlockC))))
		(theorem F lzPairRow ((Y C H I class) (x v w set))
			#"lz_valueRow Y C H I (lz_mValue x (lm_pair v w)) -> lz_word H x lz_isPair /\ (lzHas I H x mz v /\ lzHas I H x u1 w)" shut)
		(theorem F lzTypedRow ((Y C H I class) (x v w set))
			#"lz_valueRow Y C H I (lz_mValue x (lp_typed v w)) -> lz_word H x lz_isTyped /\ (lzHas I H x mz v /\ lzHas I H x u1 w)" shut)
		(def F local lzOfBytes ((H X S class) (dummy n set)) wff #"E. n (lz_word H X (lz_isBytes n) /\ lz_octets H X S n)")
		(theorem F lzBytesRow ((Y C H I class) (x v set)) #"lz_valueRow Y C H I (lz_mValue x (lp_bytes v)) -> lzOfBytes H x v" shut)
		(def F local lzOver ((I H X R G class) (dummy h set)) wff #"E. h (ll_within R G h /\ lzHasEnv I H X u1 h)")
		(theorem F lzClosureRow ((Y C H I class) (x n b r g set))
			(flat #"lz_valueRow Y C H I (lz_mValue x (lm_clo n b r g)) ->
				(lz_word H x (lz_isClosure n) /\ lz_codeIn C H x mz (lz_ofBlock b)) /\ lzOver I H x r g") shut)
		(theorem F lzOverRep ((Y C H X R G class) (bound h set)) #"lzOver (lz_known Y C H) H X R G -> E. h (ll_within R G h /\ lz_envIn Y C H X u1 h)"
			'(!! eximi h (ax_mp lzHasEnvRep anim2)))
		# by the row ROW, for the value that is the set SET
		(define (by-row at row set) `(Lsyl ,row (,at ,V ,set)))
		(define both '(ax_mp (ax_mp lzHasRep (ax_mp lzHasRep anim)) anim2))
		(theorem F pub lz_pairAt ((Y C H class) (x v w set)) #"lz_rep Y C H x (lm_pair v w) -> lz_word H x lz_isPair /\ (lz_repIn Y C H x mz v /\ lz_repIn Y C H x u1 w)"
			`(Lsyl ,both ,(by-row 'lz_repOpenAt 'lzPairRow (tset '(2 v . w)))))
		(theorem F pub lz_typedAt ((Y C H class) (x v w set)) #"lz_rep Y C H x (lp_typed v w) -> lz_word H x lz_isTyped /\ (lz_repIn Y C H x mz v /\ lz_repIn Y C H x u1 w)"
			`(Lsyl ,both ,(by-row 'lz_repOpenAt 'lzTypedRow (tset '(11 v . w)))))
		(theorem F pub lz_bytesAt ((Y C H class) (x v set) (bound n set)) #"lz_rep Y C H x (lp_bytes v) -> E. n (lz_word H x (lz_isBytes n) /\ lz_octets H x v n)"
			(by-row 'lz_repOpenAt 'lzBytesRow (tset '(4 . v))))
		(theorem F pub lz_closureAt ((Y C H class) (x n b r g set) (bound h set))
			(flat #"lz_rep Y C H x (lm_clo n b r g) ->
				(lz_word H x (lz_isClosure n) /\ lz_codeIn C H x mz (lz_ofBlock b)) /\ E. h (ll_within r g h /\ lz_envIn Y C H x u1 h)")
			`(Lsyl (ax_mp (!! lzOverRep h) anim2) ,(by-row 'lz_repOpenAt 'lzClosureRow (tset '(3 (n . b) r . g)))))

		# -- An environment

		(theorem F lzAroundRow ((C H I class) (x f g set)) #"lz_envRow C H I (lz_mEnv x (lm_pair f g)) -> lzHasEnv I H x mz g" shut)
		(theorem F pub lz_aroundAt ((Y C H class) (x f g set)) #"lz_env Y C H x (lm_pair f g) -> lz_envIn Y C H x mz g"
			`(Lsyl lzHasEnvRep ,(by-row 'lz_envOpenAt 'lzAroundRow (tset '(2 f . g)))))

		(def F local lzOfArgs ((H X A class) (dummy n set)) wff #"E. n (lz_word H X (lz_isArgs n) /\ ll_drop A n lm_nil)")
		(theorem F lzArgsRow ((C H I class) (x a g set)) #"lz_envRow C H I (lz_mEnv x (lm_pair (ll_args a) g)) -> lzOfArgs H x a /\ lz_mList x u1 a e. I" shut)
		(define args-set (tset '(2 (0 . a) . g)))
		(theorem F pub lz_argsAt ((Y C H class) (x a g set) (bound n set))
			#"lz_env Y C H x (lm_pair (ll_args a) g) -> E. n (lz_word H x (lz_isArgs n) /\ ll_drop a n lm_nil)"
			`(Lsyl anl ,(by-row 'lz_envOpenAt 'lzArgsRow args-set)))
		(theorem F lzListRow ((H I class) (x p v a set)) #"lz_partRow H I (lz_mList x p (lm_pair v a)) -> lzHas I H x p v /\ lz_mList x (ms p) a e. I" shut)
		(theorem F lzListAt ((Y C H class) (x p v a set))
			#"lz_mList x p (lm_pair v a) e. lz_known Y C H -> lz_repIn Y C H x p v /\ lz_mList x (ms p) a e. lz_known Y C H"
			`(Lsyl (ax_mp lzHasRep anim1) (Lsyl lzListRow (lzListOpenedAt ,V ,V ,(tset '(2 v . a))))))
		(theorem F lzListC ((I X P Q A B class)) #"P = Q /\ A = B -> (lz_mList X P A e. I <-> lz_mList X Q B e. I)" (proof (by congr)))
		(theorem F lzInC ((Y C H X P Q V class)) #"P = Q -> (lz_repIn Y C H X P V <-> lz_repIn Y C H X Q V)" (proof (by congr)))
		(def F local lzItem ((Y C H X V U J P A class)) wff
			#"pNat P /\ (lz_mList X P A e. lz_known Y C H /\ ll_drop A J (lm_pair V U)) -> lz_repIn Y C H X (pAdd P J) V")
		(def F local lzItems ((Y C H X V U J class) (dummy a p set)) wff #"A. a A. p lzItem Y C H X V U J p a")
		(theorem F lzItemsC ((Y C H X V U J K class)) #"J = K -> (lzItems Y C H X V U J <-> lzItems Y C H X V U K)" (proof (by congr)))
		(theorem F lzItemsAt ((Y C H X V U J class) (bound a p set)) #"lzItems Y C H X V U J -> lzItem Y C H X V U J p a" '(Lsyl (!! eal p) (!! eal a)))
		(theorem F lzPlus0 ((P class)) #"pNat P -> P = pAdd P mz" (proof (by lia)))
		(theorem F lzPlusS ((P K Q class)) #"(pNat P /\ pNat K) /\ Q = ms P -> pAdd Q K = pAdd P (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F lzPlus1 ((K Q class)) #"pNat K /\ Q = u1 -> pAdd Q K = ms K" (proof (by lia :cert ((0 1)))))
		(theorem F lzSucNat ((P Q class)) #"pNat P /\ Q = ms P -> pNat Q" (proof (by lia)))
		(theorem F lzOneNat ((Q class)) #"Q = u1 -> pNat Q" (proof (by lia)))
		(theorem F lzItem0 ((Y C H class) (x v u p a set)) #"lzItem Y C H x v u mz p a"
			(note `(Lsyl (ll_dropZeroAt ,V ,(tset '(2 v . u))) ,(snd 'anr))
				`(mpbid (Lsyl lzInC (Lsyl lzPlus0 ,(fst 'anl)))
					,(fst `(Lsyl lzListAt (mpbid (Lsyl lzListC (iand ,refl (opsSym anr))) ,(fst (snd 'anl))))))))
		(theorem F lzItemS ((Y C H class) (x v u p a k set) (bound w b q a1 p1 set)) #"pNat k /\ lzItems Y C H x v u k -> lzItem Y C H x v u (ms k) p a"
			`(exp ,(uses '(w b) `(Lsyl (!! ldrRestE w b) (Lsyl (ldrRestOfAt ,V ,V ,(tset '(2 v . u))) (iand ,(fst 'anl) ,(snd (snd 'anr)))))
				(note `(Lsyl lzListAt (mpbid (Lsyl lzListC (iand ,refl ,(fst 'anr))) ,(fst (snd (snd 'anl)))))
					`(!! opsUse q (La1i smMsSet)
						,(lets ((base (up 3)) (nat-k (fst (fst base))) (nat-p (fst (snd base))))
							`(mpbid (Lsyl lzInC (Lsyl lzPlusS (iand (iand ,nat-p ,nat-k) anr)))
								(Lmpd (iand (Lsyl lzSucNat (iand ,nat-p anr))
										(iand (mpbird (Lsyl lzListC (iand anr ,refl)) ,(snd (snd 'anl))) ,(snd (snd (up 2)))))
									(Lsyl (!! lzItemsAt b q) ,(snd (fst base)))))))))))
		(theorem F lzItemsAll ((Y C H class) (x v u set) (J class) (bound j k a p set)) #"pNat J -> lzItems Y C H x v u J"
			'(!! interpInd j k lzItemsC lzItemsC lzItemsC lzItemsC (!! ax_gen a (!! ax_gen p lzItem0))
				(exp (!! iald a (!! iald p (!! lzItemS w b q a1 p1))))))
		(theorem F pub lz_argAt ((Y C H class) (x a g j v u set))
			#"lz_env Y C H x (lm_pair (ll_args a) g) /\ ll_drop a j (lm_pair v u) -> lz_repIn Y C H x (ms j) v"
			(note `(Lsyl (ll_dropNatAt ,V ,V ,(tset '(2 v . u))) anr)
				`(!! opsUse q (La1i ,(num 1)) (!! opsUse b (La1i ,V)
					(mpbid (Lsyl lzInC (Lsyl lzPlus1 (iand ,(snd (up 2)) ,(snd 'anl))))
						(Lmpd (iand (Lsyl lzOneNat ,(snd 'anl))
								(iand
									(mpbird (Lsyl lzListC (iand ,(snd 'anl) anr)) (Lsyl anr (Lsyl lzArgsRow (Lsyl (lz_envOpenAt ,V ,args-set) ,(fst (up 3))))))
									(mpbird (Lsyl ldrDropC (iand anr (iand ,refl ,refl))) ,(snd (up 3)))))
							(Lsyl (!! lzItemsAt b q) (Lsyl (!! lzItemsAll j1 k1 a1 p1) ,(snd (up 2))))))))))

		(theorem F lzPlaceC ((R S J K N M A B class)) #"R = S /\ (J = K /\ (N = M /\ A = B)) -> (pr J (pr N A) e. R <-> pr K (pr M B) e. S)" (proof (by congr)))
		(def F local lzMembers ((C H X R class) (dummy j n b set)) wff #"A. j A. n A. b (pr j (pr n b) e. R -> lz_member C H X j n b)")
		(theorem F lzMembersE ((C H X R class) (bound j n b set)) #"lzMembers C H X R -> pr j (pr n b) e. R -> lz_member C H X j n b" (all-of '(j n b) 'Lid))
		(define frame-text
			(flat #"(E. a E. n ((T = lz_mEnv X (lm_pair (ll_args a) G) /\ lz_word H X (lz_isArgs n)) /\ (ll_drop a n lm_nil /\ lz_mList X u1 a e. I)) \/
				E. r ((T = lz_mEnv X (lm_pair (ll_group r) G) /\ lz_word H X lz_isGroup) /\ lzMembers C H X r))"))
		(def F local lzFrame ((C H I T X G class) (dummy a n r set)) wff frame-text)
		(theorem F lzFrameE ((C H I T X G class) (bound a n r set)) (str "lzFrame C H I T X G -> " frame-text) 'Lid)
		(define around-text #"E. g E. z ((lz_slot H X mz z /\ lz_mEnv z g e. I) /\ lzFrame C H I T X g)")
		(def F local lzAround ((C H I T X class) (dummy g z set)) wff around-text)
		(theorem F lzAroundE ((C H I T X class) (bound g z set)) (str "lzAround C H I T X -> " around-text) 'Lid)
		(theorem F lzEnvRowE ((C H I T class) (bound x set)) #"lz_envRow C H I T -> E. x (T = lz_mEnv x lm_nil \/ lzAround C H I T x)" 'Lid)
		(theorem F lzGroupRow ((C H I class) (x r g set) (bound j n b set))
			#"lz_envRow C H I (lz_mEnv x (lm_pair (ll_group r) g)) /\ pr j (pr n b) e. r -> lz_member C H x j n b"
			(let ((is (λ (tree e) (meet '(1 x 2 (1 . r) . g) tree e))))
				(uses '(x1) '(Lsyl (!! lzEnvRowE x1) anl)
					(split 'anr
						(clashed (is '(1 x1 0 . 0) 'anr))
						(uses '(g1 z1) '(Lsyl (!! lzAroundE g1 z1) anr)
							(open `(Lsyl (!! lzFrameE a1 n1 r1) ,(snd 'anr))
								(list '(a1 n1) (clashed (is '(1 x1 2 (0 . a1) . g1) (fst (fst 'anr)))))
								(list '(r1)
									(let ((eq (at-of (is '(1 x1 2 (1 . r1) . g1) (fst (fst 'anr))))))
										`(mpbird (Lsyl lzMemberC (iand ,refl (iand ,refl (iand ,(eq 'x) (iand ,refl (iand ,refl ,refl))))))
											(Lmpd (mpbid (Lsyl lzPlaceC (iand ,(eq 'r) (iand ,refl (iand ,refl ,refl)))) ,(snd (up 4)))
												(Lsyl (!! lzMembersE j n b) ,(snd 'anr))))))))))))
		(theorem F lzCloStep ((Y C H class) (i x z c n b r g x1 y1 set))
			(flat #"(((((lz_slot H z mz c /\ lz_code C (lz_ofBlock b) c) /\ (lz_word H z (lz_isClosure n) /\ lz_slot H z u1 x)) /\ ~ r = mz) /\
				x1 = lz_mEnv x (lm_pair (ll_group r) g)) /\ y1 = lz_mValue z (lm_clo n b r g)) /\ x1 es. i -> lzRow Y C H i y1")
			'(:steps (by decide lz_word lz_slot lz_octets lz_code (same lzWordC lzSlotC lzOctetsC lzCodeC lzClosureC lzBlockC))))
		(theorem F lzSome ((R A class)) #"A e. R -> ~ R = mz" '(Lsyl inot (exp (Lsyl xNone (iand anr anl)))))
		(theorem F lzMemberRep ((Y C H class) (x r g j n b set) (bound z c x1 y1 i set))
			#"(lz_env Y C H x (lm_pair (ll_group r) g) /\ ~ r = mz) /\ lz_member C H x j n b -> lz_repIn Y C H x (ms j) (lm_clo n b r g)"
			(uses '(z c) 'anr
				`(Lsyl (!! iex z) (iand ,(fst (fst 'anr))
					(Lmpd (La1i ,(tset '(0 z 3 (n . b) r . g)))
						(Lmpd ,(fst (fst 'anl))
							(Lsyl (!! sx_indI1c x1 y1 (exp (exp (!! iald i (exp (Lsyl (bi2i lzRowAt) lzCloStep))))))
								(iand (iand ,(fst (snd 'anr)) (iand ,(snd (fst 'anr)) ,(snd (snd 'anr)))) ,(snd (fst 'anl))))))))))
		(theorem F pub lz_memberAt ((Y C H class) (x r g j n b set))
			#"lz_env Y C H x (lm_pair (ll_group r) g) /\ pr j (pr n b) e. r -> lz_repIn Y C H x (ms j) (lm_clo n b r g)"
			`(Lsyl (!! lzMemberRep z c x1 y1 i) (iand (iand anl (Lsyl lzSome anr))
				,(wits `((j1 ,V) (n1 ,V) (b1 ,V))
					`(mpbid (Lsyl lzMemberC (iand ,refl (iand ,refl (iand ,refl (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))))
						(Lsyl (!! lzGroupRow j1 n1 b1) (iand (Lsyl (lz_envOpenAt ,V ,(tset '(2 (1 . r) . g))) ,(fst (up 3)))
							(mpbird (Lsyl lzPlaceC (iand ,refl (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))) ,(snd (up 3))))))))))
		))
