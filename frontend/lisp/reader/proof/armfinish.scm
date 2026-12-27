# A successful pair of pushes at the end of row-choice
(define-library (frontend lisp reader proof armfinish)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp reader proof lifts) lifted)
		(only (backend object proof tac) named)
		(prefix (only (frontend lisp reader proof armstack) F) frontend/lisp/reader/proof/armstack:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/armfinish"))
		(import-unit F frontend/lisp/reader/proof/armstack:F)
		(define str string-append)
		(define items "(pr (lra_do (lra_ex e) g k (ms f)) (pr (lra_do (lra_ex c) g k (ms f)) ")
		(define body "(lra_one f (lra_let f (ll_isFalse x) ")
		(define (after i j tail) (str "lra_st " items i ")) " body j ")) " tail))
		(theorem F lrlChoiceValue ((H I J N S Z B V class) (bound c e g k f x set))
			(str #"H = lra_arms c e g k f x /\ V = " (after "I" "J" "N S Z B") " -> lra_rowValue H I J N S Z B V")
			(named `(orld ,(ex '(c e g k f x) 'Lid))))
		(theorem F lrlChoiceStep ((o t set) (bound h i j n z a l c e g k f x set))
			(str #"o = lra_st (pr h i) j n z a l /\ (h = lra_arms c e g k f x /\ t = " (after "i" "j" "n z a l") ") -> lra_step o t")
			(ex '(h i j n z a l) '(iand anl (orld (orrd (Lsyl (!! lrlChoiceValue c e g k f x) anr))))))

		# Push both records over the untouched prefix. The cursor advances by 64 twice, not by the 56 bytes stored per item.
		(define top #"((lrc_top m A (pAdd (pAdd u u40) u40) /\ ~ paLT (lrc_consts_at A Q) (pAdd (pAdd u u40) u40)) /\ ")
		(define change (flat #"((blm_same D M m /\ (blm_less D (lrl_loose A Q) /\ blm_far D (blm_span (lrc_todos A Q) u))) /\
			(pNat u /\ lrl_stack M (lrc_todos A Q) u s))"))
		(define pushed (str top #"(lrl_holds m u C /\ lrl_holds m (pAdd u u40) E))"))
		(define (restore i j)
			(str "((t = lra_st " i " " j #" n z a l /\ lrl_rest P L M A Q O Y T F w (pr E (pr C s)) " i " " j #" n z a l) /\ "
				change #") /\ " pushed " -> lrl_state P L m A Q O Y T F t w"))
		(theorem F lrlTwoOn ((P L M A Q O Y T F D C E class) (s u w t m set) (bound i j n z a l set) (hA "xSet A") (hC "xSet C") (hE "xSet E")) (restore "i" "j")
			(let* ((old (fst 'anl)) (changed (fst (snd 'anl))) (prefix (snd (snd 'anl))) (nu (fst prefix))
					(kept `(Lsyl lrl_stackKept (iand (iand ,(fst changed) ,(snd (snd changed))) ,(snd prefix))))
					(one `(Lsyl (lrl_itemPush hC blm_addSet xSetS xSetS) (iand (iand (iand ,nu ,(fst (snd 'anr))) ,refl) ,kept)))
					(both `(Lsyl (lrl_itemPush hE blm_addSet blm_addSet (xSetP hC xSetS)) (iand (iand
						(iand (sylc pAddNat ,nu (La1i ,(nat 64))) ,(snd (snd 'anr))) ,refl) ,one)))
					(stay `(Lsyl blm_sameLess (iand ,(fst (snd changed)) ,(fst changed)))) (sets '(xSetP hE (xSetP hC xSetS))))
				`(Lsyl (!! lrlStateOfAt i j n z a l ,sets blm_addSet) (iand
					(iand ,(fst old) (Lsyl (lrlRestMoves hA ,sets) (iand ,stay ,(snd old)))) (iand ,(fst 'anr) ,both)))))
		(define F (lifted F 'lrlTwoOnAt '(P L M A Q O Y T F D C E)
			'((s u w t m set) (bound n z a l set) (hA "xSet A") (hC "xSet C") (hE "xSet E")) '((i I) (j J)) restore '(!! lrlTwoOn i j n z a l hA hC hE)))
		(theorem F lrlChoicePointer ((M U G K F R H class))
			"R = H -> (lrl_holds M U (lrl_todo mz R G K F mz mz) <-> lrl_holds M U (lrl_todo mz H G K F mz mz))" (proof (by congr)))
		(theorem F lrlChoiceWord ((M P R H class)) "blv_word M P u2 R -> blv_word M P u2 H -> R = H" 'abp_loadUniq)
		(theorem F pub lrl_choiceNext ((P L R M A Q O Y T F U K D class) (b o p y q v w s d r u set) (bound m h i j n z a l g k f x set) (hA "xSet A") (hK "pNat K"))
			(flat #"(((lrl_goesOn P L R A Q O Y T F o w K b /\ o = lra_st (pr h i) j n z a l) /\
				  (w = pAdd d v /\ lrl_does M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) u2 p g k f x y h d)) /\
				lrl_working P L M A Q O Y T F U (pr (ms f) (pr (ms f) q)) q v w s i (lra_one f (lra_let f (ll_isFalse x) j)) n z a l) /\
				(((blm_same D M m /\ (blm_less D (lrl_loose A Q) /\ blm_far D (blm_span (lrc_todos A Q) u))) /\
				  ((pNat u /\ lrl_stack M (lrc_todos A Q) u s) /\ blv_word M p u2 r)) /\
				 ((lrc_top m A (pAdd (pAdd u u40) u40) /\ ~ paLT (lrc_consts_at A Q) (pAdd (pAdd u u40) u40)) /\
				  (lrl_holds m u (lrl_todo mz p g k (ms f) mz mz) /\ lrl_holds m (pAdd u u40) (lrl_todo mz r g k (ms f) mz mz)))) ->
				blp_ok P L R lrc_next m (sxd_from1 (cgr_w A mz)) b (lrl_left Q w K)")
			(open `(Lsyl (!! lrl_choiceRest c1 e1 r1 t1) (iand ,(snd (fst 'anl)) ,(snd 'anl))) (list '(c1 e1 r1 t1)
				`(!! opsUse y1 (La1i lrlWorkPairSet)
					,(let* ((initial (fst (fst (fst (up 2))))) (arms (at 2 1)) (written (snd (up 2))) (start (fst written)) (pushes (snd written))
							(ptr `(Lmpd ,(snd (snd (fst arms))) (Lsyl lrlChoiceWord ,(snd (snd start)))))
							(second `(mpbid (Lsyl lrlChoicePointer ,ptr) ,(snd (snd pushes))))
							(state `(Lsyl (!! lrlTwoOnAt n z a l hA lrlWorkPairSet lrlWorkPairSet lrlWorkPairSet lrlWorkPairSet)
								(iand (iand (iand anr ,(snd (snd arms))) (iand ,(fst start) ,(fst (snd start))))
									(iand ,(fst pushes) (iand ,(fst (snd pushes)) ,second)))))
							(step `(Lsyl (!! lrlChoiceStep h i j n z a l c1 e1 g k f x) (iand ,(snd initial) (iand ,(fst (fst arms)) anr)))))
						`(Lsyl (!! lrl_rowGoes m hK) (iand ,(fst initial) (iand (iand ,state ,(fst (snd arms))) (orrd ,step)))))))))
))
