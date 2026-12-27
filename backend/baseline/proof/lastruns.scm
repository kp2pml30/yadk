# The 2 ends of the induction: a body that is only its last item, and no block between the arms
(define-library (backend baseline proof lastruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof branches) at-terms)
		(only (backend baseline proof follows) add-def)
		(except (backend baseline proof bodyruns) F)
		(only (backend baseline proof lowruns) S g from run all1 nat-n nat-w nat-a sum-is nat-all nat-own count left rooms body ready low-item first-off run-set kept-low)
		(prefix (only (backend baseline proof onesum) F) backend/baseline/proof/onesum:)
		(prefix (only (backend baseline proof forkgoes) F) backend/baseline/proof/forkgoes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lastruns"))
		(import-unit F backend/baseline/proof/onesum:F)
		(import-unit F backend/baseline/proof/forkgoes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (cut p body) `(Lmpd ,p (exp ,body)))
		(define b-set '((b set)))
		(define zero `(La1i ,(bkM-nat 0)))
		(theorem F bli_andNone ((X class) (bound x u set)) "blm_and X mz = X"
			(named '(bi2i (!! df_cleq x) (ax_gen (bitr blm_andIs (ibii (eori Lid (Lsyl (!! blt_noEl u) sx_elOf)) orl))))))

		# --The words of the statements
		(define row-vars '(m v k g h w z f q r n))
		(define (last-text m v k g h w z f q r n)
			(sp "blr_last J" v "Vf" m "A B C O S" g "I (pAdd Oc" (str q ")") h "Sr D" w z f "(pAdd Jc" (str r ")") "Ls Ad Nb" k "Fi E X In" q r "Pc Jc bln_go P L R" n "b"))
		(define (anylast-is o j p) (sp "bli_anylast J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X In" o j p "b"))
		(define last-args '(J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X In Oc Jc Pc))
		(def F bli_anylast ((J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X In Oc Jc Pc class) (b set) (dummy m v k g h w z f q r n set)) wff
			(str (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) "" row-vars) (apply last-text (map symbol->string row-vars))))
		(define F (at-terms F "bli_anylastAt" last-args b-set (anylast-is "Oc" "Jc" "Pc") row-vars '() last-text))
		(define item "(blt_with Fi E X)")
		(define lasts-has
			(str "E. o E. j E. p ((((pNat o /\\ pAdd I o = In) /\\ bli_most Co " item #" o) /\ ((pNat j /\ bli_most Cc " item #" j) /\ (pNat p /\ ~ paLT Tc (pAdd (pAdd Kp p) (pMul Ku j))))) /\ (blr_rowed J A L -> " (anylast-is "o" "j" "p") "))"))
		(def F bli_lasts ((J Vf A B C O S Ls Ad Nb Ku Kp Co Cc P L R Sr D I Fi E X In Tc class) (b set) (dummy o j p set)) wff lasts-has)
		(theorem F bli_lastsOut ((J Vf A B C O S Ls Ad Nb Ku Kp Co Cc P L R Sr D I Fi E X In Tc class) (b set) (bound o j p set)) (str "bli_lasts J Vf A B C O S Ls Ad Nb Ku Kp Co Cc P L R Sr D I Fi E X In Tc b -> " lasts-has) 'Lid)
		(theorem F bli_lastOut ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X In Qn Rn Kt Kc Bl P L R N class) (b set) (bound m v k s d set))
			(str "blr_last J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X In Qn Rn Kt Kc Bl P L R N b -> (((((blm_ready P L M A N /\\ (blr_item M A S Fi E X /\\ blr_labelled M A Nb Fi)) /\\ "
				(all-of "V" "M" "G" "H" "W" "Z" "F" "mz" "K" "Sr" "D" "I" "Q" "Rg") #") /\ ((pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				"A. m A. v A. k A. s A. d ((" (all-of "v" "m" "G" "H" "W" "Z" "F" "mz" "k" "s" "d" "In" "Qn" "Rn") #" /\ " kept-low ") -> " (goal-at "bln_ended" "m" "N") ")) -> " (goal-at "Bl" "M" "(pAdd Kt N)") ")") (named 'Lid))

		# --The last item
		(theorem F bli_goneBy ((J R G class)) #"(pNat J /\ pNat R) /\ pAdd J R = G -> pAdd R J = G" (proof (by lia :cert ((0 1)))))
		(theorem F bli_lastFit ((P K W C N A M Na Kp class))
			#"((((pNat P /\ pNat K) /\ (pNat W /\ pNat C)) /\ (pNat N /\ pNat A)) /\ (pNat Na /\ pNat Kp)) /\ ((M = pAdd Na N /\ pAdd Na Kp = pAdd A W) /\ (C = W /\ ~ paLT A (pAdd (pAdd Kp P) K))) -> ~ paLT M (pAdd P (pAdd (pAdd C K) N))"
			(proof (by lia :cert ((3 1) (2 1) (1 -1) (0 -1)))))
		# nothing has started between what costs P
		(define (read-none p) `(mpbid (Lsyl bli_costsReadC (La1i (!! bli_andNone x7 u7))) ,p))
		(define last-names '(J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Ij Na Nc P L R N))
		(define F (add-closed F 'bli_lastRuns `((Gi wff) (,@last-names class) (b set) (bound a set)
				(dummies ,@runs-vars w1 o1 j1 p1 q1 r1 m1 v2 k1 s2 d2 x2 f2 r2 v4 x5 y5 l5 m5 n5 y6 j3 x7 u7 set)
				,@(map (λ (v) (list (string->symbol (str "s" (symbol->string v))) (str "xSet " (symbol->string v)))) '(A Fi E X Is Y Na Nc G H W Z F N))
				(hKu "Gi -> pNat Ku") (hKp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw") (hF "Gi -> bli_usual Fi") (hOnce #"Gi -> bli_once Ct /\ bli_once Cw") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eh Lo") (hLows "Gi -> blr_lowsGo Lo")
				(hRow ,(str "Gi -> A. a (pr " item " a e. Ct -> bli_lasts J Vf A B C O S Ls Ad Nb Ku (blt_entering Kp Kq Fi E) Co Cc P L R Sr D I Fi E X Ij a b)")))
			"Gi -> blr_runs J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I mz Is Ij Na Nc P L R N b"
			(let* ((nat-j (λ (d) (from d 5 'anl 'anr 'anl 'anl))) (nat-kj (λ (d) `(sylc pMulNat ,(g d 'hKu) ,(nat-j d)))) (paid (λ (d) (from d 5 'anl 'anr 'anr)))
					(nat-c (λ (d) `(Lsyl bli_costsNat ,(run d 'sum-after)))) (nat-later (λ (d) `(sylc pAddNat (sylc pAddNat ,(nat-c d) ,(nat-kj d)) ,(nat-n d))))
					(after `(Lsyl (!! bli_bodyLow x5 y5 l5 m5 n5 y6 ,S ,S sFi sE sX sIs sY ,S)
						(iand (iand (iand ,(from 7 3 'anl 'anl) ,(run 7 'between)) (iand (iand ,(g 7 'hQuiet) (iand ,(g 7 'hLows) ,(g 7 'hF))) ,(from 7 7 'anr))) (iand ,(body 7) ,(rooms 7)))))
					(gone `(iand ,(nat-j 8) (Lsyl bli_goneBy (iand (iand ,(nat-j 8) ,(pth (left 8) 'anr 'anl)) ,(pth (left 8) 'anr 'anr)))))
					(ended `(Lmpd (iand (iand ,(from 8 7 'anl) ,(from 8 8 'anr)) (iand ,gone (mpbid (Lsyl blr_bodyC (opsSym (La1i (!! bli_andNone x7 u7)))) ,(from 8 8 'anl))))
						(Lsyl (blr_endsAt ,S ,S ,S ,S ,S ,S ,S ,S sY),(run 8 'ends))))
					(states `(mpbird (Lsyl bli_allC (iand (iand (iand ,same ,same) (iand ,same ,(pth (left 6) 'anl 'anr))) (iand ,(pth (left 6) 'anr 'anr) ,same))) ,(all1 6)))
					(row `(Lmpd (iand (iand
								(iand (iand ,(ready 6 (nat-later 6) (all1 6)) (iand ,low-item (Lmpd ,(pth (body 6) 'anl 'anr 'anr 'anr) (Lsyl (blr_saysAt ,S ,S sFi sE sX sIs) ,(run 6 'says))))) ,states)
								(iand (iand (Lsyl bli_octetsFit (iand (iand (iand ,(from 6 3 'anl 'anr) ,(from 6 5 'anl 'anl 'anl 'anl)) ,(pth (left 6) 'anl 'anl)) ,(from 6 5 'anl 'anl 'anl 'anr)))
										(iand ,(pth (left 6) 'anl 'anl) (Lsyl (!! blr_payRoom v4) (iand ,(pth (left 6) 'anl 'anl) ,(rooms 6)))))
									(iand ,same ,(pth (left 6) 'anr 'anl))))
							,(all-in '(m1 v2 k1 s2 d2) `(exp ,(cut after ended))))
						(Lsyl (!! bli_lastOut m1 v2 k1 s2 d2) (Lsyl (bli_anylastAt ,S ,S ,S sG sH sW sZ sF ,S ,S blm_addSet) (Lmpd ,(run 6 'rowed) ,(from 6 5 'anr)))))))
				(first-off
					`(Lmpd (Lsyl (!! bli_lastsOut o1 j1 p1) (Lmpd ,(from 4 4 'anl 'anl 'anr) (Lsyl (!! eal a) ,(g 4 'hRow)))) ,(elim '(o1 j1 p1) `(exp
						(Lmpd (Lsyl (!! bli_roomsOff q1 r1 (xSetP sFi (xSetP sE sX)) sIs) (iand (iand ,(snd (body 5)) (iand ,(from 5 3 'anr 'anl) ,(from 5 3 'anr 'anr)))
								(iand (iand ,(from 5 5 'anl 'anl 'anl 'anl) ,(from 5 5 'anl 'anl 'anr)) ,(from 5 5 'anl 'anr 'anl))))
							,(elim '(q1 r1) `(exp (Lmpd ,row (Lsyl (!! blp_lessOk j3 ,S ,run-set) (iand (Lsyl bli_natSum (iand (iand ,(nat-all 6) ,(nat-n 6)) ,(count 6)))
								(Lsyl bli_lastFit (iand (iand (iand (iand (iand ,(fst (paid 6)) ,(nat-kj 6)) (iand ,(nat-w 6) ,(nat-c 6))) (iand ,(nat-n 6) ,(nat-a 6))) (iand ,(nat-all 6) ,(nat-own 6)))
									(iand (iand ,(count 6) ,(sum-is 6))
										(iand (Lsyl (bli_costsOnce ,S sIs) (iand ,(g 6 'hOnce) (iand ,(from 6 4 'anl 'anl 'anl) ,(read-none (run 6 'sum-after))))) ,(snd (paid 6)))))))))))))))))))

		# --No block
		(define from-is (λ (g i s d r y un) (sp "blr_from J Vf m A B C O S" g i "H" s d "W Z F" r "Ls Ad Nb Zs Dp Ev Lo Co Cc Cb mz Is Is" y un)))
		(theorem F bli_fromC ((J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Is U T class) (m a s d g y set)) (str "U = T -> (" (from-is "a" "I" "s" "d" "g" "y" "U") " <-> " (from-is "a" "I" "s" "d" "g" "y" "T") ")") (proof (by congr)))
		(theorem F bli_fromEv ((J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Is U class) (m a s d g y set) (bound v k q set)) (str (from-is "a" "I" "s" "d" "g" "y" "U") " -> pr m y e. Ev")
			(named `(Lmpd (Lsyl (!! blr_fromOut v k q) Lid) ,(elim '(v k q) `(exp ,(on 'anr 'anr 'anl 'anr 'anr 'anl))))))
		(theorem F bli_blocksSelf ((M A Nb class) (bound l e f set)) "T. -> blr_blocks M M A Nb" (named '(!! iald l (!! iald e (exp (Lsyl (!! blr_blockSet f) anrr))))))
		(theorem F bli_keptSelf ((A B C S Z Nb Ev Eh Lo class) (m y set) (bound m1 n1 y1 l1 e1 f1 set)) #"blr_quiet A B C S Nb Ev Eh Lo /\ pr m y e. Ev -> blr_kept A B S Z Eh y m m"
			`(iand (La1i (ax_mp tru blm_same0)) (Lsyl anr (Lmpd anr (Lsyl anl (Lmpd (iand (La1i (ax_mp tru blm_same0)) (La1i (ax_mp tru (!! bli_blocksSelf l1 e1 f1)))) (Lsyl (!! blr_quietAt m1 n1 y1 xSetS xSetS xSetS) anl)))))))
		(define tills-args '(J Vf M A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un Rr Nc P L R N))
		(define tills-is "bli_tills J Vf M A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un Rr Nc P L R N b")
		(define till-text "A. c blr_till J Vf M A B C O S c Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb bln_next mz Y Js Un Rr Nc P L R N b")
		(define F (add-def F 'bli_tills `((,@tills-args class) (b set) (dummy c set)) till-text))
		(define F (add-theorem F 'bli_tillsSet `((,@tills-args class) (b set) (bound c set)) (str till-text " -> " tills-is) (named 'Lid)))
		(define F (at-terms F "bli_tillsAt" tills-args b-set tills-is '(c m s d g e y) '()
			(λ (c m s d g e y) (str "(" (sp "blr_from J Vf" m "A B C O S" c "Ij H" s d "W Z F" g "Ls Ad Nb Zs Dp Ev Lo Co Cc Cb mz Js Js" y "Un") #" /\ (" (sp "blr_kept A B S Z Eh Y M" m) #" /\ (pNat " e #" /\ pAdd " g " " e " = Rr))) -> "
				(goal-at "bln_next" m (str "(pAdd (pAdd Nc (pMul Ku " e ")) N)"))))))
		(theorem F bli_noneSteps ((N C K Z class)) #"((pNat N /\ pNat K) /\ pNat Z) /\ C = N -> pAdd (pAdd C (pMul K mz)) Z = pAdd N Z" (proof (by lia :cert ((0 1)))))
		(define gap-params '(J Vf A B C O S I H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Un Is Na Nc P L R))
		(define gap-is "blr_gaps J Vf A B C O S I I H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Un Is Is mz Na Nc P L R b")
		(define gap-from (from-is "a" "I" "s" "d" "g" "y" "Un"))
		(define gap-till "A. c blr_till J Vf m A B C O S c I H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb bln_next mz y Is (blm_and Un mz) g Nc P L R z b")
		(define gap-vars '(m g a s d y z))
		(define F (add-theorem F 'bli_gapSet `((,@gap-params class) (b set) (bound ,@gap-vars c set))
			(str (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) (str #"((blm_ready P L m A z /\ (" gap-from #" /\ " gap-till ")) -> " (goal-at "bln_next" "m" "(pAdd Na z)") ")") gap-vars) " -> " gap-is) (named 'Lid)))
		(define F (add-theorem F 'bli_gapNone `((Gi wff) (,@gap-params class) (b set) (bound ,@gap-vars c x7 u7 v3 k3 q3 m1 n1 y1 l1 e1 f1 set)
				(hKu "Gi -> pNat Ku") (hNa "Gi -> pNat Na") (hSame "Gi -> Nc = Na") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eh Lo")) (str "Gi -> " gap-is)
			(let ((at-from (on 'anr 'anr 'anl)))
				`(Lsyl (!! bli_gapSet ,@gap-vars c) ,(all-in gap-vars `(exp
					(mpbid ,(congr 'congr_blp_ok same same same same same same same
							`(Lsyl bli_noneSteps (iand (iand (iand (Lsyl hNa anl) (Lsyl hKu anl)) ,(on 'anr 'anl 'anl 'anr)) (Lsyl hSame anl))))
						(Lmpd (iand (mpbid (Lsyl bli_fromC (opsSym (La1i (!! bli_andNone x7 u7)))) ,at-from)
								(iand (Lsyl (!! bli_keptSelf m1 n1 y1 l1 e1 f1) (iand (Lsyl hQuiet anl) (Lsyl (!! bli_fromEv v3 k3 q3) ,at-from))) (iand ,zero (Lsyl pAdd0 (Lsyl (!! blr_fromNat v3 k3 q3) ,at-from)))))
							(Lsyl (bli_tillsAt ,S ,S ,S ,S ,S ,(num 0) ,S) (Lsyl (!! bli_tillsSet c) ,(on 'anr 'anr 'anr)))))))))))

		(define gaps-first #"(((pNat I /\ pNat Ij) /\ ~ paLT Ij I) /\ bli_sums Ct Cw Ra Js)")
		(define gaps-params '(J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I X Js Ij))
		(define F (add-theorem F 'bli_gapsSet `((,@gaps-params class) (b set) (bound h w f u a c set))
			(str gaps-first #" /\ A. h A. w A. f A. u A. a A. c ((((blr_rowed J A L /\ blr_says A Nb Lo) /\ blr_between B C Z) /\ (paLT Ij blc_most /\ (blt_costs Ct Cw u Ra a /\ blt_costs Ct Cw (blm_and u X) Js c))) -> "
				"blr_gaps J Vf A B C O S I Ij h w Z f Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb u Ra Js X a c P L R b) -> bli_gaps J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I X Js Ij b") (named 'Lid)))
		(theorem F bli_notLess ((I class)) "pNat I -> ~ paLT I I" (proof (by lia)))
		(define F (add-closed F 'bli_noGaps '((Gi wff) (J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I class) (b set)
				(dummies h w f a c m u g a2 s d y z2 c2 x7 u7 v3 k3 q3 m1 n1 y1 l1 e1 f1 set) (sRa "xSet Ra") (hTotal "Gi -> bli_total Cw")
				(hKu "Gi -> pNat Ku") (hI "Gi -> pNat I") (hOnce #"Gi -> bli_once Ct /\ bli_once Cw") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eh Lo"))
			"Gi -> bli_gaps J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I mz Ra I b"
			`(Lsyl (!! bli_gapsSet h w f u a c) (iand
				(iand (iand (iand hI hI) (Lsyl bli_notLess hI)) (Lsyl bli_sumsSame hTotal))
				,(all-in '(h w f u a c) `(exp (!! bli_gapNone m g a2 s d y z2 c2 x7 u7 v3 k3 q3 m1 n1 y1 l1 e1 f1 (Lsyl hKu anl)
					(Lsyl bli_costsNat ,(on 'anr 'anr 'anr 'anl)) (Lsyl (bli_costsOnce xSetS sRa) (iand (Lsyl hOnce anl) (iand ,(on 'anr 'anr 'anr 'anl) ,(read-none (on 'anr 'anr 'anr 'anr))))) (Lsyl hQuiet anl))))))))
))
