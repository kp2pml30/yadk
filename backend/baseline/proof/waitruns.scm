# 1 comparison more in front of what the induction has: its row only notes that it waits, and `flush` or a branch comes later
(define-library (backend baseline proof waitruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(except (backend baseline proof lowruns) F)
		(prefix (only (backend baseline proof lowruns) F) backend/baseline/proof/lowruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/waitruns"))
		(import-unit F backend/baseline/proof/lowruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (cut p body) `(Lmpd ,p (exp ,body)))
		(define b-set '((b set)))

		# --The words of the statements
		(define (row-text m v k g h w z f q r n) (sp "blr_holds J" v "Vf" m "A B C O S" g "I" q h "Sr D" w z f r "Ls Ad Nb" k "Fi E X Cx Of Pc bln_go P L R" n "b"))
		(define row-vars '(m v k g h w z f q r n))
		(define row-args '(J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X Cx Of Pc))
		(def F bli_anyhold ((J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X Cx Of Pc class) (b set) (dummy m v k g h w z f q r n set)) wff
			(str (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) "" row-vars) (row-text "m" "v" "k" "g" "h" "w" "z" "f" "q" "r" "n")))
		(define F (at-terms F "bli_anyholdAt" row-args b-set "bli_anyhold J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X Cx Of Pc b" row-vars '() row-text))
		(define item "(blt_with Fi E X)")
		(define (waits-of own cost) (sp "bli_waits J Vf A B C O S Ls Ad Nb Kw Ku" own "Co Cc P L R Sr D I Fi E X Cx Of In" cost "b"))
		(define waits-has
			(str "E. o E. p ((((pNat o /\\ pAdd I o = In) /\\ bli_most Co " item #" o) /\ (bli_most Cc " item #" u2 /\ (pNat p /\ ~ paLT Tc (pAdd (pAdd Kp (pAdd p Kw)) (pMul Ku u2))))) /\ "
				"(blr_rowed J A L -> bli_anyhold J Vf A B C O S Ls Ad Nb P L R Sr D I Fi E X Cx Of p b))"))
		(def F bli_waits ((J Vf A B C O S Ls Ad Nb Kw Ku Kp Co Cc P L R Sr D I Fi E X Cx Of In Tc class) (b set) (dummy o p set)) wff waits-has)
		(theorem F bli_waitsOut ((J Vf A B C O S Ls Ad Nb Kw Ku Kp Co Cc P L R Sr D I Fi E X Cx Of In Tc class) (b set) (bound o p set)) (str (waits-of "Kp" "Tc") " -> " waits-has) 'Lid)
		(define held-low #"(blm_same (blt_writes A B C S) M m /\ blr_blocks M m A Nb)")
		(theorem F bli_holdsOut ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X Cx Of Kt Bl P L R N class) (b set) (bound m set))
			(let ((all (λ (m hw) (sp "blr_all J V Vf" m "A B C O S G I Q H Sr D W Z F Rg" hw "Ls Ad Nb K"))))
				(str "blr_holds J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X Cx Of Kt Bl P L R N b -> (((blm_ready P L M A N /\\ blr_item M A S Fi E X) /\\ " (all "M" "mz") #") /\ "
					"A. m ((" (all "m" "(pr Cx Of)") #" /\ " held-low ") -> " (goal-at "bln_next" "m" "N") ") -> " (goal-at "Bl" "M" "(pAdd Kt N)") ")"))
			(named 'Lid))

		# --What waits, as if it were done
		(define (due x f r)
			(str #"(((pr Cx Of = pr " x " " f #" /\ blr_compares " x " " f #") /\ " r #" = Sr) /\ ((Sn = bl_after " r " " x " " f #" /\ Dn = yb_set D (natv " x #") u1) /\ blt_text V Ls (bl_op " r " " f #") I In)) /\ "
				#"((pAdd I Q = pAdd In Qn /\ (Rg = pAdd u2 Rn /\ pAdd Kw N = pAdd Kw N)) /\ ((pNat Qn /\ pNat Rn) /\ pNat N))"))
		(theorem F bli_dueC ((V Ls Kw Sr D I Q Rg Sn Dn In Qn Rn N Cx Of class) (x f r set)) (str #"x = Cx /\ (f = Of /\ r = Sr) -> ((" (due "x" "f" "r") ") <-> (" (due "Cx" "Of" "Sr") "))") (proof (by congr)))
		(theorem F bli_dueWaits ((V Ls Kw Sr D I Q Rg Sn Dn In Qn Rn N Cx Of class) (bound x f r set) (hX "xSet Cx") (hF "xSet Of") (hS "xSet Sr"))
			(str #"(blr_compares Cx Of /\ ((Sn = bl_after Sr Cx Of /\ Dn = yb_set D (natv Cx) u1) /\ blt_text V Ls (bl_op Sr Of) I In)) /\ ((pAdd I Q = pAdd In Qn /\ Rg = pAdd u2 Rn) /\ ((pNat Qn /\ pNat Rn) /\ pNat N)) -> "
				"blr_due V Ls Kw (pr Cx Of) Sr D I Q Rg (pAdd Kw N) Sn Dn In Qn Rn N")
			(named (wits '((x hX) (f hF) (r hS)) `(orrd ,(ex '(x f r) `(mpbird (Lsyl bli_dueC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (iand (iand (iand (iand ,same ,(on 'anl 'anl)) ,same) ,(on 'anl 'anr)) (iand (iand ,(on 'anr 'anl 'anl) (iand ,(on 'anr 'anl 'anr) ,same)) ,(on 'anr 'anr))) ,(up 3))))))))
		(theorem F bli_octetsDue ((I O Q T In class)) #"(((pNat I /\ pNat O) /\ pNat Q) /\ pAdd I O = In) /\ pAdd O Q = T -> pAdd I T = pAdd In Q" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F bli_waitsFit ((P W J N Kp Kw A Na M class))
			#"((((pNat P /\ pNat Kp) /\ (pNat J /\ pNat W)) /\ (pNat N /\ pNat A)) /\ (pNat Kw /\ pNat Na)) /\ ((M = pAdd Na N /\ pAdd Na Kp = pAdd A W) /\ ~ paLT A (pAdd (pAdd Kp (pAdd P Kw)) J)) -> ~ paLT M (pAdd P (pAdd Kw (pAdd W (pAdd J N))))"
			(proof (by lia :cert ((2 1) (1 -1) (0 -1)))))

		# --The comparison and `next` behind it, where it waits
		(define wait-args '(J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Tn Xb Js Ij Sn Dn In Na Nc P L R N Cx Of))
		(define wait-hyps
			`((sA "xSet A") (sG "xSet G") (sH "xSet H") (sW "xSet W") (sZ "xSet Z") (sF "xSet F") (sFi "xSet Fi") (sE "xSet E") (sX "xSet X") (sIs "xSet Is") (sSn "xSet Sn") (sDn "xSet Dn") (sIn "xSet In")
				(sY "xSet Y") (sTn "xSet Tn") (sXb "xSet Xb") (sJs "xSet Js") (sNa "xSet Na") (sNc "xSet Nc") (sN "xSet N") (sSr "xSet Sr") (sD "xSet D") (sI "xSet I") (sCx "xSet Cx") (sOf "xSet Of")
				(hKu "Gi -> pNat Ku") (hKp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw") (hF "Gi -> bli_usual Fi")
				(hT "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eh Lo Co Cc Cb P L R b") (hLink "Gi -> blr_links Eh") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eh Lo") (hLows "Gi -> blr_lowsGo Lo")
				(hName "Gi -> blr_compares Cx Of") (hDue #"Gi -> (Sn = bl_after Sr Cx Of /\ Dn = yb_set D (natv Cx) u1) /\ blt_text Vf Ls (bl_op Sr Of) I In") (hFuse "Gi -> blr_unfused (pr Cx Of) Tn")
				(hRow ,(str "Gi -> A. a (pr " item " a e. Ct -> " (waits-of "(blt_entering Kp Kq Fi E)" "a") ")"))
				(hB "Gi -> bli_goes J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Sn Dn Y Is In (pr Tn Xb) Js Ij b")))
		(define F (add-closed F 'bli_waitRuns `((Gi wff) (,@wait-args class) (b set) (bound a set) (dummies ,@runs-vars w1 o1 p1 q1 r1 m1 x2 f2 r2 x5 y5 l5 m5 n5 y6 j3 set) ,@wait-hyps)
			"Gi -> blr_runs J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Na Nc P L R N b"
			(let* ((two `(La1i ,(bkM-nat 2))) (nat-kj (λ (d) `(sylc pMulNat ,(g d 'hKu) ,two))) (nat-later (λ (d) `(sylc pAddNat ,(nat-kj d) ,(nat-n d)))) (nat-behind (λ (d) `(sylc pAddNat ,(nat-w d) ,(nat-later d))))
					(nat-rest (λ (d) `(sylc pAddNat ,(snd (g d 'hKp)) ,(nat-behind d)))) (nat-o (λ (d) (from d 5 'anl 'anl 'anl 'anl)))
					# 7 is the state behind the row, 8 the body
					(after `(Lsyl (!! bli_bodyLow x5 y5 l5 m5 n5 y6 ,S ,S sFi sE sX sIs sY ,S)
						(iand (iand (iand ,(from 7 3 'anl 'anl) ,(run 7 'between)) (iand (iand ,(g 7 'hQuiet) (iand ,(g 7 'hLows) ,(g 7 'hF))) ,(from 7 7 'anr))) (iand ,(body 7) ,(rooms 7)))))
					(ends `(Lsyl bli_endsLess (iand (iand (iand (iand ,(g 8 'hKu) ,two) (iand (Lsyl bli_costsNat ,(run 8 'sum-after)) ,(nat-n 8))) ,(pth (left 8) 'anr 'anr))
						(Lsyl (bli_endsMove ,S ,S sY sY) (iand (iand ,(from 8 8 'anr) ,(g 8 'hLink)) ,(run 8 'ends))))))
					(due `(Lsyl (!! bli_dueWaits x2 f2 r2 sCx sOf sSr) (iand (iand ,(g 8 'hName) ,(g 8 'hDue)) (iand (iand
						(Lsyl bli_octetsDue (iand (iand (iand (iand ,(from 8 3 'anl 'anr) ,(nat-o 8)) ,(pth (left 8) 'anl 'anl)) ,(from 8 5 'anl 'anl 'anl 'anr)) ,(pth (left 8) 'anl 'anr)))
						(opsSym ,(pth (left 8) 'anr 'anr))) (iand (iand ,(pth (left 8) 'anl 'anl) ,(pth (left 8) 'anr 'anl)) ,(nat-behind 8))))))
					(next `(bli_next ,S sG sH sW sZ sF (xSetP sCx sOf) sSn sDn sY sIn sTn sXb ,S ,S ,S ,S sNc blm_addSet blm_addSet ,(g 8 'hKp) ,(g 8 'hT) ,(g 8 'hLink) ,(g 8 'hB)
						(iand ,(ready 8 (nat-rest 8) (from 8 7 'anl)) ,(nat-later 8)) (iand ,(run 8 'rowed) ,(run 8 'says)) ,(run 8 'between) ,(run 8 'most)
						(iand ,(from 8 4 'anl 'anl 'anl) ,(run 8 'sum-after)) ,(g 8 'hFuse)
						(Lsyl (bli_insideSetAt ,S ,S sSr sD sI ,S ,S) (iand (iand ,(from 8 7 'anl) ,due) ,(from 8 8 'anl))) ,ends))
					(row `(Lmpd (iand (iand (iand ,(ready 6 (nat-rest 6) (all1 6)) ,low-item) ,(all1 6)) (!! iald m1 (exp ,(cut after next))))
						(Lsyl (!! bli_holdsOut m1) (Lsyl (bli_anyholdAt ,S ,S ,S sG sH sW sZ sF ,S ,S blm_addSet) (Lmpd ,(run 6 'rowed) ,(from 6 5 'anr)))))))
				(first-off
					`(Lmpd (Lsyl (!! bli_waitsOut o1 p1) (Lmpd ,(from 4 4 'anl 'anl 'anr) (Lsyl (!! eal a) ,(g 4 'hRow)))) ,(elim '(o1 p1) `(exp
						(Lmpd (Lsyl (!! bli_roomsOff q1 r1 (xSetP sFi (xSetP sE sX)) sIs) (iand (iand ,(snd (body 5)) (iand ,(from 5 3 'anr 'anl) ,(from 5 3 'anr 'anr)))
								(iand (iand ,(nat-o 5) ,(from 5 5 'anl 'anl 'anr)) (iand ,two ,(from 5 5 'anl 'anr 'anl)))))
							,(elim '(q1 r1) `(exp (Lmpd ,row (Lsyl (!! blp_lessOk j3 ,S ,run-set) (iand (Lsyl bli_natSum (iand (iand ,(nat-all 6) ,(nat-n 6)) ,(count 6)))
								(Lsyl bli_waitsFit (iand (iand (iand (iand (iand ,(from 6 5 'anl 'anr 'anr 'anl) ,(nat-own 6)) (iand ,(nat-kj 6) ,(nat-w 6))) (iand ,(nat-n 6) ,(nat-a 6))) (iand ,(snd (g 6 'hKp)) ,(nat-all 6)))
									(iand (iand ,(count 6) ,(sum-is 6)) ,(from 6 5 'anl 'anr 'anr 'anr)))))))))))))))))
))
