# What the loop has of a row of a higher rank: the item shows the code of those that it becomes, and the run goes on with these, for what is known in front of it
(define-library (backend baseline proof looping)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend baseline proof terms) str for-classes add-public)
		(prefix (only (backend baseline proof layout) F) backend/baseline/proof/layout:)
		(prefix (only (backend baseline proof shapes) F) backend/baseline/proof/shapes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/looping"))
		(import-unit F backend/baseline/proof/layout:F)
		(import-unit F backend/baseline/proof/shapes:F)
		(define names '(s d h f r a b c j k q x))
		(define (shows known items) (str "blt_shows V Ls Z Rr En (blt_is q s d " known " " items " a x j b)"))
		(define F (for-classes F 'blt_showsLift '(V Ls Z Rr En) names
			(str (shows "k" "c") #" /\ (pr (pr h (pr f r)) (pr k c) e. Rr /\ (q = u1 <-> blt_opens f)) -> " (shows "h" "(pr f r)"))
			`(!! bly_showsLift ,@names)))

		(define (all m room) (str "blr_all J V Vf " m " A B C O S G I Q H Sr D W Z F " room " Hw Ls Ad Nb K"))
		(define lift "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Js Yn Rn Kt Kc Bl P L R N b")
		(define (goes at m steps) (str "blp_ok P L R " at " " m " (sxd_from1 (cgr_w A mz)) b " steps))
		(define F (add-public F 'blr_liftLoops
			'((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Co Cc Cb Bw Fi E X Is Y Un Js Yn Rn Kt Kc Bl Qn Rm P L R N class) (b set) (bound m set))
			(str "(" lift #" /\ ((((blm_ready P L M A N /\ ((blr_high M A S Fi E X /\ blr_allowed M A S Dp Fi E X) /\ blr_roomy M A)) /\ " (all "M" "Rg") #") /\ "
				#"blr_body M A C S Z Zs Dp Ev Lo Co Cc Cb Bw Is (pr (blt_with Fi E X) Is) Y Un Qn Rm) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				"A. m (((" (all "m" "Rn") #" /\ blr_remains A B S Z Eh Y M m) /\ (blr_coming m A S Zs Dp Js /\ (pr m Yn e. Ev /\ pr m (pr Un Js) e. Lo))) -> " (goes "bln_next" "m" "N") ") -> "
				(goes "Bl" "M" "(pAdd Kt N)"))
			(let* ((at (λ steps (apply pth (append '(Lid anl anr) steps)))) (body (λ steps (apply at (append '(anl anr anl) steps)))))
				`(Lmpd (iand (iand ,(at 'anl 'anl) (iand (iand ,(body 'anl) ,(body 'anr 'anr)) ,(at 'anr))) anr) anll))))
	))
