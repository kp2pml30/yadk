# The texts of what the loop has of a row of rank 2, as `row-closure` has them: what its item shows, and that the run goes on with the items that it becomes
(define-library (backend baseline proof looptexts)
	(import (owl toplevel))
	(export shown show-classes show-sets loops loop-classes loops-from)
	(begin
		(define str string-append)
		# these stand behind the classes of the row; those of SHOW-SETS are sets
		(define show-classes '(Vs Lq Zq Sa Da Ia Tx Ja Nd))
		(define show-sets '(Sa Da Ia Tx Ja Nd))
		(define loop-classes '(Co Cc Cb Bw Qx Rx))

		(define (shown known items) (str "blt_shows Vs Lq Zq Rr En (blt_is mz Sa Da " known " " items " Ia Tx Ja Nd)"))

		(define (all m room) (str "blr_all J V Vf " m " A B C O S G I Q H Sr D W Z F " room " Hw Ls Ad Nb K"))
		(define (goes at m steps) (str "blp_ok P L R " at " " m " (sxd_from1 (cgr_w A mz)) b " steps))
		# In the state of the loop at the item WORDS, `FIELDS E X`, before `Is`, the block ROW runs with STEPS more than all behind it, if that runs with ITEMS and with Y-THEN known;
		# GROWS is `Eh`. The bound set is `m`
		(define (loops given words items y-then grows row steps)
			(str "(" given #" /\ ((((blm_ready P L M A N /\ ((blr_high M A S " words #" /\ blr_allowed M A S (blr_lispPlaces A) " words #") /\ blr_roomy M A)) /\ " (all "M" "Rg") #") /\ "
				"blr_body M A C S Z Zs (blr_lispPlaces A) (blr_lispRanked A) Lo Co Cc Cb Bw Is (pr (blt_with " words #") Is) Y Un Qx Rx) /\ (Rg = pAdd mz Rn /\ pNat Rn))) /\ "
				"A. m (((" (all "m" "Rn") #" /\ blr_remains A B S Z (" grows #" A) Y M m) /\ (blr_coming m A S Zs (blr_lispPlaces A) " items #" /\ (pr m " y-then #" e. (blr_lispRanked A) /\ pr m (pr Un " items ") e. Lo))) -> "
				(goes "bln_next" "m" "N") ") -> " (goes (str "bln_" row) "M" (str "(pAdd " steps " N)"))))
		# its proof, from that of the lift, which has GIVEN and the state at hand
		(define (loops-from lift) `(Lsyl (!! blr_liftLoops m) (iand (iand ,lift (Lsyl anr anl)) anr)))
	))
