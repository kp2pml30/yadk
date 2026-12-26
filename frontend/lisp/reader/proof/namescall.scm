# What the loop `bind-names` does from its start on: all parameters have their places, and `row-body-of` goes on
(define-library (frontend lisp reader proof namescall)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend sx text terms) ex)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof headcall) fits)
		(only (frontend lisp reader proof bindstays) frame)
		(prefix (only (frontend lisp reader proof bindall) F) frontend/lisp/reader/proof/bindall:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/namescall"))
		(import-unit F frontend/lisp/reader/proof/bindall:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# from the memory M0 with the list's end U0, for a scope whose list begins at B and was K0
		(define (done-of m0 b u0 k0)
			(str "A. m A. u ((blm_same (blm_and " frame " (lrl_bindWrites A Q " u0 ")) " m0 #" m /\ lrl_binding m A Q Y H " b " u " k0 " E S w) -> blp_ok P L R bln_row_body_of_98 m (sxd_from1 (cgr_w F (cgr_w A mz))) b N)"))
		(define (names-text m0 b u0 k0 e v o d)
			(define nodes (str m0 " (lrc_nodes A Q)"))
			(str "((((lrc_ready P L " m0 #" A Q N /\ lrl_symbols " m0 #" A Q Y) /\ ((lrl_binding " m0 " A Q Y H " b " " u0 " " k0 #" E S mz /\ yb_bits u40 F) /\ ((lrn_list " nodes " (lrn_leafs Y T) " v " " o " mz " e " " d #" /\ " (fits e) #") /\ "
				"(lrl_onlyNames " nodes " (lrc_symbols A Q) " o #" /\ lrl_binds " d #" mz q c r t w)))) /\ (" (done-of m0 b u0 k0) #" /\ lrl_refuses P L R A Q N b)) -> "
				"blp_ok P L R bln_bind_names " m0 " (sxd_from1 (cgr_w " o " (cgr_w mz (cgr_w F (cgr_w A mz))))) b (pAdd (lrc_turn " e ") N))"))
		(theorem F lrlSelfLess ((A class)) "pNat A -> ~ paLT A A" (proof (by lia)))
		(theorem F lrlZeroLess () "T. -> ~ paLT mz mz" (proof (by lia)))
		(theorem F lrlTurnsEnough ((E class)) "pNat E -> paLT E (pAdd mz (ms E))" (proof (by lia)))
		(define ready (on 'anl 'anl)) (define binding (on 'anl 'anr 'anl 'anl)) (define listed (on 'anl 'anr 'anr 'anl 'anl)) (define fit (on 'anl 'anr 'anr 'anl 'anr))
		(define F
			(lifted F 'lrlListTo '(M B Q) '((k p e d set)) '((s S)) (λ (s) (str "lrn_list M B Q k p " s " e d -> pNat e")) '(Lsyl anr (Lsyl anl lrn_listEnds))))
		(define list-end `(Lsyl (lrlListTo ,(tset 0)) ,listed))
		(define end-of `(Lsyl (Lsyl anl anr) (Lsyl lrlBindingFrom ,binding)))
		(theorem F lrlNamesFrom ((P L R A Q N Y T H E S F class) (b n f z l e k p d q c r t w set) (bound m u set) (hA "xSet A")) (names-text "n" "f" "z" "l" "e" "k" "p" "d")
			(named `(Lmpd
				(iand (Lsyl lrlTurnsEnough ,list-end) (iand
					(iand (iand (iand (iand ,ready (iand ,(on 'anl 'anr 'anl 'anr) ,fit)) (iand ,binding ,(on 'anr 'anr)))
							(iand ,ready (iand (iand (La1i (ax_mp tru blm_same0)) (Lsyl lrlSelfLess ,end-of)) ,binding)))
						,(on 'anr 'anl))
					(iand (iand ,listed (iand (La1i ,(bkM-nat 0)) (La1i (ax_mp tru lrlZeroLess))))
						(iand ,(on 'anl 'anr 'anr 'anr 'anl) (iand (Lsyl (lrlSeatsPut xSetS xSetS xSetS xSetS) ,(on 'anl 'anr 'anr 'anr 'anr)) (La1i lrl_joinNone))))))
				(Lsyl (lrlSeatAllAt ,(tset 0) xSetS ,(tset 0) ,(tset 0)) (Lsyl (lrl_seatAll hA) (Lsyl pSuccNat ,list-end))))))
		(define F
			(lifted F 'lrlNamesClasses '(P L R A Q N Y T H E S F) '((b q c r t w set) (bound m u set) (hA "xSet A"))
				`((n M) (f B ,(pth binding 'anl 'anr 'anl 'anl)) (z U) (l K) (e Z) (k V) (p O) (d D)) names-text '(!! lrlNamesFrom m u hA)))
		(theorem F pub lrl_bindNames ((P L R A Q M N Y T H B U K E S F V O Z D class) (b set) (bound m u set) (q c r t w set)
				(hM "xSet M") (hA "xSet A") (hU "xSet U") (hK "xSet K") (hZ "xSet Z") (hV "xSet V") (hO "xSet O") (hD "xSet D"))
			(names-text "M" "B" "U" "K" "Z" "V" "O" "D") (named '(!! lrlNamesClasses m u hA hM hU hK hZ hV hO hD)))
))
