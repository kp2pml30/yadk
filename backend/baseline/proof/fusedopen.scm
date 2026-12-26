# The start of a branch that fuses the comparison `Cx`, from the jump to `first-arm` to the 1st item of the arm, with `blr_forked` for the 2nd arm
(define-library (backend baseline proof fusedopen)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof firstall) add-whole)
		(only (backend baseline proof firstfused) fused-steps fused-goal fused-name)
		(only (backend baseline proof branchopen) first-given open)
		(prefix (only (backend baseline proof firstfused) F) backend/baseline/proof/firstfused:)
		(prefix (only (backend baseline proof branchopen) F) backend/baseline/proof/branchopen:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/fusedopen"))
		(import-unit F backend/baseline/proof/firstfused:F)
		(import-unit F backend/baseline/proof/branchopen:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define fused "(pAdd u1 (natv Cx))")
		(define set1 "(bl_set Sr Cx (sx_pConst (sx_B1 sx_Z)))")
		(define width1 "(yb_set D (natv Cx) u1)")

		# --`first-arm` from the state where the row jumps there, for any mark
		(define next-classes '(M J Vf V A B C O S G H Sr D Z Rn Ls Ad Nb K Mi In Qn Cx P L R N))
		(define next-text (str "blr_fusedNext" (foldr (λ (c r) (str " " (symbol->string c) r)) " b" next-classes)))
		(def F local blr_fusedNext ((M J Vf V A B C O S G H Sr D Z Rn Ls Ad Nb K Mi In Qn Cx P L R N class) (b set) (dummy x m set)) wff (str "A. x A. m " (fused-goal "x" "m")))
		(define F (add-theorem F 'blr_fusedNextAt `((,@next-classes class) (b set) (bound x m set)) (str next-text " -> A. m " (fused-goal "x" "m")) (named '(Lsyl (!! eal x) Lid))))
		(define F
			(add-whole F 'blr_fusedWhole 'blr_firstFused '(Cx) fused fused-steps (str "(" next-text #" /\ (" fused-name "))") (λ (p) `(Lsyl (!! blr_fusedNextAt x m) ,(fst p))) (list snd)))

		# --What is given: the row started in E and has written the comparison, and nothing waits in M
		(define next-end "(pAdd Z blc_size_branch)")
		(define br (str "(blr_forked J Vf E A B C O S G H Sr D W Z F Rn Ls Ad Nb Jc In Im " fused ")"))
		(define given
			(str #"(((blm_ready P L M A N /\ (blr_all J V Vf M A B C O S G I Qq H Sr D W Z F (ms Rn) mz Ls Ad Nb K /\ mem_raw_loadRel M (pAdd A blf_held) u8 mz)) /\ (" fused-name #")) /\ "
				#"((((blr_between B C Z /\ blr_between B C " next-end #") /\ pNat Rn) /\ ((blm_same (blt_writes A B C S) E M /\ blr_blocks E M A Nb) /\ blr_again E M A)) /\ "
				#"((blt_text Vf Ls (blt_jcc Jc U) I In /\ (sx_isNat U /\ pAdd In (natv U) = Im)) /\ (paLT Im " (number-text (expt 2 32)) #" /\ natv Jc = T)))) /\ "
				#"((pAdd I Qq = pAdd In Qn /\ pNat Qn) /\ blr_afterOpen J Vf E A B C O S G In Qn H " set1 " " width1 " Z Rn Ls Ad Nb " br " P L R N b)"))
		(define all-m (on 'anl 'anl 'anl 'anr 'anl))
		(define start (on 'anl 'anr 'anl))
		(define jump (on 'anl 'anr 'anr))
		(define fused-given
			(first-given
				(λ (key) (case key
					((ready) (on 'anl 'anl 'anl 'anl)) ((all) all-m) ((held) (on 'anl 'anl 'anl 'anr 'anr)) ((name) (on 'anl 'anl 'anr))
					((spots) (pth start 'anl 'anl)) ((nat-r) (pth start 'anl 'anr)) ((sums) (on 'anr 'anl)) ((later) (on 'anr 'anr))
					((opening) `(Lsyl blm_sameLess (iand (Lsyl blr_textOpening ,(core-of (pth all-m 'anl 'anl 'anl) 'order)) ,(pth start 'anr 'anl 'anl))))
					((blocks) (pth start 'anr 'anl 'anr)) ((again) (pth start 'anr 'anr))
					((jump) (pth jump 'anl 'anl)) ((offset) (pth jump 'anl 'anr)) ((near) (pth jump 'anr 'anl))
					(else (error "fusedopen: not known" key))))
				'((here . hM) (elf . hV) (waits . hK) (start . hI) (left . hQ))
				(λ (nat-i four) (open 'anr 'anr))))
		(define pool '(p1 p2 p3 p4 p5 p6 p7 p8 p9 p10))
		(define F
			(add-theorem F 'blr_fusedOpens
				`((J V Vf E M A B C O S G I Qq H Sr D W Z F Rn Ls Ad Nb K Jc T In Qn Im U Cx P L R N class) (b set) (bound x m ,@pool set)
					(hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hV "xSet V") (hI "xSet I") (hQ "xSet Qq") (hK "xSet K"))
				(str given " -> blp_ok P L R bln_first_arm M (sxd_from1 (cgr_w A (cgr_w T (cgr_w " fused " mz)))) b (pAdd " (number-text fused-steps) " N)")
				(named `(mpbid (Lsyl blr_jumpWord ,(pth jump 'anr 'anr)) (Lsyl (!! blr_fusedWhole ,@pool hA hB hC hO hG hM hM) ,fused-given)))))
))
