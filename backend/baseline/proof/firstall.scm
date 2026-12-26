# `first-arm` for a jump that fuses no comparison, from the state where the row jumps there: what its walks look at is there
(define-library (backend baseline proof firstall)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof openarm) open-goal)
		(only (backend baseline proof firstarm) first-steps)
		(prefix (only (backend baseline proof firstarm) F) backend/baseline/proof/firstarm:))
	(export F add-whole)
	(begin
		(define F (unit "backend/baseline/proof/firstall"))
		(import-unit F backend/baseline/proof/firstarm:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define (word m name x) (str "mem_raw_loadRel " m " (pAdd A blf_" name ") u8 " x))

		# --Words of the struct
		(define there '("change" "scope" "wide"))
		(define (name-of head field) (string->symbol (str head field)))
		(define F (fold (λ (F f)
				(let ((at (str "(pAdd A " (number-text (field f)) ")")) (order 'anl))
					(add-theorem
						(add-theorem F (name-of "blr_in_" f) '((A S class)) (str #"(pNat A /\ pNat S) /\ ~ paLT (pAdd A S) (pAdd A " (number-text arena) ") -> ~ paLT " at #" A /\ ~ paLT (pAdd A S) (pAdd " at " u8)")
							'(:steps (by lia :cert (() ((0 1))))))
						(name-of "blr_has_" f) '((M A B C O S class) (bound x set)) (str #"bls_order A B C O S /\ blm_area M A S -> E. x mem_raw_loadRel M " at " u8 x")
						`(Lsyl (!! blm_areaWord x) (iand anr (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) ,(n (field f)))) (Lsyl ,(name-of "blr_in_" f)
							(iand (iand (Lsyl bls_natA ,order) ,(on 'anl 'anl 'anr 'anr 'anr)) (Lsyl bls_upEnd (iand ,order (La1i (iani ,(bkM-nat arena) ,(le arena arena)))))))))))))
			F there))

		# --Where the run goes on: the mark is any
		(define classes '(P L R J V Vf M A B C O S G I Q H Sr D W Z F Rn Hw Ls Ad Nb K Mi In Qn N))
		(define next (car (ok-goal "next" '("A"))))
		(def F local blr_firstNext ((M J Vf V A B C O S G H Sr D Z Rn Ls Ad Nb K Mi In Qn Fu P L R N class) (b set) (dummy x m set)) wff
			(str "A. x A. m (" (open-goal "x" "m" "Rn" "Fu") " -> " next ")"))
		(theorem F blr_firstNextAt ((M J Vf V A B C O S G H Sr D Z Rn Ls Ad Nb K Mi In Qn Fu P L R N class) (b set) (bound x m set))
			(str "blr_firstNext M J Vf V A B C O S G H Sr D Z Rn Ls Ad Nb K Mi In Qn Fu P L R N b -> A. m (" (open-goal "x" "m" "Rn" "Fu") " -> " next ")")
			(named '(Lsyl (!! eal x) Lid)))

		# --What is given, with the jump `Jl` over the arm
		(define fork #"((blt_text Vf Ls Xc I Mi /\ blt_text Vf Ls (blt_jcc Jl U) Mi In) /\ (sx_isNat U /\ pAdd In (natv U) = Im))")
		(define (given then)
			(str #"((((blm_ready P L E A N /\ (blr_all J V Vf M A B C O S G I Q H Sr D W Z F (ms Rn) Hw Ls Ad Nb K /\ pNat Rn)) /\ "
				#"((blr_between B C Z /\ blr_between B C (pAdd Z blc_size_branch)) /\ blm_same (blr_before A O S) M E)) /\ "
				#"((bls_core J V E A B C O S G Mi Qe H (sx_arg1 Sr) D Mi sx_Nil Ls sx_Nil /\ " (word "E" "held" "mz") #") /\ "
				#"((" fork #" /\ paLT Im " (number-text (expt 2 32)) #") /\ (pAdd I Q = pAdd In Qn /\ pNat Qn)))) /\ " then ")"))
		(theorem F blr_jumpUp ((I Mi In class)) #"((pNat I /\ pNat Mi) /\ pNat In) /\ (~ paLT Mi I /\ pAdd (pAdd Mi u2) u4 = In) -> ~ paLT In I" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_oneUp ((I Mi class)) #"(pNat I /\ pNat Mi) /\ ~ paLT Mi I -> ~ paLT (pAdd Mi u1) I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_natIn ((Mi In class)) #"pNat Mi /\ pAdd (pAdd Mi u2) u4 = In -> pNat In" `(mpbid (Lsyl bNatCong anr) (sylc pAddNat (sylc pAddNat anl ,(n 2)) ,(n 4))))
		(define g (λ path (apply on (append '(anl anl anl anl) path))))
		(define all-m (g 'anl 'anl 'anl 'anr 'anl))
		(define core-m (pth all-m 'anl 'anl 'anl))
		(define owed (pth all-m 'anr 'anl 'anl 'anl))
		(define core-e (g 'anl 'anr 'anl 'anl))
		(define to (core-of core-e 'to))
		(define nat-i (core-of core-m 'nat-i))
		(define nat-mi (core-of core-e 'nat-i))
		(define four `(Lsyl blr_forkTwo (iand (iand ,(g 'anl 'anr 'anr 'anl 'anl) ,(pth to 'anr 'anl 'anr)) ,(g 'anl 'anr 'anr 'anl 'anr))))
		(define up-mi (pth four 'anl 'anr))
		(define is-in (pth four 'anr 'anl 'anl))
		(define nat-in `(Lsyl blr_natIn (iand ,nat-mi ,is-in)))
		(define (octet k path up)
			`(Lsyl (!! blt_owedBack j c p u a) (iand (iand ,owed (iand (iand ,nat-i (sylc pAddNat ,nat-mi ,(n k))) ,up)) ,(apply pth (cons four (append '(anl anl) path))))))
		# E. x, the text of M, with the mark `x`, the head `h` and the 2 bounds
		(define mark (on 'anl 'anl 'anl 'anr))
		(define head (on 'anl 'anl 'anr))
		(define sets '(hA hB hC hO hG xSetS hM hE))
		(define (facts then)
			(list
				(g 'anl 'anl 'anl 'anl) then (core-of core-e 'pos) (g 'anl 'anr 'anl 'anr)
				all-m (g 'anl 'anl 'anl 'anr 'anr) (g 'anl 'anl 'anr 'anl) mark `(iand ,(pth head 'anr 'anl) ,(fst head)) (on 'anl 'anr) 'anr
				(g 'anl 'anl 'anr 'anr) (pth to 'anl 'anl)
				`(iand ,(octet 0 '(anl) `(mpbird (noteqd ,(congr 'congr_paLT `(opsSym (Lsyl blm_zero ,nat-mi)) same)) ,up-mi)) ,(octet 1 '(anr) `(Lsyl blr_oneUp (iand (iand ,nat-i ,nat-mi) ,up-mi))))
				`(iand (iand ,nat-mi ,up-mi) ,is-in) (g 'anl 'anr 'anr 'anr)
				`(iand ,(pth four 'anr 'anl 'anr) (Lmpd ,(pth four 'anr 'anr) (Lsyl blt_owedText (iand ,owed (iand (iand ,nat-i ,nat-in)
					(Lsyl blr_jumpUp (iand (iand (iand ,nat-i ,nat-mi) ,nat-in) (iand ,up-mi ,is-in))))))))))
		(define all-0 '(anl anl anl anr anl))
		(define core-0 (apply on (append all-0 '(anl anl anl))))
		(define more-0 (apply on (append all-0 '(anl anl anr))))
		(define (deeper k p) (if (= k 0) p `(Lsyl ,p ,(up k))))
		(define (has f name k) `(Lsyl (!! ,(name-of "blr_has_" f) ,name) ,(deeper k `(iand ,(core-of core-0 'order) ,(core-of core-0 'area)))))
		# NAME from LEMMA of firstarm.scm, for a jump with the word FU. THEN says where the run goes on, and THEN-AT proves it for the mark x, from the proof of THEN; MORE
		# are the classes and EXTRA the proofs, from that of THEN, that the lemma has besides
		(define (add-whole F name lemma more fu steps then then-at extra)
			(add-theorem F name `((,@classes E Qe Xc Jl U Im ,@more class) (b set) (bound x h y z j c p u a m set) (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hM "xSet M") (hE "xSet E"))
				(str (given then) " -> blp_ok P L R bln_first_arm E (sxd_from1 (cgr_w A (cgr_w (natv Jl) (cgr_w " fu " mz)))) b (pAdd " (number-text steps) " N)")
				(named `(Lmpd ,(has "change" 'x 0) (!! opsElim x (exp (Lmpd ,(deeper 1 (pth more-0 'anl 'anl)) (!! opsElim h (exp
					(Lmpd ,(has "scope" 'y 2) (!! opsElim y (exp (Lmpd ,(has "wide" 'z 3) (!! opsElim z (exp
						(!! ,lemma m ,@sets ,@(facts (then-at (g 'anr))) ,@(map (λ (f) (f (g 'anr))) extra)))))))))))))))))
		(define F (add-whole F 'blr_firstWhole 'blr_firstPlain '() "mz" first-steps "blr_firstNext M J Vf V A B C O S G H Sr D Z Rn Ls Ad Nb K Mi In Qn mz P L R N b" (λ (p) `(Lsyl (!! blr_firstNextAt x m) ,p)) '()))
))
