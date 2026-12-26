# Joining a pending comparison to an ordinary row. The pending contract itself is proved in comparehold.
(define-library (backend baseline proof comparesinks)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) mp*)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof comparehold) compare-most run-sets)
		(prefix (only (backend baseline proof comparehold) F) backend/baseline/proof/comparehold:))
	(export F compare-most)
	(begin
		(define F (unit "backend/baseline/proof/comparesinks"))
		(import-unit F backend/baseline/proof/comparehold:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# --`blr_row` from `blr_holds`
		(define (due x f r)
			(str #"((pr Cx Of = pr " x " " f #" /\ " r #" = Sr) /\ ((bl_after Sr Cx Of = bl_after " r " " x " " f #" /\ yb_set D (natv Cx) u1 = yb_set D (natv " x #") u1) /\ blt_text V Ls (bl_op " r " " f #") I In)) /\ "
				#"(pAdd I Q = pAdd In Qn /\ (Rg = pAdd u2 Rn /\ pAdd Kw N = pAdd Kw N))"))
		(theorem F congr_bl_op ((A B C D class)) #"A = C /\ B = D -> bl_op A B = bl_op C D" (mp* 'bl_opEq 'anl 'anr))
		(theorem F congr_bl_after ((A B C D E G class)) #"A = D /\ (B = E /\ C = G) -> bl_after A B C = bl_after D E G" (mp* 'bl_afterEq 'anl 'anrl 'anrr))
		(theorem F blr_dueC ((V Ls Kw Sr D I Q Rg In Qn Rn N Cx Of class) (x f r set)) (str #"x = Cx /\ (f = Of /\ r = Sr) -> ((" (due "x" "f" "r") ") <-> (" (due "Cx" "Of" "Sr") "))") (proof (by congr)))
		(theorem F blr_dueWaits ((V Ls Kw Sr D I Q Rg In Qn Rn N Cx Of class) (bound x f r set) (hX "xSet Cx") (hF "xSet Of") (hS "xSet Sr"))
			(str #"blt_text V Ls (bl_op Sr Of) I In /\ (pAdd I Q = pAdd In Qn /\ Rg = pAdd u2 Rn) -> "
				"blr_due V Ls Kw (pr Cx Of) Sr D I Q Rg (pAdd Kw N) (bl_after Sr Cx Of) (yb_set D (natv Cx) u1) In Qn Rn N")
			(named (wits '((x hX) (f hF) (r hS)) `(orrd ,(ex '(x f r) `(mpbird (Lsyl blr_dueC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (iand (iand (iand ,same ,same) (iand (iand ,same ,same) anl)) (iand ,(on 'anr 'anl) (iand ,(on 'anr 'anr) ,same))) ,(up 3))))))))
		(theorem F blr_holdsSum ((K Kw N class)) #"(pNat K /\ pNat Kw) /\ pNat N -> pAdd K (pAdd Kw N) = pAdd (pAdd K Kw) N" (proof (by lia)))
		(define sets '((hV "xSet V") (hK "xSet K") (hX "xSet Cx") (hF "xSet Of") (hS "xSet Sr") (hD "xSet D") (hI "xSet I") (hQ "xSet Q") (hR "xSet Rg")))
		(define row-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw))
		# Still blocked: `blr_thenAt` needs an empty pending state in addition to `blr_due`.
		(define F (add-theorem F 'blr_holdsRow `((,@row-classes Fi E X Cx Of Kt Y In Qn Rn P L R N class) (b set) (bound m v k h s d i q g n x f r set) ,@sets)
			(str #"((pNat Kt /\ pNat Kw) /\ blt_text Vf Ls (bl_op Sr Of) I In) /\ blr_holds J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X Cx Of Kt Y P L R (pAdd Kw N) b -> "
				"blr_row J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X (bl_after Sr Cx Of) (yb_set D (natv Cx) u1) In Qn Rn (pAdd Kt Kw) u2 Y P L R N b")
			(let* ((nats (on 'anl 'anl 'anl)) (given (on 'anr 'anl 'anl)) (sums (on 'anr 'anl 'anr)) (ready (pth given 'anl 'anl)) (nat-n (pth ready 'anl 'anr)))
				(named `(exp (mpbid ,(congr 'congr_blp_ok same same same same same same same `(Lsyl blr_holdsSum (iand ,nats ,nat-n)))
					(Lmpd (iand (iand (iand (iand (iand ,(pth ready 'anl 'anl) (sylc pAddNat ,(snd nats) ,nat-n)) ,(snd ready)) ,(pth given 'anl 'anr 'anl)) ,(snd given))
							(!! iald m (exp (Lmpd
								(iand (iand ,(on 'anr 'anl) (Lsyl (!! blr_dueWaits x f r hX hF hS) (iand ,(on 'anl 'anl 'anl 'anr) (iand (Lsyl ,(pth sums 'anl 'anl) anl) (Lsyl ,(pth sums 'anr 'anl) anl))))) ,(on 'anr 'anr))
								(Lsyl (!! blr_thenAt m v k h s d i q g n hV hK (xSetP hX hF) hS hD hI hQ hR blm_addSet) ,(on 'anl 'anr 'anr))))))
						,(on 'anl 'anr))))))))

		# --The 2 rows: OP is the number of the op and COMPARES the term
		(define F (fold (λ (F row)
			(let ((op (cadr row)) (of (str "(" (caddr row) " Yx Zx)")) (nats `(La1i (iani ,(bkM-nat compare-most) hKw))))
				(add-theorem F (car row) `((,@row-classes Ni Cx Yx Zx Di Vi E X In Qn Rn P L R N class) (b set) (bound m p t v k h s d i q g n x f r set)
						,@run-sets (hNi "xSet Ni") (hDi "xSet Di") (hVi "xSet Vi") ,@(filter (λ (s) (not (memq (car s) '(hX hF)))) sets) (hKw "pNat Kw"))
					(str #"(blt_isName Cx /\ (blt_isName Yx /\ blt_isName Zx)) /\ blt_text Vf Ls (bl_op Sr " of ") I In -> "
						"blr_row J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw (blt_put blc_op_" op " Ni (natv Cx) (natv Yx) (natv Zx) Di Vi) E X "
						"(bl_after Sr Cx " of ") (yb_set D (natv Cx) u1) In Qn Rn (pAdd " (number-text compare-most) " Kw) u2 bln_sink_compare P L R N b")
					`(Lsyl (!! blr_holdsRow m v k h s d i q g n x f r hV hK hX ,(cadddr row) hS hD hI hQ hR) (iand (iand ,nats anr)
						(Lsyl (!! blr_sinkCompare m p t ,@(map car run-sets) ,(num (offset (str "blc_op-" op))) hNi hDi hVi) (iand anl ,(list-ref row 4))))))))
			F `((blr_sinkEq "eq" "sx_bEq" (sx_bEq_set hY hT) (orld (iand ,same ,same))) (blr_sinkLtu "ltu" "sx_bLtu" (sx_bLtu_set hY hT) (orrd (iand ,same ,same))))))
))
