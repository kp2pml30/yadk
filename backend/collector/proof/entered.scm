# The jump out of `cg_full` enters the block of `cg_save` with what that block wants
(define-library (backend collector proof entered)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof kept) all)
		(only (backend collector proof output) tr sym)
		(only (backend collector proof walktac) bv64)
		(only (backend collector proof placed) given count aimed types1 types2 is-nat lit)
		(prefix (only (backend collector proof placed) F) backend/collector/proof/placed:)
		(prefix (only (backend collector proof target) F) backend/collector/proof/target:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/entered"))
		(import-unit F backend/collector/proof/placed:F)
		(import-unit F backend/collector/proof/target:F)
		(define str string-append)

		# -- The names behind the values of the targets

		(define lists #"sx_isList sxt_OTy VS /\ sx_isList sxt_OTy S -> ")
		(define first-ty '(sylc sx_isList_Cons (La1i (ax_mp sx_isOTy_oAny sx_isOTy_el)) anl))
		(define (len-ty ty) `(sylc list_lenTy ,ty (La1i sxt_OTySized)))
		(theorem F cgx_addEqs ((A B C D class)) #"A = C /\ B = D -> pAdd A B = pAdd C D" '(:steps (by congr)))
		(theorem F cgx_nameY ((VS S class)) (str lists "natv (cg_save_y (sx_Cons sx_oAny VS)) = pAdd u4 (natv (list_len VS))")
			(tr `(Lsyl natvEq (sylc nat_addEq ,same (Lsyl list_lenEq (Lsyl cgx_restCons ,first-ty)))) `(sylc sxa_addV ,(is-nat 4) ,(len-ty 'anl)) `(Lsyl cgx_addEqs (iand ,(lit 4) ,same))))
		(theorem F cgx_nameZ ((VS S class)) (str lists "natv (cg_save_z (sx_Cons sx_oAny VS) S) = pAdd (pAdd u4 (natv (list_len VS))) (natv (list_len S))")
			(tr `(sylc sxa_addV (sylc nat_addTy ,(is-nat 4) ,(len-ty `(Lsyl cg_restTy ,first-ty))) ,(len-ty 'anr)) `(Lsyl cgx_addEqs (iand cgx_nameY ,same))))

		# -- All that `cgv_enters` asks for

		(define all-given (str "(" given #" /\ (mem_raw_loadRel M q u8 B /\ paLT (pAdd (natv (list_len VS)) (natv (list_len S))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))))"))
		(define (targets-of s) (str "(sxd_from1 (sxd_ty (cg_code " s ")))"))
		(define env (str "(cgx_env p q R (natv (list_len VS)) (yb_args t (sxd_nats (ol_xs E))) (natv (list_len S)) (yb_args t (sxd_nats (ol_xs F0))) K "
			(targets-of "(sx_Cons sx_oAny VS)") " C1 " (targets-of "S") " C2)"))
		(define (enters g) (str "cgv_enters M " g " B p q R K C1 C2 (sx_Cons sx_oAny VS) (sxd_cons (pr (yb_bv u40) mz) (yb_args t (sxd_nats (ol_xs E)))) S (yb_args t (sxd_nats (ol_xs F0)))"))
		(define from-ty '(ax_mp sxd_trSet sxd_from1Set))
		(define both-lists `(iand ,types1 ,types2))
		(define (nat-of side) `(Lsyl anl (Lsyl anl ,side)))
		(define nats `(iand ,(nat-of 'cgx_side1) ,(nat-of 'cgx_side2)))
		(define (sizes side) `(iand (iand (Lsyl ,nats anl) (Lsyl (!! cgx_belowVals x) (Lsyl (Lsyl anr (Lsyl anl ,side)) anl))) (Lsyl anr anr)))
		(theorem F cgx_entersEnv ((M B class) (L V G A C E F0 VS S R K C1 C2 class) (t u p q set) (bound x a b c l d e f i v s0 t0 set) (hR #"xSet R") (hK #"xSet K") (h1 #"xSet C1") (h2 #"xSet C2")) (str all-given " -> " (enters env))
			(let* ((first '(La1i (cgx_placesFirst xSetS xSetS hR)))
					(last `(Lsyl (sylc (!! cgx_placesLast a b c e f d i l v hK ,from-ty ,from-ty h1 h2) (La1i tru) (iand ,nats (Lsyl cgx_nameZ ,both-lists))) anl))
					(old (λ p `(Lsyl ,(apply count p) anl)))
					(target (λ (s has bits) `(!! xPut ,s ,from-ty (iand
						(sylc xElL (sylc xPairEq ,same (sylc xPairEq (Lsyl congr_yb_code (opsSym anr)) ,same)) (Lsyl ,has anl)) (Lsyl ,bits (Lsyl anl anl)))))))
				`(iand (iand
						(iand (iand ,(pth first 'anl 'anl) (iand ,(pth first 'anl 'anr) (Lsyl anl anr)))
							(iand (iand (Lsyl anr ,first) ,(old 'anl 'anr 'anr)) (iand ,(pth last 'anl 'anl) ,(old 'anr 'anr 'anr))))
						(iand (iand (La1i (cgr_first ,(pS bv64 (num 0))))
								,(all '(j1 k1 v1) `(Lsyl (!! cgx_placesOne a b c l d) ,(sizes 'cgx_side1))))
							,(all '(j1 k1 v1) `(exp (Lmpd
								(iand (iand ,(pth 'anr 'anl 'anl) (mEqTrd ,(pth 'anr 'anl 'anr) (Lsyl cgx_addEqs (iand (Lsyl (Lsyl cgx_nameY ,both-lists) (Lsyl anl anl)) ,same)))) ,(pth 'anr 'anr 'anl))
								(Lsyl (Lsyl (!! cgx_placesTwo a b c e d) ,(sizes 'cgx_side2)) anl))))))
					(iand ,(target 's0 (pth last 'anl 'anr) (aimed 'anl 'anr)) ,(target 't0 `(Lsyl anr ,last) (aimed 'anr 'anr))))))
		(theorem F cgx_entersCg ((M B P Q R K C1 C2 S1 H1 S2 H2 G1 G2 class))
			"G1 = G2 -> (cgv_enters M G1 B P Q R K C1 C2 S1 H1 S2 H2 <-> cgv_enters M G2 B P Q R K C1 C2 S1 H1 S2 H2)" '(:steps (by congr)))
		(define args "(yb_args u (sxd_from1 (sxd_nats (cgx_names A C E F0))))")
		(theorem F cgx_enters1 ((M B X Y class) (L V G A C E F0 VS S R K C1 C2 class) (t u p q set) (bound k x a b c l d e f i v s0 t0 set) (hR #"xSet R") (hK #"xSet K") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str all-given " -> (yb_argsOk u (sxd_from1 (sxd_nats (cgx_names A C E F0))) /\\ " (enters args) ") /\\ "
				"E. k sxd_block (cg_save X Y (sx_Cons sx_oAny VS) S) = pr (yb_types " args ") k")
			(let* ((placed '(Lsyl (cgx_placed hR hK h1 h2) anl)) (is `(Lsyl anr ,placed)))
				`(iand (iand (Lsyl anl ,placed) (mpbird (Lsyl cgx_entersCg ,is) (!! cgx_entersEnv x a b c l d e f i v s0 t0 hR hK h1 h2)))
					(Lmpd (Lsyl (!! cgx_blockOf k xSetS xSetS hR hK h1 h2) (Lsyl (iand ,both-lists (iand (iand ,same ,same)
							(iand (Lsyl anr (Lsyl anl cgx_low1)) (Lsyl anr (Lsyl anl cgx_low2))))) anl))
						(!! eximd k (exp (mEqTrd anr (sylc xPairEq (Lsyl congr_yb_types (opsSym (Lsyl ,is anl))) ,same))))))))
		(theorem F pub cgx_enters ((L V G M B X Y A C E F0 VS S R K C1 C2 class) (t u p q set) (bound k set) (hR #"xSet R") (hK #"xSet K") (h1 #"xSet C1") (h2 #"xSet C2"))
			(str all-given " -> (yb_argsOk u (sxd_from1 (sxd_nats (cgx_names A C E F0))) /\\ " (enters args) ") /\\ "
				"E. k sxd_block (cg_save X Y (sx_Cons sx_oAny VS) S) = pr (yb_types " args ") k")
			(named '(!! cgx_enters1 k x a b c l d e f i v s0 t0 hR hK h1 h2)))
		))
