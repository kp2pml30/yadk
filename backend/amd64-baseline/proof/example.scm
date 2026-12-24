# The backend makes an ELF of a small program, by the evaluator: `abl_B` is not empty
(define-library (backend amd64-baseline proof example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (mm0 env) env-names)
		(only (bootstrap sx eval eval) sx-eval-start sx-eval sx-eval-tree sx-eval-goals)
		(only (backend object proof tac) at up)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-baseline proof rel) F) backend/amd64-baseline/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/example"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-baseline/proof/rel:F)
		(import-unit F bootstrap/sx/eval/lemmas:F)

		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		(define (seq . xs) (foldr (λ (x r) `(sx_Cons ,x ,r)) '(sx_Nil) xs))
		(define prog
			(seq
				`(sx_bBlock (sx_Nil)
					(sx_bLet ,(num 1) (sx_bConst ,(num 64) ,(num 21)) (sx_bLet ,(num 2) (sx_bAdd ,(num 64) ,(num 1) ,(num 1)) (sx_bJump ,(num 1) ,(seq (num 2))))))
				`(sx_bBlock ,(seq `(sx_bBv ,(num 64))) (sx_bExit ,(num 1)))))
		(define (show t)
			(let ((name (symbol->string (car t))))
				(if (null? (cdr t)) name (string-append "(" name (foldr (λ (x r) (string-append " " (show x) r)) ")" (cdr t))))))
		(def F pub abj_ex () class (show prog))

		(define (ends? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p))))
		# the lemmas that the export made for each recursive function
		(define (options env)
			(let* ((names (map symbol->string (caddr (env-names env)))) (pick (λ (p) (map string->symbol (filter (λ (s) (ends? s p)) names)))))
				(list
					(cons 'intros
						(append
							'(sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isBTy_bBv sx_isBTy_el sx_isBOp_bConst sx_isBOp_bAdd
								sx_isBTerm_bLet sx_isBTerm_bJump sx_isBTerm_bExit sx_isBBlock_bBlock sx_isBBlock_el sx_isList_Nil sx_isList_Cons ws_prSet)
							(filter (λ (n) (equal? (substring (symbol->string n) 0 3) "sx_")) (pick "_set")) (pick "__rc_set") (pick "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick "__rcEq")))
					'(ctors ws_pr))))
		# abj_exVal: bl_image abj_ex = sx_Some O, O written out, and that O and the program are sets, the latter of blocks
		(generate F
			(λ (env mutation)
				(lets ((o (options env)) (v p st (sx-eval (sx-eval-start env 'abje o) (list 'bl_image prog))) (t (sx-eval-tree st v)))
					(map (λ (d) (cons 'local (cdr d)))
						(sx-eval-goals env 'abje
							`((abj_exVal (bl_image ,prog) ,t) (abj_exSet (fact (ws_isSet ,(cadr t))))
								(abj_exList (fact (sx_isList (sxt_BBlock) ,prog))) (abj_exProg (fact (ws_isSet ,prog))))
							o)))))
		(theorem F local abj_exSome ((B W class) (bound o set) (hs #"xSet W") (e #"B = sx_Some W")) #"T. -> E. o B = sx_Some o"
			'(!! xPut o hs (mEqTrd (La1i e) (Lsyl sx_Some_eq (Lsyl Teqcom anr)))))
		(theorem F pub abj_exImage ((bound o set)) #"E. o bl_image abj_ex = sx_Some o"
			'(ax_mp tru (!! abj_exSome o abj_exSet abj_exVal)))

		# --`abl_B` relates the program of B to the octets of its image
		(theorem F local abj_exCg ((B B2 O O2 P X class))
			#"B = B2 /\ O = O2 -> (((sx_isList sxt_BBlock B /\ bl_image B = sx_Some O) /\ (P = sxd_prog B /\ X = sxd_bytes O)) <-> ((sx_isList sxt_BBlock B2 /\ bl_image B2 = sx_Some O2) /\ (P = sxd_prog B2 /\ X = sxd_bytes O2)))"
			'(aneqd (aneqd (Lsyl sx_indCong anl) (Teqeqd (Lsyl bl_imageEq anl) (Lsyl sx_Some_eq anr)))
				(aneqd (Lsyl Teqeq2 (Lsyl sxb_spEq anl)) (Lsyl Teqeq2 (Lsyl sxd_bytesEq anr)))))
		(theorem F local abj_exPrCg ((A A2 X X2 class)) #"A = A2 /\ X = X2 -> (pr A X e. abl_B <-> pr A2 X2 e. abl_B)" '(:steps (by congr)))
		(theorem F local abj_exRel ((B class) (o set) (bound p x b r set) (hs #"xSet B") (hl #"sx_isList sxt_BBlock B"))
			#"bl_image B = sx_Some o -> pr (sxd_prog B) (sxd_bytes o) e. abl_B"
			`(Lsyl (!! xRelI p x sxd_spSet sxd_spSet)
				(!! xPut p sxd_spSet (!! xPut x sxd_spSet (iand (iand ,(at 2 1) ,(at 2 2))
					(!! xPut b hs (!! xPut r xSetS (mpbird (Lsyl abj_exCg (iand ,(at 4 3) ,(at 4 4)))
						(iand (iand (La1i hl) ,(up 4)) (iand ,(at 4 1) ,(at 4 2)))))))))))
		(theorem F local abj_exAny ((B class) (o set) (bound p x b r set) (hs #"xSet B") (hl #"sx_isList sxt_BBlock B"))
			#"bl_image B = sx_Some o -> E. p E. x pr p x e. abl_B"
			`(!! xPut p sxd_spSet (!! xPut x sxd_spSet (mpbird (Lsyl abj_exPrCg (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! abj_exRel p x b r hs hl) ,(up 2))))))
		(theorem F pub abj_exB ((bound p x set)) #"E. p E. x pr p x e. abl_B"
			'(ax_mp (!! abj_exImage o) (!! eex o (!! abj_exAny p x b r abj_exProg abj_exList))))
))
