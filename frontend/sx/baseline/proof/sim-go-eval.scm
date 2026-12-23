# `sks_go` at an expression: the 1st part of a form is next, and the continuation has the rest
(define-library (frontend sx baseline proof sim-go-eval)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx text terms) open)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof sim-rel) closed)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-go-pats) go never down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-moves) F) frontend/sx/baseline/proof/sim-moves:)
		(prefix (only (frontend sx baseline proof sim-end-test) F) frontend/sx/baseline/proof/sim-end-test:))
	(export F head-of other-head by-kont run-from kont-as)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-go-eval"))
		(import-unit F frontend/sx/baseline/proof/sim-moves:F)
		(import-unit F frontend/sx/baseline/proof/sim-end-test:F)
		(define V 'xSetS)

		(define (head-of p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		# what P has as KIND is no WANT
		(define (other-head kind want p) `(mtbird (Lsyl Teqeq1 ,(head-of p)) (La1i ,(sx-sym-ne kind want))))
		# the cases of a continuation: a frame, or OTHER of the kind it has
		(define (by-kont k-ty ret other)
			(open `(Lsyl (!! sksSKont a2 b2 c2 d2 m1 m2 m3 m4) ,k-ty)
				(list '(a2) ret) (list '(a2 b2 c2) (other 'kLet)) (list '(a2 b2 c2) (other 'kMatch)) (list '(a2 b2 c2 d2) (other 'kArgs))))
		# a run from the state `s` to the one that it is by IS
		(define (run-from is) `(mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl ,is))) (La1i (sksTo0 ,V))))
		(define (kont-as k-is p) `(mpbid (Lsyl congr_sks_kont (iand ,refl (iand ,refl (iand ,k-is (iand ,refl (iand ,refl ,refl)))))) ,p))

		(theorem F sksGoEval ((X Q A N C J class) (e v k l z s set))
			(string-append "sks_sim Q A (sx_dEval e v k) z s /\\ (skq_placed Q A N (sx_dEval e v k) l /\\ sk_step (sx_dEval e v k) l A = sx_mGo C J)"
				" -> sksGoes X Q A C z s")
			(let*
				((step (λ (n) (down '(Lsyl anr anr) n))) (types (λ (n) (down 'anr (- n 1)))) (v-ty (λ (n) (pth (types n) 'anl 'anl 'anr)))
					(is '(Lsyl anr anr)) (e-is (λ (n) (down is (- n 2)))) (parts (λ (n) (down '(Lsyl anl anr) (- n 2))))
					(goes (λ (n lemma given p) (go `(Lsyl ,lemma ,given) (step n) p)))
					(stops (λ (kind n lemma given) (never kind `(Lsyl ,lemma ,given) (step n))))
					# with the state of the source, N cases before it
					(state (λ (n body) (uses '(g0 c0) `(Lsyl (!! sks_evalE g0 c0) (Lsyl sks_eval_only ,(down 'anl n))) body)))
					(env (pth 'anr 'anr 'anl)) (kont (pth 'anr 'anr 'anr))
					(source (λ (n form) (run-from `(mEqTrd (Lsyl anl anr) (Lsyl congr_sxm_ev (iand (mEqTrd (Lsyl congr_srd_exp ,(e-is n)) ,form) (iand ,refl ,refl)))))))
					# to the evaluation of a part, before the frame F-SET
					(part (λ (f-set k-set run k) `(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet V f-set V)) (iand
						(Lsyl sksOfEval (Lsyl ,(state-of 'sks_eval V V k-set V `(xSetP ,f-set ,V)) (iand ,env ,k))) ,run))))
					(framed `(iand ,env ,(kont-as (down is 1) kont)))
					# to the arguments of the head H-SET, before the frame F-SET
					(args (λ (n f-set h-set k-set kont run head) `(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet V f-set V)) (iand
						(Lsyl sksOfSpine (Lsyl ,(state-of 'sks_spine V V V h-set k-set V V V `(xSetP ,f-set ,V))
							(iand (Lsyl (sksArgsStart ,f-set) (iand (iand ,env ,(v-ty n)) (iand (Lsyl sksArgsNat (Lsyl anr ,(parts n))) ,head))) ,kont))) ,run)))))
				(note '(Lsyl (iand (Lsyl sksdEvalTy anl) (Lsyl anr anr)) (Lsyl anl (Lsyl skq_type (Lsyl anl anr))))
					(open `(Lsyl (!! sksSExp a1 b1 c1 m1 m2 m3) ,(pth (types 1) 'anl 'anl 'anl))
						(list '() (stops 'mBad 2 'sksEvalNil 'anr))
						(list '(a1) (open `(Lsyl (!! skqOptions a3 m1) (sxn_syl3 sk_findTy ,(v-ty 2) (Lsyl anl anr) (La1i (ax_mp sx_isNat_Z sx_isNat_B1))))
							(list '() (stops 'mBad 3 'sksEvalNoVar (facts (e-is 3) 'anr)))
							(list '(a3) (stops 'mEnd 3 'sksEvalVar (facts (e-is 3) is)))))
						(list '(a1 b1 c1) (by-kont (pth (types 2) 'anl 'anr)
							(goes 3 'sksEvalLet (facts (e-is 3) is) (state 3
								(let ((p (λ (steps) (apply pth (cons (parts 4) steps)))) (f-set (pS (num 0) 'sxd_natvSet 'srd_expSet V)))
									(part f-set (closed 'sx_kLet_set V V V)
										`(Lsyl (sksEvLet ,V ,V sxd_natvSet srd_expSet srd_expSet) ,(source 4 `(sxn_syl3 srd_expLet ,(p '(anl anl)) ,(p '(anl anr)) ,(p '(anr)))))
										`(Lsyl sksKontLetI ,framed)))))
							(λ (kind) (stops 'mEnd 3 'sksEvalLetFrame (facts (e-is 3) (other-head kind 'kRet is))))))
						(list '(a1 b1) (open `(Lsyl (!! skqOptions a3 m1) (Lsyl sk_wordTy ,(pth (types 2) 'anl 'anl 'anl)))
							(list '() (let ((word (λ (n) (tr2 `(Lsyl sk_wordEq ,(e-is n)) (down 'anr (- n 3))))))
								(open `(Lsyl (!! skqOptions a4 m1) (sylc sk_tagTy (Lsyl anl ,(parts 3)) (Lsyl sk_count_argsTy (Lsyl anr ,(parts 3)))))
									(list '() (stops 'mBad 4 'sksEvalNoCon (facts (e-is 4) (word 4) 'anr)))
									(list '(a4) (goes 4 'sksEvalCon (facts (e-is 4) (word 4) is) (state 4
										(args 5 (pS (num 1) 'sxd_natvSet) (closed 'sx_hCon_set V) V kont
											`(Lsyl (sksEvCon ,V ,V sxd_natvSet srd_expSet) ,(source 5 `(sylc srd_expCon (Lsyl anl ,(parts 5)) (Lsyl anr ,(parts 5)))))
											(note `(Lsyl sksTagIs (iand (iand (Lsyl anl ,(parts 5)) (Lsyl sk_count_argsTy (Lsyl anr ,(parts 5)))) ,(down is 1)))
												`(Lsyl (sksHeadConI sxd_natvSet ,V) (iand ,refl (iand
													(iand ,(pth 'anr 'anr 'anl) (iand (iand (Lsyl natvNat (Lsyl anl ,(parts 6))) ,(pth 'anr 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr 'anr)))
													,refl)))))))))))
							(list '(a3) (stops 'mEnd 3 'sksEvalWord (facts (head-of (e-is 3)) is)))))
						(list '(a1 b1) (by-kont (pth (types 2) 'anl 'anr)
							(open `(Lsyl (!! skqOptions a3 m1) (sylc sk_nthTy ,(pth (types 3) 'anr) (Lsyl anl ,(parts 3))))
								(list '() (stops 'mBad 4 'sksEvalNoCall (facts (e-is 4) (down is 1) 'anr)))
								(list '(a3)
									(split '(La1i em)
										(goes 5 'sksEvalCall (facts (e-is 5) (down is 2) (down is 1) 'anr) (state 5
											(args 6 (pS (num 2) 'sxd_natvSet) (closed 'sx_hCall_set V V) (closed 'sx_kRet_set V) (kont-as (down is 3) kont)
												`(Lsyl (sksEvCall ,V ,V sxd_natvSet srd_expSet) ,(source 6 `(sylc srd_expCall (Lsyl anl ,(parts 6)) (Lsyl anr ,(parts 6)))))
												`(Lsyl (sksHeadCallI ,V ,V) (iand ,refl (iand (iand
													(Lsyl natvEq (mpbid (sylc sxa_eqV (Lsyl sx_isNat_elE ,(down '(Lsyl anl anr) 2)) (Lsyl sk_count_argsTy (Lsyl anr ,(parts 6)))) (Lsyl anr anl)))
													,(down is 2)) ,refl))))))
										(stops 'mBad 5 'sksEvalArity (facts (e-is 5) (down is 2) (down is 1) 'anr)))))
							(λ (kind) (stops 'mEnd 3 'sksEvalCallFrame (facts (e-is 3) (other-head kind 'kRet is))))))
						(list '(a1 b1 c1) (by-kont (pth (types 2) 'anl 'anr)
							(goes 3 'sksEvalMatch (facts (e-is 3) is) (state 3
								(let ((p (λ (steps) (apply pth (cons (parts 4) steps)))) (f-set (pS (num 3) 'srd_rowsSet 'srd_expSet V)))
									(part f-set (closed 'sx_kMatch_set V V V)
										`(Lsyl (sksEvMatch ,V ,V srd_expSet srd_rowsSet srd_expSet) ,(source 4 `(sxn_syl3 srd_expMatch ,(p '(anl anl)) ,(p '(anl anr)) ,(p '(anr)))))
										`(Lsyl sksKontMatchI ,framed)))))
							(λ (kind) (stops 'mEnd 3 'sksEvalMatchFrame (facts (e-is 3) (other-head kind 'kRet is))))))
						(list '(a1 b1) (stops 'mBad 2 'sksEvalArg is))))))))
