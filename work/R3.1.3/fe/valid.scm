# Transpiled once from R3.1.3/fe/valid.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fe valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (R3.1.1 fe solve) fev-finish fev-hyp)
		(prefix (only (R3.1.3 fe defs) F) R3.1.3/fe/defs:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc ws-subst)
		(only (R3.1.3 stage R2.3.2b yair sumValid) sv-arg sv-case sv-deref sv-eff sv-find sv-jmp sv-keff sv-kjmp sv-kop sv-lk sv-op))
	(export F fev-solve fev-auto fev-by fev-idx fev-n fev-unfold fev-hyp fev-ty fev-ety fev-args fev-c fev-tmpl fev-nat fev-code fev-L fev-S fev-R fev-lift fev-cl fev-chain fev-const fev-block fev-branches)
	(begin
		(define F (unit "R3.1.3/fe/valid"))
		(import-unit F R3.1.3/fe/defs:F)
		# Signatures of `addr` and `table` with class arguments
		(theorem F fev_tyAddr ((bound b set) (P R S class) (f q r set))
			#"ir_isSet R -> ir_isSet S -> f = ir_fAddr R S -> (ir_opTy P f q r <-> q = cz /\ r = ir_tCode S /\ E. b ir_block R S b e. P)"
			(fresh
				'(exp @ exp @ !! opsUse a anll @ bitrd
					(sylc ir_tyAddr (Lsyl anlr anl)
						(sylc ir_eqtr (Lsyl anr anl)
							(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId)))))
					(aneq2d @ !! exeqd b @ Lsyl ir_catElCong (sylc ir_pairEq anr (La1i mEqId))))))
		(theorem F fev_tyTable ((P H E class) (f q r set))
			#"ir_isSet H -> ir_isSet E -> f = ir_fTable H E -> (ir_opTy P f q r <-> q = cz /\ r = ir_tTable ir_w64 E)"
			(fresh
				'(exp @ exp @ !! opsUse a anll @ sylc ir_tyTable (Lsyl anlr anl)
					(sylc ir_eqtr (Lsyl anr anl)
						(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId)))))))
		# Setness
		(theorem F fev_isEq ((A B class)) #"A = B -> ir_isSet A -> ir_isSet B"
			(fresh '(exp @ Lmpd anr @ !! eximd a @ exp @ sylc ir_eqtr anr (Lsyl anl anl))))
		(theorem F fev_ifSd
			((G p wff) (A B class) (h1 #"G -> p -> ir_isSet A") (h2 #"G -> ~ p -> ir_isSet B"))
			#"G -> ir_isSet (ws_if p A B)"
			'(casesd (exp @ sylc fev_isEq (Lsyl ir_eqcom (Lsyl ws_ifT anr)) (imp h1))
				(exp @ sylc fev_isEq (Lsyl ir_eqcom (Lsyl ws_ifF anr)) (imp h2))))
		(theorem F fev_ifS ((p wff) (A B class) (hA #"ir_isSet A") (hB #"ir_isSet B"))
			#"ir_isSet (ws_if p A B)"
			'(ax_mp ir_czIsSet @ fev_ifSd (La1i @ La1i hA) (La1i @ La1i hB)))
		(theorem F fev_mzS () #"ir_isSet mz"
			(fresh 'ir_czIsSet))
		(theorem F fev_setS ((A class)) #"ir_isSet (fe_set A)"
			(fresh '(ax_mp ir_czIsSet @ fev_ifSd (La1i Lid) (La1i @ La1i fev_mzS))))
		(theorem F fev_c2S () #"ir_isSet c2"
			(fresh '(ws_natSet @ pSuccNat word_tag1Nat)))
		(theorem F fev_u32S () #"ir_isSet u100000000"
			(fresh '(ws_natSet tu100000000)))
		(theorem F fev_litS ((A class)) #"ir_isSet (fe_lit A)"
			(fresh '(ax_mp ir_czIsSet @ fev_ifSd (La1i (Lsyl ws_natSet anl)) (La1i @ La1i fev_mzS))))
		(theorem F fev_tyMem ((P H class) (f q r set))
			#"ir_isSet H -> f = ir_fMem H -> (ir_opTy P f q r <-> q = cz /\ r = ir_tMem ir_w64)"
			(fresh
				'(exp @ !! opsUse a anl @ Lsyl ir_tyMem
					(sylc ir_eqtr (Lsyl anr anl) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))))))
		# `sv-solve` with the leaves of the templates: handles, tags, numerals, `fe_set` and conditionals
		(define (fev-solve t)
			(mm1-lazy
				(tac-bind (sv-deref t)
					(lambda (e)
						(tac-bind (tac-bind (mm1-local-ctx) (lambda (%v5) (sv-find e %v5)))
							(lambda (h)
								(if (mm1-def? h) (mm1-refine h) (let ((%m5 e)) (cond ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'cz) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'ir_czIsSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'ir_w1) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'ir_czIsSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_hOS) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'ir_czIsSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'mz) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_mzS)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'c1) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'ir_c1IsSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'c2) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_c2S)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'u100000000) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_u32S)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'cv) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr (car (cdr %m5))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'ir_setIsSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_set) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr (car (cdr %m5))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_setS)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_cInvoke) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_cInvS)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_cRet) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_cRetS)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_hM) (mm1-null? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'ir_czIsSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_lit) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr (car (cdr %m5))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_litS)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_hz) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-null? (cdr (cdr (car (cdr %m5))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine 'fev_litS)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'ws_if) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-pair? (cdr (cdr (car (cdr %m5))))) (mm1-pair? (cdr (cdr (cdr (car (cdr %m5)))))) (mm1-null? (cdr (cdr (cdr (cdr (car (cdr %m5))))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine '(fev_ifS _ _))) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_tmpl) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-pair? (cdr (cdr (car (cdr %m5))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m5)))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine '(fev_ifS _ _))) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'fe_tCallOf) (mm1-pair? (cdr (car (cdr %m5)))) (mm1-pair? (cdr (cdr (car (cdr %m5))))) (mm1-pair? (cdr (cdr (cdr (car (cdr %m5)))))) (mm1-null? (cdr (cdr (cdr (cdr (car (cdr %m5))))))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine '(fev_ifS _ _))) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-equal? (car (car (cdr %m5))) 'mvar) (mm1-null? (cdr (cdr %m5)))) (mm1-error "fev-solve: setness of an unassigned metavariable")) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ir_isSet) (mm1-pair? (cdr %m5)) (mm1-pair? (car (cdr %m5))) (mm1-null? (cdr (cdr %m5)))) (mm1-refine '(ir_pairIsSet _ _))) (#true (tac-bind (tac-bind (mm1-pp e) (lambda (%v7) (tac-return (string-append "fev-solve: cannot solve " %v7)))) (lambda (%v8) (mm1-error %v8)))) (else (mm1-error "match: no arm matches" %m5)))))))))))
		(define (fev-auto)
			(mm1-lazy
				(tac-bind (mm1-get-goals)
					(lambda (%m12)
						(cond ((mm1-null? %m12) (tac-return mm1-undef))
							((mm1-pair? %m12)
								(let* ((g (car %m12)) (gs (cdr %m12))) (tac-bind (tac-bind (tac-bind (mm1-get! g) (lambda (%v14) (tac-return (mm1-goal? %v14)))) (lambda (%v16) (if (mm1-truthy %v16) (tac-bind (mm1-goal-type g) (lambda (%v15) (fev-solve %v15))) (mm1-apply-variadic%m (mm1-efn mm1-set-goals) gs)))) (lambda (%_) (fev-auto)))))
							(else (mm1-error "match: no arm matches" %m12)))))))
		(define (fev-by pf)
			(mm1-focus (tac-bind (mm1-refine pf) (lambda (_)
				(tac-bind (fev-auto) (lambda (_)
					(tac-bind (mm1-get-mvars) (lambda (vs) (fev-finish vs 1)))))))))
		# De Bruijn index of a numeral literal
		(define fev-idx
			(let loop ((names '(cz ir_n1 ir_n2 ir_n3 ir_n4 ir_n5 ir_n6 ir_n7 ir_n8 ir_n9 ir_n10 ir_n11 ir_n12
				ir_n13 fe_i14 fe_i15 fe_i16 fe_i17 fe_i18 fe_i19 fe_i20 fe_i21 fe_i22 fe_i23)) (i 0) (t empty))
				(if (null? names) t (loop (cdr names) (+ i 1) (put t (car names) i)))))
		(define (fev-n e)
			(mm1-lazy
				(let ((%m37 e))
					(cond
						((and (mm1-pair? %m37) (mm1-null? (cdr %m37)))
							(let* ((a (car %m37))) (tac-return (get fev-idx a mm1-undef))))
						(#true
							(tac-bind
								(tac-bind (mm1-pp e) (lambda (%v39) (tac-return (string-append "fev-n: " %v39))))
								(lambda (%v40) (mm1-error %v40))))
						(else (mm1-error "match: no arm matches" %m37))))))
		(define (fev-unfold f args)
			(mm1-lazy
				(tac-bind (mm1-get-decl f)
					(lambda (%m41)
						(cond
							((and (mm1-pair? %m41) (mm1-equal? (car %m41) 'def) (mm1-pair? (cdr %m41)) (mm1-pair? (cdr (cdr %m41))) (mm1-pair? (cdr (cdr (cdr %m41)))) (mm1-pair? (cdr (cdr (cdr (cdr %m41))))) (mm1-pair? (cdr (cdr (cdr (cdr (cdr %m41)))))) (mm1-null? (car (cdr (cdr (cdr (cdr (cdr %m41))))))) (mm1-pair? (cdr (cdr (cdr (cdr (cdr (cdr %m41))))))) (mm1-null? (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m41)))))))))
								(let* ((bis (car (cdr (cdr %m41)))) (val (car (cdr (cdr (cdr (cdr (cdr (cdr %m41))))))))) (tac-return (ws-subst val (map car bis) args))))
							(#true (mm1-error (string-append "fev: cannot unfold " (mm1-string f))))
							(else (mm1-error "match: no arm matches" %m41)))))))
		(define (fev-ty f)
			(mm1-lazy
				(let ((%m58 f))
					(cond
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fTable))
							(tac-return '(!! sv_tyI f q r (ax_mp _ (ax_mp _ fev_tyTable)))))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fConst64) (mm1-pair? (cdr %m58))
								(mm1-null? (cdr (cdr %m58))))
							(tac-return '(!! sv_tyI f q r (ax_mp _ ir_tyConst64))))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fConst1) (mm1-pair? (cdr %m58))
								(mm1-null? (cdr (cdr %m58))))
							(tac-return '(!! sv_tyI f q r (ax_mp _ ir_tyConst1))))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fAdd64) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyAdd64)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fSub64) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tySub64)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fEq64) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyEq64)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fLtU64) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyLtU64)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fShr32) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyShr32)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fShl32) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyShl32)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fTrunc8) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyTrunc8)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fZext8) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyZext8)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fLoad8) (mm1-null? (cdr %m58)))
							(tac-return '(!! sv_tyI f q r ir_tyLoad8)))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fMem) (mm1-pair? (cdr %m58))
								(mm1-null? (cdr (cdr %m58))))
							(tac-return '(!! sv_tyI f q r (ax_mp _ fev_tyMem))))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fGet) (mm1-pair? (cdr %m58))
								(mm1-null? (cdr (cdr %m58))))
							(tac-return '(!! sv_tyI f q r (ax_mp _ ir_tyGet))))
						((and (mm1-pair? %m58) (mm1-equal? (car %m58) 'ir_fAddr) (mm1-pair? (cdr %m58))
								(mm1-pair? (cdr (cdr %m58))) (mm1-null? (cdr (cdr (cdr %m58)))))
							(let* ((v (car (cdr %m58))))
								(tac-bind (fev-hyp v) (lambda (%v60) (tac-return (list '!! 'sv_tyI3 'f 'q 'r '(ax_mp _ (ax_mp _ (!! fev_tyAddr b))) %v60))))))
						(#true
							(tac-bind
								(tac-bind (mm1-pp f) (lambda (%v61) (tac-return (string-append "fev-ty: " %v61))))
								(lambda (%v62) (mm1-error %v62))))
						(else (mm1-error "match: no arm matches" %m58))))))
		(define (fev-ety f)
			(mm1-lazy
				(let ((%m65 f))
					(cond
						((and (mm1-pair? %m65) (mm1-equal? (car %m65) 'ir_eSet) (mm1-pair? (cdr %m65))
								(mm1-null? (cdr (cdr %m65))))
							(tac-return '(!! sv_etyI f q (ax_mp _ ir_tySet))))
						((and (mm1-pair? %m65) (mm1-equal? (car %m65) 'ir_eStore8) (mm1-null? (cdr %m65)))
							(tac-return '(!! sv_etyI f q ir_tyStore8)))
						(#true
							(tac-bind
								(tac-bind (mm1-pp f) (lambda (%v67) (tac-return (string-append "fev-ety: " %v67))))
								(lambda (%v68) (mm1-error %v68))))
						(else (mm1-error "match: no arm matches" %m65))))))
		(define (fev-args a k)
			(mm1-lazy
				(let ((%m73 a))
					(cond
						((and (mm1-pair? %m73) (mm1-equal? (car %m73) 'cz) (mm1-null? (cdr %m73)))
							(tac-return k))
						((and (mm1-pair? %m73) (mm1-equal? (car %m73) 'ir_pair) (mm1-pair? (cdr %m73))
								(mm1-pair? (cdr (cdr %m73))) (mm1-null? (cdr (cdr (cdr %m73)))))
							(let* ((i (car (cdr %m73))) (r (car (cdr (cdr %m73)))))
								(tac-bind (fev-n i) (lambda (%v75) (tac-bind (fev-args r k) (lambda (%v76) (tac-return (sv-arg %v75 %v76))))))))
						(#true
							(tac-bind
								(tac-bind (mm1-pp a) (lambda (%v77) (tac-return (string-append "fev-args: " %v77))))
								(lambda (%v78) (mm1-error %v78))))
						(else (mm1-error "match: no arm matches" %m73))))))
		# Type machine proof of a code literal, unfolding template definitions
		(define (fev-c b)
			(mm1-lazy
				(let ((%m97 b))
					(cond
						((and (mm1-pair? %m97) (mm1-equal? (car %m97) 'ir_op) (mm1-pair? (cdr %m97))
								(mm1-pair? (cdr (cdr %m97))) (mm1-pair? (cdr (cdr (cdr %m97))))
								(mm1-null? (cdr (cdr (cdr (cdr %m97))))))
							(let*
								((f (car (cdr %m97))) (a (car (cdr (cdr %m97)))) (k (car (cdr (cdr (cdr %m97))))))
								(tac-bind (tac-bind (tac-bind (fev-ty f) (lambda (%v99) (tac-bind (fev-c k) (lambda (%v100) (tac-return (sv-kop %v99 %v100)))))) (lambda (%v101) (fev-args a %v101))) (lambda (%v102) (tac-return (sv-op %v102))))))
						((and (mm1-pair? %m97) (mm1-equal? (car %m97) 'ir_eff) (mm1-pair? (cdr %m97))
								(mm1-pair? (cdr (cdr %m97))) (mm1-pair? (cdr (cdr (cdr %m97))))
								(mm1-null? (cdr (cdr (cdr (cdr %m97))))))
							(let*
								((f (car (cdr %m97))) (a (car (cdr (cdr %m97)))) (k (car (cdr (cdr (cdr %m97))))))
								(tac-bind (tac-bind (tac-bind (fev-ety f) (lambda (%v103) (tac-bind (fev-c k) (lambda (%v104) (tac-return (sv-keff %v103 %v104)))))) (lambda (%v105) (fev-args a %v105))) (lambda (%v106) (tac-return (sv-eff %v106))))))
						((and (mm1-pair? %m97) (mm1-equal? (car %m97) 'ir_br) (mm1-pair? (cdr %m97))
								(mm1-pair? (cdr (cdr %m97))) (mm1-pair? (cdr (cdr (cdr %m97))))
								(mm1-null? (cdr (cdr (cdr (cdr %m97))))))
							(let*
								((i (car (cdr %m97))) (k1 (car (cdr (cdr %m97)))) (k2 (car (cdr (cdr (cdr %m97))))))
								(tac-bind (tac-bind (fev-n i) (lambda (%v107) (tac-return (sv-lk %v107)))) (lambda (%v108) (tac-bind (fev-c k1) (lambda (%v109) (tac-bind (fev-c k2) (lambda (%v110) (tac-return (list 'sv_gBr '_ '_ '_ %v108 %v109 %v110))))))))))
						((and (mm1-pair? %m97) (mm1-equal? (car %m97) 'ir_jmp) (mm1-pair? (cdr %m97))
								(mm1-pair? (cdr (cdr %m97))) (mm1-null? (cdr (cdr (cdr %m97)))))
							(let* ((i (car (cdr %m97))) (a (car (cdr (cdr %m97)))))
								(tac-bind (tac-bind (tac-bind (fev-n i) (lambda (%v111) (tac-return (sv-kjmp %v111)))) (lambda (%v112) (fev-args a %v112))) (lambda (%v113) (tac-return (sv-jmp %v113))))))
						((and (mm1-pair? %m97) (mm1-equal? (car %m97) 'ir_exit) (mm1-pair? (cdr %m97))
								(mm1-null? (cdr (cdr %m97))))
							(let* ((i (car (cdr %m97))))
								(tac-bind (tac-bind (fev-n i) (lambda (%v114) (tac-return (sv-lk %v114)))) (lambda (%v115) (tac-return (list 'sv_gExit '_ %v115))))))
						((mm1-pair? %m97)
							(let* ((f (car %m97)) (args (cdr %m97)))
								(tac-bind (fev-unfold f args) (lambda (%v116) (fev-c %v116)))))
						(else (mm1-error "match: no arm matches" %m97))))))
		(define (fev-tmpl)
			(mm1-lazy
				(tac-bind
					(tac-bind (tac-bind (mm1-get-goals) (lambda (%v122) (tac-return (car %v122))))
						(lambda (%v123) (mm1-goal-type %v123)))
					(lambda (%m120)
						(cond
							((and (mm1-pair? %m120) (mm1-equal? (car %m120) 'sv_gc) (mm1-pair? (cdr %m120)) (mm1-pair? (cdr (cdr %m120))) (mm1-pair? (cdr (cdr (cdr %m120)))) (mm1-null? (cdr (cdr (cdr (cdr %m120))))))
								(let* ((b (car (cdr (cdr %m120))))) (tac-bind (fev-c b) (lambda (%v124) (fev-by %v124)))))
							(else (mm1-error "match: no arm matches" %m120)))))))
		# Setness of every continuation is reproved per step: the `call` template needs more than the default 5 s
		(define (fev-nat n) (if (= n 0) 'pZeroNat (list 'pSuccNat (fev-nat (- n 1)))))
		(define (fev-code n)
			(list 'ax_mp '(ws_natSet pZeroNat)
				(list 'ax_mp
					(list 'ax_mp '(ws_natSet pZeroNat) (list 'ax_mp (list 'ws_natSet (fev-nat n)) 'ws_prSet))
					'ws_prSet)))
		(theorem F fev_cInvS () #"ir_isSet fe_cInvoke"
			(fresh (fev-code 16)))
		(theorem F fev_cRetS () #"ir_isSet fe_cRet"
			(fresh (fev-code 17)))
		# Templates pass the type machine in every program holding the blocks they take the address of
		(theorem F fev_gTrap ((P class)) #"sv_gc P fe_tTrap fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gConst
			((bound b set) (P L R class) (hL #"ir_isSet L") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tConst L R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gGet
			((bound b set) (P I R class) (hI #"ir_isSet I") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tGet I R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gSet
			((bound b set) (P I R class) (hI #"ir_isSet I") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tSet I R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gAdd
			((bound b set) (P R class) (hR #"ir_isSet R") (hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tAdd R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gSub
			((bound b set) (P R class) (hR #"ir_isSet R") (hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tSub R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gEq
			((bound b set) (P L R class) (hL #"ir_isSet L") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tEq L R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gEqz
			((bound b set) (P L R class) (hL #"ir_isSet L") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tEqz L R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gBlock
			((bound b set) (P Kd N Bd R class) (hKd #"ir_isSet Kd") (hN #"ir_isSet N") (hBd #"ir_isSet Bd")
				(hR #"ir_isSet R") (hbBd #"E. b ir_block Bd fe_S0 b e. P")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tBlock Kd N Bd R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gBrIf
			((bound b set) (P R Br class) (hR #"ir_isSet R") (hBr #"ir_isSet Br")
				(hbR #"E. b ir_block R fe_S0 b e. P") (hbBr #"E. b ir_block Br fe_S0 b e. P"))
			#"sv_gc P (fe_tBrIf R Br) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gBrUp
			((bound b set) (P Br class) (hBr #"ir_isSet Br") (hbBr #"E. b ir_block Br fe_S0 b e. P"))
			#"sv_gc P (fe_tBrUp Br) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gRet
			((bound b set) (P class) (hbA #"E. b ir_block fe_aRet fe_S0 b e. P")
				(hbC #"E. b ir_block fe_cRet fe_S0 b e. P"))
			#"sv_gc P fe_tRet fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gBr0
			((bound b set) (P class) (hbA #"E. b ir_block fe_aRet fe_S0 b e. P")
				(hbC #"E. b ir_block fe_aCp fe_sCp b e. P"))
			#"sv_gc P fe_tBr0 fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gEnd ((bound b set) (P class) (hbA #"E. b ir_block fe_aRet fe_S0 b e. P"))
			#"sv_gc P fe_tEnd fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gCall
			((bound b set) (P Np Nl Nr C Bd R class) (hNp #"ir_isSet Np") (hNl #"ir_isSet Nl")
				(hNr #"ir_isSet Nr") (hC #"ir_isSet C") (hBd #"ir_isSet Bd") (hR #"ir_isSet R")
				(hbBd #"E. b ir_block Bd fe_S0 b e. P") (hbR #"E. b ir_block R fe_S0 b e. P")
				(hbZ #"E. b ir_block fe_aZf fe_sZf b e. P"))
			#"sv_gc P (fe_tCall Np Nl Nr C Bd R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gZf ((bound b set) (P class) (hbZ #"E. b ir_block fe_aZf fe_sZf b e. P"))
			#"sv_gc P fe_tZf fe_sZf"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gCp ((bound b set) (P class) (hbC #"E. b ir_block fe_aCp fe_sCp b e. P"))
			#"sv_gc P fe_tCp fe_sCp"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gHRet ((bound b set) (P class) (hbC #"E. b ir_block fe_aCp fe_sCp b e. P"))
			#"sv_gc P fe_tHRet fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gInvoke ((bound b set) (P class) (hbI #"E. b ir_block fe_cInvoke fe_S0 b e. P"))
			#"sv_gc P fe_tInvoke fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gLoad
			((bound b set) (P Off Z R class) (hO #"ir_isSet Off") (hZ #"ir_isSet Z") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tLoad Off Z R) fe_S0"
			(mm1-proof (fev-tmpl)))
		(theorem F fev_gStore
			((bound b set) (P Off Z R class) (hO #"ir_isSet Off") (hZ #"ir_isSet Z") (hR #"ir_isSet R")
				(hbR #"E. b ir_block R fe_S0 b e. P"))
			#"sv_gc P (fe_tStore Off Z R) fe_S0"
			(mm1-proof (fev-tmpl)))
		# The type machine depends on the program only through membership
		(theorem F fev_runP ((A B class) (c o set)) #"A = B -> (yRun A c o <-> yRun B c o)"
			(fresh '(!! exeqd t @ aneq2d bCEval)))
		(theorem F fev_stepP ((A B class) (c d set)) #"A = B -> (yStep A c d <-> yStep B c d)"
			(fresh '(!! exeqd o @ aneq1d fev_runP)))
		(theorem F fev_closedP ((A B class) (T X set)) #"A = B -> (yClosedIn A T X <-> yClosedIn B T X)"
			(fresh '(!! aleqd a @ imeq2d @ !! aleqd b @ imeq2d @ imeq1d fev_stepP)))
		(theorem F fev_reachP ((A B class) (c d set)) #"A = B -> (yReach A c d <-> yReach B c d)"
			(fresh '(!! exeqd T @ aneq2d @ !! aleqd X @ imeq2d @ imeq1d fev_closedP)))
		(theorem F fev_elP ((A P Q class)) #"P = Q -> (A e. P <-> A e. Q)"
			(fresh '(!! exeqd x @ aneq2d bCEval)))
		(theorem F fev_opTyP ((P Q class) (f q r set)) #"P = Q -> (ir_opTy P f q r <-> ir_opTy Q f q r)"
			(fresh
				'(oreqd
					(oreqd
						(oreqd
							(oreqd
								(oreqd (oreqd biidd @ !! exeqd v @ !! exeqd s @ aneq2d @ !! exeqd b fev_elP) biidd)
								biidd) biidd) biidd) biidd)))
		(theorem F fev_tstepP ((P Q class) (s d set)) #"P = Q -> (ir_tstep P s d <-> ir_tstep Q s d)"
			(fresh
				'(!! exeqd p @ !! exeqd b @ !! exeqd g @ !! exeqd q @ aneq2d @ oreqd
					(oreqd
						(oreqd biidd
							(aneq2d @ !! exeqd f @ !! exeqd k @ aneq2d @ !! exeqd r @ aneq1d fev_opTyP)) biidd)
					biidd)))
		(theorem F fev_tWP ((P Q class)) #"P = Q -> ir_tW P = ir_tW Q"
			(fresh '(mAbsCond @ !! aleqd c @ !! aleqd o @ imeq2d @ !! exeqd d @ aneq2d fev_tstepP)))
		(theorem F fev_gdP ((P Q class) (s set)) #"P = Q -> (sv_gd P s <-> sv_gd Q s)"
			(fresh '(!! aleqd d @ imeqd (Lsyl fev_reachP fev_tWP) (oreq1d @ !! exeqd y fev_tstepP))))
		(theorem F fev_gcP ((P Q B G class)) #"P = Q -> (sv_gc P B G <-> sv_gc Q B G)"
			(fresh '(!! aleqd s @ imeq2d fev_gdP)))
		(theorem F fev_validP ((P Q class)) #"P = Q -> (ir_valid P <-> ir_valid Q)"
			(fresh
				'(!! aleqd v @ !! aleqd q @ !! aleqd b @ imeqd fev_elP @ !! aleqd s @ !! aleqd z @ !! aleqd n
					@ imeq2d @ imeq2d @ imeq2d @ !! aleqd d @ imeqd (Lsyl fev_reachP fev_tWP)
					(oreq1d @ !! exeqd y fev_tstepP))))
		# A conditional block hypothesis: enlarge the program by everything when the condition fails
		(theorem F fev_liftEq ((bound x set) (P class) (H wff)) #"H -> {x | x ec. P \/ ~ H} = P"
			'(Lsyl (bi2i df_cleq) @ !! iald y @ syl5bb (clabE (oreq1d clCong)) (Lsyl bior2 notnot1)))
		(theorem F fev_lift ((bound x set) (P B G class) (H wff) (h #"sv_gc {x | x ec. P \/ ~ H} B G"))
			#"H -> sv_gc P B G"
			(fresh '(mpbid (Lsyl fev_gcP fev_liftEq) (La1i h))))
		(theorem F fev_inLift ((bound x set) (P class) (H wff) (y set))
			#"y ec. P \/ ~ H -> y ec. {x | x ec. P \/ ~ H}"
			'(bi2i (clabE (oreq1d clCong))))
		(theorem F fev_blkLift
			((bound x b set) (P R S class) (H wff) (hR #"ir_isSet R") (hS #"ir_isSet S")
				(h #"H -> E. b ir_block R S b e. P"))
			#"E. b ir_block R S b e. {x | x ec. P \/ ~ H}"
			'(cases (Lsyl (!! eximi b @ !! eximi y @ iand anl (Lsyl fev_inLift (Lsyl orl anr))) h)
				(Lmpd (La1i (!! emptySet b)) @ !! eximd b @ a1d @ Lmpd
					(La1i
						(!! sv_isE y
							(ax_mp (ax_mp ir_setIsSet (ax_mp hS ir_pairIsSet)) (ax_mp hR ir_pairIsSet)))) @ !!
					eximd y @ exp @ iand anr (Lsyl fev_inLift (Lsyl orr anl)))))
		# Conditional code
		(theorem F fev_cEq ((B B2 G class) (s set)) #"B = B2 -> (sv_c B G s <-> sv_c B2 G s)"
			(fresh '(!! exeqd p @ !! exeqd b @ !! exeqd g @ !! exeqd q @ aneq1d @ aneq1d @ aneq2d sv_eqR)))
		(theorem F fev_gcEq ((P B B2 G class)) #"B = B2 -> (sv_gc P B G <-> sv_gc P B2 G)"
			(fresh '(!! aleqd s @ imeq1d fev_cEq)))
		(theorem F fev_gIfD
			((H p wff) (P A B G class) (h1 #"H -> p -> sv_gc P A G") (h2 #"H -> ~ p -> sv_gc P B G"))
			#"H -> sv_gc P (ws_if p A B) G"
			'(casesd (exp @ mpbid (Lsyl fev_gcEq (Lsyl ir_eqcom (Lsyl ws_ifT anr))) (imp h1))
				(exp @ mpbid (Lsyl fev_gcEq (Lsyl ir_eqcom (Lsyl ws_ifF anr))) (imp h2))))
		(theorem F fev_gIf ((p wff) (P A B G class) (h1 #"p -> sv_gc P A G") (h2 #"~ p -> sv_gc P B G"))
			#"sv_gc P (ws_if p A B) G"
			'(cases (mpbid (Lsyl fev_gcEq (Lsyl ir_eqcom ws_ifT)) h1)
				(mpbid (Lsyl fev_gcEq (Lsyl ir_eqcom ws_ifF)) h2)))
		# Reachable code lists
		(theorem F fev_subAt ((M class) (c set) (bound x set))
			#"c ec. fe_sub M <-> A. x (fe_closed M x -> c es. x)"
			(fresh '(clabE @ !! aleqd x @ imeq2d elemEq)))
		(theorem F fev_subRoot ((M class) (bound d set)) #"fe_root M d -> d ec. fe_sub M"
			(fresh '(Lsyl (bi2i fev_subAt) @ !! iald x @ exp @ Lmpd anl (Lsyl eal (Lsyl anl anr)))))
		(theorem F fev_subSucc ((M class) (bound c d set)) #"c ec. fe_sub M -> fe_succ c d -> d ec. fe_sub M"
			(fresh
				'(exp @ Lsyl (bi2i fev_subAt) @ !! iald x @ exp @ Lmpd anlr
					(Lmpd (Lmpd anr (Lsyl eal (Lsyl (bi1i fev_subAt) anll)))
						(Lsyl eal (Lsyl eal (Lsyl anr anr)))))))
		# Blocks of the program
		(theorem F fev_progAt ((bound c set) (M class) (y set))
			#"y ec. fe_prog M <-> E. c (c ec. fe_sub M /\ y = ir_block c fe_S0 (fe_tmpl M c)) \/ y = ir_block fe_aEntry fe_S0 (ws_if (ws_fits M) fe_tInvoke fe_tTrap) \/ y = ir_block fe_aZf fe_sZf fe_tZf \/ y = ir_block fe_aCp fe_sCp fe_tCp \/ y = ir_block fe_aRet fe_S0 fe_tHRet"
			(fresh
				'(clabE @ oreqd
					(oreqd (oreqd (oreqd (!! exeqd c @ aneq2d sv_seteq) sv_seteq) sv_seteq) sv_seteq) sv_seteq)))
		(theorem F fev_tmplS ((M class) (c set)) #"ir_isSet (fe_tmpl M c)"
			(mm1-proof (fev-by '(fev_ifS _ _))))
		(theorem F fev_blkSub ((bound b c set) (M class))
			#"c ec. fe_sub M -> E. b ir_block c fe_S0 b e. fe_prog M"
			(mm1-proof
				(fev-by
					'(Lmpd (La1i (!! sv_isE b fev_tmplS))
						(!! eximd b
							(exp
								(Lmpd (La1i (!! sv_isE y _)) (!! eximd y (exp (iand anr (Lsyl (bi2i fev_progAt) (Lsyl orl (Lsyl orl (Lsyl orl (Lsyl orl (Lsyl (!! iex c) (iand (Lsyl anl anl) (sylc ir_eqtr anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl anr anl)))))))))))))))))))))
		# A successor or a root `R` of a reachable code has a block
		(theorem F fev_bSucc
			((bound b c d set) (M class) (R (class c)) (G (wff c)) (hR #"ir_isSet R")
				(h #"G -> d = R -> fe_succ c d") (hG #"G -> c ec. fe_sub M"))
			#"G -> E. b ir_block R fe_S0 b e. fe_prog M"
			'(!! opsUse d (La1i (!! sv_isE d hR)) @ mpbid
				(!! exeqd b @ Lsyl ir_catElCong @ sylc ir_pairEq anr (La1i mEqId)) @ Lsyl fev_blkSub @ sylc
				fev_subSucc (Lsyl hG anl) (sylc h anl anr)))
		(theorem F fev_bRoot
			((bound b d set) (M R class) (G wff) (hR #"ir_isSet R") (h #"G -> d = R -> fe_root M d"))
			#"G -> E. b ir_block R fe_S0 b e. fe_prog M"
			'(!! opsUse d (La1i (!! sv_isE d hR)) @ mpbid
				(!! exeqd b @ Lsyl ir_catElCong @ sylc ir_pairEq anr (La1i mEqId)) @ Lsyl fev_blkSub @ Lsyl
				fev_subRoot @ sylc h anl anr))
		(theorem F fev_bodyEq ((M A B class))
			#"A = B -> fe_set (ws_body (fe_fn M A)) = fe_set (ws_body (fe_fn M B))"
			(mm1-proof (tac-bind (ws-cc '(fe_set (ws_body (fe_fn M A))) 'A) (lambda (%v125) (fresh %v125)))))
		(theorem F fev_rootCall ((bound d set) (M I class) (hI #"ir_isSet I"))
			#"d = fe_set (ws_body (fe_fn M I)) -> fe_root M d"
			'(Lsyl orr @ Lmpd (La1i (!! sv_isE i hI)) @ !! eximd i @ exp @ sylc ir_eqtr anl
				(Lsyl fev_bodyEq (Lsyl ir_eqcom anr))))
		(theorem F fev_bZf ((bound b set) (M class)) #"E. b ir_block fe_aZf fe_sZf b e. fe_prog M"
			(mm1-proof (fev-by '(sv_blkIn _ _ _ (Lsyl (bi2i fev_progAt) (Lsyl orl (Lsyl orl orr)))))))
		(theorem F fev_bCp ((bound b set) (M class)) #"E. b ir_block fe_aCp fe_sCp b e. fe_prog M"
			(mm1-proof (fev-by '(sv_blkIn _ _ _ (Lsyl (bi2i fev_progAt) (Lsyl orl orr))))))
		(theorem F fev_bARet ((bound b set) (M class)) #"E. b ir_block fe_aRet fe_S0 b e. fe_prog M"
			(mm1-proof (fev-by '(sv_blkIn _ _ _ (Lsyl (bi2i fev_progAt) orr)))))
		(theorem F fev_bCRet ((bound b set) (M class)) #"E. b ir_block fe_cRet fe_S0 b e. fe_prog M"
			(mm1-proof (fev-by '(ax_mp ir_czIsSet (!! fev_bRoot b d _ (La1i (Lsyl orl orr)))))))
		(theorem F fev_bInv ((bound b set) (M class)) #"E. b ir_block fe_cInvoke fe_S0 b e. fe_prog M"
			(mm1-proof (fev-by '(ax_mp ir_czIsSet (!! fev_bRoot b d _ (La1i (Lsyl orl (Lsyl orl orl))))))))
		(define (fev-L x) (list '!! 'fev_blkLift 'x 'b '_ '_ x))
		(define (fev-S h hG) (list '!! 'fev_bSucc 'b 'c 'd '_ h hG))
		(define fev-R (fev-L (fev-S '(La1i (Lsyl orl (Lsyl orl orl))) 'anl)))
		(define (fev-lift g) (list 'exp (list '!! 'fev_lift 'x g)))
		(define (fev-cl g) (list 'La1i (list 'La1i g)))
		(define (fev-chain bs e)
			(if (mm1-null? (cdr bs)) (list 'fev_gIfD (car bs) e)
				(list 'fev_gIfD (car bs) (list 'a1d (fev-chain (cdr bs) e)))))
		(define fev-const (fev-lift (list '!! 'fev_gConst 'b '_ '_ fev-R)))
		(define (fev-block k)
			(fev-lift
				(list '!! 'fev_gBlock 'b '_ '_ '_ '_
					(fev-L
						(fev-S
							(list 'exp
								(list 'Lsyl '(Lsyl orl (Lsyl orl orr)) (list 'iand (list 'Lsyl k '(Lsyl anr anl)) 'anr)))
							'anl)) fev-R)))
		(define fev-branches
			(list (fev-cl '(!! fev_gEnd b fev_bARet)) fev-const fev-const
				(fev-lift (list '!! 'fev_gAdd 'b '_ fev-R)) (fev-lift (list '!! 'fev_gSub 'b '_ fev-R))
				(fev-lift (list '!! 'fev_gEq 'b '_ '_ fev-R)) (fev-lift (list '!! 'fev_gEq 'b '_ '_ fev-R))
				(fev-lift (list '!! 'fev_gEqz 'b '_ '_ fev-R)) (fev-lift (list '!! 'fev_gEqz 'b '_ '_ fev-R))
				(fev-lift (list '!! 'fev_gGet 'b '_ '_ fev-R)) (fev-lift (list '!! 'fev_gSet 'b '_ '_ fev-R))
				(fev-block 'orl) (fev-block 'orr)
				(list 'exp
					(list 'fev_gIfD (fev-cl '(!! fev_gBr0 b fev_bARet fev_bCp))
						(fev-lift
							(list '!! 'fev_gBrUp 'b '_
								(fev-L (fev-S '(exp (Lsyl orr (iand (iand (Lsyl anlr anl) (Lsyl anr anl)) anr))) 'anll))))))
				(fev-lift
					(list '!! 'fev_gBrIf 'b '_ '_ fev-R
						(fev-L (fev-S '(exp (Lsyl (Lsyl orl orr) (iand (Lsyl anr anl) anr))) 'anl))))
				(list 'exp
					(list 'fev_gIfD (fev-cl 'fev_gTrap)
						(list 'a1d
							(list '!! 'fev_lift 'x
								(list '!! 'fev_gCall 'b '_ '_ '_ '_ '_ '_ (fev-L '(!! fev_bRoot b d _ (La1i (!! fev_rootCall d _)))) fev-R (fev-L '(La1i fev_bZf)))))))
				(fev-cl '(!! fev_gRet b fev_bARet fev_bCRet))
				(fev-lift (list '!! 'fev_gLoad 'b '_ '_ '_ fev-R))
				(fev-lift (list '!! 'fev_gStore 'b '_ '_ '_ fev-R)) fev-const))
		# Every reachable code list has a good template
		(theorem F fev_tmplG ((bound c set) (M class))
			#"c ec. fe_sub M -> sv_gc (fe_prog M) (fe_tmpl M c) fe_S0"
			(mm1-proof (fev-by (fev-chain fev-branches (fev-cl 'fev_gTrap)))))
		(theorem F fev_tmplBox ((bound c set) (M class))
			#"sv_gc (fe_prog M) (ws_if (c ec. fe_sub M) (fe_tmpl M c) fe_tTrap) fe_S0"
			'(fev_gIf fev_tmplG (La1i fev_gTrap)))
		(theorem F fev_gEntry ((M class)) #"sv_gc (fe_prog M) (ws_if (ws_fits M) fe_tInvoke fe_tTrap) fe_S0"
			(fresh '(fev_gIf (La1i (fev_gInvoke fev_bInv)) (La1i fev_gTrap))))
		(theorem F pub fe_validProg ((M class)) #"ir_valid (fe_prog M)"
			(mm1-proof
				(fev-by
					`(ir_validI
						(sv_elE
							(syl5 (bi1i fev_progAt)
								(eord (eord (eord (eord (Lcom12 (!! eex c (Lcom12 (exp (Lsyl (sv_case _ _ _ fev_tmplBox) (sylc ir_eqtr (Lsyl ir_eqcom anl) (sylc ir_eqtr (Lsyl anr anr) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl ws_ifT (Lsyl anl anr)))))))))))) ,(sv-case 'fev_gEntry)) ,(sv-case '(fev_gZf fev_bZf))) ,(sv-case '(fev_gCp fev_bCp))) ,(sv-case '(fev_gHRet fev_bCp)))))))))
		(theorem F pub fe_valid ((M P class)) #"fe_compile M = fe_ok P -> ir_valid P"
			'(cases
				(exp @ mpbid
					(Lsyl fev_validP @ Lsyl anr @ Lsyl ws_prInj @ sylc ir_eqtr
						(Lsyl ir_eqcom (Lsyl ws_ifT anl)) anr) (La1i fe_validProg))
				(exp @ sylc absurd (La1i ws_zeroNeOne) @ Lsyl ir_eqcom @ Lsyl anl @ Lsyl ws_prInj @ sylc
					ir_eqtr (Lsyl ir_eqcom (Lsyl ws_ifF anl)) anr)))))
