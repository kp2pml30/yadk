# Stacks of the model
(define-library (backend wasm proof stack)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:)
		(prefix (only (model wasm wasm32 example hi_cert) F) model/wasm/wasm32/example/hi_cert:)
		(prefix (only (backend wasm proof certs) F) backend/wasm/proof/certs:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/stack"))
		(import-unit F backend/wasm/proof/certs:F)
		(import-unit F model/wasm/wasm32/example/hi_cert:F)
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)
		(define F (congr-lemmas F '((w32_width 1 #t) (w32_stack 1 #t) (w32_sub 2 #t))))

		(def F bwv_tys ((dummy t set)) class #"{t | t = mz \/ w32_width t}")
		(theorem F pub bwv_widthSet ((T class)) "w32_width T -> xSet T"
			`(ax_mp tru (eord (La1i (mpbird congr_xSet (La1i ,(num 32)))) (La1i (mpbird congr_xSet (La1i ,(num 64)))))))
		(theorem F bwv_tysInD ((T class) (bound t v set)) #"xSet T -> (T = mz \/ w32_width T) -> T e. {t | t = mz \/ w32_width t}"
			'(!! sx_abI t v (oreqd Teqeq1 congr_w32_width)))
		(theorem F bwv_tysIn ((T class)) "w32_width T -> T e. bwv_tys" '(sylc (!! bwv_tysInD t v) bwv_widthSet (orrd Lid)))
		(theorem F pub bwv_tysNil () "seq_of mz mz bwv_tys" 'seq_emptySeq)
		(theorem F pub bwv_tysCons ((T A N class)) #"w32_width T /\ seq_of A N bwv_tys -> seq_of (seq_cons T A) (ms N) bwv_tys"
			'(sylc ws_consSeq (Lsyl bwv_tysIn anl) anr))
		(theorem F bwv_fits ((N class)) #"pNat N /\ paLT N u10000 -> paLT N u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_stackOfD ((A N class) (bound t set)) #"seq_of A N {t | t = mz \/ w32_width t} /\ paLT N u10000 -> w32_stack A"
			`(iand (mpbird (Lsyl seq_lenCong (Lsyl ws_lenOf anl)) anl)
				(mpbird (Lsyl xBits (iand ,same (Lsyl ws_lenOf anl)))
					(sylc w32ex_bits32 (Lsyl seq_nat anl) (Lsyl bwv_fits (iand (Lsyl seq_nat anl) anr))))))
		(theorem F pub bwv_stackOf ((A N class)) #"seq_of A N bwv_tys /\ paLT N u10000 -> w32_stack A" '(!! bwv_stackOfD t))
		(theorem F pub bwv_stackSeq ((A class)) "w32_stack A -> seq_of A (w32_len A) bwv_tys" (with-dummies (t) 'anl))
		(theorem F bwv_stackVec ((A class)) "w32_stack A -> seq_of A (w32_len A) seq_univ" '(Lsyl ws_univSeq bwv_stackSeq))
		(theorem F pub bwv_catNil ((K class)) "w32_stack K -> w32_cat mz K = K" '(Lsyl ws_appEmptyL bwv_stackSeq))
		(theorem F pub bwv_catCons ((X S T class)) #"(xSet X /\ w32_stack S) /\ w32_stack T -> w32_cat (seq_cons X S) T = seq_cons X (w32_cat S T)"
			`(Lmpd (Lsyl bwv_stackVec anr) (Lmpd (Lsyl bwv_stackVec ,(pth 'anl 'anr)) (Lsyl (!! sxb_appConsS i b j k m w) (Lsyl ws_univ ,(pth 'anl 'anl))))))
		(theorem F pub bwv_popCat ((N K class)) #"w32_stack N /\ w32_stack K -> w32_pop (w32_cat N K) N K"
			(puts '((p (Lsyl w32ex_stackSet anl)))
				(λ (lf eqs) (lf '(and (and (w32_sub p N) (w32_stack K)) (= C (w32_cat p K))) `(iand (iand (Lsyl w32ex_subRefl anl) anr) ,same)))))
))
