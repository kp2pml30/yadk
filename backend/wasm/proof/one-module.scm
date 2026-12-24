# A file is at most 1 module
(define-library (backend wasm proof one-module)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source once) grows)
		(backend wasm proof items)
		(prefix (only (backend wasm proof items) F) backend/wasm/proof/items:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/one-module"))
		(import-unit F backend/wasm/proof/items:F)

		# -- Instructions up to `else` or `end`. The 1st octet of an instruction is none of `if`, `else` and `end`
		(define F
			(fold (λ (u n) (add u (sm "woNot" n) '((o p q r a set) (B class))
						(string-append #"((x_seq o /\ woInstr o a p) /\ wb_byte r B q) /\ (o = r /\ B = " (literal n) ") -> mz = u1")
						'(:steps (by decide woByteOnce))))
				F '(4 5 11)))
		(theorem F woBytesC ((A B N S T class)) #"A = B /\ S = T -> bytes_cat A N S = bytes_cat B N T" (proof (by congr)))
		(theorem F woSetCons ((X S class) (hx #"xSet X") (hs #"xSet S")) #"xSet (seq_cons X S)"
			(closed '(!! opsUse a (La1i (xOneSet hx)) (!! opsUse b (La1i hs) (mpbid (Lsyl woSetC (Lsyl woBytesC (iand anlr anr))) (La1i woCatSetS))))))
		(def F local woEnds ((Z class)) wff #"Z = wb_else \/ Z = wb_end")
		(def F local woCode ((i y set) (dummy z o c p q r s t a b d set)) wff
			(flat #"E. z E. o E. c E. p (y = pr z (pr o (pr c p)) /\ (
				woEnds z /\ (wb_byte o z p /\ c = mz) \/
				E. a E. q E. d ((wb_instr o a q /\ pr z (pr q (pr d p)) e. i) /\ c = seq_cons a d) \/
				E. q E. r E. s E. t E. a E. b E. d (((wb_byte o u4 q /\ wb_byte q u40 r) /\
					(pr wb_else (pr r (pr a s)) e. i /\ (pr wb_end (pr s (pr b t)) e. i /\ pr z (pr t (pr d p)) e. i))) /\
					c = seq_cons (w32_if (w32_sig mz mz) a b) d)))"))
		(theorem F woCodeC ((i y j x set)) #"i = j /\ y = x -> (woCode i y <-> woCode j x)" (proof (by congr)))
		(theorem F woCodeAt ((i y set)) #"iterEdge i y wb_codeRule <-> woCode i y" (with-dummies ,(spares 11) (step-at 'woCodeC)))
		(theorem F woConsC ((X Y S T class)) #"X = Y /\ S = T -> seq_cons X S = seq_cons Y T" (proof (by congr)))
		(theorem F woCodeMore ((r s y set) (bound z set)) (more-of "woCode") (proof (by decide wb_instr wb_byte woEnds (sets woSetCons))))
		(theorem F woCodeMono () #"sx_mono wb_codeRule" (grows 'woCodeAt '(!! woCodeMore z)))
		(define F
			(fold (λ (u n) (add u (sm "woFirst" n) '((o p q r t a set) (B class))
						(string-append #"((x_seq t /\ wb_instr o a p) /\ wb_byte r B q) /\ ((t = o /\ o = r) /\ B = " (literal n) ") -> mz = u1")
						`(Lsyl ,(sm "woNot" n) (iand
							(iand (iand (mpbid (Lsyl woSeqC ,(fst (fst 'anr))) ,(fst (fst 'anl))) (Lsyl woInstrTo ,(snd (fst 'anl)))) ,(snd 'anl))
							(iand ,(snd (fst 'anr)) ,(snd 'anr))))))
				F '(4 5 11)))
		(theorem F woFirstEnd ((o p q r t a set) (B class)) #"((x_seq t /\ wb_instr o a p) /\ (wb_byte r B q /\ woEnds B)) /\ (t = o /\ o = r) -> mz = u1"
			(let ((by (λ (n) `(Lsyl ,(sm "woFirst" n) (iand (iand ,(fst (fst (up 1))) ,(fst (snd (fst (up 1))))) (iand ,(snd (up 1)) anr))))))
				(cases* (snd (snd (fst 'Lid))) (by 5) (by 11))))
		(theorem F woNotEnd ((Z class)) #"woEnds Z /\ Z = u4 -> mz = u1" (proof (by decide)))
		(theorem F woStepRest ((a o s p set)) #"(x_seq o /\ wb_instr s a p) /\ o = s -> x_seq p" '(Lsyl woInstrRestS (ax_mp (ax_mp woInstrTo anim2) anim1)))
		(theorem F woStepOnce ((a b o r s p q set)) #"(x_seq o /\ (wb_instr r a p /\ wb_instr s b q)) /\ (o = r /\ o = s) -> a = b /\ p = q"
			'(Lsyl woInstrOnceS (ax_mp (ax_mp (anim woInstrTo woInstrTo) anim2) anim1)))
		(theorem F woCodeRest ((R M class) (i y set) (bound k o v p z set)) (rest-of "" "woCode")
			(proof (by decide woByteRest woStepRest woUseRestE (same woSeqC) (sets woSetCons))))
		(theorem F woCodeSame ((R class) (i j y x set) (bound k o v p w q z u set)) (same-of "" "woCode")
			(proof (by decide woByteOnce woByteRest woStepRest woStepOnce woFirst4 woFirstEnd woNotEnd woUseRestE woUse (same woConsC) (sets woSetCons))))
		(theorem F woCodeOnce ((Y class)) #"sx_ind wb_codeRule Y -> Y e. loWith woRests wb_codeRule woSames"
			(once (λ (p) p) 'woCodeMono 'woCodeAt 'woCodeRest 'woCodeSame))
		(theorem F woCodeOk () #"woIndOk wb_codeRule" '(!! ax_gen y (Lsyl sx_elAt woCodeOnce)))
		(define F (derived F "woExpr" #"wb_expr O X P" 'woCodeOk (num-set 11)))
		))
