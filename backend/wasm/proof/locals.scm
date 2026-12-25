# The names of the bottom as locals of the module
(define-library (backend wasm proof locals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof masks) F) backend/wasm/proof/masks:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/locals"))
		(import-unit F backend/wasm/proof/masks:F)

		(define (curried f . ps) (fold (λ (f p) `(Lmpd ,p ,f)) `(Lsyl ,f ,(car ps)) (cdr ps)))
		(theorem F bwd_slotNum ((L H class) (bound i v x set)) #"bwd_locals L H -> bytes_at L i v -> E. x w32_valRel v u40 x"
			(named `(Lsyl (Lsyl (!! eal v) (!! eal i)) ,(pth 'anl 'anr))))
		(theorem F bwd_nameHas ((L H class) (bound y t v set)) #"bwd_locals L H -> yb_at H y t v -> w32_hasAt L y (w32_val u40 v)"
			(named '(Lsyl (Lsyl (!! eal v) (Lsyl (!! eal t) (!! eal y))) anr)))
		(theorem F pub bwd_localAny ((L H Y class) (bound x set)) #"bwd_locals L H /\ (pNat Y /\ paLT Y u1000) -> E. x w32_numAt L Y u40 x"
			(let ((eq '(Lsyl anr anr)))
				(named `(!! opsUseNat y ,first
					(!! opsUse b ,(curried '(!! seq_total b) (pth (up 1) 'anl 'anl 'anl) `(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL ,eq) (Lsyl ,rest anl))))
						(Lmpd ,(curried '(!! bwd_slotNum y b x) (pth (up 2) 'anl) 'anr) (!! eximd x (exp (iand (Lsyl anl anr)
							(Lsyl (!! iex y) (Lsyl (!! iex b) (iand (iand (Lsyl ,eq ,(up 2)) (Lsyl anr anr)) (Lsyl anr anl)))))))))))))
		(theorem F bwd_hasBits ((L H Y class) (v set)) #"bwd_locals L H /\ w32_hasAt L Y (w32_val u40 v) -> yb_bits u40 v"
			(let ((is `(Lsyl anr (xInjD (xSetN bwd_nat40) ,V (xSetN bwd_nat40) ,V (mEqTrd (opsSym (Lsyl anr anr)) (Lsyl ,(item 'anr 1 3) anl))))))
				(named (ex '(i b) `(!! opsUse x ,(curried '(!! bwd_slotNum i b x) 'anl (item 'anr 2 3))
					(mpbid (Lsyl xBits (iand ,same ,is)) (Lsyl anr (Lsyl anl anr))))))))
		(theorem F bwd_atEq ((H A B C D E G class)) #"A = B /\ (C = D /\ E = G) -> (yb_at H A C E <-> yb_at H B D G)" (proof (by congr)))
		(theorem F bwd_numAtEq ((L A B C D class)) #"A = B /\ C = D -> (w32_numAt L A u40 C <-> w32_numAt L B u40 D)" (proof (by congr)))
		(theorem F bwd_localS ((L H class) (bound y t v set)) #"bwd_locals L H /\ yb_at H y t v -> w32_numAt L y u40 v"
			(let ((has '(sylc (!! bwd_nameHas y t v) anl anr)))
				`(iand (iand (La1i (orr mEqId)) (Lsyl bwd_hasBits (iand anl ,has))) ,has)))
		(theorem F pub bwd_localAt ((L H Y T V class))
			#"(bwd_locals L H /\ (ws_isSet Y /\ (ws_isSet T /\ ws_isSet V))) /\ yb_at H Y T V -> w32_numAt L Y u40 V"
			(let ((sets (pth 'anl 'anr)))
				(named `(!! opsUse y ,(pth sets 'anl) (!! opsUse t (Lsyl ,(pth sets 'anr 'anl) anl) (!! opsUse v (Lsyl ,(pth sets 'anr 'anr) ,(up 2))
					(mpbid (Lsyl bwd_numAtEq (iand ,(at 3 1) ,(at 3 3)))
						(Lsyl (!! bwd_localS y t v) (iand ,(pth (up 3) 'anl 'anl) (mpbird (Lsyl bwd_atEq (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl anr ,(up 3))))))))))))
		(theorem F pub bwd_doesName ((M F X B K V L R H A S class))
			(string-append #"((sx_isNat A /\ paLT (natv A) u1000) /\ (bwd_locals L H /\ yb_bits u40 S)) /\ "
				#"(w32_vec V /\ bwd_does M F X B K V (w32_put L (natv A) (w32_val u40 S)) R) -> bwd_does M F X B (bw_set A K) (seq_cons (w32_val u40 S) V) L R")
			(let ((name (pth 'anl 'anl)))
				(named `(!! opsUse x (Lsyl (!! bwd_localAny x) (iand ,(pth 'anl 'anr 'anl) (iand (Lsyl natvNat ,(pth name 'anl)) ,(pth name 'anr))))
					(Lsyl bwd_doesSet (iand (iand (Lsyl ,name anl) (iand (Lsyl ,(pth 'anl 'anr 'anr) anl) anr)) (Lsyl anr anl)))))))
	))
