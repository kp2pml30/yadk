# Transpiled once from R2.2-zf.2a/cycle/laps.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended cycle laps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended path path) F) model/wasm/extended/path/path:)
		(only (model wasm core cong) ws-cw))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/cycle/laps"))
		(import-unit F model/wasm/extended/path/path:F)
		(theorem F ws_stepsCongK ((M B K K2 S T class))
			#"K = K2 -> (ws_steps M B K S T <-> ws_steps M B K2 S T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'K))))
		(theorem F ws_twoNat () #"pNat (ms (ms mz))"
			'(pSuccNat @ pSuccNat pZeroNat))
		(theorem F ws_twoStep ((K Y class))
			#"pNat K -> pNat Y -> pAdd K (pMul (ms (ms mz)) (ms Y)) = ms (ms (pAdd K (pMul (ms (ms mz)) Y)))"
			'(exp @ mEqTrd
				(Taddeq2d @ mEqTrd (sylc pMulS (La1i ws_twoNat) anr)
					(Dadd22 (sylc pMulNat (La1i ws_twoNat) anr))) @ mEqTrd
				(sylc pAddS anl (Lsyl pSuccNat (sylc pMulNat (La1i ws_twoNat) anr)))
				(Tsuceqd (sylc pAddS anl (sylc pMulNat (La1i ws_twoNat) anr)))))
		# Laps after a prefix: two edges `A -> C -> A` extend a `K`-edge path to `A` by `2 * N` edges, for every natural `N`
		(theorem F pub ws_cyLapsFrom
			((M B K S A C N class) (hp #"ws_steps M B K S A") (h1 #"ws_step M B A C") (h2 #"ws_step M B C A")
				(sa #"ws_isSet A") (sc #"ws_isSet C"))
			#"pNat N -> ws_steps M B (pAdd K (pMul (ms (ms mz)) N)) S A"
			'(!! interpInd aux1 aux2 (Lsyl ws_stepsCongK (Lsyl Taddeq2 Tmuleq2))
				(Lsyl ws_stepsCongK (Lsyl Taddeq2 Tmuleq2)) (Lsyl ws_stepsCongK (Lsyl Taddeq2 Tmuleq2))
				(Lsyl ws_stepsCongK (Lsyl Taddeq2 Tmuleq2))
				(mpbir (ws_stepsCongK (mEqTr (Taddeq2 (pMul0 ws_twoNat)) (pAdd0 (ws_stepsNat hp)))) hp)
				(exp @ mpbird (Lsyl ws_stepsCongK (Lsyl (ws_twoStep (ws_stepsNat hp)) anl)) @ Lmpd
					(La1i sa) @ sylc ws_stepsNext (Lmpd (La1i sc) @ sylc ws_stepsNext anr (La1i h1))
					(La1i h2))))
		# Pump: two edges `A -> C -> A` give a path of exactly `2 * N` genuine edges from `A` back to `A`, for every natural `N`
		(theorem F pub ws_cyPump
			((M B A C N class) (h1 #"ws_step M B A C") (h2 #"ws_step M B C A") (sa #"ws_isSet A")
				(sc #"ws_isSet C"))
			#"pNat N -> ws_steps M B (pMul (ms (ms mz)) N) A A"
			'(mpbid (Lsyl ws_stepsCongK (Dadd01 (sylc pMulNat (La1i ws_twoNat) Lid)))
				(ws_cyLapsFrom (ws_stepsRefl sa) h1 h2 sa sc)))))
