# Transpiled once from R1.2.1/sets/sets.mm1 at b4bcc39179ce; this is the source
(define-library (logic bytes sets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic bytes seq) F) logic/bytes/seq:)
		(prefix (only (logic nat infinity identify) F) logic/nat/infinity/identify:)
		(prefix (only (logic nat pairfun) F) logic/nat/pairfun:))
	(export F)
	(begin
		(define F (unit "logic/bytes/sets"))
		(import-unit F logic/bytes/seq:F)
		(import-unit F logic/nat/infinity/identify:F)
		(import-unit F logic/nat/pairfun:F)
		(theorem F bsShape ((B N class) (bound t i b set)) #"bytes_seq B N -> t ec. B -> E. i E. b zOp i b t"
			(with-dummies (aux1) '(Lsyl (!! eal t) an3lr)))
		(theorem F bsBound ((B N class) (bound i b set))
			#"bytes_seq B N -> bytes_at B i b -> word_below N i /\ word_below word_mod8 b"
			(with-dummies (aux1 aux2) '(Lsyl (!! eal b) @ Lsyl (!! eal i) anlr)))
		(theorem F bsEdge ((B class) (i b set) (bound t set)) #"(zOp i b t /\ t ec. B) -> bytes_at B i b"
			'(!! iex t))
		(theorem F bsPowerAt ((O P set) (bound u set)) #"iPowerBound O P -> iSubset u O -> u es. P"
			'(!! eal u))
		(theorem F bsUp
			((bound u set) (G (wff u)) (O P a b set) (pw #"G -> iPowerBound O P") (ha #"G -> a es. O")
				(hb #"G -> b es. O") (hu #"G -> upair a b u"))
			#"G -> u es. P"
			'(Lmpd
				(!! iald k @ syld (Lsyl (bi1d (!! eal k)) hu) @ eord (Lsyl (Lcom12 memberFlip) ha)
					(Lsyl (Lcom12 memberFlip) hb)) (Lsyl bsPowerAt pw)))
		(theorem F bsOp
			((bound t set) (G (wff t)) (O P Q i b set) (p #"G -> iPowerBound O P") (q #"G -> iPowerBound P Q")
				(hi #"G -> i es. O") (hb #"G -> b es. O"))
			#"G -> zOp i b t -> t es. Q"
			'(Lcom12 @ !! eex u @ !! eex v @ Lcom12 @ exp @ bsUp (Lsyl q anl)
				(bsUp (Lsyl p anl) (Lsyl hi anl) (Lsyl hi anl) (Lsyl anll anr))
				(bsUp (Lsyl p anl) (Lsyl hi anl) (Lsyl hb anl) (Lsyl anlr anr)) anrr))
		(theorem F bsMemberD
			((bound t set) (G (wff t)) (B N class) (O P Q set) (hs #"G -> bytes_seq B N")
				(om #"G -> zOmega O") (p #"G -> iPowerBound O P") (q #"G -> iPowerBound P Q")
				(hm #"G -> t ec. B"))
			#"G -> t es. Q"
			'(Lmpd (sylc (!! bsShape t i b) hs hm) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ Lmpd
				anr @ bsOp (Lsyl p anl) (Lsyl q anl)
				(mpbird (Lsyl (!! omegaFinite i) (Lsyl om anl))
					(Lsyl anll (sylc bsBound (Lsyl hs anl) (Lsyl bsEdge (iand anr (Lsyl hm anl))))))
				(mpbird (Lsyl (!! omegaFinite b) (Lsyl om anl))
					(Lsyl anrl (sylc bsBound (Lsyl hs anl) (Lsyl bsEdge (iand anr (Lsyl hm anl))))))))
		(def F local bsInside ((B class) (Q set) (dummy t set)) wff #"A. t (t ec. B -> t es. Q)")
		(def F local bsCut ((B class) (Q s set) (dummy t set)) wff #"A. t (t es. s <-> t es. Q /\ t ec. B)")
		(theorem F bsCutEq ((B class) (Q s set)) #"bsInside B Q -> bsCut B Q s -> s = B"
			'(exp @ !! iald t @ syl5bb mMember @ bitrd (Lsyl (!! eal t) anr)
				(Lsyl bian1a (Lsyl (!! eal t) anl))))
		(theorem F bsSep ((B class) (Q set) (bound s t set)) #"(A. t (t ec. B -> t es. Q)) -> E. s s = B"
			'(mpi (! separate Q s t (welc t B)) (!! eximd s bsCutEq)))
		(theorem F pub bytes_materialize ((B N class) (bound s set)) #"bytes_seq B N -> E. s s = B"
			'(!! eex O
				(!! eex P
					(!! eex Q
						(exp @ exp @ exp @ Lsyl (!! bsSep s t) @ !! iald t @ exp @ bsMemberD anlr anllr
							an3lr an4l anr) (!! powerBound Q)) (!! powerBound P)) (!! omegaExists O)))
		(theorem F bsAtMember ((B class) (i b t set)) #"zOp i b t -> bytes_at B i b -> t ec. B"
			'(Lcom12 @ !! eex v @ exp @ sylc ax_8b (sylc opUnique anll anr) anlr))
		(def F local bsAgrees ((A B class) (dummy b i set)) wff
			#"A. i A. b (bytes_at A i b <-> bytes_at B i b)")
		(theorem F bsAgreesAt ((A B class) (bound i b set))
			#"bsAgrees A B -> (bytes_at A i b <-> bytes_at B i b)"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F bsAgreesCom ((A B class)) #"bsAgrees A B -> bsAgrees B A"
			'(!! iald i @ !! iald b @ bicomd bsAgreesAt))
		(theorem F bsIncl
			((bound t set) (G (wff t)) (A N B class) (h #"G -> bytes_seq A N") (ag #"G -> bsAgrees A B")
				(hm #"G -> t ec. A"))
			#"G -> t ec. B"
			'(Lmpd (sylc (!! bsShape t i b) h hm) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ sylc
				bsAtMember anr
				(mpbid (Lsyl bsAgreesAt (Lsyl ag anl)) (Lsyl bsEdge (iand anr (Lsyl hm anl))))))
		(theorem F pub bytes_ext ((A N B M class) (bound i b set))
			#"bytes_seq A N -> bytes_seq B M -> (A. i A. b (bytes_at A i b <-> bytes_at B i b)) -> A = B"
			'(exp @ exp @ !! iald t @ ibid (exp @ bsIncl an3l anlr anr)
				(exp @ bsIncl anllr (Lsyl bsAgreesCom anlr) anr)))))
