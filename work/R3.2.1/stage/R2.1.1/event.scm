# Transpiled once from R3.2.1/stage/R2.1.1/event.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 event)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R2.4.1 sys event) F) R2.3.2-hello/stage/R2.4.1/sys/event:)
		(prefix (only (R2.4.1 host host) F) R2.4.1/host/host:)
		(prefix (only (R1.2.1 sets sets) F) R1.2.1/sets/sets:)
		(prefix (only (R1.2.1 bytes slice) F) R1.2.1/bytes/slice:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/event"))
		(import-unit F R2.3.2-hello/stage/R2.4.1/sys/event:F)
		(import-unit F R2.4.1/host/host:F)
		(import-unit F R1.2.1/sets/sets:F)
		(import-unit F R1.2.1/bytes/slice:F)
		(theorem F x_respNat ((B N Z D class)) #"sys_response B N Z D -> pNat Z"
			'(Lsyl (eor (anwl anll) (anwl anll)) anr))
		(theorem F x_respBound ((N Z class)) #"sys_count N Z -> (pAdd mz Z = N \/ paLT (pAdd mz Z) N)"
			'(mpbird (oreqd (Teqeqd (Dadd01 anll) (La1i mEqId)) (Lsyl word_ltCongL (Dadd01 anll))) anr))
		(theorem F x_countSlice ((B N Z class))
			#"bytes_seq B N -> sys_count N Z -> bytes_seq (bytes_slice B mz Z) Z"
			'(exp @ Lmpd (Lsyl x_respBound anr) @ Lmpd (Lsyl anll anr) @ Lmpd (La1i pZeroNat) @ Lsyl
				bytes_sliceSeq anl))
		(theorem F x_setTransfer ((C D class) (bound s set)) #"D = C -> E. s s = C -> E. s s = D"
			'(!! eximd s @ bi2d opsTag))
		(theorem F x_respSetD ((B N Z D class) (bound s set)) #"sys_response B N Z D -> E. s s = D"
			'(Lmpd anr @ eord
				(exp @ sylc (!! x_setTransfer s) anrr
					(Lsyl (!! bytes_materialize s) (sylc x_countSlice (anwl anll) anrl)))
				(La1i (Lsyl (Lcom12 (!! x_setTransfer s) (word_setOfNat pZeroNat)) anr))))
		(theorem F pub x_responseEvent ((B N Z D class) (bound e set))
			#"sys_response B N Z D -> E. e sys_writeEvent c1 B Z D e"
			'(!! sys_eventBuild e (La1i (!! word_tag1Set aux1)) (Lsyl (!! bytes_materialize aux2) anll)
				(Lsyl (!! eximi r anr) x_respNat) (!! x_respSetD aux3)))))
