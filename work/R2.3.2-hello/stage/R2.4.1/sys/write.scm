# Transpiled once from R2.3.2-hello/stage/R2.4.1/sys/write.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R2.4.1 sys write)
	(import (owl toplevel)
		(core file)
		(prefix (only (R2.3.2-hello stage R2.4.1 sys event) F) R2.3.2-hello/stage/R2.4.1/sys/event:)
		(prefix (only (R2.3.2-hello stage R2.4.1 sysmem physical) F) R2.3.2-hello/stage/R2.4.1/sysmem/physical:)
		(prefix (only (model linux host contract) F) model/linux/host/contract:)
		(prefix (only (logic bytes sets) F) logic/bytes/sets:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R2.4.1/sys/write"))
		(import-unit F R2.3.2-hello/stage/R2.4.1/sys/event:F)
		(import-unit F R2.3.2-hello/stage/R2.4.1/sysmem/physical:F)
		(import-unit F model/linux/host/contract:F)
		(import-unit F logic/bytes/sets:F)
		(def F sys_write1 ((s h a n s2 set) (B R D class) (e set)) wff
			#"sys_request s h a n B /\ sys_response B n R D /\ s2 =s s /\ sys_writeEvent c1 B R D e")
		(theorem F pub sys_preservesWorld ((s h a n s2 set) (B R D class) (e set))
			#"sys_write1 s h a n s2 B R D e -> s2 =s s"
			'anlr)
		(theorem F sys_natIsSet ((R class)) #"pNat R -> sys_isSet R"
			'(!! eximi x anr))
		(theorem F pub sys_returning ((s h a n set) (B R D class) (bound e set))
			#"sys_request s h a n B -> sys_response B n R D -> E. e sys_write1 s h a n s B R D e"
			'(exp @ Lmpd
				(!! sys_eventBuild e (La1i (!! word_tag1Set aux1))
					(Lsyl (!! bytes_materialize aux2) (Lsyl sys_requestSeq anl))
					(Lsyl sys_natIsSet (Lsyl sys_resultNat anr))
					(Lsyl (eori (!! bytes_materialize aux3) (!! bytes_materialize aux4)) (Lsyl sys_deliverySeq anr))) @ !!
				eximd e @ exp @ iand (iand (iand anll anlr) eqidd) anr))
		(theorem F pub sys_decodeWrite ((s h a n s2 e set) (B R D F X V P class))
			#"sys_write1 s h a n s2 B R D e -> sys_writeEvent F X V P e -> (c1 = F /\ B = X /\ R = V /\ D = P)"
			'(Lsyl sys_eventInject anr))
		(theorem F pub sys_deliveredMemory ((s h a n s2 e set) (B R D class) (bound i b m set))
			#"sys_write1 s h a n s2 B R D e -> bytes_at D i b -> E. m (sys_mem s h m /\ sys_read m a i b)"
			'(exp @ sylc sys_requestAt (Lsyl an3l anl) (sylc sys_deliveredAt (Lsyl anllr anl) anr)))
		(theorem F pub sys_writeWrongByte ((s h a n s2 e set) (B R D class) (bound i b c set))
			#"sys_write1 s h a n s2 B R D e -> bytes_at B i b -> ~ c =s b -> ~ bytes_at D i c"
			'(exp @ con3d @ exp @ Lmpd anlr @ sylc bytes_unique (Lsyl sys_requestSeq (Lsyl an3l anll))
				(sylc sys_deliveredAt (Lsyl anllr anll) anr)))))
