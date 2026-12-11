# Transpiled once from R2.3.2-hello/stage/R2.4.1/sys/event.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R2.4.1 sys event)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 model) F) R2.3.2-hello/stage/R1.1.1/model:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R2.4.1/sys/event"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/model:F)
		(def F sys_tail ((b r d t set) (dummy v set)) wff #"E. v (zOp r d v /\ zOp b v t)")
		(def F sys_record ((f b r d e set) (dummy t set)) wff #"E. t (sys_tail b r d t /\ zOp f t e)")
		(def F sys_writeEvent ((F B R D class) (e set) (dummy b d f r set)) wff
			#"E. f E. b E. r E. d ((f = F /\ b = B /\ r = R /\ d = D) /\ sys_record f b r d e)")
		(theorem F sys_tailIntro ((b r d v t set)) #"zOp r d v -> zOp b v t -> sys_tail b r d t"
			(fresh
				'(exp @ !! put j @ exp @ iand (mpbird (Lsyl opCongP anl) anrl)
					(mpbird (Lsyl opCongB anl) anrr))))
		(theorem F sys_tailExists ((b r d set) (bound t set)) #"E. t sys_tail b r d t"
			(fresh
				'(!! eex v (mpi (!! orderedPairExists t) @ !! eximd t sys_tailIntro) (!! orderedPairExists v))))
		(theorem F sys_recordIntro ((f b r d t e set))
			#"sys_tail b r d t -> zOp f t e -> sys_record f b r d e"
			(fresh
				'(exp @ !! put j @ exp @ iand (mpbird (Lsyl (!! exeqd v @ aneq2d opCongP) anl) anrl)
					(mpbird (Lsyl opCongB anl) anrr))))
		(theorem F sys_recordExists ((f b r d set) (bound e set)) #"E. e sys_record f b r d e"
			(fresh
				'(!! eex t (mpi (!! orderedPairExists e) @ !! eximd e sys_recordIntro) (!! sys_tailExists t))))
		(theorem F sys_pack ((bound f b r d set) (F B R D class) (e set))
			#"f = F /\ b = B /\ r = R /\ d = D /\ sys_record f b r d e -> sys_writeEvent F B R D e"
			'(Lsyl (!! iex f) @ Lsyl (!! iex b) @ Lsyl (!! iex r) (!! iex d)))
		(theorem F sys_withSets
			((bound e f b r d set) (G (wff f b r d)) (F B R D class)
				(eq #"G -> (f = F /\ b = B /\ r = R /\ d = D)"))
			#"G -> E. e sys_writeEvent F B R D e"
			'(mpi (!! sys_recordExists e) @ !! eximd e @ exp @ Lsyl (!! sys_pack f b r d) @ iand (anwl eq) anr))
		(def F local sys_isSet ((A class) (dummy x set)) wff #"E. x x = A")
		(theorem F sys_eventBuild
			((G wff) (F B R D class) (bound e set) (hf #"G -> sys_isSet F") (hb #"G -> sys_isSet B")
				(hr #"G -> sys_isSet R") (hd #"G -> sys_isSet D"))
			#"G -> E. e sys_writeEvent F B R D e"
			(fresh
				'(!! opsUse f hf @ !! opsUse b (anwl hb) @ !! opsUse r (anwll hr) @ !! opsUse d (anw3l hd) @
					!! sys_withSets e f b r d (iand (iand (iand an3lr anllr) anlr) anr))))
		(theorem F sys_pairEqD
			((G wff) (a b c d p q set) (eq #"G -> p =s q") (l #"G -> zOp a b p") (r #"G -> zOp c d q"))
			#"G -> (a =s c /\ b =s d)"
			'(sylc opInject l (mpbird (Lsyl opCongP eq) r)))
		(theorem F sys_tailLast
			((G wff) (b c r s d f v w set) (outer #"G -> (b =s c /\ v =s w)") (left #"G -> zOp r d v")
				(right #"G -> zOp s f w"))
			#"G -> (b =s c /\ r =s s /\ d =s f)"
			'(iand (iand (anld outer) (anld (sys_pairEqD (anrd outer) left right)))
				(anrd (sys_pairEqD (anrd outer) left right))))
		(theorem F sys_tailEqD
			((G wff) (b c r s d f t u set) (eq #"G -> t =s u") (l #"G -> sys_tail b r d t")
				(j #"G -> sys_tail c s f u"))
			#"G -> (b =s c /\ r =s s /\ d =s f)"
			(fresh
				'(!! opsUse v l @ !! opsUse w (anwl j) @ sys_tailLast
					(sys_pairEqD (anwll eq) (anwl anrr) anrr) (anwl anrl) anrl)))
		(theorem F sys_allFields
			((G wff) (f j b c r s d h e v set) (outer #"G -> (f =s j /\ e =s v)")
				(t1 #"G -> sys_tail b r d e") (t2 #"G -> sys_tail c s h v"))
			#"G -> (f =s j /\ b =s c /\ r =s s /\ d =s h)"
			'(iand
				(iand (iand (anld outer) (Lsyl anll (sys_tailEqD (anrd outer) t1 t2)))
					(Lsyl anlr (sys_tailEqD (anrd outer) t1 t2))) (anrd (sys_tailEqD (anrd outer) t1 t2))))
		(theorem F sys_recordEqD
			((G wff) (f j b c r s d h e set) (p #"G -> sys_record f b r d e") (q #"G -> sys_record j c s h e"))
			#"G -> (f =s j /\ b =s c /\ r =s s /\ d =s h)"
			(fresh
				'(!! opsUse t p @ !! opsUse u (anwl q) @ sys_allFields (sylc opInject (anwl anrr) anrr)
					(anwl anrl) anrl)))
		(theorem F sys_useEvent
			((G Q wff) (F B R D class) (e set) (bound f b r d set) (h #"G -> sys_writeEvent F B R D e")
				(k #"(G /\ (f = F /\ b = B /\ r = R /\ d = D /\ sys_record f b r d e)) -> Q"))
			#"G -> Q"
			'(Lmpd h @ !! opsElim f @ !! opsElim b @ !! opsElim r @ !! opsElim d @ exp k))
		(theorem F sys_labelEq
			((G wff) (F B R D J C S E class) (f b r d j c s u set)
				(a #"G -> (f = F /\ b = B /\ r = R /\ d = D)") (z #"G -> (j = J /\ c = C /\ s = S /\ u = E)")
				(q #"G -> (f =s j /\ b =s c /\ r =s s /\ d =s u)"))
			#"G -> (F = J /\ B = C /\ R = S /\ D = E)"
			'(iand
				(iand
					(iand (opsLabels (Lsyl an3l a) (Lsyl an3l z) (Lsyl an3l q))
						(opsLabels (Lsyl anllr a) (Lsyl anllr z) (Lsyl anllr q)))
					(opsLabels (Lsyl anlr a) (Lsyl anlr z) (Lsyl anlr q)))
				(opsLabels (anrd a) (anrd z) (anrd q))))
		(theorem F pub sys_eventInject ((F B R D J C S E class) (v set))
			#"sys_writeEvent F B R D v -> sys_writeEvent J C S E v -> (F = J /\ B = C /\ R = S /\ D = E)"
			(fresh
				'(exp @ !! sys_useEvent f b r d anl @ !! sys_useEvent j c s u anlr @ sys_labelEq (anwl anrl)
					anrl (sys_recordEqD (anwl anrr) anrr))))))
