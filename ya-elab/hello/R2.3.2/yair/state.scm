# Transpiled from R2.3.2/yair/state.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.3.2 yair state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.3.2 yair mem) F) R2.3.2/yair/mem:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/state.mm1"))
		(import-unit F R2.3.2/yair/mem:F)
		# A world is a pair of separate handle banks. Lookup rejects an ambiguous handle.
		(def F state_at ((g h v set) (dummy u set)) wff #"yByte g h v /\ A. u (yByte g h u -> u =s v)")
		(def F state_mem ((s h m set) (dummy g t set)) wff #"E. g E. t (zOp g t s /\ state_at g h m)")
		(def F state_table ((s h m set) (dummy g t set)) wff #"E. g E. t (zOp g t s /\ state_at t h m)")
		(def F state_readable ((V N class) (s h a k set) (dummy m set)) wff
			#"E. m (state_mem s h m /\ yReadable V N m a k)")
		(def F state_loadV ((V N W class) (s h a k x set) (dummy m set)) wff
			#"E. m (state_mem s h m /\ yLoadV V N W m a k x)")
		(def F state_load ((V N W K class) (o s h a set) (bound x set) (C (wff x)) (dummy k set)) wff
			#"yRes o (E. k (wNum V N K k /\ state_readable V N s h a k)) x (E. k (wNum V N K k /\ state_loadV V N W s h a k x)) C")
		(theorem F state_atCongH ((g h h2 m set)) #"h =s h2 -> (state_at g h m <-> state_at g h2 m)"
			(fresh '(aneqd byteCongQ @ !! aleqd u @ imeq1d byteCongQ)))
		(theorem F state_atCongM ((g h m m2 set)) #"m =s m2 -> (state_at g h m <-> state_at g h m2)"
			(fresh '(aneqd byteCongB @ !! aleqd u @ imeq2d eqeq2)))
		(theorem F state_atCongG ((g g2 h m set)) #"g =s g2 -> (state_at g h m <-> state_at g2 h m)"
			(fresh '(aneqd byteCongH @ !! aleqd u @ imeq1d byteCongH)))
		(theorem F state_memCongS ((s s2 h m set)) #"s =s s2 -> (state_mem s h m <-> state_mem s2 h m)"
			(fresh '(!! exeqd g @ !! exeqd t @ aneq1d opCongP)))
		(theorem F state_memCongH ((s h h2 m set)) #"h =s h2 -> (state_mem s h m <-> state_mem s h2 m)"
			(fresh '(!! exeqd g @ !! exeqd t @ aneq2d state_atCongH)))
		(theorem F state_memCongM ((s h m m2 set)) #"m =s m2 -> (state_mem s h m <-> state_mem s h m2)"
			(fresh '(!! exeqd g @ !! exeqd t @ aneq2d state_atCongM)))
		(theorem F state_singleAt ((h m p g set)) #"zOp h m p -> upair p p g -> state_at g h m"
			(fresh
				'(exp @ iand
					(!! put t @ exp @ iand (mpbird (Lsyl opCongP anl) anrl)
						(sylc memberFlip anl (Lsyl upLeft anrr)))
					(!! iald u @ Lcom12 @ !! eex t @ exp @ Lsyl anr @ sylc opInject
						(mpbid (Lsyl opCongP (Lsyl (bi1i oridm) @ mpbid (Lsyl upAt anrr) anlr)) anll) anrl))))
		(theorem F state_memFrom ((g t s h m set)) #"zOp g t s -> state_at g h m -> state_mem s h m"
			(fresh
				'(exp @ !! put a @ exp @ !! put b @ exp @ iand
					(mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongA anrl) (Lsyl anl anrr)))
					(mpbird (Lsyl state_atCongG anrl) (Lsyl anr anrr)))))
		(theorem F pub state_memExists ((h m set) (bound s set)) #"E. s state_mem s h m"
			(fresh
				'(!! eex p
					(!! eex g
						(Lcom12 @ syl6 (mpi (! orderedPairExists g g s) @ !! eximd s @ Lcom12 state_memFrom)
							state_singleAt) (!! pairExists g)) (!! orderedPairExists p))))))
