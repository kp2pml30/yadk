# Transpiled once from R2.3.2/yair/storeProgram.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair storeProgram)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair storeRead) F) R2.3.2/yair/storeRead:)
		(prefix (only (R2.3.2 yair progress) F) R2.3.2/yair/progress:)
		(only (R2.3.2 yair slots) pj pjL))
	(export F storeLaw app2s)
	(begin
		(define F (unit "R2.3.2/yair/storeProgram"))
		(import-unit F R2.3.2/yair/storeRead:F)
		(import-unit F R2.3.2/yair/progress:F)
		# Store one octet, load through the same handle, assert the result equals the input and exit 0
		(def F store_program ((V N class) (o s h a v flag set) (dummy d x set)) wff
			#"state_store V N c8 c1 o s h a v d (state_load V N c8 c1 o d h a x (yAssume o (x =s v) (yExit V o flag)))")
		(theorem F pub store_programTotal ((bound o set) (V N class) (s h a v flag set))
			#"E. o store_program V N o s h a v flag"
			(fresh '(progress_res @ progress_res @ progress_assume progress_exit)))
		(def F store_laws ((V N class)) wff
			#"word_pairSet V N /\ wLawAddW V N /\ word_byteTyped V c8 /\ word_addZero V N /\ wLawZeroLtOne V N /\ wLawByte0 V N c8 /\ word_byteUnique V c8 /\ word_spanOne V N /\ wLawOff0 V N /\ wLawAddT V N /\ wLawLtW V N")
		(define-values (storeLaw app2s)
			(letrec
				((storeLaw
						(lambda (n) (define t (if (= n 10) (pjL 10) (pj n)))
							(if (mm1-atom? t) (list t 'laws) (app2s t (list 'laws)))))
					(app2s (lambda (a b) (if (null? a) b (cons (car a) (app2s (cdr a) b))))))
				(values storeLaw app2s)))
		(def F store_ready ((V N class) (s h a set) (dummy j set)) wff
			#"E. j (wNum V N c1 j /\ state_readable V N s h a j)")
		(def F store_canLoad ((V N class) (d h a set) (dummy j x set)) wff
			#"E. x E. j (wNum V N c1 j /\ state_loadV V N c8 d h a j x)")
		(theorem F store_readyI ((bound k set) (V N class) (s h a set))
			#"wNum V N c1 k /\ state_readable V N s h a k -> store_ready V N s h a"
			'(!! iex k))
		(theorem F store_canLoadI ((bound k v set) (V N class) (d h a set))
			#"wNum V N c1 k /\ state_loadV V N c8 d h a k v -> store_canLoad V N d h a"
			'(Lsyl (!! iex v) (!! iex k)))
		(theorem F store_expect
			((V class) (o flag set) (F P wff) (hp #"F -> P") (hf #"F -> wNum V c1 cz flag"))
			#"F -> yAssume o P (yExit V o flag) -> yX o flag"
			(fresh
				'(eord (exp @ Lmpd anrr @ Lsyl (wpBr (La1i idd) (La1i idd) orr) (Lsyl hf anl))
					(exp @ sylc absurd anrl (Lsyl hp anl)))))
		(theorem F store_loadEq ((bound j k z a v x set) (V N class) (s h d set) (laws #"store_laws V N"))
			#"store_oneArgs V N a k z v /\ store_update V N c8 s h a k v d -> (E. j (wNum V N c1 j /\ state_loadV V N c8 d h a j x)) -> x =s v"
			(fresh
				`(Lcom12 @ !! eex j @ Lcom12 @ exp @ Lmpd anrr @ Lmpd anrl @ Lmpd anlr @ Lsyl
					(store_resultUnique ,(storeLaw 7) ,(storeLaw 6) ,(storeLaw 5) ,(storeLaw 4) ,(storeLaw 2))
					anll)))
		(theorem F store_afterWrite
			((bound x a k z v d set) (V N class) (s h o flag set) (laws #"store_laws V N"))
			#"store_oneArgs V N a k z v /\ store_update V N c8 s h a k v d /\ wNum V c1 cz flag -> state_load V N c8 c1 o d h a x (yAssume o (x =s v) (yExit V o flag)) -> yX o flag"
			(fresh
				`(wpRes
					(Lsyl store_readyI @ iand (Lsyl anlr anll) @ sylc
						(store_readableAfter ,(storeLaw 7) ,(storeLaw 6) ,(storeLaw 5) ,(storeLaw 4)
							,(storeLaw 3)) anll anlr)
					(Lsyl store_canLoadI @ iand (Lsyl anlr anll) @ sylc
						(store_readAfter ,(storeLaw 7) ,(storeLaw 6) ,(storeLaw 2) ,(storeLaw 5) ,(storeLaw 4)
							,(storeLaw 1) ,(storeLaw 0)) anll anlr)
					(exp @ store_expect (Lmpd anr (Lsyl (store_loadEq laws) (Lsyl anl anl))) (Lsyl anr anl)))))
		# The equality check cannot take the false-assume outcome; every execution returns exactly the supplied zero bit
		(theorem F pub store_programCorrect
			((bound a v z set) (V N class) (s h o flag set) (laws #"store_laws V N"))
			#"wW V N a /\ wNum V N cz z /\ wW V c8 v /\ wNum V c1 cz flag /\ store_ready V N s h a -> store_program V N o s h a v flag -> yX o flag"
			(fresh
				`(store_wp ,(storeLaw 10) ,(storeLaw 9) ,(storeLaw 8) anr ,(pj 2) @ Lcom12 @ !! eex k @ Lcom12
					@ exp @ Lsyl (store_afterWrite laws) @ iand
					(iand (iand (iand ,(pjL 4) anrl) (Lsyl ,(pj 2) anl)) anrr) (Lsyl ,(pj 1) anl))))
		(theorem F pub store_programWitness
			((bound a k z v s o set) (V N class) (h flag set) (laws #"store_laws V N"))
			#"store_oneArgs V N a k z v /\ wNum V c1 cz flag -> E. s E. o (store_program V N o s h a v flag /\ yX o flag)"
			(fresh
				`(Lmpd (Lsyl (store_sourceExists ,(storeLaw 3)) anl) @ !! eximd s @ exp @ mpi
					store_programTotal @ !! eximd o @ exp @ iand anr @ Lmpd anr @ Lsyl
					(store_programCorrect laws) @ iand
					(iand (iand (Lsyl anll @ Lsyl anl anll) (Lsyl anr @ Lsyl anl anll)) (Lsyl anr anll))
					(Lsyl store_readyI (iand (Lsyl anlr @ Lsyl anl anll) anlr)))))))
