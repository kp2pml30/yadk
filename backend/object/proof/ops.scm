# The outcomes of the ops of the machine with objects, 1 per form
(define-library (backend object proof ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof step) F) backend/object/proof/step:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/ops"))
		(import-unit F backend/object/proof/step:F)
		(define F
			(congr-lemmas F
				'((yo_ofObj 1 #f) (yo_ofCode 2 #f) (yo_object 5 #f) (yo_has 7 #t) (yo_kind 3 #t) (yo_comparable 2 #t)
					(yo_readable 2 #t) (yo_writable 2 #t) (yo_toAny 1 #f) (yo_cast 2 #f) (yo_getKind 1 #f) (yo_eq 2 #f)
					(yo_numSlots 1 #f) (yo_numOctets 1 #f) (yo_readSlot 2 #f) (yo_writeSlot 3 #f) (yo_readOctets 3 #f)
					(yo_writeOctets 4 #f))))
		(define kept `(iand ,same (iand ,same ,same)))
		# an op that keeps store and memory, I of a value, a constant and `int`
		(define (pure-term i p) `(orld (orld (iand ,(dis i 3 p) ,kept))))
		(define (pure i p) (named (pure-term i p)))
		(theorem F pub obp_opConst ((P H M G N X class) (hN #"xSet N") (hX #"xSet X"))
			#"yb_bits N X -> yo_op P (yb_const N X) H M G (pr (yb_bv N) X) H M mz"
			(named
				(with-names '((n hN) (x hX))
					(λ (lf eq)
						(pure-term 1
							(ex '(n x) `(iand ,(eq #f '(yb_const n x)) (iand ,(lf '(yb_bits n x) 'Lid) ,(eq #f '(pr (yb_bv n) x))))))))))
		(theorem F pub obp_opInt ((P F H M G V class)) #"yb_int F G V -> yo_op P F H M G V H M mz" (pure 2 'Lid))
		(theorem F pub obp_opMem ((P F H M G V N class)) #"mem_raw_op F G M V N -> yo_op P F H M G V H N mz"
			(named `(orrd (iand (orld (iand Lid ,same)) ,same))))
		(theorem F pub obp_opSys ((P F H M G V N E class)) #"linux_amd64_op F G M V N E -> yo_op P F H M G V H N E"
			(named `(orrd (iand (orrd (orld Lid)) ,same))))
		(theorem F pub obp_opFd ((P F H M G V N E class)) #"wasip1_op F G M V N E -> yo_op P F H M G V H N E"
			(named `(orrd (iand (orrd (orrd Lid)) ,same))))

		# Values, I of the 4 forms
		(define (value i specs body) (pure 0 (with-names specs (λ (lf eq) (dis i 4 (body lf eq))))))
		(theorem F pub obp_opAddr ((P H M G B S K class) (hB #"xSet B") (hS #"xSet S") (hK #"xSet K"))
			#"pr B (pr S K) e. P -> yo_op P (yb_addr B) H M G (pr (yb_code S) B) H M mz"
			(value 0 '((b hB) (s hS) (k hK))
				(λ (lf eq)
					(ex '(b s k)
						`(iand ,(eq #f '(yb_addr b)) (iand ,(lf '(wcel (pr b (pr s k)) P) 'Lid) ,(eq #f '(pr (yb_code s) b))))))))
		(theorem F pub obp_opEmpty ((P H M G class)) #"yo_op P yo_refEmpty H M G (pr yo_any (yo_ofObj mz)) H M mz"
			(named `(ax_mp tru ,(pure-term 0 (dis 1 4 `(iand ,same ,same))))))
		# of the `any` a, I of the 4 ops
		(define (of-any i specs at-any body)
			(value 2 `((a hA) (x hX) ,@specs)
				(λ (lf eq) (ex '(a x) `(iand ,(lf '(yb_at G a yo_any x) at-any) ,(dis i 4 (body lf eq)))))))
		(theorem F pub obp_opToAny ((P H M G A X class) (hA #"xSet A") (hX #"xSet X"))
			#"yb_at G A yo_any X -> yo_op P (yo_toAny A) H M G (pr yo_any X) H M mz"
			(of-any 0 '() 'Lid (λ (lf eq) `(iand ,(eq #f '(yo_toAny a)) ,(eq #f '(pr yo_any x))))))
		(theorem F pub obp_opOfCode ((P H M G A S B class) (hA #"xSet A") (hS #"xSet S") (hB #"xSet B"))
			#"yb_at G A (yb_code S) B -> yo_op P (yo_toAny A) H M G (pr yo_any (yo_ofCode S B)) H M mz"
			(value 3 '((a hA) (s hS) (b hB))
				(λ (lf eq)
					(ex '(a s b)
						`(iand ,(eq #f '(yo_toAny a)) (iand ,(lf '(yb_at G a (yb_code s) b) 'Lid) ,(eq #f '(pr yo_any (yo_ofCode s b)))))))))
		(theorem F pub obp_opGetKind ((P H M G A X K class) (hA #"xSet A") (hX #"xSet X") (hK #"xSet K"))
			#"yb_at G A yo_any X /\ yo_kind H X K -> yo_op P (yo_getKind A) H M G (pr (yb_bv u40) K) H M mz"
			(of-any 1 '((k hK)) 'anl
				(λ (lf eq) (ex '(k) `(iand ,(eq #f '(yo_getKind a)) (iand ,(lf '(yo_kind H x k) 'anr) ,(eq #f '(pr (yb_bv u40) k))))))))
		(theorem F pub obp_opCast ((P H M G A S B class) (hA #"xSet A") (hS #"xSet S") (hB #"xSet B"))
			#"yb_at G A yo_any (yo_ofCode S B) -> yo_op P (yo_cast S A) H M G (pr (yb_code S) B) H M mz"
			(value 2 `((a hA) (x ,(pS (num 0) 'hS 'hB)) (s hS) (b hB))
				(λ (lf eq)
					(ex '(a x)
						`(iand ,(lf '(yb_at G a yo_any x) 'Lid)
							,(dis 2 4 (ex '(s b) `(iand ,(eq #f '(yo_cast s a)) (iand ,(eq 'x '(yo_ofCode s b)) ,(eq #f '(pr (yb_code s) b)))))))))))
		(theorem F pub obp_opEq ((P H M G A C X Y Z class) (hA #"xSet A") (hC #"xSet C") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z"))
			#"(yb_at G A yo_any X /\ yb_at G C yo_any Y) /\ ((yo_comparable H X /\ yo_comparable H Y) /\ (X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz)) -> yo_op P (yo_eq A C) H M G (pr (yb_bv u1) Z) H M mz"
			(of-any 3 '((c hC) (y hY) (z hZ)) (pth 'anl 'anl)
				(λ (lf eq)
					(ex '(c y z)
						`(iand ,(eq #f '(yo_eq a c))
							(iand ,(lf '(yb_at G c yo_any y) (pth 'anl 'anr))
								(iand ,(lf '(and (yo_comparable H x) (yo_comparable H y)) (pth 'anr 'anl))
									(iand ,(eq #f '(pr (yb_bv u1) z))
										,(lf '(or (and (= x y) (= z u1)) (and (not (= x y)) (= z mz))) (pth 'anr 'anr))))))))))
		(theorem F pub obp_kindObj ((H O K R B S D class) (hO #"xSet O") (hR #"xSet R") (hB #"xSet B") (hS #"xSet S") (hD #"xSet D"))
			#"yo_has H O K R B S D -> yo_kind H (yo_ofObj O) K"
			(named
				(with-names '((o hO) (r hR) (b hB) (c hS) (d hD))
					(λ (lf eq) `(orrd ,(ex '(o r b c d) `(iand ,(eq #f '(yo_ofObj o)) ,(lf '(yo_has H o K r b c d) 'Lid))))))))
		(theorem F pub obp_kindCode ((H S B class) (hS #"xSet S") (hB #"xSet B")) #"yo_kind H (yo_ofCode S B) yo_codeKind"
			(named `(ax_mp tru ,(with-names '((s hS) (b hB)) (λ (lf eq) `(orld ,(ex '(s b) `(iand ,(eq #f '(yo_ofCode s b)) ,same))))))))

		# The ops on an object, HAS the path of its 2 facts, the disjunct I of those that read, 0, or write, 1
		(define kind '(obp_kindObj hO hR hB hS hD))
		(define (object has i specs body)
			(named
				`(orld (orrd (iand
					,(with-names `((a hA) (o hO) (k ,(num 7)) (r hR) (b hB) (s hS) (d hD) ,@specs)
						(λ (lf eq)
							(ex '(a o k r b s d)
								`(iand
									(iand ,(lf '(yb_at G a yo_any (yo_ofObj o)) `(Lsyl anl ,has)) ,(lf '(yo_has H o k r b s d) `(Lsyl anr ,has)))
									,(dis i 2 `(iand (iand ,(lf `(,(if (= i 0) 'yo_readable 'yo_writable) H (yo_ofObj o)) `(Lsyl ,kind (Lsyl anr ,has))) ,same)
										,(body lf eq)))))))
					(iand ,same ,same))))))
		(define obj-reads
			(λ (i f v)
				(object 'Lid 0 '() (λ (lf eq) (dis i 3 `(iand ,(eq #f f) ,(eq #f v)))))))
		(theorem F pub obp_opNumSlots ((P H M G A O R B S D class) (hA #"xSet A") (hO #"xSet O") (hR #"xSet R") (hB #"xSet B")
				(hS #"xSet S") (hD #"xSet D"))
			#"yb_at G A yo_any (yo_ofObj O) /\ yo_has H O yo_refKind R B S D -> yo_op P (yo_numSlots A) H M G (pr (yb_bv u40) R) H M mz"
			(obj-reads 0 '(yo_numSlots a) '(pr (yb_bv u40) r)))
		(theorem F pub obp_opNumOctets ((P H M G A O R B S D class) (hA #"xSet A") (hO #"xSet O") (hR #"xSet R") (hB #"xSet B")
				(hS #"xSet S") (hD #"xSet D"))
			#"yb_at G A yo_any (yo_ofObj O) /\ yo_has H O yo_refKind R B S D -> yo_op P (yo_numOctets A) H M G (pr (yb_bv u40) B) H M mz"
			(obj-reads 1 '(yo_numOctets a) '(pr (yb_bv u40) b)))
		(define at-i '(yb_at G i (yb_bv u40) p))
		(theorem F pub obp_opReadSlot ((P H M G A O R B S D I W X class) (hA #"xSet A") (hO #"xSet O") (hR #"xSet R") (hB #"xSet B")
				(hS #"xSet S") (hD #"xSet D") (hI #"xSet I") (hW #"xSet W") (hX #"xSet X"))
			#"(yb_at G A yo_any (yo_ofObj O) /\ yo_has H O yo_refKind R B S D) /\ (yb_at G I (yb_bv u40) W /\ (paLT W R /\ pr W X e. S)) -> yo_op P (yo_readSlot A I) H M G (pr yo_any X) H M mz"
			(object 'anl 0 '((i hI) (p hW) (x hX))
				(λ (lf eq)
					(dis 2 3 (ex '(i p x)
						`(iand ,(lf at-i (pth 'anr 'anl))
							(orld (iand ,(eq #f '(yo_readSlot a i)) (iand ,(lf '(and (paLT p r) (wcel (pr p x) s)) (pth 'anr 'anr)) ,(eq #f '(pr yo_any x)))))))))))
		(theorem F pub obp_opReadOctets ((P H M G A O R B S D I W N X class) (hA #"xSet A") (hO #"xSet O") (hR #"xSet R") (hB #"xSet B")
				(hS #"xSet S") (hD #"xSet D") (hI #"xSet I") (hW #"xSet W") (hN #"xSet N") (hX #"xSet X"))
			#"(yb_at G A yo_any (yo_ofObj O) /\ yo_has H O yo_refKind R B S D) /\ (yb_at G I (yb_bv u40) W /\ mem_raw_loadRel D W N X) -> yo_op P (yo_readOctets N A I) H M G (pr (yb_bv (pMul u8 N)) X) H M mz"
			(object 'anl 0 '((i hI) (p hW) (x hX) (n hN))
				(λ (lf eq)
					(dis 2 3 (ex '(i p x)
						`(iand ,(lf at-i (pth 'anr 'anl))
							(orrd ,(ex '(n)
								`(iand ,(eq #f '(yo_readOctets n a i)) (iand ,(lf '(mem_raw_loadRel d p n x) (pth 'anr 'anr)) ,(eq #f '(pr (yb_bv (pMul u8 n)) x))))))))))))
		(theorem F pub obp_opWriteSlot ((P H M G A O R B S D I W C X class) (hA #"xSet A") (hO #"xSet O") (hR #"xSet R") (hB #"xSet B")
				(hS #"xSet S") (hD #"xSet D") (hI #"xSet I") (hW #"xSet W") (hC #"xSet C") (hX #"xSet X"))
			#"(yb_at G A yo_any (yo_ofObj O) /\ yo_has H O yo_refKind R B S D) /\ (yb_at G I (yb_bv u40) W /\ (paLT W R /\ yb_at G C yo_any X)) -> yo_op P (yo_writeSlot A I C) H M G mz (yb_set H O (yo_object yo_refKind R B (yb_set S W X) D)) M mz"
			(object 'anl 1 '((i hI) (p hW) (c hC) (x hX))
				(λ (lf eq)
					(ex '(i p c x)
						`(iand ,(lf at-i (pth 'anr 'anl))
							(orld (iand ,(eq #f '(yo_writeSlot a i c))
								(iand ,(lf '(and (paLT p r) (yb_at G c yo_any x)) (pth 'anr 'anr)) ,(eq #f '(yb_set H o (yo_object k r b (yb_set s p x) d)))))))))))
		(theorem F pub obp_opWriteOctets ((P H M G A O R B S D I W N C X E class) (hA #"xSet A") (hO #"xSet O") (hR #"xSet R") (hB #"xSet B")
				(hS #"xSet S") (hD #"xSet D") (hI #"xSet I") (hW #"xSet W") (hN #"xSet N") (hC #"xSet C") (hX #"xSet X") (hE #"xSet E"))
			#"(yb_at G A yo_any (yo_ofObj O) /\ yo_has H O yo_refKind R B S D) /\ (yb_at G I (yb_bv u40) W /\ (yb_at G C (yb_bv (pMul u8 N)) X /\ mem_raw_storeRel D W N X E)) -> yo_op P (yo_writeOctets N A I C) H M G mz (yb_set H O (yo_object yo_refKind R B S E)) M mz"
			(object 'anl 1 '((i hI) (p hW) (c hC) (x hX) (n hN) (e hE))
				(λ (lf eq)
					(ex '(i p c x)
						`(iand ,(lf at-i (pth 'anr 'anl))
							(orrd ,(ex '(n e)
								`(iand ,(eq #f '(yo_writeOctets n a i c))
									(iand ,(lf '(and (yb_at G c (yb_bv (pMul u8 n)) x) (mem_raw_storeRel d p n x e)) (pth 'anr 'anr))
										,(eq #f '(yb_set H o (yo_object k r b s e))))))))))))))
