# Values of the store read back
(define-library (frontend sx baseline proof open)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof octets) F) frontend/sx/baseline/proof/octets:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/open"))
		(import-unit F frontend/sx/baseline/proof/octets:F)
		(define V 'xSetS)
		(define (puts names p) (foldr (λ (n p) (put-as n V p)) p names))
		# the names NEW, put for the names OLD of the context, which has D parts
		(define (chosen new old d) (zip (λ (n o) (cons n o)) new (map (λ (i) (at (+ d (length new)) (+ d i))) (iota 1 1 (+ 1 (length new))))))
		(theorem F sktValAt ((H K O V class) (bound t r s l set)) #"skt_val H K O V <-> E. t E. r E. s E. l (V = pr t l /\ (skt_node H O t r s /\ skt_slots H K s mz r l))" (named '(ibii Lid Lid)))
		(theorem F pub skt_open ((H O V class) (k set) (bound t r s l d set))
			#"skt_val H k O V -> E. t E. r E. s E. l E. d ((V = pr t l /\ (pNat t /\ (pNat r /\ paLT r u100))) /\ ((skv_obj H O r u8 s d /\ mem_raw_loadRel d mz u8 (pAdd (pMul u100 t) r)) /\ skt_slots H k s mz r l))"
			(map-ex '(t r s l) '(bi1i (!! sktValAt t r s l))
				(let ((node `(Lsyl (bi1i (!! sktNodeAt d)) ,(pth 'anr 'anr 'anl))))
					(map-ex '(d) (snd node)
						`(iand (iand (Lsyl ,(fst 'anr) anl) (Lsyl ,(fst node) anl)) (iand anr (Lsyl ,(pth 'anr 'anr 'anr) anl)))))))
		(define words "((pNat T /\\ (pNat R /\\ paLT R u100)) /\\ (pNat C /\\ (pNat N /\\ paLT N u100))) /\\ pAdd (pMul u100 T) R = pAdd (pMul u100 C) N")
		(theorem F sktWord1 ((T R C N class)) (string-append words " /\\ paLT T C -> paLT mz mz") (proof (by lia :cert ((0 -1) (1 1) (3 256)))))
		(theorem F sktWord2 ((T R C N class)) (string-append words " /\\ paLT C T -> paLT mz mz") (proof (by lia :cert ((0 1) (2 1) (3 256)))))
		(theorem F sktWord3 ((T R C N class)) (string-append words " /\\ T = C -> R = N") (proof (by lia :cert ((0 1) (1 -256)))))
		(theorem F pub skt_word ((T R C N class)) (string-append words " -> T = C /\\ R = N")
			`(Lmpd (Lsyl sklTri (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr 'anl)) (iand (mtd (La1i sklNo10) (exp sktWord2)) (mtd (La1i sklNo10) (exp sktWord1)))))
				(exp (iand anr sktWord3))))

		# The slots from P on, for the set p that is P: the context has 2 parts
		(define (at-slot body)
			`(!! opsUse p (La1i (ax_mp hP abpD_natSet)) ,(renamed '((p . anr)) (λ (lf rl eq)
				(body lf rl `(Lsyl (!! skt_slotsE n1 m1 o1 t q u a b1) ,(rl '(skt_slots H k s p r l) (fst (up 1)))) (rl '(pNat p) '(La1i hP)))))))
		(define slot-names '(n1 m1 o1 t q u a b1))
		(theorem F sktNoSlots ((H P class) (k s r l set) (bound p n1 m1 o1 t q u a b1 set) (hP #"pNat P")) #"skt_slots H k s P r l /\ P = r -> l = mz"
			(at-slot (λ (lf rl e nat)
				(el2 (snd e) `(exp ,(snd 'anr)) (case-ex slot-names `(sylc absurd (la_ltNe (Lsyl ,nat anl) ,(pth 'anr 'anl 'anl 'anl)) (Lsyl ,(rl '(= p r) (snd (up 1))) anl)))))))
		(theorem F pub skt_noSlots ((H P class) (k s r l set) (hP #"pNat P")) #"skt_slots H k s P r l /\ P = r -> l = mz" (named '(sktNoSlots hP)))
		(theorem F sktValI ((H class) (o t q u n a set) (bound t1 r1 s1 l1 set)) #"skt_node H o t q u /\ skt_slots H n u mz q a -> skt_val H n o (pr t a)"
			`(Lsyl (bi2i (!! sktValAt t1 r1 s1 l1)) ,(puts '(t1 r1 s1 l1) (renamed (zip (λ (n i) (cons n (at 4 i))) '(t1 r1 s1 l1) '(1 2 3 4)) (λ (lf rl eq)
				`(iand ,(eq '(pr t1 l1)) (iand ,(rl '(skt_node H o t1 r1 s1) (fst (up 4))) ,(rl '(skt_slots H n s1 mz r1 l1) (snd (up 4))))))))))
		(theorem F skt_moreSlotsE ((H P class) (k s r l set) (bound n m o v b p n1 m1 o1 t q u a b1 t1 r1 s1 l1 set) (hP #"pNat P"))
			#"skt_slots H k s P r l /\ paLT P r -> E. n E. m E. o E. v E. b (((paLT n k /\ paLT m k) /\ (skv_is s P (yo_ofObj o) /\ skt_val H n o v)) /\ (skt_slots H m s (ms P) r b /\ l = pr v b))"
			(at-slot (λ (lf rl e nat)
				(el2 (snd e) `(exp (sylc absurd (la_ltNe (Lsyl ,nat anl) (Lsyl ,(rl '(paLT p r) (snd (up 1))) anl)) ,(fst 'anr)))
					# the context: 2 parts, p, the case, then the 5 names
					(case-ex slot-names (puts '(n m o) (put-as 'v (pS V V) (put-as 'b V
						(renamed `((n . ,(at 8 4)) (m . ,(at 8 5)) (o . ,(at 8 6)) (v . ,(at 8 7)) (b . ,(at 8 8))) (λ (lf2 rl2 eq2)
							(let* ((c (λ path (apply pth (cons (at 8 3) path)))) (val (λ (p) `(Lsyl (!! sktValI t1 r1 s1 l1) ,p))))
								`(iand (iand ,(rl2 '(and (paLT n k) (paLT m k)) (c 'anl 'anl 'anr))
										(iand ,(rl2 '(skv_is s P (yo_ofObj o)) (renamed `((p . ,(at 8 2))) (λ (lf3 rl3 eq3) (lf3 '(skv_is s p (yo_ofObj o1)) (c 'anl 'anr 'anl)))))
											,(rl2 '(skt_val H n o v) (val `(iand ,(c 'anl 'anr 'anr) ,(c 'anr 'anl 'anl))))))
									(iand ,(rl2 '(skt_slots H m s (ms P) r b) (renamed `((p . ,(at 8 2))) (λ (lf3 rl3 eq3) (lf3 '(skt_slots H m1 s (ms p) r b1) (c 'anr 'anl 'anr)))))
										,(rl2 '(= l (pr v b)) (c 'anr 'anr)))))))))))))))
		(theorem F pub skt_moreSlots ((H P class) (k s r l set) (bound n m o v b set) (hP #"pNat P"))
			#"skt_slots H k s P r l /\ paLT P r -> E. n E. m E. o E. v E. b (((paLT n k /\ paLT m k) /\ (skv_is s P (yo_ofObj o) /\ skt_val H n o v)) /\ (skt_slots H m s (ms P) r b /\ l = pr v b))"
			(named '(skt_moreSlotsE hP)))
))
