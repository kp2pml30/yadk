# Blocks between 2 places of the ELF: each has its code there, and no 2 of them have 1 address
(define-library (backend baseline proof zones)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) el-ex leaf)
		(only (bootstrap sx lib context) tr mp*)
		(backend object proof tac)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof words) F) backend/amd64-baseline/proof/words:)
		(prefix (only (backend baseline proof laid) F) backend/baseline/proof/laid:)
		(prefix (only (backend baseline proof layout) F) backend/baseline/proof/layout:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/zones"))
		(import-unit F backend/amd64-baseline/proof/words:F)
		(import-unit F backend/baseline/proof/laid:F)
		(import-unit F backend/baseline/proof/layout:F)
		(import-unit F logic/word/lia:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (down p) `(Lsyl ,p anl))
		# G -> Q from E : G -> E. XS P and BODY : G /\ P -> Q
		(define (withs xs e body) `(Lmpd ,e (Lcom12 ,(el-ex xs (leaf body)))))

		# --The address of a block, and where its code is
		(def F blt_home ((Ls Z W class) (dummy o u set)) wff #"E. o E. u (Z = pr o u /\ blt_address Ls o W)")
		(def F blt_lain ((V Ls Z A class) (dummy o k t set)) wff
			#"E. o E. k E. t ((Z = pr o (pr k t) /\ blt_address Ls o (pAdd u400000 A)) /\ (sx_isList sxt_BTy k /\ abl_lies V Ls t (bl_enter k) A))")
		(theorem F blt_quadOne ((N M class)) #"((sx_isNat N /\ sx_isNat M) /\ (paLT (natv N) u100000000 /\ paLT (natv M) u100000000)) /\ ab_quad N = ab_quad M -> natv N = natv M"
			(tr (sym `(Lsyl abg_addressIs (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr 'anl)))) '(Lsyl natvEq (Lsyl bl_addressEq anr))
				`(Lsyl abg_addressIs (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr 'anr)))))
		(theorem F blt_lessC ((A B class)) "A = B -> (paLT A u100000000 <-> paLT B u100000000)" (proof (by congr)))
		(theorem F blt_addressOne ((Ls B X Y class)) #"blt_address Ls B X /\ blt_address Ls B Y -> X = Y"
			(let* ((m1 (on 'anl 'anr 'anl 'anl)) (n1 (on 'anl 'anr 'anl 'anr)) (m2 (on 'anr 'anl 'anl)) (n2 (on 'anr 'anl 'anr)) (low (λ (n) `(mpbird (Lsyl blt_lessC ,(pth n 'anl 'anr)) ,(snd n)))))
				(named (withs '(m1 n1) 'anl (withs '(m2 n2) (on 'anl 'anr)
					(tr (sym (pth n1 'anl 'anr)) `(Lsyl blt_quadOne (iand (iand (iand ,(pth n1 'anl 'anl) ,(pth n2 'anl 'anl)) (iand ,(low n1) ,(low n2)))
							,(tr (sym (on 'anl 'anr 'anr)) `(Lsyl bly_quadC ,(mp* 'natvInj (fst m1) (fst m2) (tr (snd m1) (sym (snd m2))))) (on 'anr 'anr))))
						(pth n2 'anl 'anr)))))))
		(theorem F blt_addressC ((Ls A B X class)) "A = B -> (blt_address Ls A X <-> blt_address Ls B X)" (proof (by congr)))
		(theorem F blt_homeOne ((Ls W X class) (z set)) #"blt_home Ls z W /\ blt_home Ls z X -> W = X"
			(named (withs '(o1 u1) 'anl (withs '(o2 u2) (on 'anl 'anr)
				`(Lsyl blt_addressOne (iand (mpbid (Lsyl blt_addressC ,(fst `(xInjD xSetS xSetS xSetS xSetS ,(tr (sym (on 'anl 'anr 'anl)) (on 'anr 'anl))))) ,(on 'anl 'anr 'anr)) ,(on 'anr 'anr)))))))
		(theorem F blt_lainHome ((V Ls class) (z a set)) "blt_lain V Ls z a -> blt_home Ls z (pAdd u400000 a)"
			(named (withs '(o1 k1 t1) 'Lid `(Lsyl (!! iex o1) (!! xPut u (xSetP xSetS xSetS)
				(iand ,(tr (down (on 'anr 'anl 'anl)) `(sylc xPairEq ,same ,(sym 'anr))) ,(down (on 'anr 'anl 'anr))))))))

		# --The blocks X from I to J
		(def F blt_placed ((V Ls X I J class) (dummy z a set)) wff #"A. z (z e. X -> E. a ((pNat a /\ (~ paLT a I /\ paLT a J)) /\ blt_lain V Ls z a))")
		(def F blt_apart ((Ls X class) (dummy y z w set)) wff #"A. y A. z A. w ((y e. X /\ z e. X) /\ (blt_home Ls y w /\ blt_home Ls z w) -> y = z)")
		(def F blt_zone ((V Ls X I J class)) wff #"blt_placed V Ls X I J /\ blt_apart Ls X")
		(theorem F blt_placedAt ((V Ls X I J class) (bound z a set)) #"blt_placed V Ls X I J /\ z e. X -> E. a ((pNat a /\ (~ paLT a I /\ paLT a J)) /\ blt_lain V Ls z a)"
			(named '(imp (!! eal z))))
		(theorem F blt_apartAt ((Ls X class) (bound y z w set)) #"blt_apart Ls X /\ ((y e. X /\ z e. X) /\ (blt_home Ls y w /\ blt_home Ls z w)) -> y = z"
			(named '(imp (Lsyl (!! eal w) (Lsyl (!! eal z) (!! eal y))))))
		(theorem F pub blt_zoneNone ((V Ls I J class)) "blt_zone V Ls mz I J"
			(named `(iani (!! ax_gen z (ax_mp obl_noPair absurd)) (!! ax_gen y (!! ax_gen z (!! ax_gen w (sylc absurd (La1i obl_noPair) ,(on 'anl 'anl))))))))
		(theorem F blt_wide ((I J K M A class)) #"(((pNat I /\ pNat J) /\ (pNat K /\ pNat M)) /\ (~ paLT K I /\ ~ paLT J M)) /\ (pNat A /\ (~ paLT A K /\ paLT A M)) -> ~ paLT A I /\ paLT A J"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(define wider #"(((pNat I /\ pNat J) /\ (pNat K /\ pNat M)) /\ (~ paLT K I /\ ~ paLT J M))")
		(theorem F blt_placedMore ((V Ls X I J K M class)) (str wider #" /\ blt_placed V Ls X K M -> blt_placed V Ls X I J")
			(named `(!! ialda z (Lmpd (Lsyl blt_placedAt (iand ,(on 'anl 'anr) anr)) (!! eximd a (exp
				(iand (iand ,(on 'anr 'anl 'anl) (Lsyl blt_wide (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl)))) ,(on 'anr 'anr))))))))
		(theorem F pub blt_zoneWiden ((V Ls X I J K M class)) (str wider #" /\ blt_zone V Ls X K M -> blt_zone V Ls X I J")
			`(iand (Lsyl blt_placedMore (iand anl ,(on 'anr 'anl))) ,(on 'anr 'anr)))
		(theorem F blt_placedAnd ((V Ls X Y I J class)) #"blt_placed V Ls X I J /\ blt_placed V Ls Y I J -> blt_placed V Ls (blm_and X Y) I J"
			(named
				(let ((at (λ (side) `(exp (Lsyl blt_placedAt (iand ,(on 'anl 'anl side) anr))))))
					`(!! ialda z (Lmpd (Lsyl blh_inBoth anr) (eord ,(at 'anl) ,(at 'anr)))))))
		(theorem F blt_farNot ((A C K class)) #"((pNat A /\ paLT A K) /\ (pNat C /\ ~ paLT C K)) /\ pNat K -> ~ pAdd u400000 A = pAdd u400000 C" (proof (by lia :cert (lt ((0 1) (1 1))))))
		(theorem F blt_crossed ((V Ls X Y I J K class) (bound y z w set))
			#"((blt_placed V Ls X I K /\ blt_placed V Ls Y K J) /\ pNat K) /\ ((y e. X /\ z e. Y) /\ (blt_home Ls y w /\ blt_home Ls z w)) -> y = z"
			(named
				(let ((g (λ steps (apply pth (cons '(Lsyl anl anl) steps)))))
					(withs '(a1) `(Lsyl blt_placedAt (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anl)))
						(withs '(a2) `(Lsyl blt_placedAt (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anr 'anl 'anr)))
							`(sylc absurd (Lsyl blt_farNot (iand (iand (iand ,(on 'anl 'anr 'anl 'anl) ,(on 'anl 'anr 'anl 'anr 'anr)) (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anl 'anr 'anl))) ,(g 'anl 'anr)))
								,(tr `(opsSym (Lsyl blt_homeOne (iand ,(g 'anr 'anr 'anl) (Lsyl blt_lainHome ,(on 'anl 'anr 'anr)))))
									`(Lsyl blt_homeOne (iand ,(g 'anr 'anr 'anr) (Lsyl blt_lainHome ,(on 'anr 'anr)))))))))))
		(theorem F blt_apartAnd ((V Ls X Y I J K class))
			#"((blt_placed V Ls X I K /\ blt_placed V Ls Y K J) /\ pNat K) /\ (blt_apart Ls X /\ blt_apart Ls Y) -> blt_apart Ls (blm_and X Y)"
			(named
				(let* ((g (up 3)) (homes `(Lsyl ,(on 'anr 'anr) ,(up 2))) (y 'anlr) (z 'anr)
						(own (λ (side) `(Lsyl blt_apartAt (iand (Lsyl ,(on 'anr side) ,g) (iand (iand ,y ,z) ,homes))))))
					`(!! iald y (!! iald z (!! iald w (exp (Lmpd (Lsyl blh_inBoth ,(on 'anr 'anl 'anl)) (eord
						(exp (Lmpd (Lsyl blh_inBoth (Lsyl ,(on 'anr 'anl 'anr) anl)) (eord (exp ,(own 'anl)) (exp (Lsyl blt_crossed (iand (Lsyl anl ,g) (iand (iand ,y ,z) ,homes)))))))
						(exp (Lmpd (Lsyl blh_inBoth (Lsyl ,(on 'anr 'anl 'anr) anl)) (eord
							(exp (opsSym (Lsyl blt_crossed (iand (Lsyl anl ,g) (iand (iand ,z ,y) (iand ,(snd homes) ,(fst homes)))))))
							(exp ,(own 'anr))))))))))))))
		(theorem F pub blt_zoneAnd ((V Ls X Y I J K class))
			#"(((pNat I /\ pNat J) /\ pNat K) /\ (~ paLT K I /\ ~ paLT J K)) /\ (blt_zone V Ls X I K /\ blt_zone V Ls Y K J) -> blt_zone V Ls (blm_and X Y) I J"
			(named
				(let* ((nats (on 'anl 'anl)) (order (on 'anl 'anr)) (less (λ (n) `(Lsyl ordIrrefl ,n)))
						(wide (λ (a b lo hi side) `(Lsyl blt_placedMore (iand (iand (iand ,(fst nats) (iand ,a ,b)) (iand ,lo ,hi)) ,(on 'anr side 'anl)))))
						(i (pth nats 'anl 'anl)) (j (pth nats 'anl 'anr)) (k (snd nats)))
					`(iand (Lsyl blt_placedAnd (iand ,(wide i k (less i) (snd order) 'anl) ,(wide k j (fst order) (less j) 'anr)))
						(Lsyl blt_apartAnd (iand (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anr 'anl)) ,k) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr 'anr))))))))

		# --1 block alone
		(theorem F blt_oneAt ((A class)) #"pNat A -> pNat A /\ (~ paLT A A /\ paLT A (ms A))" (proof (by lia)))
		(define (lain-at a) (str "((pNat " a #" /\ (~ paLT " a #" I /\ paLT " a #" J)) /\ blt_lain V Ls Z " a ")"))
		(theorem F blt_lainC ((V Ls I J Z A B class)) (str "A = B -> (" (lain-at "A") " <-> " (lain-at "B") ")") (proof (by congr)))
		(theorem F blt_lainPut ((V Ls I J Z A class) (bound a set) (hA "xSet A")) (str (lain-at "A") " -> E. a " (lain-at "a")) '(!! xPut a hA (mpbird (Lsyl blt_lainC anr) anl)))
		(define block "(blt_block f k t)")
		(theorem F blt_blockIn ((f k t o z set)) (str #"blt_starts f o /\ z e. " block " -> z = pr o (pr k t)")
			(named (withs '(o1) `(Lsyl (!! bly_blockAt o1) (Lsyl sx_elAt anr))
				(tr (on 'anr 'anr) `(sylc xPairEq (Lsyl bly_startsOne (iand ,(on 'anr 'anl) ,(on 'anl 'anl))) ,same)))))
		(theorem F pub blt_zoneOne ((V Ls class) (f set) (bound k t o set) (a set))
			(str #"((blt_starts f o /\ blt_address Ls o (pAdd u400000 a)) /\ pNat a) /\ (sx_isList sxt_BTy k /\ abl_lies V Ls t (bl_enter k) a) -> blt_zone V Ls " block " a (ms a)")
			(named
				(let ((is (λ (steps) `(Lsyl blt_blockIn (iand ,(down (on 'anl 'anl 'anl)) ,steps)))))
					`(iand (!! ialda z (Lsyl (!! blt_lainPut a1 xSetS) (iand (Lsyl blt_oneAt ,(on 'anl 'anl 'anr))
							(Lsyl (!! iex o) (Lsyl (!! iex k) (Lsyl (!! iex t) (iand (iand ,(is 'anr) ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr))))))))
						(!! iald y (!! iald z (!! ialda w ,(tr (is (on 'anr 'anl 'anl)) (sym (is (on 'anr 'anl 'anr)))))))))))
	))
