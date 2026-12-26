# What an op of the Lisp's dialect splits off gets its entries, whatever entries were there before
(define-library (backend baseline proof opbooks)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(prefix (only (backend baseline proof typelists) F) backend/baseline/proof/typelists:)
		(prefix (only (backend baseline proof booked) F) backend/baseline/proof/booked:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/opbooks"))
		(import-unit F backend/baseline/proof/typelists:F)
		(import-unit F backend/baseline/proof/booked:F)
		(define (str . parts) (flat (apply string-append parts)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define any-set (num (offset "blc_any-type")))

		# --The names behind an op
		(define last-names "(Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(def F pub blp_hasAny ((X class)) wff #"pr mz blc_any_type e. X /\ pr u1 blc_any_type e. X")
		(theorem F blp_fewMore ((N class)) (str #"pNat N /\ paLT N (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))) -> paLT (ms N) " last-names) (proof (by lia :cert ((0 1)))))
		(theorem F blp_anyMore ((X K T class)) "blp_hasAny X -> blp_hasAny (blr_lispTyped X K T)"
			(let ((goes (λ (k st) `(mpbird (Lsyl blr_lispTypedIs (iand (La1i ,(num k)) (La1i ,any-set))) (orld ,st))))) `(iand ,(goes 0 'anl) ,(goes 1 'anr))))
		(define start #"(((pNat a /\ blp_entries e a) /\ (pNat n /\ paLT n blv_mostNames)) /\ blp_hasAny x)")
		(theorem F blp_nextKnow ((X K T N class)) #"(pNat N /\ paLT N blv_mostNames) /\ blp_hasAny X -> blp_mayKnow (ms N) (blr_lispTyped X K T)"
			`(iand (iand (Lsyl pSuccNat ,(on 'anl 'anl)) (Lsyl blp_fewMore anl)) (Lsyl blp_anyMore anr)))

		# --The last word of a record is a number
		(theorem F blp_lastWord ((O U V E I class) (b c m set) (bound p t i1 n1 b1 c1 d1 g1 m1 set) (hI "xSet I")) "blv_record O U (blv_put I mz b c mz mz m) E V -> pNat m"
			(letrec ((fields (λ (ps) (if (null? (cdr ps)) (car ps) `(xSetP ,(car ps) ,(fields (cdr ps)))))) (sets (map (λ (k) V) (iota 0 1 7))) (each (λ (names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names)))
					(last (λ (ps qs p) (if (null? (cdr ps)) p (last (cdr ps) (cdr qs) `(Lsyl anr (xInjD ,(car ps) ,(fields (cdr ps)) ,(car qs) ,(fields (cdr qs)) ,p)))))))
				(each '(p t) `(Lsyl ,(each '(i1 n1 b1 c1 d1 g1 m1) `(mpbird (Lsyl bNatCong ,(last (list 'hI (num 0) V V (num 0) (num 0) V) sets 'anl)) (Lsyl ble_wordNat ,(on 'anr 'anr 'anr 'anr)))) anr))))

		# --The claim for 1 op: from the entries E below A to those of all F that keep the new ones
		(define (booked-with h b t text) (str #"((pNat " b #" /\ blp_entries " h " " b #") /\ blp_keeps e " h #") /\ A. f (blp_keeps " h " f -> blp_opSplits f n x F a " t " " b ")"))
		(define claim (str "E. t E. h E. b (" (booked-with "h" "b" "t" "") ")"))
		(theorem F blp_opToC ((F T B class) (e n x a t h b g set) (bound f set)) (str #"(t = T /\ h = g) /\ b = B -> ((" (booked-with "h" "b" "t" "") ") <-> (" (booked-with "g" "B" "T" "") "))") (proof (by congr)))
		(theorem F blp_opTo ((F T B class) (e n x a g set) (bound t h b f set) (hT "xSet T")) (str (booked-with "g" "B" "T" "") " -> " claim)
			(named `(!! xPut t hT (!! xPut h ,V (Lmpd (Lsyl abl_natSet ,(from 2 'anl 'anl 'anl)) (!! eximd b (exp (mpbird (Lsyl (!! blp_opToC f) (iand (iand ,(from 2 'anr) ,(from 1 'anr)) anr)) ,(up 3)))))))))
		(define none-text #"(E. c F = ll_const c \/ E. g E. i E. j F = ll_var g i j)")
		(define one-text #"(E. q E. b E. g F = ll_closure q b g \/ (E. g E. x F = ll_bind g x \/ E. b E. a F = ll_frame b a))")
		(def F local blp_isPlain ((F class) (dummy c g i j set)) wff none-text)
		(def F local blp_isTest ((F class) (dummy x set)) wff "E. x F = ll_isFalse x")
		(def F local blp_isSplitter ((F class) (dummy q b g x a set)) wff one-text)
		(theorem F blp_opPlain ((F class) (e n x a set) (bound t h b f set)) (str start #" /\ blp_isPlain F -> " claim)
			(named `(Lsyl (!! blp_opTo t h b f ,any-set) (iand (iand ,(on 'anl 'anl 'anl) (La1i blp_keepsSelf)) (!! iald f (exp (orld (iand ,(from 1 'anr) (La1i (iani mEqId mEqId))))))))))
		(theorem F blp_opTest ((F class) (e n x a set) (bound t h b f set)) (str start #" /\ blp_isTest F -> " claim)
			(named `(Lsyl (!! blp_opTo t h b f ,(num 1)) (iand (iand ,(on 'anl 'anl 'anl) (La1i blp_keepsSelf)) (!! iald f (exp (orrd (orld (iand ,(from 1 'anr) (La1i (iani mEqId mEqId)))))))))))
		(theorem F blp_entryNamedC ((E B N M X Y class)) #"N = M /\ X = Y -> (blp_entry E B N X <-> blp_entry E B M Y)" (proof (by congr)))
		(define next-types "(blr_lispTyped x (ms (ms n)) blc_any_type)")
		(define types-set `(blz_typedSet ,V ,V ,any-set))
		(theorem F blp_mayKnowOf ((N X class) (m w set)) #"(m = N /\ w = X) /\ blp_mayKnow N X -> blp_mayKnow m w" '(mpbird (Lsyl blp_mayKnowC anl) anr))
		# with M and W for the names and the types of the new entries
		(define (naming body) `(!! opsUse m (Lsyl abl_natSet (Lsyl pSuccNat ,(on 'anl 'anl 'anr 'anl))) (!! opsUse w (Lsyl (!! blp_nextTypes w k9) ,(from 1 'anl 'anl 'anr 'anl)) ,body)))
		(define (knows d) `(Lsyl blp_mayKnowOf (iand (iand ,(from (+ d 1) 'anr) ,(from d 'anr)) (Lsyl blp_nextKnow (iand ,(from (+ d 2) 'anl 'anl 'anr) ,(from (+ d 2) 'anl 'anr))))))
		(define (as-named d p) `(mpbid (Lsyl blp_entryNamedC (iand ,(from (+ d 1) 'anr) ,(from d 'anr))) ,p))
		(theorem F blp_typedAtC ((X K J T class)) "K = J -> (xSet (blr_lispTyped X K T) <-> xSet (blr_lispTyped X J T))" (proof (by congr)))
		(theorem F blp_nextTypes ((n x set) (bound w k set)) (str "pNat n -> E. w w = " next-types)
			(named `(!! opsUse k (Lsyl abl_natSet (Lsyl pSuccNat (Lsyl pSuccNat Lid))) (mpbid (Lsyl blp_typedAtC anr) (La1i ,types-set)))))
		(theorem F blp_opSplitter ((F class) (e n x a set) (bound t h b f m w g set)) (str start #" /\ blp_isSplitter F -> " claim)
			(named (naming `(Lmpd (Lsyl (!! blp_growOne g s1 b1 s2 n1 x1 i1 j1 ,V) (iand ,(from 2 'anl 'anl 'anl) ,(knows 0))) (!! opsElim g (exp
				(Lsyl (!! blp_opTo t h b f ,any-set) (iand
					(iand (iand (Lsyl pSuccNat ,(from 3 'anl 'anl 'anl 'anl)) ,(from 0 'anr 'anl 'anl)) ,(from 0 'anr 'anl 'anr))
					(!! iald f (exp (orrd (orrd (orld (iand ,(from 4 'anr) (iand ,same (iand ,same
						,(as-named 2 `(Lsyl blp_keepsEntry (iand (iand anr (La1i (iani ,V (iani ,V ,V)))) ,(from 1 'anr 'anr))))))))))))))))))))
		(theorem F blp_entriesStay ((A T N X class) (g f m w set) (bound j set))
			#"((pNat A /\ pNat T) /\ blp_keeps g f) /\ (m = N /\ w = X) -> (A. j (paLT j T -> blp_entry g (pAdd A j) m w) -> A. j (paLT j T -> blp_entry f (pAdd A j) N X))"
			`(!! alimd j (a2d (exp (exp (mpbid (Lsyl blp_entryNamedC ,(from 2 'anr)) (Lsyl blp_keepsEntry (iand (iand ,(from 2 'anl 'anr)
				(iand (Lsyl abl_natSet (sylc pAddNat ,(from 2 'anl 'anl 'anl) (Lsyl ble_underNat (iand ,(from 2 'anl 'anl 'anr) ,(from 1 'anr))))) (La1i (iani ,V ,V)))) anr))))))))
		(define (sum d) `(sylc pAddNat ,(from d 'anl 'anl 'anl 'anl) (Lsyl pSuccNat ,(from d 'anr 'anr))))
		(theorem F blp_opSplitsGroup ((F class) (n x a b f set) (bound r c k j set))
			(str #"(F = ll_rec r c /\ (pNat k /\ blv_row r mz k)) /\ (b = pAdd a (ms k) /\ A. j (paLT j (ms k) -> blp_entry f (pAdd a j) (ms n) " next-types ")) -> blp_opSplits f n x F a blc_any_type b")
			(named `(orrd (orrd (orrd (Lsyl (!! iex r) (Lsyl (!! iex c) (Lsyl (!! iex k) (iand anl (iand ,same anr))))))))))
		(theorem F blp_opGroup ((F class) (e n x a set) (bound r c k t h b f m w g j l set))
			(str start #" /\ ((F = ll_rec r c /\ blv_row r mz k) /\ pNat k) -> " claim)
			(named (naming `(Lmpd (Lsyl (!! blp_growMany g j n1 x1 y1 z1 ,V) (iand ,(from 2 'anl 'anl 'anl) (iand (Lsyl pSuccNat ,(from 2 'anr 'anr)) ,(knows 0)))) (!! opsElim g (exp
				(!! opsUse l (Lsyl abl_natSet ,(sum 3)) (Lsyl (!! blp_opTo t h b f ,any-set) (iand
					(iand (iand (mpbird (Lsyl bNatCong anr) ,(sum 4)) (mpbird (Lsyl blp_entriesC (iand ,same anr)) ,(from 1 'anr 'anl 'anl))) ,(from 1 'anr 'anl 'anr))
					(!! iald f (exp (Lsyl (!! blp_opSplitsGroup r c k j) (iand (iand ,(from 5 'anr 'anl 'anl) (iand ,(from 5 'anr 'anr) ,(from 5 'anr 'anl 'anr))) (iand ,(from 1 'anr)
						(Lmpd ,(from 2 'anr 'anr) (Lsyl (!! blp_entriesStay j) (iand (iand (iand ,(from 5 'anl 'anl 'anl 'anl) (Lsyl pSuccNat ,(from 5 'anr 'anr))) anr) (iand ,(from 4 'anr) ,(from 3 'anr)))))))))))))))))))

		# --Each op is one of these
		(def F pub blp_opBooked ((F class) (n x a e set) (dummy t h b f set)) wff claim)
		(theorem F pub blp_opBooks ((O C L U F W class) (n x a e set)) (str start #" /\ blv_lispOp O C L n U F W -> blp_opBooked F n x a e")
			(let ((plain (λ (p) `(Lsyl (!! blp_opPlain t h b f) (iand ,(from 1 'anl) ,p)))) (split (λ (p) `(Lsyl (!! blp_opSplitter t h b f m w g) (iand ,(from 1 'anl) ,p)))) (is (from 0 'anr 'anl)))
				(named (open 'anr
					(list '(c1 s1) (plain `(orld (Lsyl (!! iex c1) ,is))))
					(list '(g1 i1 j1) (plain `(orrd ,(ex '(g1 i1 j1) is))))
					(list '(x1) `(Lsyl (!! blp_opTest t h b f) (iand ,(from 1 'anl) (Lsyl (!! iex x1) ,is))))
					(list '(q0 b1 g1 a1 m1) (split `(orld ,(ex '(q0 b1 g1) is))))
					(list '(r1 g1 m1 w1) `(Lsyl (!! blp_opGroup r1 g1 m1 t h b f m w g j l) (iand ,(from 1 'anl) (iand (iand ,is ,(from 0 'anr 'anr 'anl 'anl)) (Lsyl (!! blp_lastWord p1 t1 i2 n2 b2 c2 d2 g2 m2 ,(num 94)) ,(from 0 'anr 'anr 'anl 'anr 'anl))))))
					(list '(g1 x1) (split `(orrd (orld ,(ex '(g1 x1) is)))))
					(list '(b1 x1 a1 e1) (split `(orrd (orrd ,(ex '(b1 x1) is)))))))))
	))
