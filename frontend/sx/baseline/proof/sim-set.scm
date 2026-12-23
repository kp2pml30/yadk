# A stack that `sks_sim` is true of is a set, as a class that is none is not in a pair
(define-library (frontend sx baseline proof sim-set)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open)
		(only (frontend sx baseline proof sim-kont) exs)
		(only (frontend sx baseline proof sim-rel) closed val-set)
		(only (frontend sx baseline proof sim-go-pats) down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-args) F) frontend/sx/baseline/proof/sim-args:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-set"))
		(import-unit F frontend/sx/baseline/proof/sim-args:F)
		(define V 'xSetS)
		(define any `(La1i ,V))

		# -- The pair of a class Z that is no set: of the empty set and of that of its 2nd part

		(theorem F sksNoP ((p q wff)) #"~p -> ((q <-> p) <-> ~q)"
			'(ibid (exp (mtand anl (mpbid (Lsyl anr anl) anr))) (exp (ibid (exp (sylc absurd (Lsyl anr anl) anr)) (exp (sylc absurd (Lsyl anl anl) anr))))))
		(theorem F sksNotSet ((Z class) (y set)) #"~ xSet Z -> ~ y = Z" `(con3 (mpbid (Lsyl congr_xSet Lid) ,any)))
		(theorem F sksPairAt ((Z class) (c x set) (bound y set)) #"~ xSet Z -> (x ec. pr Z c <-> zEmpty x \/ upair c c x)"
			'(bitrd (La1i (!! xMemC y)) (oreqd (!! aleqd y (Lsyl sksNoP sksNotSet))
				(bitrd (!! aleqd y (bieq2d (Lsyl bior1 sksNotSet))) (La1i (bicom (!! xSingleAt y)))))))
		(theorem F sksEmptyC ((e x set) (bound y set)) #"e =s x -> (zEmpty e <-> zEmpty x)" '(!! aleqd y (noteqd xElem2)))
		(theorem F sksEmptyIs ((e x set) (bound y set)) #"zEmpty e -> (x =s e <-> zEmpty x)"
			'(ibid (exp (mpbid (Lsyl (!! sksEmptyC y) (Lsyl eqcom anr)) anl))
				(exp (Lsyl (!! ax_ext y) (!! iald y (ibid (exp (sylc absurd (Lsyl emptyNo (Lsyl anr anl)) anr)) (exp (sylc absurd (Lsyl emptyNo (Lsyl anl anl)) anr))))))))
		(theorem F sksUpairAt ((a b u x set) (bound y set)) #"upair a b u -> (x es. u <-> x =s a \/ x =s b)"
			'(!! get y (Lsyl bi1 (bieqd elemEq (oreqd eqeq1 eqeq1)))))
		(theorem F sksPairSet ((Z class) (c set) (bound e t u x y set)) #"~ xSet Z -> xSet (pr Z c)"
			`(!! opsUse e (La1i emptySet) (!! opsUse t (La1i pairExists) (!! opsUse u (La1i pairExists)
				(Lsyl (!! iex u) (Lsyl (bi2i (!! df_cleq x)) (!! iald x (bitrd (La1i mMember) (bitrd (Lsyl (!! sksUpairAt y) anr)
					(bitrd (oreqd (Lsyl (!! sksEmptyIs y) ,(pth 'anl 'anl 'anr)) (Lsyl xUpIs (Lsyl anr anl)))
						(bicomd (Lsyl (!! sksPairAt y) ,(pth 'anl 'anl 'anl)))))))))))))
		(theorem F sksPairOf ((Z class) (r q c set) (bound e y set)) #"pr Z c = pr r q -> xSet Z"
			(let ((no '(sylc absurd (Lsyl emptyNo (Lsyl anr anl)) (mpbird (Lsyl (!! sksUpairAt y) anr) (orld (La1i eqid))))))
				(split '(La1i em) 'anr `(!! opsUse e (La1i emptySet)
					,(split `(Lsyl (bi1i xMem) (mpbid (Lsyl bCEval ,(pth 'anl 'anl)) (mpbird (Lsyl (!! sksPairAt y) (Lsyl anr anl)) (orld anr)))) no no)))))

		# -- Behind other parts of a pair

		# SAME has the set `w` for the pair of Z, if Z is none
		(define (behind same) (split '(La1i em) 'anr `(!! opsUse w (Lsyl (!! sksPairSet e t u x y) anr) ,same)))
		(theorem F sksPairIn ((Z J K R T class) (c set) (bound e t u x y w r1 t1 set) (hj #"xSet J") (hk #"xSet K") (hr #"xSet R") (ht #"xSet T"))
			#"pr J (pr Z c) = pr K (pr R T) -> xSet Z"
			(behind `(!! opsUse r1 (La1i hr) (!! opsUse t1 (La1i ht) (Lsyl (!! sksPairOf e y) (mEqTrd
				,(down `(mEqTrd (opsSym anr) ,(snd `(xInjD hj ,V hk (xSetP hr ht) (mEqTrd (sylc xPairEq ,refl anr) ,(pth 'anl 'anl))))) 2)
				(sylc xPairEq (opsSym (Lsyl anr anl)) (opsSym anr))))))))
		(theorem F sksNodeIn ((Z J K R T class) (v l c set) (bound e t u x y w r1 t1 set) (hj #"xSet J") (hk #"xSet K") (hr #"xSet R") (ht #"xSet T"))
			#"pr J (pr v (pr Z c)) = pr K (pr l (pr R T)) -> xSet Z"
			(behind `(Lsyl (!! sksPairIn e t u x y w r1 t1 ,V ,V hr ht) (mEqTrd (sylc xPairEq ,refl (opsSym anr))
				,(snd `(xInjD hj (xSetP ,V ,V) hk (xSetP ,V (xSetP hr ht)) (mEqTrd (sylc xPairEq ,refl (sylc xPairEq ,refl anr)) ,(pth 'anl 'anl))))))))

		# -- The relations

		(define names '(e t u x y w r1 t1))
		(theorem F sksDoneSet ((Y D J Z class) (c set) (bound e t u x y w r1 t1 i2 y2 z2 j1 v1 z1 c1 set) (hj #"xSet J") (hy #"xSet Y") (hd #"xSet D"))
			#"sks_done Y D J Z c -> xSet Z"
			(let ((from (λ (k r t is) `(Lsyl (!! sksPairIn ,@names hj ,k ,r ,t) (mEqTrd (opsSym (Lsyl anr anl)) ,is)))))
				`(!! srdInv y2 i2 z2 sksDoneMono ,(open '(Lsyl (bi1i (!! sksDoneAt j1 v1 z1 c1)) (Lsyl anr anl))
					(list '() (from (num 0) 'hy 'hd 'anr))
					(list '(j1 v1 z1 c1) (from 'smMsSet `(xSetP ,(val-set V) ,V) `(xSetP (xSetP ,(num 5) ,V) ,V) '(Lsyl anr anr)))))))
		(theorem F sksKontSet ((Q A K Z class) (v c set) (bound e t u x y w r1 t1 i2 y2 z2 n1 v1 z1 c1 d1 u1 w1 x1 k1 l1 b1 g1 r2 e1 o1 h1 q1 set) (hj #"xSet K"))
			#"sks_kont Q A K v Z c -> xSet Z"
			(let ((from (λ (k t) `(Lsyl (!! sksNodeIn ,@names hj ,k ,V ,t) (mEqTrd (opsSym (Lsyl anr anl)) (Lsyl anl anr))))) (waits (λ (f) `(xSetP ,f ,V))))
				`(!! srdInv y2 i2 z2 sksKontMono ,(open '(Lsyl (bi1i (!! sksKontAt n1 v1 z1 c1 d1 u1 w1 x1 k1 l1 b1 g1 r2 e1 o1 h1 q1)) (Lsyl anr anl))
					(list '(n1 v1 z1 c1 d1 u1 w1) (from (closed 'sx_kRet_set V) V))
					(list '(x1 b1 n1 v1 z1 g1 c1) (from (closed 'sx_kLet_set V V V) (waits (pS (num 0) 'sxd_natvSet 'srd_expSet V))))
					(list '(r2 b1 n1 v1 z1 g1 c1) (from (closed 'sx_kMatch_set V V V) (waits (pS (num 3) 'srd_rowsSet 'srd_expSet V))))
					(list '(e1 o1 h1 k1 v1 z1 g1 q1 d1 c1) (from (closed 'sx_kArgs_set V V V V) (waits (pS (num 4) 'srd_expSet V))))))))
		(define rule-names '(i2 y2 z2 n1 v1 z1 c1 d1 u1 w1 x1 k1 l1 b1 g1 r2 e1 o1 h1 q1))
		(theorem F sksSimSet1 ((Q A D Z S class) (bound e t u x y w r1 t1 i2 y2 z2 n1 v1 z1 c1 d1 u1 w1 x1 k1 l1 b1 g1 r2 e1 o1 h1 q1 j1
				k c g o h d v z n b m p f l a q j s set)) #"sks_sim Q A D Z S -> xSet Z"
			(with-dummies (d8 y8) (let*
				((none (λ (names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names)))
					(by-kont (λ (k-set . path) `(Lsyl (!! sksKontSet ,@names ,@rule-names ,k-set) ,(apply pth (cons 'Lid path)))))
					(by-val (λ path `(mpbird (Lsyl congr_xSet ,(apply pth (cons 'Lid path))) (La1i (xSetP ,(val-set V) ,V))))))
				`(eori
					(eori ,(none '(e v k g c) (by-kont V 'anr 'anr))
						,(none '(e v o h k g s d c) `(Lsyl ,(none '(j l) `(Lsyl (!! sksDoneSet ,@names i2 y2 z2 j1 v1 z1 c1 ,V ,V (xSetP ,V ,V)) (Lsyl anl anr))) ,(pth 'Lid 'anr 'anl))))
					(eori ,(none '(v k u z c) (by-val 'anr 'anl))
						(eori ,(none '(m p b u g c) `(Lsyl ,(none '(r2 e v n z) (by-val 'anl 'anr 'anl)) (Lsyl anr anr)))
							,(none '(m p b u g c l v n a f e q j h s w x) (by-kont (closed 'sx_kRet_set V) 'anr 'anl 'anl 'anr))))))))
		(theorem F sksSimSet ((Q A D Z S class)) #"sks_sim Q A D Z S -> xSet Z"
			(with-dummies ,(map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 48)) 'sksSimSet1))))
