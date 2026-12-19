# Wave 3c: the backend's layout arithmetic (R3.1.3 `backend/layout`, `backend/packed`, `backend/packedWriter`,
# `stagebe/R3.2.3/bk/defs`): `natv` of the exported defs against the old ones. The Nat homomorphisms and the
# bridges of other waves enter as premises `sxc_h*`, universal over sets
(define-library (SX bridge cc arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (mm0 lex) lex empty-atoms)
		(only (mm0 parse) parse-statement)
		(only (mm0 error) fault? fault-message)
		(SX bridge nat tac)
		(only (SX bridge bridge) sxb-isnat sxb-natv)
		(prefix (only (R3.1.3 top auto) F) R3.1.3/top/auto:)
		(prefix (only (SX bridge cc layout) F) SX/bridge/cc/layout:)
		(prefix (only (SX bridge cc data) F) SX/bridge/cc/data:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/arith"))
		(import-unit F R3.1.3/top/auto:F)
		(import-unit F SX/bridge/cc/layout:F)
		(import-unit F SX/bridge/cc/data:F)
		(define refl '(La1i mEqId))
		(define (str . xs) (apply string-append (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs)))
		(define (sp xs) (if (null? xs) "" (fold (λ (a x) (str a " " x)) (car xs) (cdr xs))))
		(define (lnest f xs) (fold (λ (a x) (list f a x)) (car xs) (cdr xs)))
		(define (conj ws) (fold (λ (a w) (str a " /\\ " w)) (car ws) (cdr ws)))
		# the conjunct k (0-based) of n left-nested ones, as a projection
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		# A premise def `NAME PS = A. x1 .. A. xn BODY`, BODY `(λ (vs) string)` of M implications, with NAME_C (the
		# congruence of BODY, by the tactic `cong`), NAME_S (BODY at sets) and the pub INAME: `NAME PS -> BODY` at
		# classes X1 .., the set of Xi from premise (list-ref SETS i) by `sx_indSet`
		(define (head-text name ps) (if (null? ps) (symbol->string name) (str "(" name " " (sp ps) ")")))
		(define (def-body xs body) (str (apply str (map (λ (x) (str "A. " x " ")) xs)) "(" (body xs) ")"))
		(define (c-text cs us body) (str (conj (zip (λ (x u) (str x " = " u)) cs us)) " -> ((" (body cs) ") <-> (" (body us) "))"))
		# Q_k = A. x1 .. A. xk BODY (x1 .. xk, a_{k+1} .. a_n), from Q_n = NAME to Q_0 = BODY (a1 .. an)
		(define (s-proof cname xs)
			(lets ((n (length xs))
					(step (λ (k)
						(lets ((eqs (map (λ (i) (if (= i k) '(bi2i mSetEq) refl)) (iota 1 1 (+ n 1))))
								(c `(bi1d (Lsyl ,cname ,(if (= n 1) (car eqs) (lnest 'iand eqs)))))
								(g `(!! get ,(list-ref xs (- k 1)) ,c)))
							(fold (λ (p x) `(!! alimi ,x ,p)) g (reverse (take xs (- k 1))))))))
				(fold (λ (p k) `(Lsyl ,p ,(step k))) (step 1) (iota 2 1 (+ n 1)))))
		(define (i-proof cname sname xs as m sets)
			(lets ((n (length xs)) (g0 (+ 1 m)) # context: NAME, P1 .. Pm, then a_i = X_i
					(at (λ (k) (proj k (+ g0 n))))
					(eqs (map (λ (i) (at (+ g0 i))) (iota 0 1 n)))
					(uses (fold (λ (p i) `(!! opsUse ,(list-ref as i)
							(Lsyl (!! sxb_setE ,(list-ref as i)) (Lsyl sx_indSet ,(proj (+ 1 (list-ref sets i)) (+ g0 i)))) ,p))
						`(mpbid (Lsyl ,cname ,(if (= n 1) (car eqs) (lnest 'iand eqs))) (Lsyl ,sname ,(at 0)))
						(reverse (iota 0 1 n))))
					(applied (fold (λ (p j) `(Lmpd ,(proj (+ 1 j) g0) ,p)) uses (iota 0 1 m))))
				(with-dummies ,xs (fold (λ (p _) `(exp ,p)) applied (iota 0 1 m)))))
		# the declaration of MM0 text in env, as the elaborator's parse-text makes it
		(define (decl env text)
			(lets ((bv (list->bytevector (string->bytes text)))
					(toks atoms (lex bv empty-atoms))
					(r (parse-statement env atoms bv toks)))
				(if (or (fault? r) (not (car r))) (error "arith: no statement:" text (if (fault? r) (fault-message r) "")) (car r))))
		(define (nums p n) (map (λ (i) (string->symbol (str p (number->string i)))) (iota 1 1 (+ n 1))))
		(define (binders ps vs sort) (if (null? vs) "" (str "(" (sp (append ps vs)) ": " sort ") ")))
		# the items of (generate F ..) for the premise def NAME (declared before it, `(def-body xs BODY)` over
		# x1 .. xn): NAME_C, NAME_S, INAME
		(define (premise env name ps n m sets body iname)
			(lets ((xs (nums "x" n)) (cs (nums "X" n)) (us (nums "U" n)) (as (nums "a" n))
					(cname (string->symbol (str name "_C"))) (sname (string->symbol (str name "_S")))
					(h (head-text name ps)))
				(list
					(list 'local (decl env (str "theorem " cname " " (binders ps (append cs us) "class") ": $ " (c-text cs us body) " $;"))
						'(:steps (by cong)))
					(list 'local (decl env (str "theorem " sname " " (binders '() ps "class") (binders '() as "set") "{" (sp xs) ": set}: $ "
							h " -> " (body as) " $;"))
						(s-proof cname xs))
					(list 'pub (decl env (str "theorem " iname " " (binders ps cs "class") ": $ " h " -> " (body cs) " $;"))
						(i-proof cname sname xs as m sets)))))
		(define (nat-hom op hop)
			(λ (v) (str "sx_isNat " (car v) " -> sx_isNat " (cadr v) " -> natv (" op " " (car v) " " (cadr v) ") = " hop " (natv "
				(car v) ") (natv " (cadr v) ")")))
		(def F pub sxc_hAdd ((dummy x1 x2 set)) wff (def-body '(x1 x2) (nat-hom "nat_add" "pAdd")))
		(generate F (λ (env _) (premise env 'sxc_hAdd '() 2 2 '(0 1) (nat-hom "nat_add" "pAdd") 'sxc_add)))
		(def F pub sxc_hMul ((dummy x1 x2 set)) wff (def-body '(x1 x2) (nat-hom "nat_mul" "pMul")))
		(generate F (λ (env _) (premise env 'sxc_hMul '() 2 2 '(0 1) (nat-hom "nat_mul" "pMul") 'sxc_mul)))
		(theorem F pub sxc_x_addr ((X class)) #"sxc_hAdd -> sx_isNat X -> natv (c_x_addr X) = x_addr (natv X)"
			`(exp ,(tr (mp* 'sxc_add 'anl `(La1i ,(sxb-isnat #x400000)) 'anr)
				`(sylc pAddEq (La1i (ax_mp sx_isNat_Z ,(sxb-natv #x400000))) ,refl))))
		(theorem F pub sxc_p4_entryEnd () #"sxc_hAdd -> natv c_p4_entryEnd = p4_entryEnd"
			(tr (mp* 'sxc_add 'Lid '(La1i c_x_elf78Ty) '(La1i c_x_lenMovTy))
				'(sylc pAddEq (La1i sxc_x_elf78) (La1i sxc_x_lenMov))))
		(theorem F pub sxc_p4_slotsLen ((X class))
			#"sxc_hMul -> sx_isNat X -> natv (c_p4_slotsLen X) = p4_slotsLen (natv X)"
			`(exp ,(tr (mp* 'sxc_mul 'anl '(La1i c_x_lenMovTy) 'anr) '(sylc pMulEq (La1i sxc_bk_ten) (La1i mEqId)))))))
