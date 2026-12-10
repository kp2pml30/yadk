# Transpiled from R0.2b/basis/set.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b basis set)
	(import (owl toplevel)
		(core file)
		(core mm1))
	(export F)
	(begin
		(define F (unit "R0.2b/basis/set.mm1"))
		(delimiter F #"( [ { ~" #"} ] )")
		(sort F wff strict provable)
		(term F wi ((ph ps wff)) wff)
		(infixr F wi #"->" 25)
		(term F wn ((ph wff)) wff)
		(prefix F wn #"~" 41)
		(axiom F ax_1 ((ph ps wff)) #"ph -> ps -> ph")
		(axiom F ax_2 ((ph ps ch wff)) #"(ph -> ps -> ch) -> (ph -> ps) -> ph -> ch")
		(axiom F ax_3 ((ph ps wff)) #"(~ph -> ~ps) -> ps -> ph")
		(axiom F ax_mp ((ph ps wff) (_ #"ph") (_ #"ph -> ps")) #"ps")
		(theorem F pub a1i ((ph ps wff) (h #"ph")) #"ps -> ph"
			'(ax_mp h ax_1))
		(def F wb ((ph ps wff)) wff #"~((ph -> ps) -> ~(ps -> ph))")
		(infixl F wb #"<->" 20)
		(theorem F a2i ((ph ps ch wff) (h #"ph -> ps -> ch")) #"(ph -> ps) -> ph -> ch"
			'(ax_mp h ax_2))
		(theorem F mpd ((ph ps ch wff) (h1 #"ph -> ps") (h2 #"ph -> ps -> ch")) #"ph -> ch"
			'(ax_mp h1 (ax_mp h2 ax_2)))
		(theorem F id ((ph wff)) #"ph -> ph"
			'(mpd (! ax_1 _ ph) ax_1))
		(theorem F syl ((ph ps ch wff) (h1 #"ps -> ch") (h2 #"ph -> ps")) #"ph -> ch"
			'(mpd h2 (a1i h1)))
		(theorem F a2d ((ph ps ch th wff) (h #"ph -> ps -> ch -> th")) #"ph -> (ps -> ch) -> ps -> th"
			'(syl ax_2 h))
		(theorem F com12 ((ph ps ch wff) (h #"ph -> ps -> ch")) #"ps -> ph -> ch"
			'(syl (a2i h) ax_1))
		(theorem F mpcom ((ph ps wff)) #"ph -> (ph -> ps) -> ps"
			'(com12 id))
		(theorem F imidm ((ph ps wff)) #"(ph -> ph -> ps) -> ph -> ps"
			'(a2i mpcom))
		(theorem F imim2 ((ph ps ch wff)) #"(ps -> ch) -> (ph -> ps) -> ph -> ch"
			'(a2d ax_1))
		(theorem F con1 ((ph ps wff)) #"(~ph -> ps) -> (~ps -> ph)"
			'(syl ax_3
				(ax_mp
					(ax_mp
						(syl (ax_mp (! imidm ph ph) (syl (a2i ax_3) (a1i (a1i (! id ph))))) (syl ax_3 ax_1))
						ax_3) imim2)))
		(theorem F con2 ((ph ps wff)) #"(ph -> ~ps) -> (ps -> ~ph)"
			'(syl ax_3 (com12 (syl (com12 id) (ax_mp id con1)))))
		(theorem F pub bi1 ((ph ps wff)) #"(ph <-> ps) -> ph -> ps"
			'(ax_mp (syl ax_3 ax_1) con1))
		(theorem F pub bi2 ((ph ps wff)) #"(ph <-> ps) -> ps -> ph"
			'(ax_mp ax_1 con1))
		(theorem F pub bi3 ((ph ps wff)) #"(ph -> ps) -> (ps -> ph) -> (ph <-> ps)"
			'(syl con2 (com12 id)))
		(theorem F biid ((ph wff)) #"ph <-> ph"
			'(ax_mp id (ax_mp id bi3)))
		(def F wa ((ph ps wff)) wff #"~(ph -> ~ps)")
		(infixl F wa #"/\" 34)
		(theorem F pub df_an ((ph ps wff)) #"(ph /\ ps) <-> ~(ph -> ~ps)"
			'biid)
		(def F or ((ph ps wff)) wff #"~ph -> ps")
		(infixl F or #"\/" 30)
		(theorem F pub df_or ((ph ps wff)) #"(ph \/ ps) <-> ~ph -> ps"
			'biid)
		(term F wtru () wff)
		(prefix F wtru #"T." max)
		(axiom F tru () #"T.")
		(theorem F pub df_tru ((ph wff)) #"T. <-> (ph <-> ph)"
			'(ax_mp (a1i tru) (ax_mp (a1i biid) bi3)))
		(sort F set pure)
		(term F wal ((bound x set) (ph (wff x))) wff)
		(prefix F wal #"A." 41)
		(def F wex ((bound x set) (ph (wff x))) wff #"~(A. x ~ph)")
		(prefix F wex #"E." 41)
		(theorem F pub df_ex ((bound x set) (ph (wff x))) #"E. x ph <-> ~(A. x ~ph)"
			'biid)
		(axiom F ax_gen ((bound x set) (ph (wff x)) (_ #"ph")) #"A. x ph")
		(axiom F ax_4 ((bound x set) (ph ps (wff x))) #"A. x (ph -> ps) -> A. x ph -> A. x ps")
		(axiom F ax_5 ((bound x set) (ph wff)) #"ph -> A. x ph")
		(term F weq ((a b set)) wff)
		(infixl F weq #"=s" 50)
		(term F wel ((a b set)) wff)
		(infixl F wel #"es." 50)
		(def F weu ((bound x set) (ph (wff x)) (dummy y set)) wff #"E. y A. x (ph <-> x =s y)")
		(prefix F weu #"E!" 41)
		(theorem F pub df_eu ((bound x y set) (ph (wff x))) #"E! x ph <-> E. y A. x (ph <-> x =s y)"
			'biid)
		(axiom F ax_6 ((bound x set) (a set)) #"E. x x =s a")
		(axiom F ax_7 ((a b c set)) #"a =s b -> a =s c -> b =s c")
		(axiom F ax_8 ((a b c set)) #"a =s b -> a es. c -> b es. c")
		(axiom F ax_9 ((a b c set)) #"a =s b -> c es. a -> c es. b")
		(axiom F ax_10 ((bound x set) (ph (wff x))) #"~(A. x ph) -> A. x ~(A. x ph)")
		(axiom F ax_11 ((bound x y set) (ph (wff x y))) #"A. x A. y ph -> A. y A. x ph")
		(axiom F ax_12 ((bound x set) (a set) (ph (wff x))) #"x =s a -> ph -> A. x (x =s a -> ph)")
		(def F sb ((a set) (bound x set) (ph (wff x)) (dummy y set)) wff
			#"A. y (y =s a -> A. x (x =s y -> ph))")
		(notation F sb ((a set) (bound x set) (ph (wff x))) wff (#"[" 41) a (#"/" 0) x (#"]" 0) ph)
		(theorem F pub df_sb ((a set) (bound x y set) (ph (wff x)))
			#"[a / x] ph <-> A. y (y =s a -> A. x (x =s y -> ph))"
			'biid)
		(axiom F ax_ext ((bound x set) (a b set)) #"A. x (x es. a <-> x es. b) -> a =s b")
		(axiom F ax_rep ((bound x y z set) (a set) (ph (wff y z)))
			#"A. y E. x A. z (ph -> z =s x) -> E. x A. z (z es. x <-> E. y (y es. a /\ ph))")
		(axiom F ax_pow ((bound x y z set) (a set)) #"E. x A. y (A. z (z es. y -> z es. a) -> y es. x)")
		(axiom F ax_un ((bound x y z set) (a set)) #"E. x A. y (E. z (y es. z /\ z es. a) -> y es. x)")
		(axiom F ax_reg ((bound x y set) (a set))
			#"E. x x es. a -> E. x (x es. a /\ A. y (y es. x -> ~ y es. a))")
		(axiom F ax_inf ((bound x set) (a set) (bound y z set))
			#"E. x (a es. x /\ A. y (y es. x -> E. z (y es. z /\ z es. x)))")
		(sort F class strict)
		(term F cab ((bound x set) (ph (wff x))) class)
		(term F welc ((a set) (A class)) wff)
		(infixl F welc #"ec." 50)
		(notation F cab ((bound x set) (ph (wff x))) class (#"{" max) x (#"|" 0) ph (#"}" 0))
		(axiom F ax_8b ((a b set) (A class)) #"a =s b -> a ec. A -> b ec. A")
		(axiom F ax_clab ((a set) (bound x set) (ph (wff x))) #"a ec. {x | ph} <-> [a / x] ph")
		(def F wceq ((A B class) (dummy x set)) wff #"A. x (x ec. A <-> x ec. B)")
		(infixl F wceq #"=" 50)
		(theorem F pub df_cleq ((bound x set) (A B class)) #"A = B <-> A. x (x ec. A <-> x ec. B)"
			'biid)
		(theorem F eqcid ((A class)) #"A = A"
			'(!! ax_gen x biid))
		(def F cv ((a set) (dummy x set)) class #"{x | x es. a}")
		(coercion F cv set class)
		(theorem F pub df_sab ((bound x set) (a set)) #"a = {x | x es. a}"
			'eqcid)
		(def F wcel ((A B class) (dummy x set)) wff #"E. x (x = A /\ x ec. B)")
		(infixl F wcel #"e." 50)
		(theorem F pub df_clel ((bound x set) (A B class)) #"A e. B <-> E. x (x = A /\ x ec. B)"
			'biid)))
