# The patterns of a placed block are well-formed: the fields of a constructor's pattern match lists of their length alone
(define-library (frontend sx baseline proof sim-spine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) closed spec)
		(only (frontend sx baseline proof sim-go-pats) down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-parts) F) frontend/sx/baseline/proof/sim-parts:)
		(prefix (only (frontend sx baseline proof sim-pats) F) frontend/sx/baseline/proof/sim-pats:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-spine"))
		(import-unit F frontend/sx/baseline/proof/sim-parts:F)
		(import-unit F frontend/sx/baseline/proof/sim-pats:F)
		(define V 'xSetS)
		(define any `(La1i ,V))

		# -- A block for what is left of a row

		(define (left n r v m a f e l) (string-append "skq_placed Q A " n " (sx_dPats " r " " v " " m " " a " " f " " e ") " l))
		(define some-left "E. n E. v E. m E. a E. f E. e E. l ")
		(def F local sksAt ((Q A R class) (dummy n v m a f e l set)) wff (string-append some-left (left "n" "R" "v" "m" "a" "f" "e" "l")))
		(define (at-names p body) (open `(Lsyl Lid ,p) (list '(n v m a f e l) body)))
		(theorem F sksAtC ((Q A R N W M D F E L B C G H I J K class))
			(string-append "(((((N = B /\\ W = C) /\\ M = G) /\\ D = H) /\\ F = I) /\\ E = J) /\\ L = K -> (" (left "N" "R" "W" "M" "D" "F" "E" "L") " <-> " (left "B" "R" "C" "G" "H" "I" "J" "K") ")")
			(proof (by congr)))
		(theorem F sksAtEx ((Q A R class) (bound n v m a f e l set)) (string-append some-left (left "n" "R" "v" "m" "a" "f" "e" "l") " -> sksAt Q A R") 'Lid)
		(theorem F sksAtI ((Q A R N W D L class) (m f e set) (hn #"xSet N") (hv #"xSet W") (hd #"xSet D") (hl #"xSet L")) (string-append (left "N" "R" "W" "m" "D" "f" "e" "L") " -> sksAt Q A R")
			`(Lsyl (!! sksAtEx n1 v1 m1 a1 f1 e1 l1)
				,(exists '(n1 v1 m1 a1 f1 e1 l1) 'sksAtC `((La1i hn) (La1i hv) ,any (La1i hd) ,any ,any (La1i hl)) 'Lid)))
		(define (step d) (string-append (left "n" "K" "v" "m" "a" "f" "e" "l") " /\\ sk_step (sx_dPats K v m a f e) l A = " d " -> sksAt Q A R"))
		(theorem F sksAtGo ((Q A R K W class) (n v m a f e l set) (hw #"xSet W")) (step "sx_mGo (sx_dPats R W m a f e) sx_Nil")
			`(Lsyl (sksAtI ,V hw ,V ,(closed 'nat_addSet V (closed 'list_lenSet 'sx_Nil_set))) skq_next))
		(theorem F sksAtEnd ((Q A R K W D T I class) (n v m a f e l set) (hw #"xSet W") (hd #"xSet D")) (step "sx_mEnd T (sx_Cons (sx_dPats R W m D f e) I)")
			`(Lsyl (!! eex k (sksAtI sxd_natvSet hw hd ,V)) (!! sksLater k)))

		# -- What the patterns are, by induction: those that the compiler takes at a value and as the rest of the fields

		(define (matched v g h) (string-append "(sxm_binds (srd_pat X) " v " " g " " h " -> skd_len (natv (sk_count X)) " v ")"))
		(def F local sksSpine ((X class) (dummy v g h set)) wff (string-append "A. v A. g A. h " (matched "v" "g" "h")))
		(define (at-value r) (string-append "(sksAt Q A (sx_Cons (sx_at X) " r ") -> sksAt Q A " r ")"))
		(define (at-fields r m i) (string-append "(sksAt Q A (sx_Cons (sx_fields X " m " " i ") " r ") -> sksSpine X /\\ sksAt Q A " r ")"))
		(def F local sksValueOk ((Q A X class) (dummy r set)) wff (string-append "A. r " (at-value "r")))
		(def F local sksFieldsOk ((Q A X class) (dummy r m i set)) wff (string-append "A. r A. m A. i " (at-fields "r" "m" "i")))
		(def F local sksOk ((Q A X class)) wff "sksValueOk Q A X /\\ sksFieldsOk Q A X")
		(theorem F sksOkC ((Q A X Y class)) "X = Y -> (sksOk Q A X <-> sksOk Q A Y)" (proof (by congr)))
		(theorem F sksValueC ((Q A X R S class)) (string-append "R = S -> (" (at-value "R") " <-> " (at-value "S") ")") (proof (by congr)))
		(theorem F sksValueE ((Q A X R class) (hr #"xSet R")) (string-append "sksValueOk Q A X -> " (at-value "R")) `(sylc (!! skqSpec r1 sksValueC) (La1i hr) Lid))
		(theorem F sksValueI ((Q A X class) (bound r set)) (string-append "A. r " (at-value "r") " -> sksValueOk Q A X") 'Lid)
		(theorem F sksFieldsC ((Q A X R M I S N J class)) (string-append "(R = S /\\ M = N) /\\ I = J -> (" (at-fields "R" "M" "I") " <-> " (at-fields "S" "N" "J") ")") (proof (by congr)))
		(theorem F sksFieldsE ((Q A X R M I class) (hr #"xSet R") (hm #"xSet M") (hi #"xSet I")) (string-append "sksFieldsOk Q A X -> " (at-fields "R" "M" "I"))
			(spec '(r1 m1 i1) 'sksFieldsC '((La1i hr) (La1i hm) (La1i hi)) 'Lid))
		(theorem F sksFieldsAll ((Q A X class) (bound r m i set)) (string-append "A. r A. m A. i " (at-fields "r" "m" "i") " -> sksFieldsOk Q A X") 'Lid)
		(theorem F sksSpineAtC ((X V G H W I J class)) (string-append "(V = W /\\ G = I) /\\ H = J -> (" (matched "V" "G" "H") " <-> " (matched "W" "I" "J") ")") (proof (by congr)))
		(theorem F sksSpineE ((X V G H class) (bound v2 g2 h2 set) (hv #"xSet V") (hg #"xSet G") (hh #"xSet H")) (string-append "sksSpine X -> " (matched "V" "G" "H"))
			(spec '(v2 g2 h2) 'sksSpineAtC '((La1i hv) (La1i hg) (La1i hh)) 'Lid))
		(theorem F sksSpineI ((X class) (bound v g h set)) (string-append "A. v A. g A. h " (matched "v" "g" "h") " -> sksSpine X") 'Lid)
		(theorem F sksSpineNil () "sksSpine sx_pNil"
			`(ax_mp (!! ax_gen v (!! ax_gen g (!! ax_gen h
					,(note `(Lsyl (bi1i (smBindNil ,V ,V)) (mpbid (Lsyl smBindC (iand (iand (La1i srd_patNil) ,refl) (iand ,refl ,refl))) Lid))
						`(mpbird (Lsyl congr_skd_len (iand (La1i sksCount0) (Lsyl anl anr))) (La1i (!! sksLen0I q9)))))))
				(!! sksSpineI v g h)))
		(theorem F sksSpineArg ((p q set)) "(sx_isSPat p /\\ sx_isSPat q) /\\ sksSpine q -> sksSpine (sx_pArg p q)"
			(let ((types (λ (n) (down '(Lsyl anl anl) n))))
				`(Lsyl (!! sksSpineI v g h) (!! iald v (!! iald g (!! iald h (exp
					,(uses '(v1 w1 k1) `(Lsyl (bi1i (!! smBindArg v1 w1 k1 srd_patSet srd_patSet ,V ,V))
							(mpbid (Lsyl smBindC (iand (iand (Lsyl (imp srd_patArg) ,(types 0)) ,refl) (iand ,refl ,refl))) anr))
						`(mpbird (Lsyl congr_skd_len (iand (Lsyl sksCountS ,(down 'anl 2)) (Lsyl anl anr)))
							(Lsyl (!! sksLenSI1 l2 s2 w2 r2 q5 w5 sxd_natvSet ,V) (iand (Lsyl sksCountNat (Lsyl anr ,(down 'anl 2)))
								(Lmpd ,(pth 'anr 'anr 'anr) (Lsyl (!! sksSpineE v2 g2 h2 ,V ,V ,V) ,(down 'anr 2))))))))))))))

		# with the names of a block for `at X` or for the fields of X, and the rest `r`, before BODY; what is known of X is 2 up
		(define (at-value-of body) `(Lsyl (!! sksValueI r) (!! iald r (exp ,(at-names 'anr body)))))
		(define (at-fields-of body) `(Lsyl (!! sksFieldsAll r m0 i0) (!! iald r (!! iald m0 (!! iald i0 (exp ,(at-names 'anr body)))))))
		(define (value-by thm facts) `(Lsyl ,thm ,facts))
		(define (goes placed val . hw) `(Lsyl (sksAtGo ,(if (null? hw) V (car hw))) (iand ,placed ,val)))
		(define (stops placed val) `(sylc absurd (Lsyl skq_never ,placed) ,val))
		(define (dpats-of placed) `(Lsyl sksdPatsTy (Lsyl anl (Lsyl anl (Lsyl skq_type ,placed)))))
		(define (env-of placed) (pth (dpats-of placed) 'anl 'anl 'anl 'anl 'anr))
		# the block, behind a case
		(define before '(Lsyl anr anl))

		(theorem F sksOkAny ((Q A class)) "sksOk Q A sx_pAny"
			`(ax_mp tru (iand ,(at-value-of (goes 'anr (value-by 'sksStepAny (facts refl refl)))) ,(at-fields-of (stops 'anr (value-by 'sksStepFieldsAny (facts refl refl)))))))
		(theorem F sksOkNil ((Q A class)) "sksOk Q A sx_pNil"
			`(ax_mp tru (iand ,(at-value-of (stops 'anr (value-by 'sksStepAtNil (facts refl refl))))
				,(at-fields-of `(iand (La1i sksSpineNil) ,(goes 'anr (value-by 'sksStepNoField (facts refl refl))))))))
		(theorem F sksOkVar ((Q A class) (x set)) "sksOk Q A (sx_pVar x)"
			`(ax_mp tru (iand
				,(at-value-of (open `(Lsyl (!! sksSEnv w1 w2 m1 m2) ,(env-of 'anr))
					(list '() (stops before (value-by 'sksStepVarNone (facts refl refl 'anr))))
					(list '(w1 w2) (stops before (value-by 'sksStepVarHas (facts refl refl '(Lsyl anr anr)))))
					(list '(w1) (goes before(value-by 'sksStepVar (facts refl refl '(Lsyl anr anr))) (closed 'sx_vHas_set V V)))))
				,(at-fields-of (stops 'anr (value-by 'sksStepFieldsVar (facts refl refl)))))))
		(theorem F sksOkCon ((Q A class) (t q set)) "(sx_isNat t /\\ sx_isSPat q) /\\ sksOk Q A q -> sksOk Q A (sx_pCon t q)"
			(let ((types (down 'anl 2)))
				`(iand
					,(at-value-of (open `(Lsyl (!! skqOptions w1 m1) (sylc sk_tagTy (Lsyl anl ,types) (Lsyl sk_countTy (Lsyl anr ,types))))
						(list '() (stops before (value-by 'sksStepNoTag (facts refl refl 'anr))))
						(list '(w1) `(Lsyl anr (Lmpd (Lsyl (sksAtEnd ,V ,V) (iand ,before,(value-by 'sksStepTest (facts refl refl '(Lsyl anr anr)))))
							(Lsyl (sksFieldsE ,V ,(closed 'nat_predSet (closed 'sk_sizeSet V)) sx_Z_set) (Lsyl anr ,(down 'anr 3))))))))
					,(at-fields-of (stops 'anr (value-by 'sksStepFieldsCon (facts refl refl)))))))
		(define rest-set (closed 'sx_fields_set V V (closed 'nat_incSet V)))
		(theorem F sksOkArg ((Q A class) (p q set)) "((sx_isSPat p /\\ sksOk Q A p) /\\ sx_isSPat q) /\\ sksOk Q A q -> sksOk Q A (sx_pArg p q)"
			(let*
				((known (λ (p) (down p 3))) (p-ty (λ (n) (down (pth 'anl 'anl 'anl) n))) (q-ty (λ (n) (down '(Lsyl anr anl) n)))
					# from a block for the fields left, N names deep
					(rest (λ (p) `(Lmpd ,p (Lsyl (sksFieldsE ,V ,V ,(closed 'nat_incSet V)) ,(known '(Lsyl anr anr))))))
					(both (λ (p) (note (rest p) `(iand (Lsyl sksSpineArg (iand (iand ,(p-ty 4) ,(q-ty 4)) (Lsyl anl anr))) (Lsyl anr anr)))))
					(field (λ (kind eq)
						(both `(Lmpd (Lsyl (sksAtEnd ,(closed 'sx_vAnon_set V) ,(closed 'nat_incSet V))
									(iand ,before ,(value-by 'sksStepField(facts refl refl `(mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode))) (La1i ,(sx-sym-ne kind 'pAny)))))))
								(Lsyl (sksValueE ,(closed 'sx_Cons_set rest-set V)) (Lsyl anl ,(known (pth 'anl 'anl 'anr)))))))))
				`(iand
					,(at-value-of (stops 'anr (value-by 'sksStepAtArg (facts refl refl))))
					,(at-fields-of (open `(Lsyl (!! sksSPat p2 q2 m1 m2) ,(p-ty 2))
						(list '() (both (goes before (value-by 'sksStepSkip (facts refl refl 'anr)))))
						(list '() (field 'pNil 'anr))
						(list '(p2) (field 'pVar '(Lsyl anr anr)))
						(list '(p2 q2) (field 'pCon '(Lsyl anr anr)))
						(list '(p2 q2) (field 'pArg '(Lsyl anr anr))))))))
		(theorem F sksOkAll ((Q A X class)) "sx_isSPat X -> sksOk Q A X"
			(let ((in (λ (set p) `(sylc (!! sx_abI o v sksOkC) (La1i ,set) ,p))) (out '(!! sx_abE o v sksOkC)))
				`(Lsyl ,out (!! sx_isSPatInd a b (ax_mp tru ,(in 'sx_pAny_set '(La1i sksOkAny))) (ax_mp tru ,(in 'sx_pNil_set '(La1i sksOkNil)))
					,(in (closed 'sx_pVar_set V) '(La1i sksOkVar)) (exp (exp ,(in (closed 'sx_pCon_set V V) `(Lsyl sksOkCon (iand anl (Lsyl ,out (Lsyl sx_elOf anr)))))))
					(exp (exp (exp ,(in (closed 'sx_pArg_set V V)
						`(Lsyl sksOkArg (iand (iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl ,out (Lsyl sx_elOf (Lsyl anr (Lsyl anl anl))))) (Lsyl anr anl)) (Lsyl ,out (Lsyl sx_elOf anr))))))))))))
		# the test of a placed block: the constructor's pattern matches lists of its length
		(theorem F sksConOk ((Q A N L V G H class) (t q r v n a f e set) (hv #"xSet V") (hg #"xSet G") (hh #"xSet H") (hn #"xSet N") (hl #"xSet L"))
			"((sx_isNat t /\\ sx_isSPat q) /\\ skq_placed Q A N (sx_dPats (sx_Cons (sx_fields q (nat_pred (sk_size v)) sx_Z) r) v n a f e) L) /\\ sxm_binds (srd_pat q) V G H -> skd_len (natv (sk_count q)) V"
			`(Lmpd anr (Lsyl (!! sksSpineE v2 g2 h2 hv hg hh) (Lsyl anl (Lmpd (Lsyl (sksAtI hn ,V ,V hl) (Lsyl anr anl))
				(Lsyl (sksFieldsE ,V ,(closed 'nat_predSet (closed 'sk_sizeSet V)) sx_Z_set) (Lsyl anr (Lsyl sksOkAll (Lsyl anr (Lsyl anl anl))))))))))))
