# The octets of a list of numbers below 256, and that those below 128 are UTF-8 of themselves
(define-library (frontend lisp push ascii)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push intro) close-1)
		(rename (only (frontend lisp push letters) F mp* list-ind) (F letters))
		(prefix (only (frontend lisp push intro) F) frontend/lisp/push/intro:)
		(prefix (only (frontend lisp push octets) F) frontend/lisp/push/octets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/ascii"))
		(import-unit F frontend/lisp/push/octets:F)
		(import-unit F letters)
		(import-unit F frontend/lisp/push/intro:F)

		# -- What the octets of a list are
		(def F local lhbSpells ((L class)) wff #"lp_octets (lpd_chars L) (sxd_bytes L)")
		(theorem F lhbSpellsC ((L K class)) #"L = K -> (lhbSpells L <-> lhbSpells K)" (proof (by congr)))
		(theorem F lhbSpellsNil () #"lhbSpells sx_Nil"
			'(ax_mp lhoEmpty (bi2i (ax_mp (iani lpd_charsNil sxd_bytesNil) lhoOctetsC))))
		(theorem F lhbSpellsCons ((c l set)) #"(c e. abs_byte /\ sx_isList abs_byte l) /\ lhbSpells l -> lhbSpells (sx_Cons c l)"
			(let*
				((octet '(Lsyl abs_byteE (Lsyl anl anl))) (rest '(Lsyl anr anl)) (nats (fst `(Lsyl abs_octSeq ,rest)))
					(is (mp* 'sxd_bytesCons (fst octet) nats)))
				`(mpbird (Lsyl lhoOctetsC (iand ,(mp* 'lpd_charsCons (fst octet) nats) ,refl))
					(Lsyl (lhoAdd sxd_natvSet sxd_spSet)
						(iand (iand anr (iand (Lsyl natvNat ,(fst octet)) ,(snd octet)))
							(iand ,is
								(iand (Lsyl lhoSet ,(snd `(Lsyl abs_octSeq ,rest)))
									(Lsyl lhoSet ,(snd `(Lsyl abs_octSeq ,(mp* 'sx_isList_Cons '(Lsyl anl anl) rest)))))))))))
		(theorem F lhbSpellsAll ((L class)) #"sx_isList abs_byte L -> lhbSpells L" (list-ind 'lhbSpellsC 'lhbSpellsNil 'lhbSpellsCons))

		# -- Octets below 128
		(def F local lhbAscii ((dummy x set)) class #"{x | sx_isNat x /\ paLT (natv x) u80}")
		(theorem F lhbAsciiC ((A B class)) #"A = B -> (sx_isNat A /\ paLT (natv A) u80 <-> sx_isNat B /\ paLT (natv B) u80)" (proof (by congr)))
		(theorem F lhbAsciiE ((A class)) #"A e. lhbAscii -> sx_isNat A /\ paLT (natv A) u80" '(!! sx_abE x v lhbAsciiC))
		(theorem F lhbAsciiI ((A class)) #"sx_isNat A /\ paLT (natv A) u80 -> A e. lhbAscii" '(sylc (!! sx_abI x v lhbAsciiC) (Lsyl sx_indSet anl) Lid))
		(theorem F lhbBelow ((N class)) #"pNat N /\ paLT N u80 -> paLT N word_mod8" (proof (by lia :cert ((0 1)))))
		(theorem F lhbByte ((A class)) #"A e. lhbAscii -> A e. abs_byte"
			(mp* 'abs_byteI (fst 'lhbAsciiE) `(Lsyl lhbBelow (iand (Lsyl natvNat ,(fst 'lhbAsciiE)) ,(snd 'lhbAsciiE)))))
		(theorem F lhbListC ((T A B class)) #"A = B -> (sx_isList T A <-> sx_isList T B)" '(Lsyl sx_indCong Lid))
		(theorem F lhbBytes ((L class)) #"sx_isList lhbAscii L -> sx_isList abs_byte L"
			(list-ind 'lhbListC 'sx_isList_Nil (mp* 'sx_isList_Cons '(Lsyl lhbByte (Lsyl anl anl)) 'anr)))

		# -- UTF-8 of them
		(theorem F lhbRune ((c l set)) #"paLT c u80 -> lp_rune c (lp_c c l) l" (with-dummies (n1 n2 n3 n4 n5 n6) `(orld (orld (orld (iand Lid ,refl))))))
		(theorem F lhbRuneC ((C L M D K N class)) #"C = D /\ (L = K /\ M = N) -> (lp_rune C L M <-> lp_rune D K N)" (proof (by congr)))
		(theorem F lhbEchoStep ((c o l w z y i set))
			#"((((lp_rune c (lp_c c o) o /\ w = pr o l) /\ z = pr o l) /\ y = pr (lp_c c o) (lp_c c l)) /\ w es. i) /\ z es. i -> lbDecodes i y"
			(proof (by decide lp_rune (same lhbRuneC))))
		(theorem F lhbEchoSet ((c l set)) #"paLT c u80 /\ lp_decodes l l -> lp_decodes (lp_c c l) (lp_c c l)"
			(close-1 'lbDecodesAt 'lhbEchoStep '((2 (8 . c) . l) 2 (8 . c) . l) '(Lsyl lhbRune anl) 'anr))
		(theorem F lhbEchoC ((C L D K class)) #"C = D /\ L = K -> (paLT C u80 /\ lp_decodes L L -> lp_decodes (lp_c C L) (lp_c C L) <-> paLT D u80 /\ lp_decodes K K -> lp_decodes (lp_c D K) (lp_c D K))"
			(proof (by congr)))
		(theorem F lhbEchoOf ((C L class) (hc #"xSet C") (hl #"xSet L")) #"paLT C u80 /\ lp_decodes L L -> lp_decodes (lp_c C L) (lp_c C L)"
			`(ax_mp tru (!! opsUse c1 (La1i hc) (!! opsUse l1 (La1i hl) (mpbid (Lsyl lhbEchoC (iand ,(at 2 1) ,(at 2 2))) (La1i lhbEchoSet))))))
		(def F local lhbEcho ((L class)) wff #"lp_decodes (lpd_chars L) (lpd_chars L)")
		(theorem F lhbEchoesC ((L K class)) #"L = K -> (lhbEcho L <-> lhbEcho K)" (proof (by congr)))
		(theorem F lhbDecodesC ((L K class)) #"L = K -> (lp_decodes L L <-> lp_decodes K K)" (proof (by congr)))
		(theorem F lhbNilEchoes () #"lp_decodes lm_nil lm_nil" (proof (by ground)))
		(theorem F lhbEchoNil () #"lhbEcho sx_Nil" '(ax_mp lhbNilEchoes (bi2i (ax_mp lpd_charsNil lhbDecodesC))))
		(theorem F lhbEchoCons ((c l set)) #"(c e. lhbAscii /\ sx_isList lhbAscii l) /\ lhbEcho l -> lhbEcho (sx_Cons c l)"
			(let ((ascii '(Lsyl lhbAsciiE (Lsyl anl anl))))
				`(mpbird (Lsyl lhbDecodesC ,(mp* 'lpd_charsCons (fst ascii) (fst '(Lsyl abs_octSeq (Lsyl lhbBytes (Lsyl anr anl))))))
					(Lsyl (lhbEchoOf sxd_natvSet sxd_spSet) (iand ,(snd ascii) anr)))))
		(theorem F lhbEchoes ((L class)) #"sx_isList lhbAscii L -> lhbEcho L" (list-ind 'lhbEchoesC 'lhbEchoNil 'lhbEchoCons))))
