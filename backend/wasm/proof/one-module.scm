# A file is at most 1 module
(define-library (backend wasm proof one-module)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source once) grows)
		(backend wasm proof items)
		(prefix (only (backend wasm proof items) F) backend/wasm/proof/items:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/one-module"))
		(import-unit F backend/wasm/proof/items:F)

		# -- Instructions up to `else` or `end`. The 1st octet of an instruction is none of `if`, `else` and `end`
		(define F
			(fold (λ (u n) (add u (sm "woNot" n) '((o p q r a set) (B class))
						(string-append #"((x_seq o /\ woInstr o a p) /\ wb_byte r B q) /\ (o = r /\ B = " (literal n) ") -> mz = u1")
						'(:steps (by decide woByteOnce))))
				F '(4 5 11)))
		(theorem F woBytesC ((A B N S T class)) #"A = B /\ S = T -> bytes_cat A N S = bytes_cat B N T" (proof (by congr)))
		(theorem F woSetCons ((X S class) (hx #"xSet X") (hs #"xSet S")) #"xSet (seq_cons X S)"
			(closed '(!! opsUse a (La1i (xOneSet hx)) (!! opsUse b (La1i hs) (mpbid (Lsyl woSetC (Lsyl woBytesC (iand anlr anr))) (La1i woCatSetS))))))
		(def F local woEnds ((Z class)) wff #"Z = wb_else \/ Z = wb_end")
		(def F local woCode ((i y set) (dummy z o c p q r s t a b d set)) wff
			(flat #"E. z E. o E. c E. p (y = pr z (pr o (pr c p)) /\ (
				woEnds z /\ (wb_byte o z p /\ c = mz) \/
				E. a E. q E. d ((wb_instr o a q /\ pr z (pr q (pr d p)) e. i) /\ c = seq_cons a d) \/
				E. q E. r E. s E. t E. a E. b E. d (((wb_byte o u4 q /\ wb_byte q u40 r) /\
					(pr wb_else (pr r (pr a s)) e. i /\ (pr wb_end (pr s (pr b t)) e. i /\ pr z (pr t (pr d p)) e. i))) /\
					c = seq_cons (w32_if (w32_sig mz mz) a b) d)))"))
		(theorem F woCodeC ((i y j x set)) #"i = j /\ y = x -> (woCode i y <-> woCode j x)" (proof (by congr)))
		(theorem F woCodeAt ((i y set)) #"iterEdge i y wb_codeRule <-> woCode i y" (with-dummies ,(spares 11) (step-at 'woCodeC)))
		(theorem F woConsC ((X Y S T class)) #"X = Y /\ S = T -> seq_cons X S = seq_cons Y T" (proof (by congr)))
		(theorem F woCodeMore ((r s y set) (bound z set)) (more-of "woCode") (proof (by decide wb_instr wb_byte woEnds (sets woSetCons))))
		(theorem F woCodeMono () #"sx_mono wb_codeRule" (grows 'woCodeAt '(!! woCodeMore z)))
		(define F
			(fold (λ (u n) (add u (sm "woFirst" n) '((o p q r t a set) (B class))
						(string-append #"((x_seq t /\ wb_instr o a p) /\ wb_byte r B q) /\ ((t = o /\ o = r) /\ B = " (literal n) ") -> mz = u1")
						`(Lsyl ,(sm "woNot" n) (iand
							(iand (iand (mpbid (Lsyl woSeqC ,(fst (fst 'anr))) ,(fst (fst 'anl))) (Lsyl woInstrTo ,(snd (fst 'anl)))) ,(snd 'anl))
							(iand ,(snd (fst 'anr)) ,(snd 'anr))))))
				F '(4 5 11)))
		(theorem F woFirstEnd ((o p q r t a set) (B class)) #"((x_seq t /\ wb_instr o a p) /\ (wb_byte r B q /\ woEnds B)) /\ (t = o /\ o = r) -> mz = u1"
			(let ((by (λ (n) `(Lsyl ,(sm "woFirst" n) (iand (iand ,(fst (fst (up 1))) ,(fst (snd (fst (up 1))))) (iand ,(snd (up 1)) anr))))))
				(cases* (snd (snd (fst 'Lid))) (by 5) (by 11))))
		(theorem F woNotEnd ((Z class)) #"woEnds Z /\ Z = u4 -> mz = u1" (proof (by decide)))
		(theorem F woStepRest ((a o s p set)) #"(x_seq o /\ wb_instr s a p) /\ o = s -> x_seq p" '(Lsyl woInstrRestS (ax_mp (ax_mp woInstrTo anim2) anim1)))
		(theorem F woStepOnce ((a b o r s p q set)) #"(x_seq o /\ (wb_instr r a p /\ wb_instr s b q)) /\ (o = r /\ o = s) -> a = b /\ p = q"
			'(Lsyl woInstrOnceS (ax_mp (ax_mp (anim woInstrTo woInstrTo) anim2) anim1)))
		(theorem F woCodeRest ((R M class) (i y set) (bound k o v p z set)) (rest-of "" "woCode")
			(proof (by decide woByteRest woStepRest woUseRestE (same woSeqC) (sets woSetCons))))
		(theorem F woCodeSame ((R class) (i j y x set) (bound k o v p w q z u set)) (same-of "" "woCode")
			(proof (by decide woByteOnce woByteRest woStepRest woStepOnce woFirst4 woFirstEnd woNotEnd woUseRestE woUse (same woConsC) (sets woSetCons))))
		(theorem F woCodeOnce ((Y class)) #"sx_ind wb_codeRule Y -> Y e. loWith woRests wb_codeRule woSames"
			(once (λ (p) p) 'woCodeMono 'woCodeAt 'woCodeRest 'woCodeSame))
		(theorem F woCodeOk () #"woIndOk wb_codeRule" '(!! ax_gen y (Lsyl sx_elAt woCodeOnce)))
		(define F (derived F "woExpr" #"wb_expr O X P" 'woCodeOk (num-set 11)))

		# -- Segments, with the offset as an instruction, and functions
		(theorem F woOneInj ((X Y class)) #"bytes_one X = bytes_one Y /\ xSet X -> X = Y"
			`(!! opsUse i (La1i ,(num-set 0)) (!! opsUse x ,(snd 'anl) ,(tr (sym 'anr)
				`(Lsyl anr (Lsyl (bi1i bytes_oneAt) (mpbid (Lsyl seq_edgeCong ,(fst (fst 'anl))) (Lsyl (bi2i bytes_oneAt) (iand anlr anr)))))))))
		(theorem F woConstInj ((x z set)) #"bytes_one (w32_const u20 x) = bytes_one (w32_const u20 z) -> x = z"
			(let ((v 'xSetS) (s num-set))
				(define (inj a b c d p) `(xInjD ,a ,b ,c ,d ,p))
				(lets ((p `(Lsyl woOneInj (iand Lid (La1i ,(tset '(0 0 32 . x))))))
						(q (snd (inj (s 0) (tset '(0 32 . x)) (s 0) (tset '(0 32 . z)) p)))
						(r (snd (inj (s 0) (tset '(32 . x)) (s 0) (tset '(32 . z)) q))))
					(snd (inj (s 32) v (s 32) v r)))))
		(define const (let ((s num-set)) `(xOneSet (xSetP ,(s 0) (xSetP ,(s 0) (xSetP ,(s 32) xSetS))))))
		(define F
			(closed-item (for-sets (named F "woOffset" #"woExpr O (bytes_one (w32_const u20 X)) P") "woOffset"
				`(Lsyl woExprRest (iand anl (iand anr (La1i ,const))))
				`(Lsyl (anim1 woConstInj) (Lsyl woExprOnce (iand anl (iand anr (La1i (iani ,const ,const))))))) "woOffset"))
		(define F (item F "woElem" #"E. a E. l E. q E. r ((woU32 O mz q /\ woOffset q a r) /\ (woSomes r l P /\ X = w32_segment a l))"
			'woU32Rest 'woU32Once 'woOffsetRest 'woOffsetOnce 'woSomesRest 'woSomesOnce))
		(define F (item F "woFunc" #"E. l E. c E. q ((woLocalLists O l q /\ woExpr q c P) /\ X = pr l c)"
			'woLocalListsRest 'woLocalListsOnce 'woExprRest 'woExprOnce))

		# -- F of an item G behind its size, and as a section with the number N
		(define (sized u f g)
			(lets ((aux (string-append f "Aux")) (to (sm f 'To))
					(u (item u aux (string-append "E. n E. q (woU32 O n q /\\ (" g " q X P /\\ pAdd n (w32_len P) = w32_len q))")
						'woU32Rest 'woU32Once (sm g 'Rest) (sm g 'Once)))
					(u (named u f (string-append "wb_sized o x p (" g " o x p) O X P")))
					(u (add u to '((O X P class)) (string-append f " O X P -> " aux " O X P")
						`(!! eximi n (!! eximi q (ax_mp (ax_mp (!! woByOut o1 x1 p1 ,(sm g 'C)) anim1) anim2))))))
				(closed-item (for-sets u f
					`(Lsyl ,(sm aux 'RestS) (ax_mp (ax_mp ,to anim2) anim1))
					`(Lsyl ,(sm aux 'OnceS) (ax_mp (ax_mp (anim ,to ,to) anim2) anim1))) f)))
		(define (section u f g n)
			(let ((in (string-append g "Sized")))
				(item (sized u in g) f (string-append "E. q (wb_byte O " n " q /\\ " in " q X P)") 'woByteRest 'woByteOnce (sm in 'Rest) (sm in 'Once))))
		(define F (list-of F "woElems" "woElem"))
		(define F (list-of (sized F "woFuncSized" "woFunc") "woCodes" "woFuncSized"))
		(define F (section F "woSec1" "woTypes" "u1"))
		(define F (section F "woSec2" "woImports" "u2"))
		(define F (section F "woSec3" "woIndices" "wb_3"))
		(define F (section F "woSec4" "woTables" "u4"))
		(define F (section F "woSec5" "woMems" "wb_5"))
		(define F (section F "woSec7" "woExports" "wb_7"))
		(define F (section F "woSec9" "woElems" "wb_9"))
		(define F (section F "woSec10" "woCodes" "wb_a"))

		# -- The octets behind the preamble
		(theorem F woLess8 ((N I J class)) #"(pNat N /\ pNat I) /\ (pAdd u8 I = J /\ paLT J N) -> paLT u8 (ms N)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F woLessSum8 ((N class) (j set)) #"(pNat N /\ finiteNat j) /\ pAdd (ms u8) j = ms N -> pAdd u8 j = N" (proof (by lia :cert ((0 1)))))
		(theorem F woGap8 ((N I J class) (bound m set)) #"(pNat N /\ pNat I) /\ (pAdd u8 I = J /\ paLT J N) -> E. m (finiteNat m /\ pAdd u8 m = N)"
			`(Lmpd woLess8 (!! eximd m (exp (iand ,(fst 'anr) (Lsyl woLessSum8 (iand (iand ,(fst (fst 'anl)) ,(fst 'anr)) ,(snd 'anr))))))))
		(theorem F woBehind ((O B class)) #"x_seq O /\ w32_hasAt (seq_drop O u8) mz B -> x_seq (seq_drop O u8)"
			(open 'anr
				(list '(i x)
					(let ((is `(Lsyl (bi1i (!! seq_dropAt j)) ,(snd 'anr))))
						(open (snd is)
							(list '(j)
								(lets ((s `(Lsyl woSeqOf ,(fst (up 2)))) (in `(sylc seq_bound ,s ,(snd 'anr))))
									(open `(Lsyl (!! woGap8 m) (iand (iand (Lsyl seq_nat ,s) (Lsyl indNatCv ,(fst (down is)))) (iand ,(fst 'anr) ,(snd (fst in)))))
										(list '(m)
											`(Lsyl x_seqView (Lsyl (bi2i seq_bytes)
												(Lmpd ,(snd 'anr) (Lmpd (Lsyl indNatCv ,(fst 'anr)) (Lmpd (La1i ,(nat 8)) (Lsyl seq_dropSeq ,(down s))))))))))))))))

		# -- The module: a table and a memory are lists of 1, and behind the last section is nothing
		(theorem F woOneSame ((x z set)) #"bytes_one x = bytes_one z -> x = z" '(Lsyl woOneInj (iand Lid (La1i xSetS))))
		(define (single u f g)
			(let ((one '(xOneSet xSetS)))
				(for-sets (named u f (string-append g " O (bytes_one X) P")) f
					`(Lsyl ,(sm g 'Rest) (iand anl (iand anr (La1i ,one))))
					`(Lsyl (ax_mp woOneSame anim1) (Lsyl ,(sm g 'Once) (iand anl (iand anr (La1i (iani ,one ,one)))))))))
		(define F (single F "woTable1" "woSec4"))
		(define F (single F "woMem1" "woSec5"))
		(def F local woLast ((O X class)) wff #"woSec10 O X mz")
		(theorem F woLastSame ((o r s x z set)) #"(x_seq o /\ (woLast r x /\ woLast s z)) /\ (o = r /\ o = s) -> x = z"
			`(!! opsUse p (La1i ,(num-set 0))
				,(let ((moved (λ (p) `(mpbird (Lsyl woSec10C (iand ,refl (iand ,refl anr))) ,p))) (h (fst 'anl)))
					`(Lsyl anl (Lsyl woSec10OnceS (iand (iand ,(fst h) (iand ,(moved (fst (snd h))) ,(moved (snd (snd h))))) ,(snd 'anl)))))))
		(define file-names '(y m t n l x e c a b d f g h j))
		(define (sections o)
			(string-append "woSec1 " o #" y a /\ woSec2 a m b /\ woSec3 b t d /\ woTable1 d n f /\ woMem1 f l g /\ woSec7 g x h /\ woSec9 h e j /\ woLast j c /\
				w32_len t = w32_len c /\ M = w32_module y (w32_cat m (wb_funcs t c)) (w32_some n) (w32_limits l u10000) mz e mz x mz)"))
		(define all-names "E. y E. m E. t E. n E. l E. x E. e E. c E. a E. b E. d E. f E. g E. h E. j (")
		(def F local woFile ((O M class) (dummy y m t n l x e c a b d f g h j set)) wff (flat (string-append all-names (sections "O"))))
		(def F local woWhole ((O M class) (dummy y m t n l x e c a b d f g h j set)) wff
			(flat (string-append all-names #"(bytes_seq O (w32_len O) /\ seq_take O u8 = wb_preamble) /\ " (sections "(seq_drop O u8)"))))
		(theorem F woFuncsC ((T C S D class)) #"T = S /\ C = D -> wb_funcs T C = wb_funcs S D" (proof (by congr)))
		(theorem F woFileOnce ((o m n set)) #"x_seq o /\ (woFile o m /\ woFile o n) -> m = n"
			(proof (by decide woSec1Rest woSec1Once woSec2Rest woSec2Once woSec3Rest woSec3Once woTable1Rest woTable1Once woMem1Rest woMem1Once
				woSec7Rest woSec7Once woSec9Rest woSec9Once woLastSame (same woCatC woFuncsC))))
		(theorem F woFileC ((O S M class)) #"O = S -> (woFile O M <-> woFile S M)" (proof (by congr)))
		(theorem F woSec1Has ((O X P class)) #"woSec1 O X P -> w32_hasAt O mz u1" '(!! eex q (Lsyl anl anl)))
		# section by section, as a proof has at most 55 bound variables
		(define F
			(fold
				(λ (u s)
					(add u (sm (car s) 'To) '((bound o v p i r s set) (O X P class))
						(string-append "wb_section o v p " (cadr s) " (wb_list i r s (" (caddr s) " i r s) o v p) O X P -> " (car s) " O X P") 'Lid))
				F '(("woSec1" "u1" "wb_functype") ("woSec2" "u2" "wb_import") ("woSec3" "wb_3" "wb_u u20") ("woSec4" "u4" "wb_table") ("woSec5" "wb_5" "wb_mem")
					("woSec7" "wb_7" "wb_export") ("woSec9" "wb_9" "wb_elem") ("woSec10" "wb_a" "wb_code"))))
		(theorem F woToWhole ((O M class)) #"wb_module O M -> woWhole O M"
			(with-dummies (n1 n2 n3 n4 n5 n6) (foldr (λ (x p) `(!! eximi ,x ,p))
				(let ((and-to (λ (p q) `(ax_mp ,q (ax_mp ,p anim)))))
					(fold and-to 'Lid '(woSec1To woSec2To woSec3To woSec4To woSec5To woSec7To woSec9To woSec10To Lid Lid)))
				file-names)))
		(theorem F woWholeSeq ((O M class)) #"woWhole O M -> x_seq (seq_drop O u8)"
			(el-ex file-names `(Lsyl woBehind (iand (Lsyl x_seqView ,(fst (up 10))) (Lsyl woSec1Has ,(at 10 1))))))
		(theorem F woWholeFile ((O M class)) #"woWhole O M -> woFile (seq_drop O u8) M"
			(foldr (λ (x p) `(!! eximi ,x ,p)) (fold (λ (p _) `(ax_mp ,p anim1)) 'anr (iota 0 1 9)) file-names))
		(theorem F pub wb_moduleOnce ((O class) (m n set)) #"wb_module O m /\ wb_module O n -> m = n"
			(let ((moved (λ (p) `(mpbird (Lsyl woFileC anr) (Lsyl woWholeFile (Lsyl woToWhole ,p))))))
				`(!! opsUse o (Lsyl bytes_materialize (Lsyl woWholeSeq (Lsyl woToWhole anl)))
					(Lsyl woFileOnce (iand (mpbird (Lsyl woSeqC anr) (Lsyl woWholeSeq (Lsyl woToWhole ,(fst 'anl)))) (iand ,(moved (fst 'anl)) ,(moved (snd 'anl))))))))))
