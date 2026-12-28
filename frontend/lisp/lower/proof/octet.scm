# The octet at an index in the runtime: `octet-at`
(define-library (frontend lisp lower proof octet)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 enter run-let)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(frontend lisp lower proof lets)
		(prefix (only (frontend lisp lower proof rests) F) frontend/lisp/lower/proof/rests:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/octet"))
		(import-unit F frontend/lisp/lower/proof/rests:F)
		(define V 'xSetS)
		(define heap (expt 2 31))

		# -- The read

		(theorem F lzWordParts ((H X W class) (bound o r b s d set))
			#"lz_word H X W -> E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has H o yo_refKind r b s d) /\ mem_raw_loadRel d mz u8 W)" 'Lid)
		(theorem F lzPowSame ((A B class)) #"A = B -> pow2 A = pow2 B" (proof (by congr)))
		(theorem F lzWordLess ((H X W class) (bound o r b s d set)) #"lz_word H X W -> paLT W word_mod64"
			(uses '(o r b s d) '(!! lzWordParts o r b s d)
				`(mpbid (La1i (ordLtCongR (Teqtr (ax_mp lzEightWide lzPowSame) abp_pow64))) ,(pth 'anr 'anr 'anr 'anl 'anr 'anr))))
		(theorem F pub lz_wordLow ((H X W class)) #"lz_word H X W -> paLT W word_mod64" (named 'lzWordLess))
		(theorem F lzOctetParts ((H X S N class) (bound o r b s d set))
			#"lz_octets H X S N -> E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has H o yo_refKind r b s d) /\ (bytes_seq S N /\ bytes_slice d u8 N = S))" 'Lid)
		(theorem F lzSliceLen ((D A N M class)) #"N = M -> bytes_slice D A N = bytes_slice D A M" (proof (by congr)))
		(theorem F lzPartBuf ((D S N class)) #"bytes_seq S N /\ bytes_slice D u8 N = S -> skm_buf D u8 N S"
			(let ((len '(Lsyl x_seqLength anl)) (nat '(Lsyl bytes_nat anl)))
				`(iand (iand (iand (La1i ,(bkM-nat 8)) ,nat) (iand (Lsyl x_seqView anl) (mpbird (noteqd (Lsyl ordLtCongR ,len)) (Lsyl sklNoLtSelf ,nat))))
					(iand (mpbird (Lsyl xSeqC anr) anl) (mEqTrd (Lsyl lzSliceLen ,len) anr)))))
		(theorem F lzOpOctet ((P H M G A J X S N class) (i c set) (bound o r b s d set) (hA #"xSet A") (hJ #"xSet J"))
			(str #"((xSet H /\ xSet M) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((skv_is G A (pr yo_any X) /\ skv_is G J (pr (yb_bv u40) (pAdd u8 i))) /\ "
				#"(lz_octets H X S N /\ bytes_at S i c)) -> skv_op P (yo_readOctets u1 A J) H M G (pr (yb_bv u8) c) H M")
			(uses '(o r b s d) `(Lsyl (!! lzOctetParts o r b s d) ,(pth 'anr 'anr 'anl))
				(let ((q (λ path (apply pth (cons 'anl path)))) (seq (pth 'anr 'anr 'anl)))
					`(Lsyl (skv_opReadOctets hA hJ ,(num 1) ,(num 8) skn8Is)
						(iand ,(q 'anl 'anl)
							(iand
								(iand
									(iand (mpbid (Lsyl lzAtObject ,(pth 'anr 'anl 'anl)) ,(q 'anr 'anl 'anl)) (Lsyl lzObjectOf (iand ,(q 'anl 'anr 'anl) ,(pth 'anr 'anl 'anr))))
									(iand ,(q 'anr 'anl 'anr) (Lsyl skn_load (iand (Lsyl lzPartBuf ,(snd 'anr)) ,(q 'anr 'anr 'anr)))))
								(iand (Lsyl abpD_natSet (sylc pAddNat (La1i ,(bkM-nat 8)) (word_belowNat (Lsyl anl (Lsyl sknBound (iand ,seq ,(q 'anr 'anr 'anr))))))) (La1i ,V))))))))
		(theorem F pub lz_opOctet ((P H M G A J X S N class) (i b set) (hA #"xSet A") (hJ #"xSet J"))
			(str #"((xSet H /\ xSet M) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((skv_is G A (pr yo_any X) /\ skv_is G J (pr (yb_bv u40) (pAdd u8 i))) /\ "
				#"(lz_octets H X S N /\ bytes_at S i b)) -> skv_op P (yo_readOctets u1 A J) H M G (pr (yb_bv u8) b) H M")
			(named '(lzOpOctet hA hJ)))

		# -- The results

		(define (row a b v) (str "(" a " = lp_bytes y /\\ " b " = lp_nat n) /\\ ((x_seq y /\\ bytes_at y n b) /\\ " v " = lp_nat b)"))
		(define (some-row a b v) (str "E. y E. n E. b (" (row a b v) ")"))
		(def F lz_octetOf ((A B class) (dummy v y n b set)) class (str "{v | " (some-row "A" "B" "v") "}"))
		(theorem F lzOctetRowC ((A B V X class) (bound y n b set)) (str "V = X -> (" (some-row "A" "B" "V") " <-> " (some-row "A" "B" "X") ")") (proof (by congr)))
		(theorem F lzOctetHas ((A B class) (v set) (bound y n b set))
			#"((A = lp_bytes y /\ B = lp_nat n) /\ (x_seq y /\ bytes_at y n b)) /\ v = lp_nat b -> v e. lz_octetOf A B"
			(named `(Lsyl (!! sx_abI q1 q2 (!! lzOctetRowC y n b) ,V) ,(ex '(y n b) `(iand ,(fst 'anl) (iand ,(snd 'anl) anr))))))
		(theorem F lzOctetArg ((A B M class)) #"A = B -> (A e. M <-> B e. M)" (proof (by congr)))
		(theorem F lzOctetIn ((A B class) (bound y n b v set))
			#"(A = lp_bytes y /\ B = lp_nat n) /\ (x_seq y /\ bytes_at y n b) -> lp_nat b e. lz_octetOf A B"
			`(!! opsUse v (La1i (xSetP ,(num 8) ,V)) (mpbid (Lsyl lzOctetArg anr) (!! lzOctetHas y n b))))
		(theorem F lzBytesArg ((A B class)) #"A = B -> lp_bytes A = lp_bytes B" (proof (by congr)))
		(theorem F lzBytesSome ((A class) (y set) (bound s set)) #"A = lp_bytes y -> E. s A = lp_bytes s" (put-as 's V '(mEqTrd anl (opsSym (Lsyl lzBytesArg anr)))))
		(theorem F lzOctetE ((A B V class) (bound y n b set)) (str "V e. lz_octetOf A B -> " (some-row "A" "B" "V")) (named '(!! sx_abE q1 q2 (!! lzOctetRowC y n b))))
		(theorem F lzNoOctet ((G wff) (A B class) (bound v y n b set) (h #"G /\ ((A = lp_bytes y /\ B = lp_nat n) /\ ((x_seq y /\ bytes_at y n b) /\ v = lp_nat b)) -> mz = u1")) #"G -> ~ E. v v e. lz_octetOf A B"
			`(mtd (La1i ,(ne 0 1)) (com12 (!! eex v (com12 (exp ,(uses '(y n b) '(Lsyl (!! lzOctetE y n b) anr) `(Lsyl h (iand ,(up 2) anr)))))))))

		# -- The index

		(define at-q " /\\ (pNat Q /\\ W = pMul u2 Q)")
		(theorem F lzNegHigh ((N W class)) #"(pNat N /\ paLT N u20000000) /\ (pNat W /\ pAdd W (pMul u2 (ms N)) = u80000000) -> ~ paLT W u10000000" (proof (by lia :cert ((0 -1) (1 2)))))
		(theorem F lzTwiceLow ((Q W class)) #"(pNat Q /\ W = pMul u2 Q) /\ paLT Q u8000000 -> paLT W u10000000" (proof (by lia :cert ((0 1) (1 2)))))
		(theorem F lzHalfIs ((V W Q class) (bound n set)) (str "(lz_number V W" at-q ") /\\ paLT Q u8000000 -> V = lp_nat Q")
			(uses '(n) `(Lsyl (!! lzNumberE n) ,(fst 'anl))
				(split (snd 'anr)
					`(mEqTrd ,(fst 'anr) (Lsyl lzNatC (Lsyl lzTwiceOnce (iand (iand ,(pth (up 1) 'anr 'anl 'anl) ,(pth (up 2) 'anl 'anr 'anl)) (mEqTrd (opsSym ,(snd 'anr)) ,(pth (up 2) 'anl 'anr 'anr))))))
					`(sylc absurd
						(Lsyl lzNegHigh (iand ,(pth (up 1) 'anr 'anl)
							(iand (mpbird (Lsyl bNatCong ,(pth (up 2) 'anl 'anr 'anr)) (sylc pMulNat (La1i ,(bkM-nat 2)) ,(pth (up 2) 'anl 'anr 'anl))) ,(snd 'anr))))
						(Lsyl lzTwiceLow (iand ,(pth (up 2) 'anl 'anr) ,(snd (up 2))))))))
		(theorem F lzHalfNat ((V W Q class)) (str "(lz_number V W" at-q ") /\\ paLT Q u8000000 -> V = lp_nat Q") (named 'lzHalfIs))
		(theorem F lzNegNo ((Z class) (n k set)) #"Z = lp_neg n /\ Z = lp_nat k -> mz = u1" '(:steps (by decide)))
		(theorem F lzSameBytes ((Z class) (n k set)) #"Z = lp_bytes n /\ Z = lp_bytes k -> n = k" '(:steps (by decide)))
		(theorem F lzIndexIs ((V W Q class) (k set) (bound n set)) (str "(lz_number V W" at-q ") /\\ V = lp_nat k -> k = Q")
			(uses '(n) `(Lsyl (!! lzNumberE n) ,(fst 'anl))
				(split (snd 'anr)
					`(mEqTrd (opsSym (Lsyl lzNatOnce (iand ,(fst 'anr) ,(snd (up 2)))))
						(Lsyl lzTwiceOnce (iand (iand ,(pth (up 1) 'anr 'anl 'anl) ,(pth (up 2) 'anl 'anr 'anl)) (mEqTrd (opsSym ,(snd 'anr)) ,(pth (up 2) 'anl 'anr 'anr)))))
					`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lzNegNo (iand ,(fst 'anr) ,(snd (up 2))))))))

		# -- `octet-at`

		(theorem F lzSomeBit ((G P wff) (bound e set)) #"G -> E. e (P /\ e = u1 \/ ~ P /\ e = mz)"
			(split '(La1i em) (put-as 'e (num 1) '(orld (iand anlr anr))) (put-as 'e (num 0) '(orrd (iand anlr anr)))))
		(define cut-wide "((pNat X /\\ (pNat Q /\\ pNat R)) /\\ (X = pAdd (pMul ")
		(theorem F lzWideHalf ((X Q R class)) (str cut-wide "u2 Q) R /\\ paLT R u2)) /\\ paLT X word_mod64 -> paLT Q word_mod64") (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F lzWidePart ((X Q R class)) (str cut-wide "u10 Q) R /\\ paLT R u10)) /\\ paLT X word_mod64 -> paLT Q word_mod64") (proof (by lia :cert ((0 -1) (2 1)))))
		(theorem F lzTagWide ((N class)) #"pNat N /\ paLT N u8000000 -> paLT (pAdd (pMul u10 N) (Tb1 u2)) word_mod64" (proof (by lia :cert ((0 16)))))
		(theorem F lzCountWide ((N class)) #"pNat N /\ paLT N u8000000 -> paLT N word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzPlaceWide ((Q N class)) #"(pNat Q /\ pNat N) /\ (paLT Q N /\ paLT N u8000000) -> paLT Q u8000000 /\ paLT (pAdd u8 Q) word_mod64" (proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F lzOctetWide ((X class)) #"pNat X /\ paLT X word_mod8 -> paLT X word_mod64 /\ paLT X u20000000" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lzTagPart ((N class) (bound r set)) #"pNat N -> word_div (pAdd (pMul u10 N) (Tb1 u2)) u10 N"
			`(!! opsUse r (La1i ,(num 5)) (Lsyl lz_cutDiv
				(iand (iand (La1i ,(bkM-nat 16)) (iand anl (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 5))))))
					(iand (opsSym (Lsyl Taddeq2 anr)) (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 5 16))))))))
		(theorem F lzTagDiv ((N class)) #"pNat N -> word_div (pAdd (pMul u10 N) (Tb1 u2)) u10 N" (named 'lzTagPart))

		(define words "((lz_rep Y C H x a /\\ lz_word H x V1) /\\ (lz_rep Y C H y b /\\ lz_word H y V2)) /\\ (pNat c /\\ (c = Tb1 (Tb0 (Tb1 u2)) <-> E. s a = lp_bytes s))")
		(define (names n1 n2 n3 n4 n5 n6)
			(str "(((skv_is G " n1 " (pr yo_any x) /\\ skv_is G " n2 " (pr (yb_bv u40) c)) /\\ (skv_is G " n3 " (pr (yb_bv u40) V1) /\\ skv_is G " n4 " (pr (yb_bv u40) V2))) /\\ "
				"(skv_is G " n5 " (pr yo_any K) /\\ skv_is G " n6 " (pr yo_any Z)))"))
		(define env6 (named-at (base 'anr 'anl 'anl 'anl) (base 'anr 'anl 'anl 'anr) (base 'anr 'anl 'anr 'anl) (base 'anr 'anl 'anr 'anr) (base 'anr 'anr 'anl) (base 'anr 'anr 'anr)))
		(define object (fact 'anl 'anl))
		(define nat-c (fact 'anr 'anl))
		(define (nat-v d) `(Lsyl lz_wordNat ,(snd (object d))))
		(define (low-v d) `(Lsyl lz_wordLow ,(snd (object d))))
		(define (store d) `(Lsyl anl (Lsyl lzWorldE ,(fst (state d)))))
		# the index has its half and last bit at depth 2, and is a number where depth 5 says that this is 0
		(define index-parts (operand-of 'anr 2 5))
		(define index (part-of index-parts))
		(define nat-w (index 0))
		(define nat-q (index 1))
		(define nat-r (index 2))
		(define (wide-q d) `(Lsyl lzWideHalf (iand (iand (iand ,(nat-w d) (iand ,(nat-q d) ,(nat-r d))) ,(snd (at d 2))) (Lsyl lz_wordLow ,(snd ((fact 'anl 'anr) d))))))
		(define k30 (body-of 30))
		# through all lets before the 1st branch. The tests have the bits IS, EVEN and IN, each (SET . CASE); U is the word without 2^31
		# and M its 16th part: (NAT WIDE REM) and (NAT WIDE DIV)
		(define (walk d is even in u m go)
			((const 64 21) k30 d env6 (λ (env) ((test 'skv_opEq 64 (car is) nat-c (lit 21) (cdr is)) (after 1 k30) d env (λ (env)
				((const 1 0) (after 2 k30) d env (λ (env) ((trunc 64 nat-w nat-r (index 3) (index 4)) (after 3 k30) d env (λ (env)
					((test 'skv_opEq 1 (car even) nat-r (lit 0) (cdr even)) (after 4 k30) d env (λ (env) ((const 64 heap) (after 5 k30) d env (λ (env)
						((difference nat-v (lit heap) (car u) (cadr u) (caddr u)) (after 6 k30) d env (λ (env)
							((shr (car u) (car m) (cadr m) (caddr m)) (after 7 k30) d env (λ (env)
								((shr nat-w nat-q wide-q (index 5)) (after 8 k30) d env (λ (env)
									((test 'skv_opLtu 64 (car in) nat-q (car m) (cdr in)) (after 9 k30) d env (λ (env) (go (after 10 k30) d env))))))))))))))))))))))
		(define (bit b case) (cons (num b) (as-bit b case)))
		(define (some-bit e) (cons V (λ (d) (at d e))))

		# where `a` is no octets, as depth 3 says
		(define no-octets
			(let*
				((fin-m (λ (d) (pth (at d 5) 'anl 'anl))) (nat-m (λ (d) `(Lsyl indNatCv ,(fin-m d)))) (fin-c (λ (d) (pth (at d 5) 'anl 'anr)))
					(nat-u (λ (d) `(Lsyl indNatCv ,(pth (at d 4) 'anl 'anl)))) (low-u (λ (d) (pth (at d 4) 'anl 'anr))) (is (λ (d) (snd (at d 5))))
					(u (list nat-u low-u (λ (d) (snd (at d 4)))))
					(m (list nat-m (λ (d) `(Lsyl lzWidePart (iand (iand (iand ,(nat-u d) (iand ,(nat-m d) (Lsyl indNatCv ,(fin-c d)))) ,(is d)) ,(low-u d))))
							(λ (d) `(Lsyl lz_cutDiv (iand (iand ,((lit 16) d) (iand ,(nat-m d) ,(fin-c d))) ,(is d)))))))
				(uses '(t) `(Lsyl (!! lz_subSome t) (iand (iand ,(nat-v 3) ,(low-v 3)) (La1i (iani ,(bkM-nat heap) ,(bkM-lt heap (expt 2 64))))))
					(uses '(l m) `(Lsyl (!! lz_cutSome m l) (iand (Lsyl indNatCv ,(fst (fst 'anr))) (La1i (iani ,(bkM-nat 16) ,(bkM-lt 0 16)))))
						(uses '(e) '(!! lzSomeBit e) (uses '(f) '(!! lzSomeBit f)
							(walk 7 (bit 0 (λ (d) `(mpbird (noteqd ,((fact 'anr 'anr) d)) ,(at d 3)))) (some-bit 6) (some-bit 7) u m
								(λ (k d env) (branch k d env 0
									(wrong (else-of k) d env `(!! lzNoOctet v z n w (sylc absurd ,(at 8 3) (Lsyl (!! lzBytesSome s) ,(pth 'anr 'anl 'anl))))))))))))))

		# where depth 3 says that `a` is the octets s
		(theorem F lzOctetsSeq ((H X S N class) (bound o r b s d set)) #"lz_octets H X S N -> bytes_seq S N" (uses '(o r b s d) '(!! lzOctetParts o r b s d) (pth 'anr 'anr 'anl)))
		(theorem F lzSeqOf ((H X S N class)) #"lz_octets H X S N -> bytes_seq S N" (named 'lzOctetsSeq))
		(theorem F lzRepBytes ((Y C H X V U class)) #"V = U -> (lz_rep Y C H X V <-> lz_rep Y C H X U)" (proof (by congr)))
		(theorem F lzOctetSet ((D B class) (i c set)) #"D = B -> (bytes_at D i c <-> bytes_at B i c)" (proof (by congr)))
		(theorem F lzIndexIn ((A B V W Q N class) (s y n b set))
			(str "((bytes_seq s N /\\ A = lp_bytes s) /\\ (lz_number B W" at-q ")) /\\ (" (row "A" "B" "V") ") -> paLT Q N")
			(let ((is `(Lsyl (!! lzIndexIs q1) (iand ,(snd 'anl) ,(pth 'anr 'anl 'anr)))) (same `(Lsyl lzSameBytes (iand ,(pth 'anr 'anl 'anl) ,(pth 'anl 'anl 'anr)))))
				(named `(mpbid (Lsyl word_ltCongL ,is)
					(Lsyl anr (Lsyl anl (Lsyl sknBound (iand ,(pth 'anl 'anl 'anl) (mpbid (Lsyl lzOctetSet ,same) ,(pth 'anr 'anr 'anl 'anr))))))))))
		(theorem F lzIndexLow ((X Q R N class)) (str cut-wide "u2 Q) R /\\ paLT R u2)) /\\ ((pNat N /\\ paLT N u8000000) /\\ paLT Q N) -> paLT X u80000000") (proof (by lia :cert ((0 1) (1 1) (3 2) (2 2)))))
		(theorem F lzPlaceLess ((Q N class)) #"(pNat Q /\ pNat N) /\ (paLT Q N /\ paLT N u8000000) -> paLT Q u20000000" (proof (by lia :cert ((0 1) (1 1)))))
		# an index into N octets is a small number
		(theorem F lzIndexRow ((A B V N class) (s y n b set))
			(str "((bytes_seq s N /\\ A = lp_bytes s) /\\ paLT N u8000000) /\\ (" (row "A" "B" "V") ") -> B = lp_nat n /\\ paLT n u20000000")
			(let*
				((same `(Lsyl lzSameBytes (iand ,(pth 'anr 'anl 'anl) ,(pth 'anl 'anl 'anr))))
					(bound `(Lsyl sknBound (iand ,(pth 'anl 'anl 'anl) (mpbid (Lsyl lzOctetSet ,same) ,(pth 'anr 'anr 'anl 'anr))))))
				`(iand ,(pth 'anr 'anl 'anr) (Lsyl lzPlaceLess (iand (iand (word_belowNat (Lsyl anl ,bound)) (Lsyl bytes_nat ,(pth 'anl 'anl 'anl))) (iand (Lsyl anr (Lsyl anl ,bound)) ,(snd 'anl)))))))
		(theorem F lzIndexInt ((A B V class) (y b set) (bound n set)) (str (row "A" "B" "V") " -> lp_isInt B")
			(named `(Lsyl (!! lzNatInt n q1 q2) (iand (word_belowNat (Lsyl anl (Lsyl sknBound ,(pth 'anr 'anl)))) ,(pth 'anl 'anr)))))
		(define is-octets
			(let*
				((is (λ (d) (at d 3))) (octets (λ (d) (snd (at d 4)))) (small (λ (d) (pth (at d 4) 'anl 'anl))) (seq (λ (d) `(Lsyl lzSeqOf ,(octets d))))
					(nat-n (λ (d) `(Lsyl bytes_nat ,(seq d)))) (nat-u (λ (d) `(sylc pAddNat (sylc pMulNat ,((lit 16) d) ,(nat-n d)) ,((lit 5) d))))
					(low-u (λ (d) `(Lsyl lzTagWide (iand ,(nat-n d) ,(small d)))))
					(word-is (λ (d) `(Lsyl lz_wordOnce (iand (Lsyl anl ,(store d)) (iand ,(snd (object d)) ,(pth (at d 4) 'anl 'anr))))))
					(u
						(list nat-u low-u
							(λ (d) `(mpbird (Lsyl skxRemC (mEqTrd (Lsyl lzPlusTurn (iand ,(nat-u d) ,((lit heap) d))) (opsSym ,(word-is d)))) (Lsyl skxRemSelf (iand ,(nat-v d) ,(low-v d)))))))
					(m (list nat-n (λ (d) `(Lsyl lzCountWide (iand ,(nat-n d) ,(small d)))) (λ (d) `(Lsyl lzTagDiv ,(nat-n d)))))
					(whole (λ (d low) `(iand ,((index 7) d low) (iand ,(nat-q d) ,((index 8) d)))))
					(low-index (λ (d) `(Lsyl lzIndexLow (iand (iand (iand ,(nat-w d) (iand ,(nat-q d) ,(nat-r d))) ,(snd (at d 2))) (iand (iand ,(nat-n d) ,(small d)) ,(at d 6))))))
					(place (λ (d) `(Lsyl lzPlaceWide (iand (iand ,(nat-q d) ,(nat-n d)) (iand ,(at d 6) ,(small d))))))
					# the octet z of depth 7
					(range (λ (d) `(Lsyl anr (Lsyl sknBound (iand ,(seq d) ,(at d 7)))))) (nat-z (λ (d) `(Lsyl indNatCv ,(fst (range d)))))
					(wide-z (λ (d) `(Lsyl lzOctetWide (iand ,(nat-z d) ,(snd (range d))))))
					(nat-p (λ (d) `(sylc pAddNat ,((lit 8) d) ,(nat-q d)))) (low-p (λ (d) (snd (place d))))
					(value (λ (d) `(Lsyl (!! lzOctetIn k q z v) (iand (iand ,(is d) (Lsyl lzHalfNat (iand ,(whole d (low-index d)) ,(fst (place d))))) (iand (Lsyl x_seqView ,(seq d)) ,(at d 7))))))
					(load (λ (k d env go)
						(run-let k (pS (num 0) (num 8))
							`(Lsyl (lz_opOctet ,(num 1) ,(num (cadddr (caddr k))))
								(iand (iand ,(stores d) ,(store d)) (iand (iand ,((seen env 1) d) ,((seen env (cadddr (caddr k))) d)) (iand ,(octets d) ,(at d 7)))))
							(go (put-val (cadr k) 8 nat-z env)))))
					(found (λ (k d env)
						((const 64 8) k d env (λ (env)
							((sum 64 nat-q (lit 8) nat-p low-p
									(λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzPlusTurn (iand ,(nat-q d) ,((lit 8) d)))) (Lsyl skxRemSelf (iand ,(nat-p d) ,(low-p d)))))) (after 1 k) d env (λ (env)
								(load (after 2 k) d env (λ (env) ((zext 8 nat-z (λ (d) (fst (wide-z d)))) (after 3 k) d env (λ (env)
									(to-twice (after 4 k) d env (λ (d) (fst (range d))) (λ (d) (snd (wide-z d))) (value d))))))))))))
					(yes (λ (d) `(mpbird ,((fact 'anr 'anr) d) (Lsyl (!! lzBytesSome s) ,(at d 3))))) (none (λ (h) `(!! lzNoOctet v w p z ,h)))
					(even-no (λ (k d env) (branch k d env 0 (wrong (else-of k) d env (none `(sylc absurd ,((index 6) 7) (Lsyl (!! lzIndexInt p) anr)))))))
					(run (λ (d even in go) (walk d (bit 1 yes) (bit even (λ (d) (at d 5))) (bit in (λ (d) (at d 6))) u m (λ (k d env) (branch k d env 1 (go (then k) d env)))))))
				(uses '(n) `(Lsyl (!! lz_bytesAt n) (mpbid (Lsyl lzRepBytes ,(is 3)) ,(fst (object 3)))) (split '(La1i em)
					(split '(La1i em)
						(uses '(z) `(Lmpd (iand ,(pth (up 4) 'anr 'anl 'anl) anr) (Lmpd ,(seq 6) (La1i (!! bytes_total q z))))
							(run 7 1 1 (λ (k d env) (branch k d env 1 (let ((k (then k))) (branch k d env 1 (found (then k) d env)))))))
						(run 6 1 0 (λ (k d env) (branch k d env 1 (let ((k (then k))) (branch k d env 0
							(wrong (else-of k) d env (none (split '(La1i em)
								`(sylc absurd ,(at 8 6) (Lsyl lzIndexIn (iand (iand (iand ,(seq 8) ,(is 8)) ,(whole 8 'anr)) anlr)))
								`(Lsyl lzWideNat (iand ,((index 9) 8 'anr) (Lsyl lzIndexRow (iand (iand (iand ,(seq 8) ,(is 8)) ,(small 8)) anlr)))))))))))))
					(split '(La1i em) (run 6 0 1 even-no) (run 6 0 0 even-no))))))
		(theorem F lzBytesOrNot ((A class) (bound k s set)) #"(E. k A = lp_bytes k) \/ ~ (E. s A = lp_bytes s)" '(ax_mp em (eori (Lsyl orl (!! eex s (!! lzBytesSome k))) orr)))
		(theorem F lzOctetBlock ((U I T P Y C L H M G W S K Z E V1 V2 class) (a b c x y set) (bound g s k q r n t l m e f v w p z set)
				(hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E") (hS #"xSet S"))
			(str (given "(lz_octetOf a b)" words) " /\\ " (names "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))") (goes 30))
			`(!! iald g (skr_sets ,(uses '(r q) (halved index-parts 1 'q 'r)
				`(Lmpd (La1i (!! lzBytesOrNot k s)) (eord ,(case-ex '(k)is-octets) (exp ,no-octets)))))))
		(define (n6 look) `(iand (iand (iand ,(look 1) ,(look 2)) (iand ,(look 3) ,(look 4))) (iand ,(look 5) ,(look 6))))
		(theorem F lzOctetAt ((U I T P Y C L H M G W S K Z E V1 V2 N1 N2 N3 N4 N5 N6 class) (a b c x y set) (bound g s k q r n t l m e f v w p z set) (hS #"xSet S") (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E")
				(h1 #"xSet N1") (h2 #"xSet N2") (h3 #"xSet N3") (h4 #"xSet N4") (h5 #"xSet N5") (h6 #"xSet N6"))
			(str (given "(lz_octetOf a b)" words) " /\\ " (names "N1" "N2" "N3" "N4" "N5" "N6")
				" -> lz_goes U I T P Y C L H M G (yb_jump (Tb0 (Tb1 (Tb1 (Tb1 u1)))) (sxd_from1 (sxd_cons N1 (sxd_cons N2 (sxd_cons N3 (sxd_cons N4 (sxd_cons N5 (sxd_cons N6 mz)))))))) S")
			(let*
				((typed (λ (nat) (cons BV64 `(Lsyl abpD_natSet ,nat))))
					(vals (list (known V) (typed (nat-c 0)) (typed (nat-v 0)) (typed `(Lsyl lz_wordNat ,(snd ((fact 'anl 'anr) 0)))) (known 'hK) (known 'hZ)))
					(env (enter vals)))
				`(!! iald g ,(run-to 30 '(h1 h2 h3 h4 h5 h6) (map (λ (e) ((cadr e) 0)) env6) vals (runtime 0)
					(all-of '(g) `(Lsyl (!! lzOctetBlock g s k q r n t l m e f v w p z hK hZ hE hS) (iand anl ,(n6 (λ (n) (cadr (assq n env)))))))))))
		(theorem F pub lz_octetAt ((U I T P Y C L H M G W S K Z E V1 V2 N1 N2 N3 N4 N5 N6 class) (a b c x y set) (bound s set) (hS #"xSet S") (hK #"xSet K") (hZ #"xSet Z") (hE #"xSet E")
				(h1 #"xSet N1") (h2 #"xSet N2") (h3 #"xSet N3") (h4 #"xSet N4") (h5 #"xSet N5") (h6 #"xSet N6"))
			(str (given "(lz_octetOf a b)" words) " /\\ " (names "N1" "N2" "N3" "N4" "N5" "N6")
				" -> lz_goes U I T P Y C L H M G (yb_jump (Tb0 (Tb1 (Tb1 (Tb1 u1)))) (sxd_from1 (sxd_cons N1 (sxd_cons N2 (sxd_cons N3 (sxd_cons N4 (sxd_cons N5 (sxd_cons N6 mz)))))))) S")
			(named '(lzOctetAt hS hK hZ hE h1 h2 h3 h4 h5 h6)))
))
