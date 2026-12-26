# Values from what the store has
(define-library (frontend lisp lower proof build)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof made) F) frontend/lisp/lower/proof/made:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/build"))
		(import-unit F frontend/lisp/lower/proof/made:F)
		(define F (congr-lemmas F
			'((lz_rep 5 #t) (lz_repIn 6 #t) (lz_word 3 #t) (lz_wide 4 #t) (lz_octets 4 #t) (lz_small 3 #t) (lz_isBytes 1 #f) (lm_pair 2 #f) (lp_typed 2 #f) (lp_bytes 1 #f))))
		(define V 'xSetS)

		# -- The rows of values

		(theorem F lzValueRow ((Y C H I T class) (bound x v w z a c n b r g h set))
			(flat #"E. x (
				E. v E. w (T = lz_mValue x v /\ (lz_word H x w /\ lz_small Y v w)) \/
				E. v E. w E. a E. c ((T = lz_mValue x (lm_pair v w) /\ lz_word H x lz_isPair) /\
					((lz_slot H x mz a /\ lz_mValue a v e. I) /\ (lz_slot H x u1 c /\ lz_mValue c w e. I))) \/
				E. v E. w E. a E. c ((T = lz_mValue x (lp_typed v w) /\ lz_word H x lz_isTyped) /\
					((lz_slot H x mz a /\ lz_mValue a v e. I) /\ (lz_slot H x u1 c /\ lz_mValue c w e. I))) \/
				E. v E. n (T = lz_mValue x (lp_bytes v) /\ ((paLT n u8000000 /\ lz_word H x (lz_isBytes n)) /\ lz_octets H x v n)) \/
				E. n E. b E. r E. g E. h E. z E. c ((T = lz_mValue x (lm_clo n b r g) /\ lz_takes H x n) /\
					((lz_slot H x mz c /\ lz_code C (lz_ofBody b) c) /\ (ll_within r g h /\ (lz_slot H x u1 z /\ lz_mEnv z h e. I)))) \/
				E. v E. w (T = lz_mValue x v /\ lz_wide H x v w)) ->
				lz_valueRow Y C H I T") 'Lid)
		# row I of 6, with the witnesses NAMES
		(define (row i names p) `(Lsyl (bi2i lzRowAt) (orld (orld (Lsyl (!! lzValueRow x v w z a c n b r g h) ,(ex '(x) (dis i 6 (ex names p))))))))
		(define (is-set v) `(La1i (xSetP ,(num 0) (xSetP ,V ,v))))
		(define (alone i names v) `(Lmpd ,(is-set v) (!! sx_indI0c y (exp (!! iald i ,(row i names `(iand anr ,(up 1))))))))
		(theorem F lzSmallIs ((Y C H class) (bound x v w z a c n b r g h i y set)) #"lz_word H x w /\ lz_small Y v w -> lz_rep Y C H x v"
			(alone 0 '(v w) V))
		(theorem F lzBytesIs ((Y C H class) (bound x v w z a c n b r g h i y set))
			#"(paLT n u8000000 /\ lz_word H x (lz_isBytes n)) /\ lz_octets H x v n -> lz_rep Y C H x (lp_bytes v)"
			(alone 3 '(v n) `(xSetP ,(num 4) ,V)))
		(theorem F lzWideIs ((Y C H class) (bound x v w z a c n b r g h i y set)) "lz_wide H x v w -> lz_rep Y C H x v" (alone 5 '(v w) V))
		(define two-text #" /\ ((lz_slot H x mz a /\ lz_rep Y C H a v) /\ (lz_slot H x u1 c /\ lz_rep Y C H c w)) -> lz_rep Y C H x ")
		(define (two i tag)
			(let ((in (λ (e p) `(Lsyl sktMem (iand ,(at 5 e) ,(at 5 p))))))
				`(Lmpd ,(is-set `(xSetP ,(num tag) (xSetP ,V ,V))) (Lmpd ,(pth 'anr 'anr 'anr) (Lmpd ,(pth 'anr 'anl 'anr)
					(!! sx_indI2c x1 z1 y (exp (exp (exp (!! iald i (exp (exp ,(row i '(v w a c)
						`(iand (iand ,(at 5 3) ,(fst (up 5))) (iand (iand ,(pth (up 5) 'anr 'anl 'anl) ,(in 1 4)) (iand ,(pth (up 5) 'anr 'anr 'anl) ,(in 2 5)))))))))))))))))
		(theorem F lzPairOf ((Y C H class) (bound x v w z a c n b r g h i x1 z1 y set)) (str "lz_word H x lz_isPair" two-text "(lm_pair v w)") (two 1 2))
		(theorem F lzTypedOf ((Y C H class) (bound x v w z a c n b r g h i x1 z1 y set)) (str "lz_word H x lz_isTyped" two-text "(lp_typed v w)") (two 2 11))
		(theorem F lzRepInE ((Y C H X P W class) (bound a set)) #"lz_repIn Y C H X P W -> E. a (lz_slot H X P a /\ lz_rep Y C H a W)" 'Lid)
		(define slots-text #" /\ (lz_repIn Y C H x mz v /\ lz_repIn Y C H x u1 w) -> lz_rep Y C H x ")
		(define (slots of)
			(uses '(a) `(Lsyl (!! lzRepInE a) ,(fst 'anr)) (uses '(c) `(Lsyl (!! lzRepInE c) ,(pth 'anl 'anr 'anr))
				`(Lsyl (!! ,of x v w z a c n b r g h i x1 z1 y) (iand ,(pth 'anl 'anl 'anl) (iand ,(at 2 1) anr))))))
		(theorem F lzPairIs ((Y C H class) (bound x v w z a c n b r g h i x1 z1 y set)) (str "lz_word H x lz_isPair" slots-text "(lm_pair v w)") (slots 'lzPairOf))
		(theorem F lzTypedIs ((Y C H class) (bound x v w z a c n b r g h i x1 z1 y set)) (str "lz_word H x lz_isTyped" slots-text "(lp_typed v w)") (slots 'lzTypedOf))

		# RULE for the classes X, V, W in the place of its x, v, and w or n
		(define (at-sets last goal whole rule)
			`(!! opsUse x (La1i hX) (!! opsUse v (La1i hV) (!! opsUse ,last (La1i hW)
				,(renamed `((x . ,(at 3 1)) (v . ,(at 3 2)) (,last . anr)) (λ (lf rl eq) (lf goal `(Lsyl ,rule ,(rl whole (up 3))))))))))
		(theorem F lzSmallClass ((Y C H X V W class) (bound x v w z a c n b r g h i y set) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"lz_word H X W /\ lz_small Y V W -> lz_rep Y C H X V"
			(at-sets 'w '(lz_rep Y C H x v) '(and (lz_word H x w) (lz_small Y v w)) '(!! lzSmallIs x v w z a c n b r g h i y)))
		(theorem F lzWideClass ((Y C H X V W class) (bound x v w z a c n b r g h i y set) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W")) "lz_wide H X V W -> lz_rep Y C H X V"
			(at-sets 'w '(lz_rep Y C H x v) '(lz_wide H x v w) '(!! lzWideIs x v w z a c n b r g h i y)))
		(theorem F lzPairClass ((Y C H X V W class) (bound x v w z a c n b r g h i x1 z1 y set) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"lz_word H X lz_isPair /\ (lz_repIn Y C H X mz V /\ lz_repIn Y C H X u1 W) -> lz_rep Y C H X (lm_pair V W)"
			(at-sets 'w '(lz_rep Y C H x (lm_pair v w)) '(and (lz_word H x lz_isPair) (and (lz_repIn Y C H x mz v) (lz_repIn Y C H x u1 w)))
				'(!! lzPairIs x v w z a c n b r g h i x1 z1 y)))
		(theorem F lzTypedClass ((Y C H X V W class) (bound x v w z a c n b r g h i x1 z1 y set) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"lz_word H X lz_isTyped /\ (lz_repIn Y C H X mz V /\ lz_repIn Y C H X u1 W) -> lz_rep Y C H X (lp_typed V W)"
			(at-sets 'w '(lz_rep Y C H x (lp_typed v w)) '(and (lz_word H x lz_isTyped) (and (lz_repIn Y C H x mz v) (lz_repIn Y C H x u1 w)))
				'(!! lzTypedIs x v w z a c n b r g h i x1 z1 y)))
		(theorem F lzBytesClass ((Y C H X V N class) (bound x v w z a c n b r g h i y set) (hX #"xSet X") (hV #"xSet V") (hW #"xSet N"))
			#"(paLT N u8000000 /\ lz_word H X (lz_isBytes N)) /\ lz_octets H X V N -> lz_rep Y C H X (lp_bytes V)"
			(at-sets 'n '(lz_rep Y C H x (lp_bytes v)) '(and (and (paLT n u8000000) (lz_word H x (lz_isBytes n))) (lz_octets H x v n))
				'(!! lzBytesIs x v w z a c n b r g h i y)))
		(theorem F pub lz_smallIs ((Y C H X V W class) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W")) #"lz_word H X W /\ lz_small Y V W -> lz_rep Y C H X V"
			(named '(lzSmallClass hX hV hW)))
		(theorem F pub lz_wideIs ((Y C H X V W class) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W")) "lz_wide H X V W -> lz_rep Y C H X V" (named '(lzWideClass hX hV hW)))
		(theorem F pub lz_pairIs ((Y C H X V W class) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"lz_word H X lz_isPair /\ (lz_repIn Y C H X mz V /\ lz_repIn Y C H X u1 W) -> lz_rep Y C H X (lm_pair V W)" (named '(lzPairClass hX hV hW)))
		(theorem F pub lz_typedIs ((Y C H X V W class) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"lz_word H X lz_isTyped /\ (lz_repIn Y C H X mz V /\ lz_repIn Y C H X u1 W) -> lz_rep Y C H X (lp_typed V W)" (named '(lzTypedClass hX hV hW)))
		(theorem F pub lz_bytesIs ((Y C H X V N class) (hX #"xSet X") (hV #"xSet V") (hN #"xSet N"))
			#"(paLT N u8000000 /\ lz_word H X (lz_isBytes N)) /\ lz_octets H X V N -> lz_rep Y C H X (lp_bytes V)" (named '(lzBytesClass hX hV hN)))

		# -- An object

		(define (has more) (str "(skv_obj G o r b s d /\\ " more ") /\\ X = yo_ofObj o -> "))
		(define (object more) (ex '(o r b s d) `(iand (iand anr (Lsyl skv_val ,(pth 'anl 'anl 'anr))) ,more)))
		(theorem F lzObjectWord ((G X W class) (bound o r b s d set)) (str (has "mem_raw_loadRel d mz u8 W") "lz_word G X W") (object (snd 'anl)))
		(theorem F lzObjectSlot ((G X P Z class) (bound o r b s d set)) (str (has #"(paLT P r /\ skv_is s P Z)") "lz_slot G X P Z")
			(object `(iand ,(pth 'anl 'anr 'anl) (Lsyl skv_val ,(pth 'anl 'anr 'anr)))))
		(theorem F lzObjectOctets ((G X T N class) (bound o r b s d set)) (str (has #"(bytes_seq T N /\ bytes_slice d u8 N = T)") "lz_octets G X T N") (object (snd 'anl)))
		(define (at-object more rule)
			(let ((s (λ path (apply pth `((Lsyl anl anl) ,@path)))))
				(named (with-sets `((q1 ,(s 'anl)) (q2 ,(s 'anr 'anl 'anl)) (q3 ,(s 'anr 'anl 'anr)) (q4 ,(s 'anr 'anr 'anl)) (q5 ,(s 'anr 'anr 'anr)))
					(λ (d lf rl eq) `(Lsyl (!! ,rule q1 q2 q3 q4 q5) (iand ,(rl `(and (skv_obj G q1 q2 q3 q4 q5) ,more) (up d)) ,(eq '(yo_ofObj q1)))))))))
		(theorem F pub lz_objectWord ((G O R B S D W class)) #"skv_obj G O R B S D /\ mem_raw_loadRel D mz u8 W -> lz_word G (yo_ofObj O) W"
			(at-object '(mem_raw_loadRel q5 mz u8 W) 'lzObjectWord))
		(theorem F pub lz_objectSlot ((G O R B S D P Z class)) #"skv_obj G O R B S D /\ (paLT P R /\ skv_is S P Z) -> lz_slot G (yo_ofObj O) P Z"
			(at-object '(and (paLT P q2) (skv_is q4 P Z)) 'lzObjectSlot))
		(theorem F pub lz_objectOctets ((G O R B S D T N class))
			#"skv_obj G O R B S D /\ (bytes_seq T N /\ bytes_slice D u8 N = T) -> lz_octets G (yo_ofObj O) T N"
			(at-object '(and (bytes_seq T N) (= (bytes_slice q5 u8 N) T)) 'lzObjectOctets))
))
