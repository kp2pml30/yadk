# Where the 2 windows of a sweep are among the halves and the page
(define-library (backend collector proof spans)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof facts) inv)
		(prefix (only (backend collector proof both) F) backend/collector/proof/both:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/spans"))
		(import-unit F backend/collector/proof/both:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(def F cgm_spans ((B O P T S Q D R class)) wff
			(str #"((pNat Q /\ pNat D) /\ pNat R) /\ (((~ paLT Q O /\ ~ paLT P (pAdd Q (pMul u8 R))) /\ (~ paLT D T /\ ~ paLT S (pAdd D (pMul u8 R)))) \/ "
				#"(Q = D /\ (~ paLT D B /\ ~ paLT (pAdd B u10000) (pAdd D (pAdd (pMul u8 R) u8)))))"))
		(def F cgm_frame ((B O P T E S G class)) wff
			(str #"((pNat B /\ (pNat O /\ pNat P)) /\ ((pNat T /\ pNat E) /\ (pNat S /\ pNat G))) /\ "
				#"((((~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000)) /\ (~ paLT P O /\ ~ paLT G S)) /\ "
				#"((~ paLT E G /\ ~ paLT S T) /\ (~ paLT u800000000000 P /\ ~ paLT u800000000000 E))) /\ (~ paLT O E \/ ~ paLT T P))"))

		(theorem F cgm_halfLe_ ((O N P class)) #"(pNat O /\ pNat N) /\ pAdd O N = P -> ~ paLT P O" (proof (by lia :cert ((0 1)))))
		(theorem F cgm_halfLe ((U C O P T E class) (bound n m set)) #"cgc_halves U C O P T E -> ~ paLT P O"
			(named `(!! eex n (!! eex m (Lsyl cgm_halfLe_ (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl 'anl 'anl)))))))
		(theorem F cgm_partEnd_ ((X Y S T class)) #"((pNat X /\ pNat Y) /\ pNat T) /\ (pAdd X Y = S /\ ~ paLT X T) -> pNat S /\ ~ paLT S T" (proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F pub cgm_frameOf ((B U L C A I F O P T E X Y S G class)) (str #"cgm_sides B O P T E /\ " inv " -> cgm_frame B O P T E S G")
			(named (let* ((halves '(Lsyl cgi_halves anr)) (places '(Lsyl cgi_places anr)) (free '(Lsyl (!! cgm_free k) (Lsyl (!! cgi_free k) anr))) (s (λ path (apply pth (cons 'anl path))))
					(end `(Lsyl cgm_partEnd_ (iand (iand (Lsyl anl ,places) ,(s 'anl 'anr 'anl)) (iand ,(pth places 'anr 'anl) ,(pth places 'anr 'anr 'anl))))))
				`(iand (iand (iand ,(s 'anl 'anl 'anl) ,(s 'anl 'anl 'anr)) (iand ,(s 'anl 'anr) (iand (Lsyl anl ,end) ,(pth free 'anl 'anl))))
					(iand (iand (iand ,(s 'anr 'anl 'anr) (iand (Lsyl (!! cgm_halfLe n m) ,halves) ,(pth places 'anr 'anr 'anr)))
						(iand (iand (Lsyl anr ,free) (Lsyl anr ,end)) ,(s 'anr 'anr))) ,(s 'anr 'anl 'anl))))))

		# --The windows
		(define hole #"cgc_hole I F X Y H Q R K Z")
		(define regions #"E. v E. n (obl_region v R K Q Y /\ obl_region n R K X Y)")
		(define F (congr-lemmas F '((cgm_spans 8 #t))))
		(theorem F cgm_holeSpans1 ((I F X Y H Q R K Z class) (bound a c v n b s d set)) (str hole #" -> E. a E. c (obl_region a R K Q Y /\ obl_region c R K X Y)")
			(named `(!! eex v (!! eex n (!! eex b (!! eex s (!! eex d ,(put-names '() `((a ,V) (c ,V)) (λ (lf eq)
				(lf '(and (obl_region a R K Q Y) (obl_region c R K X Y)) (pth 'anr 'anr 'anl)))))))))))
		(theorem F cgm_holeSpans ((I F X Y H Q R K Z class) (bound v n set)) (str hole " -> " regions) (named '(!! cgm_holeSpans1 v n)))
		(theorem F cgm_oldEnd_ ((V R K Q Y P class)) #"obl_region V R K Q Y /\ (pNat P /\ ~ paLT P (pAdd Q Y)) -> ~ paLT P (pAdd Q (pMul u8 R))" (proof (by lia :cert ((0 1) (1 -1) (2 1)))))
		(theorem F cgm_newEnd_ ((V R K X Y S class)) #"obl_region V R K X Y /\ pAdd X Y = S -> pNat X /\ ~ paLT S (pAdd X (pMul u8 R))" (proof (by lia :cert (#false ((0 1) (1 -1) (2 1))))))
		(theorem F cgm_holeOld1 ((U L C A I F O P T E X Y S G H Z X1 class) (bound r k q y v n b s d set))
			(str inv #" /\ cgc_hole I F X1 y H q r k Z -> pNat q /\ (~ paLT q O /\ ~ paLT P (pAdd q (pMul u8 r)))")
			(named `(Lmpd anr ,(elim '(v n b s d) (let* ((reg (pth 'anr 'anr 'anr 'anl 'anl)) (facts '(Lsyl cgi_facts anll))
					(in (mps '(!! cgi_apartIn v r b s d q y) `(Lsyl cgi_apart ,facts) `(iand ,(pth 'anr 'anl 'anr) (Lsyl (!! cgi_tileI k)(iand ,(pth 'anr 'anr 'anl 'anr) ,reg))))))
				`(iand (Lsyl anl (Lsyl obl_regionNat ,reg)) (iand (Lsyl anl ,in)
					(Lsyl cgm_oldEnd_ (iand ,reg (iand (Lsyl ,(pth 'anl 'anr) (Lsyl (!! cgk_ends n m) (Lsyl cgi_halves anll))) (Lsyl anr ,in)))))))))))
		(theorem F cgm_holeOld ((U L C A I F O P T E X Y S G H Q R K Z class) (bound v n b s d r k q y set))
			(str inv " /\\ " hole #" -> pNat Q /\ (~ paLT Q O /\ ~ paLT P (pAdd Q (pMul u8 R)))")
			(let* ((nat (λ (d . path) `(Lsyl ,(apply pth (cons '(Lsyl (!! cgs_holeNat v n b s d) anr) path)) ,(up d)))) (eq (λ (i) (snd (at 4 i)))) (is-q (eq 3)))
				`(!! opsUseNat r ,(nat 0 'anl 'anl) (!! opsUseNat k ,(nat 1 'anl 'anr) (!! opsUseNat q ,(nat 2 'anr 'anl) (!! opsUseNat y ,(nat 3 'anr 'anr)
					(mpbid (aneqd (Lsyl obl_natC ,is-q) (aneqd (noteqd (Lsyl word_ltCongL ,is-q)) (noteqd (Lsyl ordLtCongR (sylc pAddEq ,is-q (Lsyl Tmuleq2 ,(eq 1)))))))
						(Lsyl (!! cgm_holeOld1 r k q y v n b s d) (iand ,(pth (up 4) 'anl) (mpbird ,(congr 'congr_cgc_hole same same same (eq 4) same is-q (eq 1) (eq 2) same) ,(pth (up 4) 'anr)))))))))))
		(theorem F pub cgm_spansOf ((B U L C A I F O P T E X Y S G H Q D R K Z class))
			(str "(" inv #" /\ cgm_place I F B X Y H Q D R K Z) /\ pNat R -> cgm_spans B O P T S Q D R")
			(let* ((iv '(Lsyl anl anll)) (places `(Lsyl cgi_places ,iv)) (old `(Lsyl (!! cgm_holeOld v n b s d r k q y) (iand ,iv anrl))))
				`(Lmpd ,(pth 'anl 'anr 'anr) (eord
					(exp (Lmpd (Lsyl (!! cgm_holeSpans v n) anrl) (!! opsElim v (!! opsElim n (exp
						(mpbird ,(congr 'congr_cgm_spans same same same same same same '(Lsyl anr anlr) same)
							,(let ((new `(Lsyl cgm_newEnd_ (iand anrr (Lsyl ,(pth 'Lid 'anr 'anl) (Lsyl ,places anl))))))
								`(iand (iand (iand (Lsyl (Lsyl anl ,old) anl) (Lsyl anl ,new)) (Lsyl anr anll))
									(orld (iand (Lsyl (Lsyl anr ,old) anl) (iand (Lsyl ,(pth 'Lid 'anr 'anr 'anl) (Lsyl ,places anl)) (Lsyl anr ,new))))))))))))
					(exp (iand (iand (iand (mpbird (Lsyl obl_natC (Lsyl anl anrl)) ,(pth 'anr 'anr 'anl 'anl 'anl)) ,(pth 'anr 'anr 'anl 'anl 'anl)) anlr)
						(orrd (iand (Lsyl anl anrl) ,(pth 'anr 'anr 'anl 'anr)))))))))

		# --Chains of places. The context has the frame, the windows and MORE; then which windows they are, and how the halves lie
		(theorem F cgm_le ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (~ paLT B A /\ ~ paLT C B) -> ~ paLT C A" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgm_lePage_ ((D R class)) #"pNat D /\ pNat R -> ~ paLT (pAdd D (pAdd (pMul u8 R) u8)) (pAdd D (pMul u8 R))" (proof (by lia)))
		(define both #"cgm_frame B O P T E S G /\ cgm_spans B O P T S Q D R")
		(define (fr . path) (λ (d) (apply pth (append (list (up d) 'anl 'anl) path))))
		(define (sp . path) (λ (d) (apply pth (append (list (up d) 'anl 'anr) path))))
		(define (case-at . path) (λ (d) (apply pth (cons (at d 1) path))))
		(define (sum a b) (λ (d) `(sylc pAddNat ,(a d) ,(b d))))
		(define words (λ (d) `(sylc pMulNat ,eight ,((sp 'anl 'anr) d))))
		(define nats (list
			(cons 'b (fr 'anl 'anl 'anl)) (cons 'o (fr 'anl 'anl 'anr 'anl)) (cons 'p (fr 'anl 'anl 'anr 'anr)) (cons 't (fr 'anl 'anr 'anl 'anl)) (cons 'e (fr 'anl 'anr 'anl 'anr))
			(cons 's (fr 'anl 'anr 'anr 'anl)) (cons 'g (fr 'anl 'anr 'anr 'anr)) (cons 'q (sp 'anl 'anl 'anl)) (cons 'd (sp 'anl 'anl 'anr))
			(cons 'qe (sum (sp 'anl 'anl 'anl) words)) (cons 'de (sum (sp 'anl 'anl 'anr) words)) (cons 'dt (sum (sp 'anl 'anl 'anr) (λ (d) `(sylc pAddNat ,(words d) ,eight))))
			(cons 'be (sum (fr 'anl 'anl 'anl) (λ (d) `(La1i ,(bkM-nat 65536))))) (cons 'top (λ (d) `(La1i ,(bkM-nat 140737488355328))))))
		(define les (list
			(cons '(be o) (fr 'anr 'anl 'anl 'anl 'anl)) (cons '(be t) (fr 'anr 'anl 'anl 'anl 'anr)) (cons '(o p) (fr 'anr 'anl 'anl 'anr 'anl)) (cons '(s g) (fr 'anr 'anl 'anl 'anr 'anr))
			(cons '(g e) (fr 'anr 'anl 'anr 'anl 'anl)) (cons '(t s) (fr 'anr 'anl 'anr 'anl 'anr)) (cons '(p top) (fr 'anr 'anl 'anr 'anr 'anl)) (cons '(e top) (fr 'anr 'anl 'anr 'anr 'anr))
			(cons '(o q) (case-at 'anl 'anl)) (cons '(qe p) (case-at 'anl 'anr)) (cons '(t d) (case-at 'anr 'anl)) (cons '(de s) (case-at 'anr 'anr))
			(cons '(dt be) (case-at 'anr 'anr)) (cons '(de dt) (λ (d) `(Lsyl cgm_lePage_ (iand ,((sp 'anl 'anl 'anr) d) ,((sp 'anl 'anr) d)))))
			(cons '(e o) (λ (d) (at d 2))) (cons '(p t) (λ (d) (at d 2)))))
		(define (find x xs) (cond ((null? xs) #f) ((equal? (caar xs) x) (cdar xs)) (else (find x (cdr xs)))))
		# the first of XS is at most the last. NS and LS are places and facts more
		(define (chain d ns ls . xs)
			(let ((nat (λ (x) ((find x (append ns nats)) d))) (le (λ (x y) ((find (list x y) (append ls les)) d))))
				(let loop ((xs xs))
					(if (null? (cddr xs)) (le (car xs) (cadr xs))
						`(Lsyl cgm_le (iand (iand (iand ,(nat (car xs)) ,(nat (cadr xs))) ,(nat (last xs #f))) (iand ,(le (car xs) (cadr xs)) ,(loop (cdr xs)))))))))
		(define (windows halves page) `(Lmpd ,((sp 'anr) 0) (eord (exp ,halves) (exp ,page))))
		(define (sides old new) `(Lmpd ,((fr 'anr 'anr) 1) (eord (exp ,old) (exp ,new))))
		# the word at `A`
		(define nat-a (list (cons 'a (λ (d) (pth (up d) 'anr 'anl))) (cons 'ae (λ (d) `(sylc pAddNat ,(pth (up d) 'anr 'anl) ,eight)))))
		(define (le-a x y) (list (cons (list x 'a) (λ (d) (pth (up d) 'anr 'anr 'anl))) (cons (list 'ae y) (λ (d) (pth (up d) 'anr 'anr 'anr)))))
		(define (by-d d ls . rest) (apply chain (append (list d nat-a ls 'de) rest)))
		(theorem F cgm_farPage ((Q D R A class)) #"Q = D /\ obl_clear D (pMul u8 R) A u8 -> obl_clear Q (pMul u8 R) A u8" `(mpbird ,(congr 'congr_obl_clear 'anl same same same) anr))
		(theorem F pub cgm_farFree ((B O P T E S G Q D R A class))
			(str "(" both #") /\ (pNat A /\ (~ paLT A G /\ ~ paLT E (pAdd A u8))) -> obl_clear Q (pMul u8 R) A u8 /\ obl_clear D (pMul u8 R) A u8")
			(let* ((ls (le-a 'g 'e)) (page `(orld ,(by-d 1 ls 'dt 'be 't 's 'g 'a))))
				(windows
					`(iand ,(sides `(orrd ,(chain 2 nat-a ls 'ae 'e 'o 'q)) `(orld ,(chain 2 nat-a ls 'qe 'p 't 's 'g 'a))) (orld ,(by-d 1 ls 's 'g 'a)))
					`(iand (Lsyl cgm_farPage (iand (Lsyl anl anr) ,page)) ,page))))
		(theorem F pub cgm_farOld ((B O P T E S G Q D R A class))
			(str "(" both #") /\ (pNat A /\ (~ paLT A O /\ ~ paLT P (pAdd A u8))) -> obl_clear D (pMul u8 R) A u8")
			(let ((ls (le-a 'o 'p)))
				(windows (sides `(orld ,(by-d 2 ls 's 'g 'e 'o 'a)) `(orrd ,(chain 2 nat-a ls 'ae 'p 't 'd))) `(orld ,(by-d 1 ls 'dt 'be 'o 'a)))))
		(theorem F cgm_farSelf1 ((B O P T E S G Q D R class)) (str "(" both #") /\ T. -> Q = D \/ obl_clear Q (pMul u8 R) D (pMul u8 R)")
			(windows `(orrd ,(sides `(orrd ,(chain 2 '() '() 'de 's 'g 'e 'o 'q)) `(orld ,(chain 2 '() '() 'qe 'p 't 'd)))) '(orld (Lsyl anl anr))))
		(theorem F pub cgm_farSelf ((B O P T E S G Q D R class)) (str both #" -> Q = D \/ obl_clear Q (pMul u8 R) D (pMul u8 R)") '(Lsyl cgm_farSelf1 (iand Lid (La1i tru))))

		# --Slots
		(theorem F cgm_slotEnd_ ((Q R class) (j set)) #"(pNat Q /\ pNat R) /\ word_below R j -> pNat (pAdd (pAdd Q (pMul u8 j)) u8) /\ ~ paLT (pAdd Q (pMul u8 R)) (pAdd (pAdd Q (pMul u8 j)) u8)" (proof (by lia :cert (#false ((0 8))))))
		(theorem F cgm_below_ ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT B A /\ ~ paLT u800000000000 B) -> pNat A /\ paLT A u1000000000000" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F cgm_endBits ((Q R class) (j set)) #"((pNat Q /\ pNat R) /\ word_below R j) /\ ~ paLT u800000000000 (pAdd Q (pMul u8 R)) -> yb_bits u40 (pAdd (pAdd Q (pMul u8 j)) u8)"
			`(Lsyl obl_bits48 (Lsyl cgm_below_ (iand (iand (Lsyl (Lsyl anl cgm_slotEnd_) anl) (sylc pAddNat (Lsyl anl anll) (sylc pMulNat ,eight (Lsyl anr anll)))) (iand (Lsyl (Lsyl anr cgm_slotEnd_) anl) anr)))))
		(theorem F cgm_topPage ((Q D R class)) #"Q = D /\ ~ paLT u800000000000 (pAdd D (pMul u8 R)) -> ~ paLT u800000000000 (pAdd Q (pMul u8 R))"
			'(mpbird (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 anl))) anr))
		(theorem F pub cgm_slotBits ((B O P T E S G Q D R class) (j set))
			(str "(" both #") /\ word_below R j -> yb_bits u40 (pAdd (pAdd Q (pMul u8 j)) u8) /\ yb_bits u40 (pAdd (pAdd D (pMul u8 j)) u8)")
			(let ((bits (λ (x top) `(Lsyl cgm_endBits (iand (iand (iand ,((sp 'anl 'anl x) 1) ,((sp 'anl 'anr) 1)) (Lsyl anr anl)) ,top)))) (page (chain 1 '() '() 'de 'dt 'be 'o 'p 'top)))
				(windows `(iand ,(bits 'anl (chain 1 '() '() 'qe 'p 'top)) ,(bits 'anr (chain 1 '() '() 'de 's 'g 'e 'top)))
					`(iand ,(bits 'anl `(Lsyl cgm_topPage (iand (Lsyl anl anr) ,page))) ,(bits 'anr page)))))
		(theorem F cgm_slotHole1_ ((V R K X Y class) (j set)) #"obl_region V R K X Y /\ word_below R j -> (pNat (pAdd X (pMul u8 j)) /\ pNat u8) /\ (~ paLT (pAdd X (pMul u8 j)) X /\ ~ paLT (pAdd X Y) (pAdd (pAdd X (pMul u8 j)) u8))" (proof (by lia :cert (#false (#false ((2 8) (0 1) (1 -1)))))))
		(theorem F cgm_slotHole1 ((V R K X Y class) (j set)) #"obl_region V R K X Y /\ word_below R j -> obl_within (pAdd X (pMul u8 j)) u8 X Y" 'cgm_slotHole1_)
		(theorem F cgm_slotHole ((V R K D X Y class) (j set)) #"(obl_region V R K X Y /\ D = X) /\ word_below R j -> obl_within (pAdd D (pMul u8 j)) u8 X Y"
			`(mpbird ,(congr 'congr_obl_within '(Lsyl Taddeq1 anlr) same same same) (Lsyl cgm_slotHole1 (iand anll anr))))
		(theorem F cgm_slotPage_ ((B D R class) (j set)) #"(obl_within D (pAdd (pMul u8 R) u8) B u10000 /\ (pNat R /\ pNat B)) /\ word_below R j -> (pNat (pAdd D (pMul u8 j)) /\ pNat u8) /\ (~ paLT (pAdd D (pMul u8 j)) B /\ ~ paLT (pAdd B u10000) (pAdd (pAdd D (pMul u8 j)) u8))" (proof (by lia :cert (#false (((0 1)) ((1 1) (2 8)))))))
		(theorem F cgm_slotPage ((B D R class) (j set)) #"(obl_within D (pAdd (pMul u8 R) u8) B u10000 /\ (pNat R /\ pNat B)) /\ word_below R j -> obl_within (pAdd D (pMul u8 j)) u8 B u10000" 'cgm_slotPage_)
		(theorem F pub cgm_slotPlace ((B U L C A I F O P T E X Y S G H Q D R K Z class) (j set))
			(str "((cgm_sides B O P T E /\\ " inv #") /\ cgm_place I F B X Y H Q D R K Z) /\ (pNat R /\ word_below R j) -> "
				#"obl_within (pAdd D (pMul u8 j)) u8 X Y \/ cgc_off (pAdd D (pMul u8 j)) u8 O P /\ cgc_off (pAdd D (pMul u8 j)) u8 T E")
			`(Lmpd ,(pth 'anl 'anr 'anr) (eord
				(exp (Lmpd (Lsyl (!! cgm_holeSpans v n) anrl) (!! opsElim v (!! opsElim n (exp (orld (Lsyl cgm_slotHole (iand (iand anrr (Lsyl anr anlr)) ,(pth (up 2) 'anr 'anr)))))))))
				(exp (orrd ,(mps 'cgm_pageOff (pth (up 1) 'anl 'anl 'anl) `(Lsyl cgm_slotPage (iand (iand ,(pth 'anr 'anr 'anl) (iand ,(pth (up 1) 'anr 'anl) ,(pth (up 1) 'anl 'anl 'anl 'anl 'anl 'anl))) ,(pth (up 1) 'anr 'anr)))))))))
		(theorem F cgm_inHalf_ ((A X Y S T G E N class)) #"(obl_within A u8 X Y /\ ((pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S)))) /\ (((pNat G /\ pNat E) /\ ~ paLT E G) /\ ((pNat T /\ pNat N) /\ pAdd T N = E)) -> (pNat A /\ pNat u8) /\ (~ paLT A T /\ ~ paLT (pAdd T N) (pAdd A u8))"
			(proof (by lia :cert (#false (((4 1) (2 1)) ((3 1) (0 1) (5 1) (6 1) (1 -1)))))))
		(theorem F cgm_inHalf ((A X Y S T G E N class)) #"(obl_within A u8 X Y /\ ((pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S)))) /\ (((pNat G /\ pNat E) /\ ~ paLT E G) /\ ((pNat T /\ pNat N) /\ pAdd T N = E)) -> obl_within A u8 T N"
			'cgm_inHalf_)
		(theorem F cgm_newRead ((U L C A I F O P T E X Y S G B class) (bound n m k set)) (str inv #" -> obl_within B u8 X Y -> mem_raw_readable U B u8")
			(named `(exp (Lmpd (Lsyl cgi_halves anl) ,(elim '(n m) (let ((nats (pth 'anr 'anl 'anr)))
				(mps 'cgm_readIn `(iand ,(pth 'anr 'anr 'anr 'anl 'anr) ,nats)
					`(Lsyl cgm_inHalf (iand (iand anlr (Lsyl cgi_places anll)) (iand (Lsyl (!! cgm_free k) (Lsyl (!! cgi_free k) anll)) (iand ,nats ,(pth 'anr 'anr 'anl 'anl 'anr))))))))))))
		(theorem F pub cgm_slotRead ((B U L C A I F O P T E X Y S G H Q D R K Z class) (j set))
			(str "(" inv #" /\ cgm_place I F B X Y H Q D R K Z) /\ (pNat R /\ word_below R j) -> mem_raw_readable U (pAdd Q (pMul u8 j)) u8 -> mem_raw_readable U (pAdd D (pMul u8 j)) u8")
			`(exp (Lmpd ,(pth (up 1) 'anl 'anr 'anr) (eord
				(exp (Lmpd (Lsyl (!! cgm_holeSpans v n) anrl) (!! opsElim v (!! opsElim n (exp
					,(mps '(!! cgm_newRead n m k) (pth (up 3) 'anl 'anl) `(Lsyl cgm_slotHole (iand (iand anrr (Lsyl anr anlr)) ,(pth (up 3) 'anr 'anr)))))))))
				(exp (mpbid ,(congr 'congr_mem_raw_readable same '(Lsyl Taddeq1 (Lsyl anl anrl)) same) anlr))))))
		))
