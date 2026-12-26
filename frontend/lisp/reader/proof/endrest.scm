# A block ends: what the state says without its item, and that it holds with the block among the finished ones
(define-library (frontend lisp reader proof endrest)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp reader proof called) keep-word)
		(only (frontend sx source tac) tset)
		(only (backend object proof simtac) congr)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend lisp reader proof endroom) by-ends)
		(prefix (only (frontend lisp reader proof endroom) F) frontend/lisp/reader/proof/endroom:))
	(export F order places change)
	(begin
		(define F (unit "frontend/lisp/reader/proof/endrest"))
		(import-unit F frontend/lisp/reader/proof/endroom:F)
		(define str string-append)

		# -- The numbers of the blocks
		(theorem F lrlEndDealtC ((M A C D E Z B class)) "D = E -> (lrl_dealt M A C D Z B <-> lrl_dealt M A C E Z B)" (proof (by congr)))
		(theorem F lrlEndNumbers ((M A C D Z X class) (b set) (hX "xSet X")) #"lrlCount M A C (lt_add D b) Z /\ ~ lrlSome Z b -> lrlCount M A C D (yb_set Z b X)"
			(open 'anl (list '(n1) (ex '(n1) `(iand ,(fst 'anr) (Lsyl (lrlBlocksEnd hX) (iand ,(snd 'anr) ,(down 'anr))))))))
		(theorem F lrlDealtEnd ((M A C D Z B X class) (b set) (hX "xSet X")) #"lrl_dealt M A C (lt_add D b) Z B /\ lrl_fresh b C D -> ~ lrlSome Z b /\ lrl_dealt M A C D (yb_set Z b X) B"
			(let* ((old '(Lsyl (bi1i lrlDealtIs) anl)) (free `(Lsyl lrlNotIn ,(snd old))))
				`(iand ,free (Lsyl (bi2i lrlDealtIs) (iand (Lsyl (lrlEndNumbers hX) (iand ,(fst old) ,free)) (Lsyl (lrlApartEnd hX) (iand ,(snd old) (iand anr ,free))))))))

		# -- What the state says of all but the item: the block is B with the type H, and the one around it has the body E so far
		(define has (λ (m o vs)
			(let ((v (λ (k) (string-append " " (cdr (assq k vs))))))
				(flat (str "((((pNat" (v 'w) #" /\ pNat k) /\ lrl_base P L " m " A Q " o #" Y T F g k) /\ lrlMeansEnded " m " (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q)" (v 's) (v 'r) (v 'w) " c d" (v 'b)
					#") /\ ((lrl_knows " m " A Q Y" (v 's) (v 'r) (v 'n) (v 'h) (v 'w) #" /\ lrl_dealt " m " A c d" (v 'z) (v 'v) #") /\ ((lrc_field " m " A blf_reader_low l /\\ lrc_field " m " A blf_reader_high u)"
					#" /\ lrlEndingAt " m " A Q Y T g " o (v 's) (v 'r) (v 'p) (v 'q) (v 'x) (v 'b) (v 't) (v 'z) " k l u)))")))))
		(define in-classes '((w . "W") (s . "S") (r . "I") (p . "E") (q . "J") (n . "N") (h . "U") (z . "Z") (v . "B") (x . "X") (b . "b") (t . "H")))
		(define in-sets '((w . "w") (s . "s") (r . "r") (p . "p") (q . "q") (n . "n") (h . "h") (z . "z") (v . "B") (x . "x") (b . "b") (t . "t")))
		(def F local lrlEndOpen ((P L M A Q O Y T F W S I E J N U X H Z B class) (b set) (dummy g c d k l u set)) wff (str "E. g E. c E. d E. k E. l E. u " (has "M" "O" in-classes)))
		(def F local lrlEndTaken ((P L M A Q O Y T F W S I J N U X Z B class) (dummy b t p r q set)) wff
			#"E. b E. t E. p E. r E. q ((I = pr (lra_end b t p) r /\ J = lra_got q) /\ lrlEndOpen P L M A Q O Y T F W S r p J N U X t Z B b)")
		(theorem F lrlEndKindC ((M A Q Y T G E O Z K C D class) (p g k f x y s i set))
			"C = D -> (lrl_written M A Q Y T G E (pr (lrl_todo C p g k f x y) s) i O Z K <-> lrl_written M A Q Y T G E (pr (lrl_todo D p g k f x y) s) i O Z K)" (proof (by congr)))
		(theorem F lrlEndKnows ((M A Q Y W H class) (c p g k f x y s i r n z set) (hH "xSet H"))
			#"(c = Tb0 (Tb1 u2) /\ i = pr H r) /\ lrl_knows M A Q Y (pr (lrl_todo c p g k f x y) s) i n z W -> lrl_knows M A Q Y s r n z W"
			(let ((c-is (down (fst 'anl))))
				`(!! opsUse h1 (La1i hH) (Lsyl lrlKnowsOff (iand
					(iand (iand (mpbird (Lsyl lrlBelowC ,c-is) (La1i ,(bkM-lt 10 11))) (mpbird (noteqd (Lsyl Teqeq1 ,c-is)) (La1i ,(ne 10 9)))) ,(tr (down (snd 'anl)) '(Lsyl lrlPairC (opsSym anr))))
					,(down 'anr))))))
		(theorem F lrlEndOff ((P L M A Q O Y T F Z B class) (c p g k f x y s i j n u w set) (hM "xSet M"))
			#"c = Tb0 (Tb1 u2) /\ lrl_rest P L M A Q O Y T F w (pr (lrl_todo c p g k f x y) s) i j n u Z B -> lrlEndTaken P L M A Q O Y T F w s i j n u x Z B"
			(open 'anr (list '(g1 c1 d1 k1) (open `(Lsyl (lrlWrittenEnds hM) (mpbid (Lsyl lrlEndKindC ,(down 'anl)) ,(fst (snd (snd 'anr))))) (list '(b2 t2 p2 r2 j2 l2 u2)
				(let* ((old (down 'anr)) (rest (snd old)) (item `(iand ,(downs 2 'anl) ,(fst (fst 'anr)))))
					(ex '(b2 t2 p2 r2 j2) `(iand ,(fst 'anr) ,(ex '(g1 c1 d1 k1 l2 u2) `(iand
						(iand (iand ,(fst (fst old)) ,(fst (snd (fst old)))) (Lsyl lrlMeansEnd (iand ,item ,(snd (snd (fst old))))))
						(iand (iand (Lsyl (lrlEndKnows ,(tset '(7 b2 t2 . p2))) (iand ,item ,(fst rest))) ,(snd (snd rest))) ,(snd 'anr))))))))))))

		# -- All of it behind the change, where the state weighs less
		(theorem F lrlEndLessLia ((W A class)) #"pNat A /\ W = pAdd u1 A -> ((pNat W /\ pNat A) /\ ~ paLT W A) /\ paLT A W" (proof (by lia :cert ((#false ((0 -1))) ((0 -1))))))
		(define moved (λ (y) (str #"(((pNat v /\ pNat " y #") /\ ((l = pAdd x " y #" /\ u = pAdd v " y #") /\ ~ paLT v x)) /\ bytes_slice N v " y " = bytes_slice M x " y ")")))
		(theorem F lrlEndMovedC ((M N Y class) (l u v x y set)) (str "Y = y -> (" (moved "Y") " <-> " (moved "y") ")") (proof (by congr)))
		(define change #"(blm_same (lrlEndWrites A v u) M N /\ (bytes_slice N v (pMul u8 y) = bytes_slice M x (pMul u8 y) /\ (lrc_field N A blf_reader_low x /\ lrc_field N A blf_reader_high v)))")
		(define places #"(lrlEndRoom x l u v y /\ (~ paLT x (lrc_out A Q) /\ ~ paLT o u))")
		(define order #"((pNat A /\ pNat Q) /\ ((pNat x /\ ~ paLT x (lrc_out A Q)) /\ ((pNat v /\ ~ paLT v x) /\ ((pNat u /\ ~ paLT u v) /\ (pNat o /\ ~ paLT o u)))))")
		(theorem F lrlEndOrder ((M A Q class) (x l u v y o set)) (str "((((pNat A /\\ pNat Q) /\\ pNat o) /\\ lrc_field M A blf_reader_high u) /\\ " places ") -> " order)
			(let* ((nats (fst (fst 'anl))) (u (fst (snd `(Lsyl blm_loadBits ,(snd 'anl))))) (room (fst 'anr)) (x (fst (fst (fst room)))) (v (snd (fst (fst room)))) (words `(sylc pMulNat (La1i ,(bkM-nat 8)) ,(snd (fst room)))) (is (snd (fst (snd room)))))
				`(iand ,(fst nats) (iand (iand ,x ,(fst (snd 'anr))) (iand (iand ,v ,(snd (snd room))) (iand (iand ,u (Lsyl lrlEndUp (iand (iand ,v ,words) ,is))) (iand ,(snd nats) ,(snd (snd 'anr)))))))))
		(define more "(yb_set z b (pr t j))")
		(def F local lrlEndLeft ((P L N A Q O Y T F W S I J C U Z B class) (dummy a set)) wff #"E. a (W = pAdd u1 a /\ lrl_rest P L N A Q O Y T F a S I J C U Z B)")
		(theorem F lrlEndRest ((P L M N A Q Y T F B class) (o w s r p q n h z b t j d l u y set) (bound g c k x v set) (hA "xSet A") (hM "xSet M"))
			(str "(" (has "M" "o" in-sets) #" /\ q = lra_got j) /\ (" places #" /\ " change ") -> lrlEndLeft P L N A Q o Y T F w s r p n h " more " B")
			(let* ((had (fst (fst 'anl))) (more-has (snd (fst 'anl))))
				(open (snd had) (list '(a1 e1) (open `(Lsyl lrlBaseHere ,(down (snd (fst had)))) (list '(e3)
					`(!! opsUse y5 (Lsyl blr_natSet (sylc pMulNat (La1i ,(bkM-nat 8)) ,(downs 2 (snd (fst (fst (fst 'anr)))))))
						,(let* ((d (λ (p) (downs 3 p))) (had (d had)) (more-has (d more-has)) (base (snd had)) (is (downs 2 'anr)) (here (down 'anr))
								(w-is (fst is)) (fresh (fst (fst (snd is)))) (d-is (snd (fst (snd is)))) (means (snd (snd is)))
								(ready (fst (fst here))) (ends (snd (fst here))) (symbols (snd here)) (nats `(Lsyl lrc_readyNats ,ready)) (o (fst (snd ends)))
								(names (fst (fst more-has))) (dealt (snd (fst more-has))) (fields (fst (snd more-has))) (ending (snd (snd more-has)))
								(places (d (fst 'anr))) (change (d (snd 'anr))) (same (fst change)) (room (fst places))
								(order `(Lsyl lrlEndOrder (iand (iand (iand ,nats ,o) ,(snd fields)) ,places))) (far (λ (l) `(Lsyl ,l ,order)))
								(lia `(Lsyl lrlEndLessLia (iand (Lsyl lrl_meansNat ,means) ,w-is)))
								(blocks `(Lsyl (lrlDealtEnd (xSetP xSetS xSetS)) (iand (mpbid (Lsyl lrlEndDealtC ,d-is) ,dealt) ,fresh)))
								(moved `(mpbid (Lsyl lrlEndMovedC (opsSym anr)) (iand (iand (iand ,(snd (fst (fst room))) (sylc pMulNat (La1i ,(bkM-nat 8)) ,(snd (fst room)))) ,(snd room)) ,(fst (snd change))))))
							(ex '(a1) `(iand ,w-is ,(ex '(g c e1 k) `(iand
								(iand (iand ,(snd (fst (fst lia))) ,(snd (fst (fst had)))) (iand
									(Lsyl (lrl_baseFreely hA) (iand ,(snd (fst had)) (iand (Lsyl lrlEndFreely (iand ,order ,same)) ,(far 'lrlEndCounted))))
									(Lsyl lrl_meansKept (iand (iand (iand (Lsyl lrc_nat_nodes ,nats) (Lsyl lrc_nat_symbols ,nats)) (iand ,same ,(far 'lrlEndNodes))) ,means))))
								(iand
									(Lsyl lrl_knowsKept (iand (iand (iand (iand ,ready ,symbols) ,same) (iand (iand ,(far 'lrlEndUndone) ,(far 'lrlEndLevel)) (iand (iand ,(far 'lrlEndLevels) ,(far 'lrlEndScopes)) ,(far 'lrlEndUndones))))
										(Lsyl lrlKnowsLess (iand ,(fst lia) ,names))))
									(iand (Lsyl (!! lrlEndWritten x v hM) (iand (iand
											(iand (iand (iand (iand ,ready ,ends) ,same) (iand ,(far 'lrlEndNodes) (iand ,(far 'lrlEndFront) ,(far 'lrlEndBehind)))) (iand ,moved ,(snd (snd change))))
											(iand ,(d (snd 'anl)) ,(fst blocks))) ,ending))
										(Lsyl lrl_dealtKept (iand (iand (iand ,(fst nats) ,same) ,(far 'lrlEndBlockNumber)) ,(snd blocks)))))))))))))))))

		# -- What waits stays as well
		(theorem F lrlEndWaits ((M N A Q class) (x v u o e s set))
			(str "((lrc_top M A e /\\ (pNat e /\\ ~ paLT (lrc_consts_at A Q) e)) /\\ lrl_stack M (lrc_todos A Q) e s) /\\ (" order #" /\ blm_same (lrlEndWrites A v u) M N) -> lrc_top N A e /\ lrl_stack N (lrc_todos A Q) e s")
			(let ((order (fst 'anr)) (same (snd 'anr)) (at (snd (fst 'anl))))
				`(iand ,(keep-word by-ends order (fst (fst 'anl)) same `(Lsyl lrlEndTodo ,order) "todo" '(("todo" "todos")))
					(Lsyl lrl_stackKept (iand (iand ,same (Lsyl (lrcFarPart blm_addSet xSetS) (iand (iand (Lsyl lrlEndStack ,order) ,(fst at)) ,(snd at)))) ,(snd 'anl))))))
))
