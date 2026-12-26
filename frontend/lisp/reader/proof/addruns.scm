# `add` as a whole: a leaf comes into the open list o as the new node e, whatever the kind of the list and whether it has a last node F
(define-library (frontend lisp reader proof addruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) open)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof ways) way-steps needs)
		(only (frontend lisp reader proof arena) by-parts part-at)
		(only (frontend lisp reader proof frees) far-of joined)
		(only (frontend lisp reader proof loopstays) node-places places-text)
		(only (frontend lisp reader proof addways) add-ways)
		(only (frontend lisp reader proof nodeputs) shapes shape-given shape-changes shape-loads)
		(prefix (only (frontend lisp reader proof addways) F) frontend/lisp/reader/proof/addways:)
		(prefix (only (frontend lisp reader proof nodeputs) F) frontend/lisp/reader/proof/nodeputs:))
	(export F add-steps)
	(begin
		(define F (unit "frontend/lisp/reader/proof/addruns"))
		(import-unit F frontend/lisp/reader/proof/addways:F)
		(import-unit F frontend/lisp/reader/proof/nodeputs:F)
		(define str string-append)
		(define (cat . xs) (string->symbol (apply str xs)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (lift d p) (if (= d 0) p `(Lsyl ,p ,(up d))))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define sizes #"pNat A /\ pNat Q")

		# -- The nodes that there are, up to the new one, lie in their part
		(define part "(pAdd (pMul u40 Q) u40)")
		(define room (str "~ paLT " part " (pMul u20 (ms e))"))
		(define at-i "(pAdd B (pMul u20 i))")
		(theorem F lrwNodeIn ((B Q S i e K E class))
			(str #"((((pNat B /\ pNat Q) /\ (pNat i /\ pNat e)) /\ (" room #" /\ S = pAdd B " part #")) /\ paLT i (ms e)) /\ ((pNat K /\ pNat E) /\ ~ paLT u20 E) -> ((pNat (pAdd " at-i #" K) /\ pNat (pAdd " at-i #" E)) /\ (pNat B /\ pNat S)) /\ (~ paLT (pAdd " at-i #" K) B /\ ~ paLT S (pAdd " at-i " E))")
			(proof (by lia :cert (#false (#false ((2 32) (3 1) (0 -1) (1 1)))))))
		(theorem F lrwNodeArea1 ((A B S O Q i e class))
			(str #"(((pNat A /\ pNat B) /\ (pNat S /\ pNat O)) /\ ((pNat Q /\ pNat i) /\ pNat e)) /\ ((~ paLT B (pAdd A mz) /\ S = pAdd B " part #") /\ (~ paLT O S /\ (" room #" /\ paLT i (ms e)))) -> (pNat " at-i #" /\ pNat u20) /\ (~ paLT " at-i #" A /\ ~ paLT O (pAdd " at-i " u20))")
			(proof (by lia :cert (#false (((1 1)) ((4 32) (0 -1) (3 1) (2 1)))))))
		(theorem F lrwLtSucc ((i e class)) #"(pNat i /\ pNat e) /\ paLT i e -> paLT i (ms e)" (proof (by lia :cert ((0 1)))))
		(theorem F lrwApart1 ((B i Y class)) (str #"((pNat B /\ pNat i) /\ pNat Y) /\ ~ paLT B Y -> ~ paLT (pAdd " at-i " mz) Y") (proof (by lia :cert ((0 1)))))
		(theorem F lrwApart2 ((B i k class)) (str #"(pNat B /\ (pNat i /\ pNat k)) /\ paLT i k -> ~ paLT (pAdd (pAdd B (pMul u20 k)) mz) (pAdd " at-i " u20)") (proof (by lia :cert ((0 32)))))
		(theorem F lrwAtNext ((B e class)) #"pNat B /\ pNat e -> pAdd (lrn_at B e) u20 = lrn_at B (ms e)" (proof (by lia)))
		(theorem F lrwSlotTo0 ((M B I X class)) #"(pNat B /\ pNat I) /\ lrn_slot M B I mz X -> mem_raw_loadRel M (lrn_at B I) u8 X"
			`(mpbid ,(congr 'congr_mem_raw_loadRel same `(mEqTrd (La1i (Taddeq2 (pMul0 ,(bkM-nat 8)))) (opsSym (Lsyl blm_zero (Lsyl lrwAtNat anl)))) same same) anr))
		(theorem F lrwTextTo0 ((M A X class)) #"pNat A /\ lrc_field M A blf_reader_text X -> mem_raw_loadRel M A u8 X"
			`(mpbid ,(congr 'congr_mem_raw_loadRel same '(opsSym (Lsyl blm_zero anl)) same same) anr))
		(theorem F lrwReadyBlocks ((P L M A Q J class)) #"lrc_ready P L M A Q J -> yb_layout P L /\ blb_has P" (named (on 'anl 'anl 'anl 'anl)))

		# -- What is within the arena can be read
		(theorem F lrwPlaceLia ((A k z O Y K class))
			#"(((pNat A /\ pNat k) /\ (pNat Y /\ pNat K)) /\ (pNat z /\ pNat O)) /\ ((pAdd A k = z /\ ~ paLT z O) /\ (~ paLT Y A /\ ~ paLT O (pAdd Y K))) -> ~ paLT Y A /\ ~ paLT (pAdd A k) (pAdd Y K)"
			(proof (by lia :cert (((2 1)) ((3 1) (1 1) (0 -1))))))
		(theorem F lrwPlaceArea ((P L M A Q J Y K class)) #"lrc_ready P L M A Q J /\ ((pNat Y /\ pNat K) /\ (~ paLT Y A /\ ~ paLT (lrc_out A Q) (pAdd Y K))) -> blm_area M Y K"
			(let ((nats `(Lsyl lrc_readyNats ,(lift 2 'anl))) (place (lift 2 'anr)) (ends (on 'anl 'anr 'anl)) (area (on 'anr 'anr)))
				(named (open (on 'anl 'anr) (list '(z) (open (on 'anr 'anr) (list '(k)
					`(Lsyl blk_part (iand ,area (iand ,(fst place) (Lsyl lrwPlaceLia (iand
						(iand (iand ,(pth area 'anl 'anl) ,(fst place)) (iand ,(pth ends 'anr 'anl) (Lsyl lrc_nat_out ,nats)))
						(iand (iand (Lsyl anl anr) ,(pth ends 'anr 'anr)) ,(snd place))))))))))))))
		(theorem F lrwNodeArea ((P L M A Q J i e class)) (str #"lrc_ready P L M A Q J /\ ((pNat i /\ pNat e) /\ (" room #" /\ paLT i (ms e))) -> blm_area M (lrn_at (lrc_nodes A Q) i) u20")
			(let ((nats '(Lsyl lrc_readyNats anl)))
				`(Lsyl lrwPlaceArea (iand anl (Lsyl lrwNodeArea1 (iand
					(iand (iand (iand ,(fst nats) (Lsyl lrc_nat_nodes ,nats)) (iand (Lsyl lrc_nat_symbols ,nats) (Lsyl lrc_nat_out ,nats))) (iand (iand ,(snd nats) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr)))
					(iand (iand ,((by-parts 'order) nats 0 'nodes) (La1i mEqId)) (iand (Lsyl lrc_symbols_to_out ,nats) anrr))))))))
		(theorem F lrwStructArea ((P L M A Q J class)) "lrc_ready P L M A Q J -> blm_area M A blc_size_reader"
			(let ((nats 'lrc_readyNats))
				`(Lsyl lrwPlaceArea (iand Lid (iand (iand ,(fst nats) ,(n (offset "blc_size_reader"))) (iand (Lsyl ordIrrefl ,(fst nats)) ,((by-parts 'order) nats "reader" 'out)))))))

		# -- Where a way of `add` writes: 2 places of the struct, and the nodes
		(define places '(("node" "nodes-end") ("last" "root") (nodes symbols)))
		(define places-of (places-text places))
		(theorem F lrwAddFar ((A Q class)) (str sizes " -> blm_far " places-of " " (places-text '(("open" "last")))) (far-of by-parts places #false '(("open" "last"))))
		(theorem F lrwAddLess ((A Q class)) (str sizes " -> blm_less " places-of " (lrt_nodePlaces A Q)") (joined 'blm_lessAnd (map (λ (s) ((by-parts 'less) 'Lid (list s) node-places)) places)))
		(define (links shape) (append (if (cadr shape) '((z 2)) '((o 1))) (if (caddr shape) '((o 0)) '())))
		(define F
			(fold (λ (F shape)
				(let* ((base (if (cadr shape) (on 'anl 'anl) 'anl)) (sized (fst base)) (o (pth base 'anr 'anl 'anl)) (e (pth base 'anr 'anl 'anr)) (z (on 'anl 'anr 'anl 'anl))
						(within (λ (i below lo hi) `(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds
							(Lsyl lrwNodeIn (iand (iand (iand (iand (iand (Lsyl lrc_nat_nodes ,sized) ,(snd sized)) (iand ,i ,e)) (iand anr (La1i mEqId))) ,below)
								(La1i (iani (iani ,(bkM-nat lo) ,(bkM-nat hi)) ,(le hi 32)))))))))))
						(up-to (λ (i i-e) `(Lsyl lrwLtSucc (iand (iand ,i ,e) ,i-e)))))
					(add-theorem F (cat "lrwLess" (car shape)) `((A Q class) ,(if (cadr shape) '(o e z set) '(o e set))) (str "(" (shape-given shape) #" /\ " room ") -> blm_less " (shape-changes shape) " " places-of)
						(joined 'blm_lessAnd (append
							(list ((by-parts 'less) sized '(("node" "nodes-end")) places) (within e `(Lsyl ordLtSuccSelf ,e) 0 32))
							(append (map (λ (l) (let ((k (* 8 (cadr l)))) (if (eq? (car l) 'o) (within o (up-to o (pth base 'anr 'anr)) k (+ k 8)) (within z (up-to z (on 'anl 'anr 'anr)) k (+ k 8))))) (links shape))
								(list ((by-parts 'less) sized '(("last" "root")) places))))))))
				F shapes))

		# -- The offset of the octets in the text
		(theorem F lrwAddFlip ((X G class)) #"pNat X /\ pNat G -> pAdd G X = pAdd X G /\ ~ paLT (pAdd X G) G" (proof (by lia)))
		(theorem F lrwBegun ((X G class)) #"(pNat X /\ pNat G) /\ yb_bits u40 (pAdd X G) -> pAdd G X = pAdd X G /\ (yb_bits u40 (pAdd X G) /\ yb_bits u40 G)"
			'(iand (Lsyl anl (Lsyl lrwAddFlip anl)) (iand anr (sylc obl_bitsLe anr (iand (Lsyl anr anl) (Lsyl anr (Lsyl lrwAddFlip anl)))))))

		# -- What `add` is given, but for the list, and what goes on behind it
		(define firm #"(lrt_firm P L M A Q I X J /\ lrt_makes M A Q o F e)")
		(define call #"((lrc_field M A blf_reader_begun (pAdd X G) /\ pNat G) /\ lrc_field M A blf_reader_add_frame W)")
		(define values (str "(" room #" /\ ((yb_bits u40 K /\ yb_bits u40 V) /\ pNat N))"))
		(define binders '(P L M A Q I X J o F e W K V G N class))
		(def F local lrwAdding ((P L M A Q I X J o F e W K V G N class)) wff (str "(" firm #" /\ " call #") /\ (((pNat o /\ pNat e) /\ paLT o e) /\ " values ")"))
		(def F lrt_added ((M A Q o F e K V G m class)) wff
			#"blm_same (lrt_nodePlaces A Q) M m /\ (lrn_adds M m (lrc_nodes A Q) o F e K V G /\ lrt_makes m A Q o (lrn_at (lrc_nodes A Q) e) (ms e))")
		(def F lrt_adding ((P L R M A Q o F e W K V G N class) (b set) (dummy m set)) wff
			#"A. m (lrt_added M A Q o F e K V G m -> blp_leads P L R W m (lrc_two A (lrn_at (lrc_nodes A Q) e)) b N)")
		(theorem F lrwAddingC ((P L M A Q I X J o F e W K V G N H D class)) #"F = H /\ K = D -> (lrwAdding P L M A Q I X J o F e W K V G N <-> lrwAdding P L M A Q I X J o H e W D V G N)" (proof (by congr)))
		(theorem F lrtAddingC ((P L R M A Q o F e W K V G N H D class) (b set)) #"F = H /\ K = D -> (lrt_adding P L R M A Q o F e W K V G N b <-> lrt_adding P L R M A Q o H e W D V G N b)" (proof (by congr)))
		(theorem F lrwMoreSteps ((S T N class)) #"((pNat S /\ pNat T) /\ pNat N) /\ ~ paLT T S -> pNat (pAdd T N) /\ ~ paLT (pAdd T N) (pAdd S N)" (proof (by lia :cert (#false ((0 1))))))
		(define add-steps (fold (λ (t w) (max t (apply way-steps w))) 0 add-ways))
		(define (goal k) (str "blp_ok P L R bln_add M (sxd_from1 (cgr_w A (cgr_w " k " (cgr_w V mz)))) b (pAdd " (number-text add-steps) " N)"))

		# -- Each way: its shape, the kind of the list that it is for, and that of the leaf
		(define kinds
			`((other #"(lrn_slot M (lrc_nodes A Q) o mz k /\ (~ k = u4 /\ (~ k = Tb1 u2 /\ ~ k = Tb1 (Tb1 u1))))" "K") (octet #"(lrn_slot M (lrc_nodes A Q) o mz (Tb1 u2) /\ paLT V u200)" "u1")
				(tail #"lrn_slot M (lrc_nodes A Q) o mz (Tb1 (Tb1 u1))" "K")))
		(define uses '(("First" other) ("Next" other) ("Tail" tail) ("First" octet) ("Next" octet)))
		(define (add-run F way use)
			(let* ((shape (assoc (car use) shapes)) (kind (cadr use)) (z? (cadr shape)) (leaf (caddr (assq kind kinds))) (last (if z? "(lrn_at (lrc_nodes A Q) z)" "mz")) (T (apply way-steps way))
					(given (on 'anl 'anl 'anl)) (the-kind (on 'anl 'anr)) (z-in (on 'anl 'anl 'anr))
					(firm (pth given 'anl 'anl 'anl)) (makes (pth given 'anl 'anl 'anr)) (begun (pth given 'anl 'anr 'anl)) (frame (pth given 'anl 'anr 'anr))
					(numbers (pth given 'anr 'anl)) (room-in (pth given 'anr 'anr 'anl)) (words (pth given 'anr 'anr 'anr 'anl)) (nat-n (pth given 'anr 'anr 'anr 'anr))
					(o (pth numbers 'anl 'anl)) (e (pth numbers 'anl 'anr)) (o-e (snd numbers)) (z (pth z-in 'anl 'anl)) (z-e (snd z-in)) (o-z `(Lsyl lrwUpLt (iand (iand ,o ,z) ,(pth z-in 'anl 'anr))))
					(ready (pth firm 'anl 'anl)) (ends (pth firm 'anr 'anr)) (sized `(Lsyl lrc_readyNats ,ready)) (nodes `(Lsyl lrwNodesNot0 ,sized)) (nat-b (fst nodes)) (text (pth ends 'anl 'anl)) (nat-x `(Lsyl lrtLoadNat ,text))
					(below (λ (i) (cond ((eq? i 'o) (list o `(Lsyl lrwLtSucc (iand (iand ,o ,e) ,o-e)))) ((eq? i 'z) (list z `(Lsyl lrwLtSucc (iand (iand ,z ,e) ,z-e)))) (else (list e `(Lsyl ordLtSuccSelf ,e))))))
					(area (λ (i) `(Lsyl lrwNodeArea (iand ,ready (iand (iand ,(car (below i)) ,e) (iand ,room-in ,(cadr (below i))))))))
					(from-struct (λ (i) `(orrd (Lsyl lrwApart1 (iand (iand (iand ,nat-b ,(car (below i))) ,((by-parts 'nat) sized "put-frame")) ,((by-parts 'order) sized "put-frame" 'nodes))))))
					(before (λ (i k i-k) `(orrd (Lsyl lrwApart2 (iand (iand ,nat-b (iand ,i ,k)) ,i-k)))))
					(slot-k (if (eq? kind 'tail) the-kind (fst the-kind)))
					(is-not (λ (k) (case k ((4) (pth the-kind 'anr 'anl)) ((5) (pth the-kind 'anr 'anr 'anl)) (else (pth the-kind 'anr 'anr 'anr)))))
					(shaped (let ((base `(iand ,sized ,numbers))) (if z? `(iand ,base ,z-in) base)))
					# that the list has no dot, or that it has one
					(seven (case kind ((tail) the-kind) ((octet) `(mtand (La1i ,(ne 5 7)) (Lsyl lrnSlotOne (iand ,(lift 1 slot-k) anr)))) (else `(mtand ,(is-not 7) (Lsyl lrnSlotOne (iand ,(lift 1 slot-k) anr))))))
					# behind the way, in the context with what it wrote
					(big-same `(Lsyl blm_sameLess (iand (Lsyl ,(cat "lrwLess" (car shape)) ,(lift 1 `(iand ,shaped ,room-in))) anrl)))
					(put (λ (k) (let loop ((k k) (p 'anrr)) (if (= k 0) (fst p) (loop (- k 1) (snd p))))))
					(put-last (let loop ((k (if (caddr shape) 7 6)) (p 'anrr)) (if (= k 0) p (loop (- k 1) (snd p)))))
					(added `(iand (Lsyl blm_sameLess (iand (Lsyl lrwAddLess ,(lift 1 sized)) ,big-same)) (iand
						(Lsyl ,(cat "lrwAdds" (car shape)) (iand ,(lift 1 `(iand ,shaped ,seven)) anr))
						(iand (iand (Lmpd ,(lift 1 (pth makes 'anl 'anl)) (Lsyl (blm_sameLoad blm_addSet blm_addSet) (iand ,big-same (iand (Lsyl blr_fieldNat (iand ,(lift 1 (fst sized)) ,(n (part-at "open"))))
								,((by-parts 'far-word) (lift 1 sized) "open" `(Lsyl lrwAddFar ,(lift 1 sized)) '(("open" "last")))))))
							,put-last)
							(mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl lrwAtNext (iand ,(lift 1 nat-b) ,(lift 1 e)))) ,(put 0)))))))
				(add-theorem F (cat (car way) "Runs")
					`(,(if (eq? kind 'octet) '(P L R M A Q I X J W V G N class) '(P L R M A Q I X J W K V G N class)) (o e ,@(if z? '(z) '()) ,@(if (eq? kind 'other) '(k) '()) b set) (bound m g j set) (hM "xSet M"))
					(str "((lrwAdding P L M A Q I X J o " last " e W " leaf " V G N /\\ " (if z? #"((pNat z /\ ~ paLT z (ms o)) /\ paLT z e)" "T.") #") /\ " (cadr (assq kind kinds)) #") /\ lrt_adding P L R M A Q o " last " e W " leaf " V G N b -> " (goal leaf))
					`(sylc (!! blr_upto g j hM)
						(iand (Lsyl blr_args3 (iand ,(fst sized) (iand ,(if (eq? kind 'octet) (n 1) `(Lsyl anrl ,(fst words))) (Lsyl anrl ,(snd words)))))
							(Lsyl lrwMoreSteps (iand (iand (iand ,(n T) ,(n add-steps)) ,nat-n) (La1i ,(le T add-steps)))))
						(Lsyl (!! ,(cat (car way) "_in") m hM) (iand
							(iand (iand (Lsyl lrwReadyBlocks ,ready) ,nat-n) (Lsyl lrwStructArea ,ready))
							(iand (!! iald m (exp (Lmpd ,added (Lsyl (!! eal m) (Lsyl anr anl)))))
								,(needs (caddr way)
									`(((base O) . ,(area 'o)) ((base Q) . ,(area 'e)) ((base I) . ,(area 'z))
										((apart A 0 "reader_put-frame" O) . ,(from-struct 'o)) ((apart A 0 "reader_put-frame" Q) . ,(from-struct 'e)) ((apart A 0 "reader_put-frame" I) . ,(from-struct 'z))
										((apart O 0 32 Q) . ,(before o e o-e)) ((apart I 0 32 Q) . ,(before z e z-e)) ((apart O 0 32 I) . ,(before o z o-z))
										((load A "reader_last") . ,(pth makes 'anl 'anr)) ((fact (eq (at I 0) 0)) . (Lsyl lrnAtNot0 (iand ,nodes ,z)))
										((load A "reader_open") . ,(pth makes 'anl 'anl)) ((load O 0) . (Lsyl lrwSlotTo0 (iand (iand ,nat-b ,o) ,slot-k)))
										((load A "reader_node") . ,(snd makes)) ((load A "reader_nodes-end") . ,(pth ends 'anr 'anl 'anr))
										((fact (ltu E (at Q 32))) . ,(pth `(Lsyl lrwNodeIn (iand (iand (iand (iand (iand ,nat-b ,(snd sized)) (iand ,e ,e)) (iand ,room-in (La1i mEqId))) (Lsyl ordLtSuccSelf ,e))
											(La1i (iani (iani ,(bkM-nat 0) ,(bkM-nat 32)) ,(le 32 32))))) 'anr 'anr))
										((load A "reader_begun") . ,(fst begun)) ((load A "reader_text") . (Lsyl lrwTextTo0 (iand ,(fst sized) ,text))) ((load A "reader_add-frame") . ,frame)
										((word T) . ,(pth `(Lsyl lrwBegun (iand (iand ,nat-x ,(snd begun)) (Lsyl blm_loadBits ,(fst begun)))) 'anr 'anr))
										((fact (sub G X)) . (Lsyl lrwBegun (iand (iand ,nat-x ,(snd begun)) (Lsyl blm_loadBits ,(fst begun)))))
										((word Y) . ,(fst words)) ((word V) . ,(snd words)) ((word K) . (Lsyl blm_loadBits ,slot-k))
										((fact (eq K 4)) . ,(is-not 4)) ((fact (eq K 5)) . ,(is-not 5)) ((fact (eq K 7)) . ,(is-not 7)) ((fact (ltu V 512)) . ,(snd the-kind)))))))))))
		(define F (fold (λ (F wu) (add-run F (car wu) (cdr wu))) F (zip cons add-ways uses)))

		# -- The last node of what is open, if it has one, lies between the list and the first free node. Only a list with one can have a dot
		(def F local lrwLastIn ((B O L E class) (dummy z set)) wff #"E. z (L = lrn_at B z /\ ((pNat z /\ ~ paLT z (ms O)) /\ paLT z E))")
		(def F local lrwOpenAt ((M B O L E K class)) wff #"lrn_slot M B O mz K /\ (L = mz /\ ~ K = Tb1 (Tb1 u1) \/ lrwLastIn B O L E)")
		(theorem F lrwOpenAtC ((M B O L E K J class)) #"K = J -> (lrwOpenAt M B O L E K <-> lrwOpenAt M B O L E J)" (proof (by congr)))
		(theorem F lrwOpenPut ((M B class) (o l e k set) (bound j set)) #"lrwOpenAt M B o l e k -> E. j lrwOpenAt M B o l e j" '(!! xPut j xSetS (mpbird (Lsyl lrwOpenAtC anr) anl)))
		(theorem F lrwOpenNone ((M B O L E K class)) #"lrn_slot M B O mz K /\ (L = mz /\ ~ K = Tb1 (Tb1 u1)) -> lrwOpenAt M B O L E K" '(iand anl (orld anr)))
		(theorem F lrwDotAny ((F A class)) #"lrn_opens (Tb1 (Tb1 u1)) F A -> lrn_some A" '(:steps (by decide lrn_some lrn_each)))
		(theorem F lrwNoPair ((x a set)) #"lm_nil = lm_pair x a -> mz = u1" (proof (by decide)))
		(theorem F lrwSomeNil () "lrn_some lm_nil -> mz = u1" (open 'Lid (list '(x a) '(Lsyl lrwNoPair anr))))
		(theorem F lrwDotNil ((F class)) #"lrn_opens (Tb1 (Tb1 u1)) F lm_nil -> mz = u1" '(Lsyl lrwSomeNil lrwDotAny))
		(theorem F lrwDotSome ((K A class) (f set)) #"(lrn_opens K f A /\ A = lm_nil) -> ~ K = Tb1 (Tb1 u1)"
			`(mtand (La1i ,(ne 0 1)) (Lsyl lrwDotNil (mpbid (Lsyl lrnOpensC anr) (Lsyl (mpbid (Lsyl lrnOpensAC anr) anl) anl)))))
		(theorem F lrwAtZC ((B L E O Z Y class)) #"Z = Y -> (L = lrn_at B Z /\ ((pNat Z /\ ~ paLT Z (ms O)) /\ paLT Z E) <-> L = lrn_at B Y /\ ((pNat Y /\ ~ paLT Y (ms O)) /\ paLT Y E))" (proof (by congr)))
		(theorem F lrwAtZPut ((B class) (o l e y set)) #"l = lrn_at B y /\ ((pNat y /\ ~ paLT y (ms o)) /\ paLT y e) -> lrwLastIn B o l e"
			'(!! xPut z1 xSetS (mpbird (Lsyl lrwAtZC anr) anl)))
		(theorem F lrwTopOpen ((M B Q class) (o l e j set) (bound i set)) "lrn_top M B Q o l e j -> E. i lrwOpenAt M B o l e i"
			(open 'Lid (list '(k v a f h)
				(let* ((slot (on 'anr 'anl 'anl 'anl 'anl)) (o (on 'anr 'anl 'anl 'anr 'anl)) (part (on 'anr 'anl 'anl 'anr 'anr)) (opens (on 'anr 'anl 'anr 'anl)))
					(open part
						(list '() `(Lsyl lrwOpenPut (Lsyl lrwOpenNone (iand ,(lift 1 slot) (iand ,(on 'anr 'anl 'anl) (Lsyl lrwDotSome (iand ,(lift 1 opens) ,(on 'anr 'anr 'anl))))))))
						(list '(z d c) (let ((ends `(Lsyl lrnFinalEnds (iand ,(lift 1 o) anr))))
							`(Lsyl lrwOpenPut (iand ,(lift 1 slot) (orrd (Lsyl lrwAtZPut (iand ,(on 'anr 'anl 'anl) (iand (iand ,(pth ends 'anl 'anl 'anr) ,(pth ends 'anl 'anr)) ,(pth ends 'anr 'anr))))))))))))))

		# -- All of them, by what is open
		(define eq0 '(La1i mEqId))
		(define (adding last) (str "lrwAdding P L M A Q I X J o " last " e W K V G N"))
		(define (going last) (str "lrt_adding P L R M A Q o " last " e W K V G N b"))
		(theorem F lrwNotFour ((M B O K class)) #"lrn_slot M B O mz K /\ ~ lrn_slot M B O mz u4 -> ~ K = u4" '(mtand anr (mpbid (Lsyl lrnKindC anr) (Lsyl anl anl))))
		# the list has the kind k, and its last node is LAST
		(define (shape-run F name last z-in more tail?)
			(let* ((facts (λ (d) (map (λ (p) (lift d p)) (list (on 'anl 'anl 'anl) (on 'anl 'anl 'anr) (on 'anl 'anr 'anl 'anl) (on 'anl 'anr 'anl 'anr) 'anr))))
					(slot-as (λ (slot) `(mpbid (Lsyl lrnKindC anr) ,slot)))
					(by-octets (λ (d not7)
						`(Lmpd (La1i em) (eord
							(exp ,(let* ((l (facts (+ d 1))) (slot (slot-as (list-ref l 2))) (is `(Lmpd ,slot ,(snd (list-ref l 3)))) (same-k `(iand ,eq0 ,(fst is))))
								`(mpbird (Lsyl blr_equal3 (iand ,eq0 (iand ,(fst is) ,eq0))) (Lsyl (!! ,(cat "lrw_addOctet" name "Runs") m g j hM) (iand
									(iand (iand (mpbid (Lsyl lrwAddingC ,same-k) ,(car l)) ,(cadr l)) (iand ,slot ,(snd is)))
									(mpbid (Lsyl lrtAddingC ,same-k) ,(list-ref l 4)))))))
							(exp ,(let ((l (facts (+ d 1))))
								`(Lsyl (!! ,(cat "lrw_add" name "Runs") m g j hM) (iand
									(iand (iand ,(car l) ,(cadr l)) (iand ,(list-ref l 2) (iand (Lsyl lrwNotFour (iand ,(list-ref l 2) ,(fst (list-ref l 3)))) (iand anr ,(lift 1 not7)))))
									,(list-ref l 4))))))))))
				(add-theorem F (cat "lrwAdd" name "Any") `((P L R M A Q I X J W K V G N class) (o e ,@(if tail? '(z) '()) k b set) (bound m g j set) (hM "xSet M"))
					(str "((" (adding last) #" /\ " z-in #") /\ ((lrn_slot M (lrc_nodes A Q) o mz k /\ lrn_fits M (lrc_nodes A Q) o K V) /\ " more #")) /\ " (going last) " -> " (goal "K"))
					(if tail?
						(let ((l (facts 1)))
							`(Lmpd (La1i em) (eord
								(exp (Lsyl (!! lrw_addTailRuns m g j hM) (iand (iand (iand ,(car l) ,(cadr l)) ,(slot-as (list-ref l 2))) ,(list-ref l 4))))
								(exp ,(by-octets 1 'anr)))))
						(by-octets 0 (on 'anl 'anr 'anr))))))
		(define F (shape-run F "First" "mz" "T." #"~ k = Tb1 (Tb1 u1)" #false))
		(define F (shape-run F "Next" "(lrn_at (lrc_nodes A Q) z)" #"((pNat z /\ ~ paLT z (ms o)) /\ paLT z e)" "T." #true))
		(theorem F lrw_addRuns ((P L R M A Q I X J W K V G N Y class) (o l e h b set) (bound m g j set) (hM "xSet M"))
			(str "(" (adding "l") #" /\ (lrn_top M (lrc_nodes A Q) Y o l e h /\ lrn_fits M (lrc_nodes A Q) o K V)) /\ " (going "l") " -> " (goal "K"))
			(let* ((run (λ (name z-in more) (let ((same-l `(iand ,(on 'anr 'anl) ,eq0)))
						`(Lsyl (!! ,(cat "lrwAdd" name "Any") m g j hM) (iand
							(iand (iand (mpbid (Lsyl lrwAddingC ,same-l) ,(lift 2 (on 'anl 'anl))) ,z-in) (iand (iand ,(on 'anl 'anr 'anl) ,(lift 2 (on 'anl 'anr 'anr))) ,more))
							(mpbid (Lsyl lrtAddingC ,same-l) ,(lift 2 'anr))))))))
				(open `(Lsyl lrwTopOpen ,(on 'anl 'anr 'anl)) (list '(k)
					(open (on 'anr 'anr)
						(list '() (run "First" '(La1i tru) (on 'anr 'anr)))
						(list '(z) (run "Next" (on 'anr 'anr) '(La1i tru))))))))
))
