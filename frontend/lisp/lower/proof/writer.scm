# The operation `write`, blocks 39 to 42: the octets go to stdout through the buffer, and the program gets what came of it
(define-library (frontend lisp lower proof writer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(except (frontend sx baseline proof exec) F)
		(only (frontend lisp lower proof makes) body-of has)
		(only (frontend lisp lower proof put) set-put)
		(only (frontend lisp lower proof bound) OBJ any lit do-slot run-consts in-order)
		(only (frontend lisp lower proof failed) constant-let)
		(only (frontend lisp lower proof tests) stores lit-nat width put const-let bits-let branch eq-op)
		(only (frontend lisp lower proof sends) ALL-SENT IO-ERROR one-set)
		(prefix (only (frontend lisp lower proof sends) F) frontend/lisp/lower/proof/sends:)
		(prefix (only (frontend lisp lower proof failed) F) frontend/lisp/lower/proof/failed:)
		(prefix (only (frontend lisp lower proof talk) F) frontend/lisp/lower/proof/talk:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/writer"))
		(import-unit F frontend/lisp/lower/proof/sends:F)
		(import-unit F frontend/lisp/lower/proof/failed:F)
		(import-unit F frontend/lisp/lower/proof/talk:F)
		(define V 'xSetS)
		(define BV8 (width 8))
		(define TO (set-of-types (list (width 1) ANY ANY ANY)))
		(define CODE (pS (num 1) TO))
		(define at-o (cons ANY `(La1i ,OBJ)))
		(define (state-set value) (pS (pS (num 1) (one-set value) V) V V))

		# -- What holds in the whole loop: the object x has the n octets c, k waits as e, the buffer is at u

		(define w-text "(pAdd u80000000 (pAdd (pMul u10 n) (Tb1 u2)))")
		(define fixed (str #"(((lz_hasRuntime P /\ lz_isPut l V P) /\ (lz_mayPut V P T s u1 c g /\ lz_writeEnds V T s c g e)) /\ (((bytes_seq c n /\ paLT n u8000000) /\ w = "
			w-text #") /\ (pNat u /\ paLT u u800000000000)))"))
		(define (no-fact x) (error "writer: no such fact:" x))
		(define (fx p x)
			(case x
				((rt) (pth p 'anl 'anl 'anl)) ((put) (pth p 'anl 'anl 'anr)) ((may) (pth p 'anl 'anr 'anl)) ((ends) (pth p 'anl 'anr 'anr))
				((text) (pth p 'anr 'anl 'anl 'anl)) ((nn) `(Lsyl bytes_nat ,(fx p 'text))) ((few) `(iand ,(fx p 'nn) ,(pth p 'anr 'anl 'anl 'anr)))
				((w) `(iand ,(fx p 'few) ,(pth p 'anr 'anl 'anr))) ((u) (pth p 'anr 'anr)) (else (no-fact x))))
		(def F local lzWriterBase ((Y C L K N class) (x z c n u w k e set)) wff
			(str #"(lz_world lz_linuxBuffer Y C L K N z /\ lz_linked Y C L) /\ ((lz_octets K x c n /\ lz_word K x w) /\ (lz_word K z u /\ lz_cont Y C K k e))"))
		(define base "lzWriterBase Y C L K N x z c n u w k e")
		(define always (str "(" fixed " /\\ " base ")"))

		# -- The object o has x and k in its slots, and in its octets D the place p of the next octet

		(def F local lzWriterObj ((K H D class) (o x k set)) wff
			#"lz_making K H u2 (yb_set (yb_set (lz_empty u2) mz x) u1 k) D o /\ bytes_seq D u8")
		(define (here i) `(La1i (ax_mp (iani ,(num i) ,V) skv_here)))
		(define (there i j p) `(Lsyl skv_there (iand (La1i ,(ne i j)) ,p)))
		(theorem F lzWriterReads ((Y C L K N D class) (y o x z c n u w k e set))
			(str base #" /\ lzWriterObj K y D o x k -> ((lz_storeOnce y /\ lz_storeOk y) /\ lz_grows K y) /\ ((lz_slot y (yo_ofObj o) mz x /\ lz_slot y (yo_ofObj o) u1 k) /\ ((lz_octets y x c n /\ lz_word y x w) /\ lz_word y z u))")
			(note (in-order 2 (list (cons 0 V) (cons 1 V)) (pth 'anl 'anl 'anl) (fst 'anr) (snd 'anr))
				(let*
					((base (pth (up 1) 'anl)) (grows (snd 'anr)) (keep (λ (rule p) `(Lmpd ,p (Lsyl ,rule ,grows))))
						(slot (λ (i is) `(Lsyl lz_objectSlot (iand (Lsyl anr ,(pth (up 1) 'anr 'anl)) (iand (La1i ,(bkM-lt i 2)) ,is))))))
					`(iand (iand (Lsyl anl (Lsyl lzWorldE ,(fst 'anr))) ,grows)
						(iand (iand ,(slot 0 (there 0 1 (here 0))) ,(slot 1 (here 1)))
							(iand (iand ,(keep 'lzOctetsKeep (pth base 'anr 'anl 'anl)) ,(keep 'lzWordKeep (pth base 'anr 'anl 'anr))) ,(keep 'lzWordKeep (pth base 'anr 'anr 'anl))))))))
		(theorem F lzWriterBufferI ((U H M Z class) (bound u set)) #"pr M u e. U /\ lz_word H Z u -> lzBuffers U H M Z" (ex '(u) 'Lid))
		(theorem F lzWriterWorldI ((U Y C L H M Z class)) #"(lz_storeOnce H /\ lz_storeOk H) /\ (lzBuffers U H M Z /\ lzConstants Y C H L Z) -> lz_world U Y C L H M Z" 'Lid)
		(theorem F lzWriterMove ((Y C L K N class) (m z set) (bound u set)) #"lz_world lz_linuxBuffer Y C L K N z /\ (lz_buffer m u /\ lz_word K z u) -> lz_world lz_linuxBuffer Y C L K m z"
			`(Lsyl lzWriterWorldI (iand (Lsyl anl (Lsyl lzWorldE anl))
				(iand (Lsyl (!! lzWriterBufferI u) (iand (Lsyl (bi2i lz_linuxBufferAt) ,(fst 'anr)) ,(snd 'anr))) (Lsyl anr (Lsyl anr (Lsyl lzWorldE anl)))))))
		(theorem F lzWriterWorld ((Y C L K N D class) (m y o x z c n w k e set) (bound u set))
			(str "(" base #" /\ lzWriterObj K y D o x k) /\ lz_buffer m u -> lz_world lz_linuxBuffer Y C L y m z /\ lz_grows K y")
			(in-order 2 (list (cons 0 V) (cons 1 V)) `(Lsyl (!! lzWriterMove u) (iand ,(pth 'anl 'anl 'anl 'anl) (iand anr ,(pth 'anl 'anl 'anr 'anr 'anl))))
				(pth 'anl 'anr 'anl) (pth 'anl 'anr 'anr)))

		# -- The octets: E are written, D are in the buffer, and both are the first J ones

		(def F local lzWriterOut ((M J A D E class) (c g n u h set)) wff
			#"skm_buf M u u10000 D /\ ((x_seq E /\ lk_writes u1 E E g h) /\ (((pNat J /\ ~ paLT n J) /\ A = pAdd u8 J) /\ io_cat E D = seq_take c J))")
		(define (ox p x)
			(case x
				((buf) (fst p)) ((dseq) (pth p 'anl 'anl 'anr 'anl)) ((k) `(iand (Lsyl bytes_nat (Lsyl x_seqView ,(ox p 'dseq))) ,(pth p 'anl 'anl 'anr 'anr)))
				((tseq) (pth p 'anr 'anl 'anl)) ((writes) (pth p 'anr 'anl 'anr)) ((out) (pth p 'anr 'anl)) ((at) (pth p 'anr 'anr 'anl))
				((j) (pth p 'anr 'anr 'anl 'anl)) ((cat) (pth p 'anr 'anr 'anr)) (else (no-fact x))))
		(theorem F lzWriterNext ((T D N C L class) (j set) (bound b set))
			#"((x_seq T /\ bytes_seq D N) /\ io_cat T D = seq_take C j) /\ (bytes_seq C L /\ (pNat j /\ paLT j L)) -> E. b ((bytes_at C j b /\ yb_bits u8 b) /\ io_cat T (io_cat D (mem_raw_le u1 b)) = seq_take C (pAdd j u1))"
			(map-ex '(b) '(Lsyl (!! lz_octetNext b) anr)
				(note `(Lsyl anr (Lsyl sknBound (iand ,(pth (up 1) 'anr 'anl) ,(pth 'anr 'anl 'anl))))
					`(iand ,(fst (at 2 1)) (mEqTrd
						(opsSym (Lsyl lz_catAssoc (iand ,(pth (up 2) 'anl 'anl) (mpbird (Lsyl xSeqC (Lsyl sknLe1 anr)) (Lsyl ioOneSeq anr)))))
						(mEqTrd (Lsyl ioCatC (iand ,(pth (up 2) 'anl 'anr) ,refl)) ,(snd (at 2 1))))))))
		(theorem F lzWriterStarts ((S K class) (bound i b set)) #"bytes_seq (seq_take S K) K -> io_starts S (seq_take S K)"
			`(iand x_seqView (!! iald i (!! iald b (exp (Lsyl anr (Lsyl (bi1i seq_takeAt) anr)))))))
		(theorem F lzWriterPart ((X C N class) (j set) (bound i b set)) #"(bytes_seq C N /\ (pNat j /\ ~ paLT N j)) /\ X = seq_take C j -> io_starts C X"
			`(mpbird (Lsyl ioStartsC anr) (Lsyl (!! lzWriterStarts i b) (Lsyl skmTakeSeq anl))))
		(theorem F lzWriterWhole ((X C N class) (j set) (bound i b k l set)) #"X = seq_take C j /\ (bytes_seq C N /\ j = N) -> X = C"
			`(mEqTrd anl (mEqTrd (Lsyl lzLineTake ,(snd 'anr)) (Lsyl anr (Lsyl (!! sklWhole i b k l) ,(fst 'anr))))))
		(theorem F lzWriterBothC ((F S C class) (g h set)) #"S = C -> (lk_writes F S S g h <-> lk_writes F C C g h)" (proof (by congr)))

		# -- The state of block 40, at any octet J

		(define R "(lz_sim lz_linuxBuffer P Y C L)")
		(define (five i k) (str "(sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr (yb_bv u40) " i ") (sxd_cons (pr (yb_bv u40) " k ") (sxd_cons (pr (yb_bv u40) u) (sxd_cons (pr yo_any z) mz))))))"))
		(define (runs m env block hist) (str "skr_run I T P " R " y " m " " env " " block " (pr s (pr g " hist "))"))
		(define (run40 m i k) (runs m (five i k) "lzb_40" "h"))
		(define ps "s c g x z n u o k")
		(define given "lzWriterObj K y a o x k /\\ lzWriterOut m J p d t c g n u h")
		(define not-end "(~ x_len d = u10000 /\\ ~ J = n)")
		(def F local lzWriterAt ((I T P Y C L K J class) (s c g x z n u o k set) (dummy p y a m d t h set)) wff
			(str "A. p A. y A. a A. m A. d A. t A. h (" given " -> " (run40 "m" "p" "(x_len d)") ")"))
		(def F local lzWriterRoom ((I T P Y C L K J class) (s c g x z n u o k set) (dummy p y a m d t h set)) wff
			(str "A. p A. y A. a A. m A. d A. t A. h ((" given ") /\\ " not-end " -> " (run40 "m" "p" "(x_len d)") ")"))
		(define all-names '(p y a m d t h))
		(theorem F lzWriterAtE ((I T P Y C L K J class) (s c g x z n u o k set) (bound p y a m d t h set))
			(str "lzWriterAt I T P Y C L K J " ps " -> (" given " -> " (run40 "m" "p" "(x_len d)") ")") (all-of all-names 'Lid))
		(theorem F lzWriterRoomE ((I T P Y C L K J class) (s c g x z n u o k set) (bound p y a m d t h set))
			(str "lzWriterRoom I T P Y C L K J " ps " -> ((" given ") /\\ " not-end " -> " (run40 "m" "p" "(x_len d)") ")") (all-of all-names 'Lid))
		(define given-out "lzWriterObj K y B o x k /\\ lzWriterOut M J A D E c g n u h")
		(theorem F lzWriterGivenC ((K J A B M D E class) (p y a m d t h c g x n u o k set))
			(str "(p = A /\\ a = B) /\\ (m = M /\\ (d = D /\\ t = E)) -> (" given " <-> " given-out ")") (proof (by congr)))
		(theorem F lzWriterRunC ((I T P Y C L A B X N M class) (y m s g z u h o set))
			(str "(A = B /\\ X = N) /\\ m = M -> (" (run40 "m" "A" "X") " <-> " (run40 "M" "B" "N") ")") (proof (by congr)))
		(define sets-text "((xSet A /\\ xSet B) /\\ (xSet M /\\ (xSet D /\\ xSet E)))")
		# the use of a statement about any state at A, B, M, D and E, the 5 facts that `opsUse` adds; GIVEN and RULE are for that depth
		(define (at-state goal)
			(let ((sets (pth 'anl 'anl)))
				`(!! opsUse p ,(pth sets 'anl 'anl) (!! opsUse a ,(pth (up 1) sets 'anl 'anr) (!! opsUse m ,(pth (up 2) sets 'anr 'anl)
					(!! opsUse d ,(pth (up 3) sets 'anr 'anr 'anl) (!! opsUse t ,(pth (up 4) sets 'anr 'anr 'anr)
						(mpbid (Lsyl lzWriterRunC (iand (iand ,(at 5 1) (mEqTrd (Lsyl lzTalkLenC ,(at 5 4)) (opsSym ,(pth (up 5) 'anr 'anr)))) ,(at 5 3))) ,goal))))))))
		(define (as-given p) `(mpbird (Lsyl lzWriterGivenC (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,(at 5 3) (iand ,(at 5 4) ,(at 5 5))))) ,p))
		(theorem F lzWriterAtUse ((I T P Y C L K J A B M D E X class) (s c g x z n u o k set) (bound p y a m d t h set))
			(str "(" sets-text " /\\ lzWriterAt I T P Y C L K J " ps ") /\\ ((" given-out ") /\\ X = x_len D) -> " (run40 "M" "A" "X"))
			(at-state `(Lmpd ,(as-given (pth (up 5) 'anr 'anl)) (Lsyl (!! lzWriterAtE p y a m d t h) ,(pth (up 5) 'anl 'anr)))))
		(theorem F lzWriterRoomUse ((I T P Y C L K J A B M D E X class) (s c g x z n u o k set) (bound p y a m d t h set))
			(str "(" sets-text " /\\ lzWriterRoom I T P Y C L K J " ps ") /\\ (((" given-out ") /\\ (~ x_len D = u10000 /\\ ~ J = n)) /\\ X = x_len D) -> " (run40 "M" "A" "X"))
			(at-state `(Lmpd
				(iand ,(as-given (pth (up 5) 'anr 'anl 'anl))
					(iand (mpbird (noteqd (Lsyl Teqeq1 (Lsyl lzTalkLenC ,(at 5 4)))) ,(pth (up 5) 'anr 'anl 'anr 'anl)) ,(pth (up 5) 'anr 'anl 'anr 'anr)))
				(Lsyl (!! lzWriterRoomE p y a m d t h) ,(pth (up 5) 'anl 'anr)))))

		# -- The steps that the blocks share, in a context that starts with the state

		(define state (str "(" always " /\\ (lzWriterObj K y a o x k /\\ lzWriterOut m j p d t c g n u h))"))
		(define (fix d x) (fx (pth (up d) 'anl 'anl 'anl) x))
		(define (based d) (pth (up d) 'anl 'anl 'anr))
		(define (object d) (pth (up d) 'anl 'anr 'anl))
		(define (ou d x) (ox (pth (up d) 'anl 'anr 'anr) x))
		(define (st d x)
			(let ((reads `(Lsyl lzWriterReads (iand ,(based d) ,(object d)))))
				(case x
					((order) (pth reads 'anl 'anl)) ((grows) (pth reads 'anl 'anr)) ((text) (pth reads 'anr 'anl 'anl)) ((cont) (pth reads 'anr 'anl 'anr))
					((octets) (pth reads 'anr 'anr 'anl 'anl)) ((word) (pth reads 'anr 'anr 'anl 'anr)) ((buffer) (pth reads 'anr 'anr 'anr)) (else (no-fact x)))))
		(define (placed d) `(iand ,(fix d 'few) ,(ou d 'at)))
		(define (place d) (fst `(Lsyl lzTalkPlace ,(placed d))))
		(define (after k) (if (eq? (car k) 'oDo) (caddr k) (cadddr k)))
		(define (put-nat k nat env) (λ (d) (put-word k (nat d) (env d))))
		(define (held d) (fst (ou d 'k)))
		(define (buffer d) (fst (fix d 'u)))
		(define (one d) (lit-nat 1))
		(define (more d) `(Lsyl lzTalkMore ,(ou d 'k)))
		(define (behind d) `(Lsyl lzTalkQ (iand ,(fix d 'u) ,(ou d 'k))))
		(define (new-memory d) `(iand ,(fst (stores d)) (La1i ,V)))
		(define (words5 d) (list at-o (word-of (place d)) (word-of (held d)) (word-of (buffer d)) any))
		(define types5 (set-of-types (list ANY BV64 BV64 BV64 ANY)))
		(define b40 (body-of 40))
		# the sum K of the words A and B, S by SUM, a proof that S is a word; ENV, NA, NB and SUM are for any depth
		(define (sum-let k d st env a b na nb sum go)
			(run-let k BV64 (word-op 'skv_opAdd st (look (env d) a) (look (env d) b) (na d) (nb d) (fst (sum d)) (snd (sum d)) `(Lsyl skxRemSelf ,(sum d)))
				(go (after k) (put-nat (cadr k) (λ (d) (fst (sum d))) env))))
		(define (const64 k st env n go) (run-let k BV64 (const-op st n) (go (after k) (put-nat (cadr k) (λ (_) (lit-nat n)) env))))
		# the let K of a slot, N its number, or of the word of an object, by IS that it has that
		(define (slot-let k d n is env go)
			(let ((f (caddr k)))
				(run-let k ANY `(Lsyl (lz_opSlot ,(num (cadr f)) ,(num (caddr f)) ,(num n))
						(iand (iand ,(stores d) ,(st d 'order)) (iand (iand ,(look (env d) (cadr f)) ,(look (env d) (caddr f))) ,is)))
					(go (after k) (put (cadr k) (pS ANY V) env)))))
		(define (load-let k d is nat env go)
			(let ((f (caddr k)))
				(run-let k BV64 `(Lsyl (lz_opWord ,(num (caddr f)) ,(num (cadddr f)) ,V)
						(iand (iand ,(stores d) ,(st d 'order)) (iand (iand ,(look (env d) (caddr f)) ,(look (env d) (cadddr f))) ,is)))
					(go (after k) (put-nat (cadr k) nat env)))))
		# the lets from the word of the text, the last name, to the place behind its last octet
		(define (length d) `(Lsyl lzTalkW ,(fix d 'w)))
		(define (ending d) `(Lsyl lzTalkEnd ,(fix d 'few)))
		(define (end-lets k d env go)
			(let ((c (cadr k)) (v (λ (d) `(Lsyl lzTalkV ,(fix d 'few)))))
				(const-let k d 64 (expt 2 31) env (λ (k env)
					(run-let k BV64 `(Lsyl (skv_opSub ,(num 64)) (iand ,(stores d)
							(iand (iand (iand ,(look (env d) (- c 1)) ,(look (env d) c)) (iand ,(fst (length d)) ,(lit-nat (expt 2 31))))
								(iand (Lsyl skxBits ,(v d)) (Lsyl lzTalkRem (iand (Lsyl lzTalkSub ,(fix d 'w)) ,(length d)))))))
						(let ((env (put-nat (cadr k) (λ (d) (fst (v d))) env)) (k (after k)))
							(run-let k BV64 `(Lsyl (skv_opLshr ,(num 4) ,(num 64)) (iand ,(stores d)
									(iand (iand ,(look (env d) (+ c 1)) ,(fst (v d))) (iand (Lsyl skxBits (Lsyl lzTalkCount ,(fix d 'few))) (Lsyl (!! lzTalkDiv q) ,(fix d 'nn))))))
								(const-let (after k) d 64 8 (put-nat (cadr k) (λ (d) (fix d 'nn)) env) (λ (k env)
									(sum-let k d (stores d) env (+ c 2) (+ c 3) (λ (d) (fix d 'nn)) (λ (_) (lit-nat 8)) ending go))))))))))

		# -- Block 40: 1 octet more goes behind the buffer, or to block 41 where the text ends or the buffer is full

		(define next (str "(paLT j n -> lzWriterAt I T P Y C L K (pAdd j u1) " ps ")"))
		(define (run41 hist) (runs "m" (five "p" "(x_len d)") "lzb_41" hist))
		(define (next-octet k d env0)
			(let*
				((less (λ (d) `(Lsyl lzTalkLeft (iand ,(placed d) ,(at d 2))))) (nj (λ (d) (fst (ou d 'j)))) (d1 (+ d 1)) (d2 (+ d 2))
					(step (λ (d) `(Lsyl lzTalkStep ,(placed d)))) (st2 (new-memory d2)))
				(uses '(b) `(Lsyl (!! lzWriterNext b) (iand (iand (iand ,(ou d 'tseq) (Lsyl x_seqView ,(ou d 'dseq))) ,(ou d 'cat)) (iand ,(fix d 'text) (iand ,(nj d) ,(less d)))))
					(run-let k BV8
						`(Lsyl (lz_octetRead ,(num 7) ,(num 2)) (iand (iand ,(stores d1) ,(st d1 'order))
							(iand (iand ,(look (env0 d1) 7) (mpbid (Lsyl lzTalkIsC ,(snd (ou d1 'at))) ,(look (env0 d1) 2))) (iand ,(st d1 'octets) ,(fst (fst 'anr))))))
						(sum-let (after k) d1 (stores d1) (put 17 (pS BV8 V) env0) 4 3 buffer held behind (λ (k env)
							(uses '(m1) `(Lsyl (!! lz_bufStore m1)
									(iand (iand (iand ,(snd (stores d1)) ,(ou d1 'buf)) (iand ,refl ,refl))
										(iand (iand (La1i lzTalkOne) (Lsyl lzTalkByte ,(snd (fst 'anr)))) (Lsyl lzTalkRoomed (iand ,(ou d1 'k) ,(at d1 3))))))
								(run-do k
									`(Lsyl (skv_opStore ,(num 18) ,(num 17) ,(num 1) ,(num 8) skn8Is)
										(iand ,(stores d2) (iand (iand (iand ,(look (env d2) 18) ,(look (env d2) 17)) ,(fst 'anr))
											(iand (iand (Lsyl abpD_natSet ,(fst (behind d2))) (La1i ,V)) (La1i ,V)))))
									(const64 (after k) st2 env 1 (λ (k env)
										(sum-let k d2 st2 env 2 19 place one step (λ (k env)
											(sum-let k d2 st2 env 3 19 held one more (λ (k env)
												(run-jump 40 (env d2) (caddr k)
													(list at-o (word-of (fst (step d2))) (word-of (fst (more d2))) (word-of (buffer d2)) any)
													types5 (set-of-body b40) (has 40 (fix d2 'rt))
													`(Lsyl (!! lzWriterAtUse p1 y a1 m2 d2 t2 h) (iand
														(iand
															(iand (iand (Lsyl abpD_natSet ,(fst (step d2))) (La1i ,V))
																(iand (La1i ,V) (iand (Lsyl lzSet ,(pth 'anr 'anr 'anl 'anl 'anr 'anl)) (La1i ,V))))
															(Lmpd ,(less d2) ,(pth (up d2) 'anr 'anr)))
														(iand
															(iand ,(object d2)
																(iand ,(fst (snd 'anr)) (iand ,(ou d2 'out)
																	(iand (iand (Lsyl lzTalkNext (iand (iand ,(fix d2 'nn) ,(nj d2)) ,(less d2))) (Lsyl lzTalkOver (iand ,(nj d2) ,(snd (ou d2 'at)))))
																		,(snd (at d2 d1))))))
															(opsSym ,(snd (snd 'anr)))))))))))))))))))))
		(define block-names '(l s g p y a m d t h b m1 q p1 a1 m2 d2 t2))
		(theorem F lzWriterBlock ((V I T P Y C L K N class) (c x z n u w o k e j set) (bound l s g p y a m d t h b m1 q p1 a1 m2 d2 t2 set))
			(str state " /\\ ((x_len d = u10000 \\/ j = n -> " (run41 "h") ") /\\ " next ") -> " (run40 "m" "p" "(x_len d)"))
			(let*
				((env0 (λ (d) (enter (words5 d))))
					(to41 (λ (k env d case) (run-jump 41 (env d) (caddr k) (words5 d) types5 (set-of-body (body-of 41)) (has 41 (fix d 'rt)) `(Lmpd ,case ,(pth (up d) 'anr 'anl))))))
				`(skr_sets ,(const-let b40 1 64 0 env0 (λ (k env)
					(slot-let k 1 0 (st 1 'text) env (λ (k env)
						(load-let k 1 (st 1 'word) (λ (d) (fst (length d))) env (λ (k env)
							(end-lets k 1 env (λ (k env)
								(bits-let k 1 (eq-op 64 2 13 place (λ (d) (fst (ending d)))) env (λ (k all? env d)
									(const-let k d 64 65536 env (λ (k env)
										(bits-let k d (eq-op 64 3 15 held (λ (_) (lit-nat 65536))) env (λ (k full? env d)
											(branch k all? env d (λ (k)
												(if all?
													(to41 k env d `(orrd (Lsyl lzTalkAll (iand ,(placed d) ,(at d 2)))))
													(branch k full? env d (λ (k)
														(if full? (to41 k env d `(orld ,(at d 3))) (next-octet k d env))))))))))))))))))))))))

		# -- Block 42, where the octets of the buffer are written or a write failed

		(define all-out "(io_cat t d)")
		(define room (str "lzWriterRoom I T P Y C L K j " ps))
		(define saved (str "(mem_raw_loadRel a mz u8 p /\\ " room ")"))
		(define (run42 bit) (runs "m" (str "(sxd_from1 (sxd_cons (pr (yb_bv u1) " bit ") (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr yo_any z) mz)))))") "lzb_42" "q"))
		(theorem F lzWriterAhead ((I T P R H M G K B C class) (hB #"xSet B") (hC #"xSet C")) #"pr B (pr mz C) e. T /\ skr_run I T P R H M G K C -> skr_run I T P R H M G K B"
			`(exp (Lsyl (lzOnC hB hC) (iand ,(fst 'anl) (Lmpd (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (La1i hC))) ,(snd 'anl))))))
		(define (step value) (str "pr (pr s (pr g h)) (pr mz (pr (lm_rt (lm_one " value ") e) (pr h h))) e. T"))
		(theorem F lzWriterEndsAll ((V T class) (s c g e set) (bound h set)) (str #"lz_writeEnds V T s c g e /\ lk_writes u1 c c g h -> " (step "(lp_ok lm_nil)"))
			(with-dummies (d1 d2) '(Lmpd anr (Lsyl anl (Lsyl (!! eal h) anl)))))
		(theorem F lzWriterEndsFail ((V T class) (s c g e set) (bound h t i set))
			(str #"lz_writeEnds V T s c g e /\ (lk_writes u1 c t g i /\ lz_failsBy V u1 c t i h) -> " (step "lp_errIo"))
			`(Lmpd ,(ex '(t i) 'anr) (Lsyl anr (Lsyl (!! eal h) anl))))
		(define (seq-all d) `(Lsyl ioCatSeq (iand ,(ou d 'tseq) ,(ou d 'dseq))))
		(define (part-of d) `(Lsyl (!! lzWriterPart i1 i2) (iand (iand ,(fix d 'text) ,(ou d 'j)) ,(ou d 'cat))))
		(define (world d) (fst `(Lsyl (!! lzWriterWorld u) (iand (iand ,(based d) ,(object d)) (iand ,(fix d 'u) ,(pth (ou d 'buf) 'anr 'anl))))))
		(define (waits d) `(Lmpd ,(pth (based d) 'anr 'anr 'anr) (Lsyl lz_contKeep ,(st d 'grows))))
		(define (linked d) (pth (based d) 'anl 'anr))
		# (END K ENV) behind the branch by the bit, 0 or 1
		(define (said-block bit end)
			(let ((env (λ (d) (enter (list (cons (width 1) `(La1i ,(num bit))) at-o at-o any)))))
				`(skr_sets ,(const-let (body-of 42) 1 64 0 env (λ (k env)
					(const-let k 1 64 1 env (λ (k env)
						(slot-let k 1 1 (st 1 'cont) env (λ (k env)
							(branch k (= bit 1) env 1 (λ (k) (end k env))))))))))))
		(theorem F lzWriterSaid ((V I T P Y C L K N class) (l c x z n w o k e j set) (bound u s g p y a m d t h q v1 q1 p1 a1 m2 d2 t2 i1 i2 i3 i4 set))
			(str state " /\\ (" saved " /\\ lk_writes u1 " all-out " " all-out " g q) -> " (run42 "u1"))
			(let*
				((extra (λ (d . path) (apply pth (cons (up d) (cons 'anr path)))))
					(finish (λ (k env)
						(const-let k 2 64 3 env (λ (k env)
							(constant-let k 2 'v1 ALL-SENT world (cons (λ (d) (pth (linked d) 'anr 'anr 'anr 'anl)) 3) env (λ (k env d)
								`(Lsyl (lzWriterAhead ,(pS V V V) ,(state-set ALL-SENT)) (iand
									(Lsyl (!! lzWriterEndsAll q) (iand ,(fix d 'ends) (mpbid (Lsyl lzWriterBothC (Lsyl (!! lzWriterWhole i1 i2 i3 i4)
											(iand ,(ou d 'cat) (iand ,(fix d 'text) (Lsyl lzTalkAll (iand ,(placed d) ,(at d 2))))))) ,(extra d 'anr))))
									(Lsyl (!! eal q) (Lsyl (lz_toReturn ,(num 18) ,(num 7) ,(num 4) ,V ,V ,V ,ALL-SENT ,V)
										(iand ,(fix d 'rt) (iand (iand ,(world d) (iand ,(snd 'anr) ,(waits d)))
											(iand (iand ,(look (env d) 18) ,(look (env d) 7)) ,(look (env d) 4))))))))))))))
					(go-on (λ (k env)
						(load-let k 2 (st 2 'buffer) buffer env (λ (k env)
							(run-jump 40 (env 2) (caddr k) (list at-o (word-of (place 2)) (word-of (lit-nat 0)) (word-of (buffer 2)) any)
								types5 (set-of-body b40) (has 40 (fix 2 'rt))
								`(Lsyl (!! lzWriterRoomUse p1 y a1 m2 d2 t2 q) (iand
									(iand (iand (iand (La1i ,V) (La1i ,V)) (iand (La1i ,V) (iand (La1i ,(num 0)) (Lsyl lzSet ,(seq-all 2))))) ,(extra 2 'anl 'anr))
									(iand
										(iand
											(iand ,(object 2) (iand
												(Lsyl lz_bufStart (iand (mpbird (Lsyl lzBufAt (Lsyl ioCatNilL ,(ou 2 'dseq))) ,(ou 2 'buf)) (iand (La1i lzNilSeq) ,(ou 2 'dseq))))
												(iand (iand ,(seq-all 2) ,(extra 2 'anr)) (iand ,(ou 2 'at) (mEqTrd (Lsyl ioCatNil (iand ,(seq-all 2) ,refl)) ,(ou 2 'cat))))))
											(iand (La1i lzTalkNone) (mtd ,(at 2 2) (exp (Lsyl lzTalkMeet (iand (iand ,(fix 3 'nn) ,(ou 3 'at)) anr))))))
										(La1i (Teqcom lzNilLen)))))))))))
				(said-block 1 (λ (k env)
					(load-let k 1 `(Lsyl lz_objectWord (iand (Lsyl anr ,(fst (object 1))) ,(extra 1 'anl 'anl))) place env (λ (k env)
						(slot-let k 1 0 (st 1 'text) env (λ (k env)
							(load-let k 1 (st 1 'word) (λ (d) (fst (length d))) env (λ (k env)
								(end-lets k 1 env (λ (k env)
									(bits-let k 1 (eq-op 64 8 15 place (λ (d) (fst (ending d)))) env (λ (k all? env d)
										(branch k all? env d (λ (k) ((if all? finish go-on) k env)))))))))))))))))
		(theorem F lzWriterFailed ((V I T P Y C L K N class) (l c x z n w o k e j set) (bound u s g p y a m d t h q t1 i i1 i2 set))
			(str state " /\\ (" saved " /\\ (lk_writes u1 " all-out " t1 g i /\\ lz_failsBy V u1 " all-out " t1 i q)) -> " (run42 "mz"))
			(said-block 0 (λ (k env)
				(let ((env43 (enter (list any any))))
					(run-jump 43 (env 1) (caddr k) (list any any) (set-of-types (list ANY ANY)) (set-of-body (body-of 43)) (has 43 (fix 1 'rt))
						`(Lsyl (lzWriterAhead ,(pS V V V) ,(state-set IO-ERROR)) (iand
							(Lsyl (!! lzWriterEndsFail q t1 i) (iand ,(fix 1 'ends) (iand
								(Lsyl lz_writesFrom (iand ,(part-of 1) ,(pth (up 1) 'anr 'anr 'anl)))
								(Lsyl lz_failsByFrom (iand ,(part-of 1) ,(pth (up 1) 'anr 'anr 'anr))))))
							(Lsyl (!! eal q) (Lsyl lz_ioFailed (iand (iand ,(fix 1 'rt) ,(linked 1))
								(iand (iand ,(world 1) ,(waits 1)) (iand ,(look env43 1) ,(look env43 2)))))))))))))
		(theorem F lzWriterAfter ((V I T P Y C L K N class) (l c x z n w o k e j set) (bound u s g p y a m d t h q v1 q1 p1 a1 m2 d2 t2 i1 i2 i3 i4 t1 i set))
			(str state " /\\ " saved " -> lz_putAfter V I T P " R " y m lzb_42 " all-out " u1 (yo_ofObj o) (yo_ofObj o) z s g")
			`(!! iald q (iand
				(exp (Lsyl (!! lzWriterSaid u s g p y a m d t h q v1 q1 p1 a1 m2 d2 t2 i1 i2 i3 i4) (iand ,(fst 'anl) (iand ,(snd 'anl) anr))))
				,(case-ex '(t1 i) `(Lsyl (!! lzWriterFailed u s g p y a m d t h q t1 i i1 i2) (iand ,(fst 'anl) (iand ,(snd 'anl) anr)))))))

		# -- Block 41: the place goes into the object, and the octets of the buffer to `put`

		(define put-types (set-of-types (list BV64 BV64 BV64 CODE ANY ANY ANY)))
		(define after-names '(u s g p h1 a1 m d t h q v1 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i))
		(theorem F lzWriterPut ((V I T P Y C L K N class) (c x z n w o k e j set) (bound u l s g p y a m d t h h1 a1 e1 e2 q v1 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 set))
			(str state " /\\ " room " -> " (run41 "h"))
			(let*
				((b41 (body-of 41)) (b42 (body-of 42)) (d 2) (stored `(iand (La1i ,V) ,(snd (stores d)))))
				`(skr_sets ,(const-let b41 1 64 0 (λ (d) (enter (words5 d))) (λ (k env)
					`(!! lz_putWord h1 a1 e1 e2 ,(num 1) ,(num 6) ,(num 2) ,(set-of-body (after k))
						(iand (iand ,(look (env 1) 1) ,(fst (object 1)))
							(iand (iand ,(look (env 1) 6) ,(look (env 1) 2)) (iand ,(snd (object 1)) (Lsyl lzTalkPlace ,(placed 1)))))
						,(const64 (after k) stored env 1 (λ (k env)
							(run-let k CODE `(Lsyl (skv_opAddr ,(num 42) ,TO ,(set-of-body b42)) (iand ,stored ,(has 42 (fix d 'rt))))
								(run-jump 49 ((put 8 `(xSetP ,CODE ,(num 42)) env) d) (caddr (after k))
									(list (word-of (lit-nat 1)) (word-of (buffer d)) (word-of (held d)) (cons CODE `(La1i ,(num 42))) at-o at-o any)
									put-types (set-put (body-of 49)) (fst (fix d 'put))
									`(Lsyl (!! lzTalkFlush l s g h f t3 ,(set-of-body b42) ,(num 42) ,OBJ ,OBJ ,V)
										(iand (Lsyl lzSet ,(seq-all d)) (iand
											(iand (iand ,(fix d 'put) ,(has 42 (fix d 'rt)))
												(iand (La1i (iani ,(bkM-nat 1) ,(bkM-lt 1 4))) (Lsyl lz_mayPutSome (iand ,(part-of d) ,(fix d 'may)))))
											(iand
												(Lsyl (!! lzWriterAfter ,@after-names) (iand
													(iand ,(pth (up d) 'anl 'anl) (iand (iand ,(pth 'anr 'anl 'anl) ,(snd 'anr)) ,(pth (up d) 'anl 'anr 'anr)))
													(iand ,(pth 'anr 'anl 'anr) ,(pth (up d) 'anr))))
												(iand (iand (iand ,(ou d 'buf) ,(snd (fix d 'u))) ,refl)
													(iand
														(iand ,(ou d 'tseq)
															(Lsyl lz_writesFrom (iand (Lsyl lzStartsCut (iand ,(ou d 'tseq) (Lsyl ioStartsAll (iand ,(seq-all d) ,refl)))) ,(ou d 'writes))))
														,refl))))))))))))))))

		# -- All octets

		(define put-names '(u l s g p y a m d t h h1 a1 e1 e2 q v1 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3))
		(define (each go) (foldr (λ (x k) `(!! iald ,x ,k)) `(exp ,go) all-names))
		(define (block d given to41) `(Lsyl (!! lzWriterBlock ,@block-names) (iand (iand ,(fst (up d)) ,given) (iand (exp ,to41) ,(snd (up d))))))
		(theorem F lzWriterRoomAt ((V I T P Y C L K N class) (c x z n u w o k e j set) (bound l s g p y a m d t h b m1 q p1 a1 m2 d2 t2 set))
			(str always " /\\ " next " -> " room)
			(each (block 1 (fst 'anr) (split 'anr `(sylc absurd ,(pth (at 3 1) 'anr 'anl) anr) `(sylc absurd ,(pth (at 3 1) 'anr 'anr) anr)))))
		(define prev-names '(u l s g p y a m d t h h1 a1 e1 e2 q v1 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1))
		(theorem F lzWriterPrev ((V I T P Y C L K N class) (c x z n w o k e j set) (bound u l s g p y a m d t h h1 a1 e1 e2 q v1 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1 set))
			(str always " /\\ " next " -> lzWriterAt I T P Y C L K j " ps)
			(note `(!! lzWriterRoomAt ,@block-names)
				(each (block 2 'anr `(Lsyl (!! lzWriterPut ,@put-names) (iand (iand ,(fst (up 3)) ,(at 3 2)) ,(at 3 1)))))))
		(def F local lzWriterFrom ((I T P Y C L K N class) (s c g x z n u o k set) (dummy j set)) wff
			(str "A. j ((pNat j /\\ ~ paLT n j) /\\ paLT n (pAdd j N) -> lzWriterAt I T P Y C L K j " ps ")"))
		(theorem F lzWriterFromC ((I T P Y C L K N M class) (s c g x z n u o k set))
			(str "N = M -> (lzWriterFrom I T P Y C L K N " ps " <-> lzWriterFrom I T P Y C L K M " ps ")") (proof (by congr)))
		(theorem F lzWriterAtC ((I T P Y C L K J M class) (s c g x z n u o k set))
			(str "J = M -> (lzWriterAt I T P Y C L K J " ps " <-> lzWriterAt I T P Y C L K M " ps ")") (proof (by congr)))
		(theorem F lzWriterFromAt ((I T P Y C L K N J class) (s c g x z n u o k set) (bound j set))
			(str "(xSet J /\\ lzWriterFrom I T P Y C L K N " ps ") /\\ ((pNat J /\\ ~ paLT n J) /\\ paLT n (pAdd J N)) -> lzWriterAt I T P Y C L K J " ps)
			`(!! opsUse j ,(fst 'anl) (mpbid (Lsyl lzWriterAtC anr) (Lmpd (mpbird (Lsyl lzTalkCountC anr) ,(snd 'anl)) (Lsyl (!! eal j) ,(snd (fst 'anl)))))))
		(theorem F lzWriterInd ((V I T P Y C L K N M class) (c x z n w o k e set) (bound j j1 v1 v2 u l s g p y a m d t h h1 a1 e1 e2 q v3 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1 set))
			(str always " -> pNat M -> lzWriterFrom I T P Y C L K M " ps)
			(let ((nn (fx (pth (up 3) 'anl 'anl) 'nn)) (nj (pth (at 3 2) 'anl 'anl)))
				`(!! interpIndD v1 v2 lzWriterFromC lzWriterFromC lzWriterFromC lzWriterFromC
					(!! iald j (exp (sylc absurd ,(pth 'anr 'anl 'anr) (Lsyl lzTalkZero (iand (iand ,(fx (fst 'anl) 'nn) ,(pth 'anr 'anl 'anl)) ,(snd 'anr))))))
					(exp (!! iald j (exp (Lsyl (!! lzWriterPrev u l s g p y a m d t h h1 a1 e1 e2 q v3 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1) (iand ,(pth (up 2) 'anl)
						(exp (Lsyl (!! lzWriterFromAt j1) (iand
							(iand (Lsyl abpD_natSet (Lsyl anl (Lsyl lzTalkNext (iand (iand ,nn ,nj) anr)))) ,(at 3 1))
							(iand (Lsyl lzTalkNext (iand (iand ,nn ,nj) anr))
								(Lsyl lzTalkDown (iand (iand ,nn (iand ,nj ,(pth (up 3) 'anr))) ,(snd (at 3 2))))))))))))))))

		# -- Block 39: the new object gets the octets and the continuation, and the loop starts at the 1st octet

		(define MACHINE "(ll_step Q lp_operations W)")
		(define CALLS (str "(lz_callStep E0 " MACHINE ")"))
		(theorem F lzWriterWordC ((H X A class) (w set)) #"w = A -> (lz_word H X w <-> lz_word H X A)" (proof (by congr)))
		(theorem F lzWriterWordNat ((n set)) (str "pNat n -> pNat " w-text) (proof (by lia)))
		(theorem F lzWriterFirst ((n set)) #"pNat n -> (pNat mz /\ ~ paLT n mz) /\ paLT n (pAdd mz (ms n))" (proof (by lia)))
		(theorem F lzWriterEight () #"u8 = pAdd u8 mz" (proof (by lia)))
		(theorem F lzWriterNilC ((g h t set)) #"t = mz -> (lk_writes u1 t t g h <-> lk_writes u1 mz mz g h)" (proof (by congr)))
		(theorem F lzWriterNil ((g h set) (bound t set)) #"h = g -> lk_writes u1 mz mz g h"
			(wits `((t ,(num 0))) '(mpbid (Lsyl lzWriterNilC anr) (Lsyl lzWritesNil (iand anr anl)))))
		(theorem F lzWriterHistC ((I T P R H M G K class) (s g h set)) #"h = g -> (skr_run I T P R H M G K (pr s (pr g h)) <-> skr_run I T P R H M G K (pr s (pr g g)))" (proof (by congr)))
		(theorem F lzWriterTakeNil ((C N class)) #"bytes_seq C N -> io_cat mz mz = seq_take C mz"
			`(mEqTrd (La1i (ax_mp bytes_emptySeq ioCatNilL))
				(opsSym (Lsyl sklNone (iand (Lsyl skmTakeSeq (iand Lid (Lsyl lzLineZero bytes_nat))) (La1i (iani mEqId mEqId)))))))
		(define (write-text s) (str "(((lz_hasRuntime P /\\ lz_hosts E0 V0 P) /\\ lz_linked Y C L) /\\ (lz_running " s " v e /\\ v = la_op ln_write (lm_one (lp_bytes c)))) /\\ "
			"((lz_world lz_linuxBuffer Y C L H M z /\\ lz_cont Y C H k e) /\\ (lz_rep Y C H x (lp_bytes c) /\\ yo_makes H u2 u8 o y)) -> "
			"lz_goes lz_linuxBuffer I " CALLS " P Y C L y M (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr yo_any x) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz))))) lzb_39 " s))
		# further facts: 1 the stores, 2 the text, 3 the buffer, 4 `put`, 5 the word, 6 the calls until now, 7 and 8 the slots
		(theorem F lzWriterWrite ((Q W I P Y C L H M E0 V0 class) (v e x k z o y set)
				(bound s c g n u l w h r1 r2 j j1 v1 v2 p y1 a m d t h0 h1 a1 e1 e2 q v3 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1 set))
			(write-text "s")
			(let*
				((part (λ (d . path) (apply pth (cons (up d) path)))) (act (λ (d) (part d 'anl 'anr))) (host (λ (d) (part d 'anl 'anl 'anl 'anr)))
					(octets (λ (d) (snd (at d 2)))) (buf (λ (d) (pth (at d 3) 'anr 'anl))) (in-word (λ (d) (fst (buf d))))
					(seq (λ (d) `(Lsyl lz_copySeq ,(octets d)))) (nn (λ (d) `(Lsyl bytes_nat ,(seq d)))) (first (λ (d) `(Lsyl lzWriterFirst ,(nn d))))
					(fixed (λ (d) `(iand
								(iand (iand ,(part d 'anl 'anl 'anl 'anl) ,(at d 4))
									(iand (Lsyl (!! lz_hostMaySend s c n g) (iand ,(host d) (iand ,(act d) ,(seq d)))) (Lsyl (!! lz_hostWriteEnds c n s g) (iand (Lsyl anl ,(host d)) (iand ,(act d) ,(seq d))))))
								(iand (iand (iand ,(seq d) ,(pth (at d 2) 'anl 'anl)) ,(at d 5)) ,(in-word d)))))
					(base (λ (d) `(iand (iand ,(part d 'anr 'anl 'anl) ,(part d 'anl 'anl 'anr))
								(iand (iand ,(octets d) (mpbird (Lsyl lzWriterWordC ,(at d 5)) ,(pth (at d 2) 'anl 'anr))) (iand ,(pth (at d 3) 'anr 'anr) ,(part d 'anr 'anl 'anr))))))
					(object `(iand ,(at 8 8) (La1i lzZeros))) (reads `(Lsyl lzWriterReads (iand ,(base 8) ,object))) (always `(iand ,(fixed 8) ,(base 8))))
				`(!! iald g (skr_sets
					,(uses '(n) `(Lsyl (!! lz_bytesAt n) ,(part 1 'anr 'anr 'anl))
						(uses '(u) `(Lsyl (!! lz_worldBuffer u) (iand ,(snd (at 2 1)) ,(part 2 'anr 'anl 'anl)))
							(uses '(l) `(Lsyl (!! lzCanPutE l) (Lsyl lz_hostPut ,(host 3)))
								`(!! opsUse w (Lsyl abpD_natSet (Lsyl lzWriterWordNat ,(nn 4))) (!! opsUse h (La1i ,V) (mpbid (Lsyl lzWriterHistC anr)
									,(run-consts '(0 1 8) (body-of 39) (enter (list at-o any any any)) (at 6 1) (λ (env k)
										(do-slot 'r1 k env 1 5 0 2 2 V `(Lsyl lzMakingNew (iand ,(part 6 'anr 'anr 'anr) ,(lit 2))) (λ (k)
											(do-slot 'r2 k env 1 6 1 2 3 V (at 7 7) (λ (k)
												(run-let k BV64 `(Lsyl (lz_opWord ,(num 4) ,(num 5) ,V)
														(iand (iand (iand (La1i ,V) ,(snd (at 8 1))) ,(pth reads 'anl 'anl)) (iand (iand ,(look env 4) ,(look env 5)) ,(pth reads 'anr 'anr 'anr))))
													(let ((env (put-word 8 (fst (in-word 8)) env)) (k (after k)))
														(run-jump 40 env (caddr k) (list at-o (word-of (lit-nat 8)) (word-of (lit-nat 0)) (word-of (fst (in-word 8))) any)
															types5 (set-of-body b40) (has 40 (part 8 'anl 'anl 'anl 'anl))
															`(Lsyl (!! lzWriterAtUse p r2 a m d t h) (iand
																(iand
																	(iand (iand (La1i ,(num 8)) (La1i (ax_mp (ax_mp lzZeros x_seqView) lzSet))) (iand ,(snd (at 8 1)) (La1i (iani ,(num 0) ,(num 0)))))
																	(Lsyl (!! lzWriterFromAt j1) (iand
																		(iand (La1i ,(num 0)) (Lmpd (Lsyl pSuccNat ,(nn 8))
																			(Lsyl (!! lzWriterInd j j1 v1 v2 u l s g p y1 a m d t h0 h1 a1 e1 e2 q v3 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1) ,always)))
																		,(first 8))))
																(iand
																	(iand ,object
																		(iand (Lsyl lz_bufEmpty ,(buf 8))
																			(iand (iand (La1i ioSeqNil) (Lsyl (!! lzWriterNil t) ,(at 8 6)))
																				(iand (iand ,(fst (first 8)) (La1i lzWriterEight)) (Lsyl lzWriterTakeNil ,(seq 8))))))
																	(La1i (Teqcom lzNilLen))))))))))))))))))))))))
		(theorem F lzWriterSC ((Q W I P Y C L H M E0 V0 class) (v e x k z o y c s s1 set)) (str "s1 = s -> ((" (write-text "s1") ") <-> (" (write-text "s") "))") (proof (by congr)))
		(define write-names '(s1 c g n u l w h r1 r2 j j1 v1 v2 p y1 a m d t h0 h1 a1 e1 e2 q v3 q1 p1 a2 m2 d2 t2 i1 i2 i3 i4 t1 i f t3 b m1))
		(define (spare x) (if (memq x '(c)) x (string->symbol (str "z" (symbol->string x)))))
		(theorem F pub lz_write ((Q W I P Y C L H M E0 V0 class) (s v e x k z o y set) (bound c set)) (write-text "s")
			`(ax_mp tru (!! opsUse zs1 (La1i ,V) (mpbid (Lsyl lzWriterSC anr) (La1i (!! lzWriterWrite ,@(map spare write-names)))))))
		))
