# A run of a small program with an object, and a state without a step
(define-library (backend object proof example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas congr-name)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(backend object proof tac)
		(prefix (only (backend object proof stepinv) F) backend/object/proof/stepinv:)
		(prefix (only (backend amd64-bootstrap proof prog) F) backend/amd64-bootstrap/proof/prog:))
	(export F str setp value look op const word64 state after)
	(begin
		(define F (unit "backend/object/proof/example"))
		(import-unit F backend/object/proof/stepinv:F)
		(import-unit F backend/amd64-bootstrap/proof/prog:F)
		(define F (congr-lemmas F '((seq_of 3 #t) (seq_rep 2 #f))))
		(define (wits specs body) (with-names specs body))
		# facts of closed terms
		(define (fact p) `(ax_mp tru ,p))

		(define elC (congr-name 'wcel))

		# Maps: the entry of the last name set, and of another one
		(define (map-in arm)
			(fact
				(wits '((a hA) (v hW))
					(λ (lf eq) `(Lsyl (!! xRelI a v hA hW) ,(ex '(a v) `(iand (iand ,(eq 'a #f) ,(eq 'v #f)) ,(arm lf eq))))))))
		(theorem F obx_here ((G A W class) (hA #"xSet A") (hW #"xSet W")) #"pr A W e. yb_set G A W"
			(named (map-in (λ (lf eq) `(orld (iand ,(eq 'a #f) ,(eq 'v #f)))))))
		(theorem F obx_there ((G A B V W class) (hA #"xSet A") (hW #"xSet W") (ne #"~ A = B") (h #"pr A W e. G"))
			#"pr A W e. yb_set G B V"
			(named (map-in (λ (lf eq) `(orrd (iand (mpbird (noteqd (Lsyl Teqeq1 ,(eq 'a #f))) (La1i ne)) ,(lf '(wcel (pr a v) G) '(La1i h))))))))
		(theorem F obx_setE ((G A B V W class) (hA #"xSet A") (hW #"xSet W"))
			#"pr A W e. yb_set G B V -> A = B /\ W = V \/ ~ A = B /\ pr A W e. G"
			(named
				`(Lsyl
					(!! eex a @ !! eex v @ mpbid
						(oreqd (aneqd (Lsyl Teqeq1 ,(fst 'anl)) (Lsyl Teqeq1 ,(snd 'anl)))
							(aneqd (noteqd (Lsyl Teqeq1 ,(fst 'anl))) (Lsyl ,elC (iand (sylc xPairEq ,(fst 'anl) ,(snd 'anl)) ,same)))) anr)
					(!! xRelE a v hA hW))))
		(theorem F obx_none ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F obx_no ((A class)) #"~ A e. mz" '(mt obx_none (ax_mp tru notnot1)))
		# in a map of 1 name, and of the last name set or another in a larger one
		(theorem F obx_oneE ((A B V W class) (hA #"xSet A") (hW #"xSet W")) #"pr A W e. yb_set mz B V -> A = B /\ W = V"
			'(Lsyl (eori Lid (Lsyl obx_none anr)) (obx_setE hA hW)))
		(theorem F obx_hereE ((G A V W class) (hA #"xSet A") (hW #"xSet W")) #"pr A W e. yb_set G A V -> W = V"
			`(Lsyl (eori anr (sylc absurd anl (La1i mEqId))) (obx_setE hA hW)))
		(theorem F obx_thereE ((G A B V W class) (Q wff) (hA #"xSet A") (hW #"xSet W") (ne #"~ A = B") (h #"pr A W e. G -> Q"))
			#"pr A W e. yb_set G B V -> Q"
			`(Lsyl (eori (sylc absurd (La1i ne) anl) (Lsyl h anr)) (obx_setE hA hW)))

		# Arguments: of a jump with none, and with the name A at position 1
		(define (rel-eq names body)
			(fact `(!! mAbsCond p ,(foldr (λ (x k) `(!! exeqd ,x ,k)) `(aneq2d ,body) names))))
		(define N1 (num 1))
		(theorem F obx_relNone ((bound a b set) (P (wff a b)) (h #"~ P")) #"relationClass a b P = mz"
			(named
				(fact
					`(Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ ibid
						(exp @ Lsyl (!! eex a @ !! eex b @ sylc absurd (La1i h) anr) (Lsyl (bi1i relationBit) anr))
						(exp @ sylc absurd (La1i mNoBits) anr)))))
		(theorem F obx_args0 ((G class)) #"yb_args G mz = mz"
			(named `(!! obx_relNone i v (!! nexi x (mt anl obx_no)))))
		(theorem F obx_types0 () #"yb_types mz = mz"
			(named `(!! obx_relNone i t (!! nexi x obx_no))))
		(theorem F obx_args1 ((G A V class) (bound v set) (hA #"xSet A") (in #"pr A V e. G") (only #"pr A v e. G -> v = V"))
			#"yb_args G (yb_set mz u1 A) = yb_set mz u1 V"
			(named
				(rel-eq '(i v)
					`(ibid
						(exp @ orld @ Lsyl
							(!! eex x @ iand (Lsyl anl @ Lsyl (obx_oneE xSetS xSetS) anl)
								(Lsyl only @ mpbid (Lsyl ,elC (iand (Lsyl xEq1 (Lsyl anr @ Lsyl (obx_oneE xSetS xSetS) anl)) ,same)) anr))
							anr)
						(exp @ Lsyl
							(eori
								(!! xPut x hA @ iand
									(mpbird (Lsyl ,elC (iand (sylc xPairEq (Lsyl anl anl) anr) ,same)) (La1i (obx_here ,N1 hA)))
									(mpbird (Lsyl ,elC (iand (sylc xPairEq anr (Lsyl anr anl)) ,same)) (La1i in)))
								(Lsyl obx_none anr))
							anr)))))
		(theorem F obx_types1 ((T X class) (hT #"xSet T") (hX #"xSet X"))
			#"yb_types (yb_set mz u1 (pr T X)) = yb_set mz u1 T"
			(named
				(rel-eq '(i t)
					`(ibid
						(exp @ orld @ Lsyl
							(!! eex x @ Lsyl (iand anl (Lsyl (xFst xSetS hT) anr)) (obx_oneE xSetS (xSetP xSetS xSetS)))
							anr)
						(exp @ Lsyl
							(eori
								(!! xPut x hX @
									mpbird (Lsyl ,elC (iand (sylc xPairEq (Lsyl anl anl) (sylc xPairEq (Lsyl anr anl) anr)) ,same))
										(La1i (obx_here ,N1 (xSetP hT hX))))
								(Lsyl obx_none anr))
							anr)))))
		(theorem F obx_ok0 ((G class)) #"yb_argsOk G mz"
			(named `(iani (!! ax_gen i @ !! ax_gen x obx_none) (!! ax_gen i @ !! ax_gen x @ !! ax_gen y obx_none))))
		(theorem F obx_ok1 ((G A V class) (hA #"xSet A") (hV #"xSet V") (in #"pr A V e. G")) #"yb_argsOk G (yb_set mz u1 A)"
			(named
				`(iani
					(!! ax_gen i @ !! ax_gen x @ !! xPut v hV @
						mpbird (Lsyl ,elC (iand (sylc xPairEq (Lsyl anr @ Lsyl (obx_oneE xSetS xSetS) anl) anr) ,same)) (La1i in))
					(!! ax_gen i @ !! ax_gen x @ !! ax_gen y @ exp @ mEqTrd (Lsyl anr @ Lsyl (obx_oneE xSetS xSetS) anl)
						(opsSym (Lsyl anr @ Lsyl (obx_oneE xSetS xSetS) anr))))))
		(theorem F obx_enter ((P B S G K class) (ty #"yb_types G = S") (in #"pr B (pr S K) e. P")) #"yo_enters P B G K"
			`(mpbir (,elC (iani (xEq2 (xEq1 ty)) mEqId)) in))
		(theorem F obx_newArgs ((G O class)) #"yo_newArgs G mz O = yb_set mz u1 (pr yo_any (yo_ofObj O))"
			`(ax_mp (iani obx_args0 (iani mEqId mEqId)) ,(congr-name 'yb_set)))

		# The machine reaches the state A with the history H
		(def F local obx_start () class #"yb_set mz mz (yo_object yo_refKind mz mz mz mz)")
		(def F local obx_reach ((P A H class) (dummy s x y n set)) wff
			#"E. s E. x E. y E. n ((s ec. yo_start P /\ (x = pr s mz /\ y = pr A H)) /\ foldVal x (run_step (yo_step P)) n y)")
		(define Z (num 0))
		(define start-set (list 'abp_setSet Z (pS Z (num 7) Z Z Z Z)))
		(theorem F obx_reach0 ((P K class) (hK #"xSet K") (in #"pr mz (pr mz K) e. P"))
			#"obx_reach P (yo_state obx_start mz mz K) mz"
			(let ((S (pS start-set Z Z 'hK)))
				(named
					(fact
						(wits `((s ,S) (x (xSetP ,S ,Z)) (y (xSetP ,S ,Z)) (n emptySet))
							(λ (lf eq)
								(ex '(s x y n)
									`(iand
										(iand
											(Lsyl (bi2i (!! mBeta q @ !! exeqd k @ aneq2d (Lsyl Teqeq1 (bi2i mSetEq))))
												(!! xPut k hK @ iand
													(mpbird (Lsyl ,elC (iand (Lsyl xEq2 (Lsyl xEq2 anr)) ,same)) (La1i in))
													(mEqTrd ,(at 5 1) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))))))
											(iand (mEqTrd ,(at 4 2) (Lsyl xEq1 (opsSym ,(at 4 1)))) ,(at 4 3)))
										(mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) (mEqTrd ,(at 4 3) (opsSym ,(at 4 2))))) (Lsyl foldZero ,(at 4 4)))))))))))
		(theorem F obx_reachS
			((P A H E C D class) (hA #"xSet A") (hH #"xSet H") (hE #"xSet E") (hC #"xSet C") (hD #"xSet D")
				(st #"pr A (pr E C) e. yo_step P") (hi #"E = mz /\ D = H \/ ~ E = mz /\ D = pr E H"))
			#"obx_reach P A H -> obx_reach P C D"
			(named
				`(!! eex s @ !! eex x @ !! eex y @ !! eex n
					,(wits '((z (xSetP hC hD)) (m successorExists))
						(λ (lf eq)
							(let ((start (pth (up 2) 'anl 'anl)) (x-is (pth (up 2) 'anl 'anr 'anl)) (y-is (pth (up 2) 'anl 'anr 'anr)))
								(ex '(s x z m)
									`(iand (iand ,start (iand ,x-is ,(at 2 1)))
										(Lmpd
											(Lsyl (bi2i xEdge)
												(mpbird (Lsyl ,elC (iand (sylc xPairEq ,y-is ,(at 2 1)) ,same))
													(La1i (ax_mp (iani st hi) (xRunI hA hH hE hC hD)))))
											(sylc foldSucc ,(snd (up 2)) ,(at 2 2)))))))))))
		# a silent step, and an equal state
		(theorem F obx_silent
			((P A H C class) (hA #"xSet A") (hH #"xSet H") (hC #"xSet C") (st #"pr A (pr mz C) e. yo_step P"))
			#"obx_reach P A H -> obx_reach P C H"
			`(obx_reachS hA hH ,Z hC hH st (ax_mp (iani mEqId mEqId) orl)))
		(theorem F obx_reachC ((P A C H class) (e #"A = C")) #"obx_reach P A H -> obx_reach P C H"
			(named `(!! eximi s @ !! eximi x @ !! eximi y @ !! eximi n @
				iand (iand (Lsyl anl anl) (iand (Lsyl anl @ Lsyl anr anl) (mEqTrd (Lsyl anr @ Lsyl anr anl) (La1i (xEq1 e))))) anr)))
		# A run that has ended after the event E
		(theorem F obx_ends ((P E class) (h set)) #"h = pr E mz /\ obx_reach P mz (pr E mz) -> h ec. yo_traces P"
			(named
				`(imp @ Lcom12 @ !! eex s @ !! eex x @ !! eex y @ !! eex n @ exp @ Lsyl (bi2i (!! xTracesAt s t x y n))
					,(let ((q (λ steps (apply pth (append '(Lid anl anl anl) steps)))))
						(ex '(s)
							`(!! xPut t ,Z
								,(ex '(x y n)
									`(iand (iand ,(q 'anl) (iand ,(q 'anr 'anl)
											(mEqTrd ,(q 'anr 'anr) (sylc xPairEq (opsSym anr) (opsSym (Lsyl anr anl))))))
										(Lsyl anr (Lsyl anl anl))))))))))

		# The octets of the object, new and after the write of 42
		(define (nat n) (bkM-nat n))
		(theorem F obx_setC ((A B class) (e #"A = B") (h #"xSet B")) #"xSet A"
			(named '(ax_mp h (!! eximi a (mEqTrd Lid (opsSym (La1i e)))))))
		(theorem F obx_repSeq ((X N V class) (bound x set) (hX #"xSet X") (hN #"pNat N") (h #"x = X -> x ec. V"))
			#"seq_of (seq_rep X N) N V"
			(fact
				`(!! opsUse x (La1i hX) @
					mpbid (Lsyl ,(congr-name 'seq_of) (iand (Lsyl ,(congr-name 'seq_rep) (iand anr ,same)) (iand ,same ,same)))
					(Lmpd (Lsyl h anr) (La1i (ax_mp hN seq_repSeq))))))
		(theorem F obx_repSet ((X N class) (hX #"xSet X") (hN #"pNat N")) #"xSet (seq_rep X N)"
			(named '(ax_mp (!! obx_repSeq x hX hN (La1i seq_univAt)) (!! seq_materialize a))))
		(theorem F obx_bits ((X class)) #"x_word X -> yb_bits u40 X"
			`(mpbid (Lsyl xBits (iand (La1i ,(bkM-mul 8 8)) ,same)) abp_wordBits))
		(define (word n) `(iani ,(nat n) ,(bkM-lt n (expt 2 64))))
		(define s42 "(Tb0 (Tb1 (Tb0 (Tb1 u2))))")
		(def F local obx_oct () class (string-append "seq_write (seq_rep mz u8) mz (mem_raw_le u8 " s42 ") u8"))
		(theorem F obx_mapped () #"mem_raw_size u8 /\ mem_raw_writable (seq_rep mz u8) mz u8"
			(named
				`(iani (ax_mp mEqId orr)
					(mpbir seq_bytes
						(ax_mp (ax_mp ,(bkM-add 0 8) orl)
							(ax_mp ,(nat 8) (ax_mp ,(nat 0)
								(ax_mp
									(!! obx_repSeq x ,Z ,(nat 8)
										(Lsyl (bi2i seq_octetsAt)
											(iand (Lsyl powFin (mpbird bNatCong (La1i ,(nat 0)))) (mpbird word_ltCongL (La1i ,(bkM-lt 0 256))))))
									seq_sliceSeq))))))))
		(theorem F obx_stored () (string-append "mem_raw_storeRel (seq_rep mz u8) mz u8 " s42 " obx_oct")
			`(iani obx_mapped (iani (ax_mp ,(word 42) abp_wordBits) mEqId)))
		(theorem F obx_octSet () #"xSet obx_oct"
			(named
				`(ax_mp (ax_mp (iani obx_mapped (ax_mp ,(word 42) abp_wordBits)) (ax_mp ,(nat 0) (!! abp_storeSet a (obx_repSet ,Z ,(nat 8)))))
					(!! eximi a (Lsyl anr anr)))))

		# Terms: a number, a name or (NAME . TERMS). Their text, and a proof that one is a set
		(define (numeral n)
			(cond ((= n 0) "mz") ((= n 1) "u1") ((= n 64) "u40") ((= n 8) "u8") ((= n 4) "u4") ((= n 2) "u2")
				(else (string-append "(" (if (= (modulo n 2) 0) "Tb0 " "Tb1 ") (numeral (quotient n 2)) ")"))))
		(define (str t)
			(cond ((number? t) (numeral t)) ((symbol? t) (symbol->string t))
				(else
					(string-append "(" (symbol->string (car t)) (foldr (λ (a s) (string-append " " (str a) s)) ")" (cdr t))))))
		(define (operator t)
			(case t ((yo_toAny) '(10 0)) ((yo_eq) '(10 3)) ((yb_branch) '(7)) ((yo_cast) '(10 1)) ((yo_readSlot) '(10 6)) ((yo_writeSlot) '(10 7)) ((yo_readOctets) '(10 8))
				((yo_writeOctets) '(10 9)) ((yb_const) '(0 0)) ((yb_addr) '(0 1)) ((yb_let) '(5)) ((yb_do) '(6)) ((yb_jumpInd) '(9))
				((linux_amd64_exit) '(4 3)) ((yb_bv) '(0)) ((yb_code) '(1)) ((yo_ofCode) '(0)) ((yo_ofObj) '(1)) (else '())))
		(define (setp t)
			(cond
				((number? t) (num t))
				((eq? t 'yo_any) (pS (num 2) Z))
				((eq? t 'yo_refEmpty) (pS (num 11) Z))
				((eq? t 'yo_refKind) (num 7))
				((eq? t 'obx_start) start-set)
				((eq? t 'obx_oct) 'obx_octSet)
				((eq? t 'obx_any1) (setp '(yb_set 0 1 yo_any)))
				((symbol? t) 'xSetS)
				(else
					(case (car t)
						((yb_set) (list 'abp_setSet (setp (cadr t)) (list 'xSetP (setp (caddr t)) (setp (cadddr t)))))
						((seq_rep) (list 'obx_repSet (setp (cadr t)) (nat (caddr t))))
						((pMul) `(xSetN (ax_mp ,(nat (caddr t)) (ax_mp ,(nat (cadr t)) pMulNat))))
						((yo_new)
							(lets ((s (map setp (cdr t))) (at (λ (i) (list-ref s i))))
								(pS (num 12) (at 0) (at 1) (list 'xSetP (at 2) (at 3)) (at 4) (at 5))))
						(else (apply pS (append (map num (operator (car t))) (map setp (cdr t)))))))))
		# In a chain of `yb_set`: the value at A, that it is there and that there is no other
		(define (value g a) (if (= (caddr g) a) (cadddr g) (value (cadr g) a)))
		(define (look g a)
			(let ((v (setp (value g a))))
				(let loop ((g g))
					(if (= (caddr g) a) (list 'obx_here (num a) v)
						(list 'obx_there (num a) v (ne a (caddr g)) (loop (cadr g)))))))
		(define (only g a)
			(if (= (caddr g) a) (list 'obx_hereE (num a) 'xSetS)
				(list 'obx_thereE (num a) 'xSetS (ne a (caddr g)) (only (cadr g) a))))

		# The program
		(define word8 '(yb_bv (pMul 8 8)))
		(define b3 '(yb_let 2 (yb_const 64 0) (yb_let 3 (yo_readOctets 8 1 2) (linux_amd64_exit 3))))
		(define b1
			'(yb_let 2 (yb_addr 3) (yb_let 3 (yo_toAny 2) (yb_let 4 (yb_const 64 0) (yb_do (yo_writeSlot 1 4 3) (yb_let 5 (yb_const 64 42)
				(yb_do (yo_writeOctets 8 1 4 5) (yb_let 6 (yo_readSlot 1 4) (yb_let 7 (yo_cast obx_any1 6) (yb_jumpInd 7 (yb_set 0 1 1)))))))))))
		(define b2 '(yb_let 1 (yb_const 64 2) (linux_amd64_exit 1)))
		(define b0 '(yb_let 1 (yb_const 64 1) (yb_let 2 (yb_const 64 8) (yo_new 1 2 1 0 2 0))))
		(define prog `(yb_set (yb_set (yb_set (yb_set 0 3 (pr obx_any1 ,b3)) 2 (pr 0 ,b2)) 1 (pr obx_any1 ,b1)) 0 (pr 0 ,b0)))
		(def F obx_any1 () class #"yb_set mz u1 yo_any")
		(def F obx_b0 () class (str b0))
		(def F obx_b1 () class (str b1))
		(def F obx_b2 () class (str b2))
		(def F obx_b3 () class (str b3))
		(def F obx_prog () class
			#"yb_set (yb_set (yb_set (yb_set mz (Tb1 u1) (pr obx_any1 obx_b3)) u2 (pr mz obx_b2)) u1 (pr obx_any1 obx_b1)) mz (pr mz obx_b0)")
		(theorem F obx_p0 () (string-append "pr mz (pr mz " (str b0) ") e. obx_prog") (look prog 0))
		(theorem F obx_p1 () (string-append "pr u1 (pr obx_any1 " (str b1) ") e. obx_prog") (look prog 1))
		(theorem F obx_p2 () (string-append "pr u2 (pr mz " (str b2) ") e. obx_prog") (look prog 2))
		(theorem F obx_p3 () (string-append "pr (Tb1 u1) (pr obx_any1 " (str b3) ") e. obx_prog") (look prog 3))

		# The states of its run
		(define (state h g k) (list 'yo_state h 0 g k))
		(define (reach s h) (string-append "obx_reach obx_prog " (str s) " " h))
		(define (silent s s2) (string-append (reach s "mz") " -> " (reach s2 "mz")))
		(define (silent-by s s2 p) (list 'obx_silent (setp s) Z (setp s2) p))
		# the state after the let or `do` that S begins with, of value V and with the store H2, and the step to it by P for its op
		(define (after s v h2)
			(let ((g (cadddr s)) (k (list-ref s 4)))
				(if (eq? (car k) 'yb_let) (state h2 (list 'yb_set g (cadr k) v) (cadddr k)) (state h2 g (caddr k)))))
		(define (by-op s v h2 p)
			(lets ((h (setp (cadr s))) (g (setp (cadddr s))) (k (list-ref s 4)))
				(silent-by s (after s v h2)
					(if (eq? (car k) 'yb_let)
						`(ax_mp (iani ,p (xPairNe ,(setp (cadr v))))
							(obp_let ,(setp (caddr k)) ,h ,Z ,g ,(setp v) ,(setp h2) ,Z ,Z ,(setp (cadr k)) ,(setp (cadddr k))))
						`(ax_mp ,p (obp_do ,(setp (cadr k)) ,h ,Z ,g ,(setp h2) ,Z ,Z ,(setp (caddr k))))))))
		(define (const n) `(ax_mp (ax_mp ,(word n) obx_bits) (obp_opConst ,(num 64) ,(num n))))
		(define (word64 n) `(pr (yb_bv 64) ,n))

		(define s0 (state 'obx_start 0 b0))
		(define s1 (after s0 (word64 1) 'obx_start))
		(define s2 (after s1 (word64 8) 'obx_start))
		(theorem F obx_s0 () (reach s0 "mz") `(obx_reach0 ,(setp b0) obx_p0))
		(theorem F obx_s1 () (silent s0 s1) (by-op s0 (word64 1) 'obx_start (const 1)))
		(theorem F obx_s2 () (silent s1 s2) (by-op s1 (word64 8) 'obx_start (const 8)))

		# The object 1 with the slots and octets, and the block that it goes to
		(define (object slots octets) `(yb_set obx_start 1 (yo_object yo_refKind 1 8 ,slots ,octets)))
		(define slots0 '(seq_rep (yo_ofObj 0) 1))
		(define octets0 '(seq_rep 0 8))
		(define env '(yb_set 0 1 (pr yo_any (yo_ofObj 1))))
		(define h0 (object slots0 octets0))
		(define s3 (state h0 env b1))
		(define type1 `(obx_types1 ,(setp 'yo_any) ,(pS N1 'xSetS)))
		(theorem F obx_makes () (string-append "yo_makes obx_start u1 u8 u1 " (str h0))
			(named
				`(ax_mp
					(iani (mt anl ,(ne 1 0))
						(iani (iani ,(nat 1) (!! nexi e (mt (obx_oneE ,N1 xSetS) (mt anl ,(ne 1 0))))) mEqId))
					orr)))
		(theorem F obx_s3 () (silent s2 s3)
			(lets ((g (cadddr s2)) (o1 (pS N1 N1))
					(to `(obx_setC obx_newArgs ,(setp env)))
					(ty (λ (o) `(Teqtr (ax_mp obx_newArgs congr_yb_types) (obx_types1 ,(setp 'yo_any) (xSetP ,N1 ,o))))))
				(named
					`(Lsyl (obx_reachC (ax_mp (iani mEqId (iani mEqId (iani obx_newArgs mEqId))) congr_yo_state))
						(obx_silent ,(setp s2) ,Z (xSetP ,(setp h0) (xSetP ,Z (xSetP ,to ,(setp b1))))
							(ax_mp
								(iani
									(iani (iani ,(look g 1) ,(look g 2))
										(iani (iani (iani obx_ok0 (!! nexi o obx_no)) (obx_enter ,(ty Z) obx_p1))
											(iani obx_ok0 (obx_enter (Teqtr (ax_mp obx_args0 congr_yb_types) obx_types0) obx_p2))))
									obx_makes)
								(!! obp_new o ,start-set ,Z ,(setp g) ,N1 ,(num 2) ,N1 ,Z ,(num 2) ,Z ,N1 ,(num 8) ,(setp b1) ,(setp b2) ,N1
									,(setp h0) ,to)))))))

		# Block 1
		(theorem F obx_wide ((G A X class)) #"yb_at G A (yb_bv u40) X <-> yb_at G A (yb_bv (pMul u8 u8)) X"
			`(ax_mp (iani (xEq2 (xEq1 (xEq2 (Teqcom ,(bkM-mul 8 8))))) mEqId) ,elC))
		(define code3 '(pr (yb_code obx_any1) 3))
		(define slot '(yo_ofCode obx_any1 3))
		# an op by its theorem F, sets by TS and what it asks for
		(define (op f ts . ps) `(ax_mp ,(let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (list 'iani (car ps) (loop (cdr ps))))) (,f ,@(map setp ts))))
		(define s4 (after s3 code3 h0))
		(theorem F obx_s4 () (silent s3 s4) (by-op s3 code3 h0 (op 'obp_opAddr (list 3 'obx_any1 b3) 'obx_p3)))
		(define any3 (list 'pr 'yo_any slot))
		(define s5 (after s4 any3 h0))
		(define env-of cadddr)
		(theorem F obx_s5 () (silent s4 s5) (by-op s4 any3 h0 (op 'obp_opOfCode '(2 obx_any1 3) (look (env-of s4) 2))))
		(define s6 (after s5 (word64 0) h0))
		(theorem F obx_s6 () (silent s5 s6) (by-op s5 (word64 0) h0 (const 0)))
		(define slots1 (list 'yb_set slots0 0 slot))
		(define h1 `(yb_set ,h0 1 (yo_object yo_refKind 1 8 ,slots1 ,octets0)))
		(define s7 (after s6 0 h1))
		# the object, name 1, in the state S
		(define (at-object s) `(iani ,(look (env-of s) 1) ,(look (cadr s) 1)))
		(define lt01 (bkM-lt 0 1))
		(theorem F obx_s7 () (silent s6 s7)
			(by-op s6 0 h1
				(op 'obp_opWriteSlot (list 1 1 1 8 slots0 octets0 4 0 3 slot) (at-object s6) (look (env-of s6) 4) lt01 (look (env-of s6) 3))))
		(define s8 (after s7 (word64 42) h1))
		(theorem F obx_s8 () (silent s7 s8) (by-op s7 (word64 42) h1 (const 42)))
		(define h2 `(yb_set ,h1 1 (yo_object yo_refKind 1 8 ,slots1 obx_oct)))
		(define s9 (after s8 0 h2))
		(theorem F obx_s9 () (silent s8 s9)
			(by-op s8 0 h2
				(op 'obp_opWriteOctets (list 1 1 1 8 slots1 octets0 4 0 8 5 42 'obx_oct) (at-object s8) (look (env-of s8) 4)
					`(mpbi obx_wide ,(look (env-of s8) 5)) 'obx_stored)))
		(define s10 (after s9 any3 h2))
		(theorem F obx_s10 () (silent s9 s10)
			(by-op s9 any3 h2
				(op 'obp_opReadSlot (list 1 1 1 8 slots1 'obx_oct 4 0 slot) (at-object s9) (look (env-of s9) 4) lt01 (look slots1 0))))
		(define s11 (after s10 code3 h2))
		(theorem F obx_s11 () (silent s10 s11) (by-op s10 code3 h2 (op 'obp_opCast '(6 obx_any1 3) (look (env-of s10) 6))))
		(define s12 (state h2 env b3))
		(theorem F obx_s12 () (silent s11 s12)
			(lets ((g (env-of s11)) (args `(!! obx_args1 v ,N1 ,(look g 1) ,(only g 1)))
					(ty `(Teqtr (ax_mp ,args congr_yb_types) (obx_types1 ,(setp 'yo_any) ,(pS N1 N1))))
					(set `(obx_setC ,args ,(setp env))))
				(named
					`(Lsyl (obx_reachC (ax_mp (iani mEqId (iani mEqId (iani ,args mEqId))) congr_yo_state))
						(obx_silent ,(setp s11) ,Z (xSetP ,(setp h2) (xSetP ,Z (xSetP ,set ,(setp b3))))
							(ax_mp
								(iani (obx_ok1 ,N1 ,(setp '(pr yo_any (yo_ofObj 1))) ,(look g 1))
									(iani
										(mpbir (ax_mp (iani (xEq2 (xEq1 (xEq2 ,ty))) mEqId) ,elC) ,(look g 7))
										(obx_enter ,ty obx_p3)))
								(obp_jumpInd ,(setp h2) ,Z ,(setp g) ,(num 7) ,(num 3) ,(setp '(yb_set 0 1 1)) ,(setp b3) ,set)))))))

		# Block 3, and the whole run
		(define s13 (after s12 (word64 0) h2))
		(theorem F obx_s13 () (silent s12 s13) (by-op s12 (word64 0) h2 (const 0)))
		(define read `(pr ,word8 42))
		(define s14 (after s13 read h2))
		(theorem F obx_s14 () (silent s13 s14)
			(by-op s13 read h2
				(op 'obp_opReadOctets (list 1 1 1 8 slots1 'obx_oct 2 0 8 42) (at-object s13) (look (env-of s13) 2)
					`(ax_mp obx_stored (ax_mp ,(nat 0) mem_raw_storeLoad)))))
		(define ES (pS (num 60) (num 42)))
		(theorem F obx_s15 () (string-append (reach s14 "mz") " -> obx_reach obx_prog mz (pr (linux_amd64_exitEvent " s42 ") mz)")
			`(obx_reachS ,(setp s14) ,Z ,ES ,Z (xSetP ,ES ,Z)
				(ax_mp (mpbir obx_wide ,(look (env-of s14) 3))
					(obp_exit ,(setp h2) ,Z ,(setp (env-of s14)) ,(num 3) ,(num 42)))
				(ax_mp (iani (xPairNe ,(num 60)) mEqId) orr)))
		(theorem F pub obx_exits ((h set))
			(string-append "h = pr (linux_amd64_exitEvent " s42 ") mz -> h ec. yo_traces obx_prog")
			`(Lsyl obx_ends (iand Lid (La1i
				,(fold (λ (p s) (list 'ax_mp p s)) 'obx_s0
					'(obx_s1 obx_s2 obx_s3 obx_s4 obx_s5 obx_s6 obx_s7 obx_s8 obx_s9 obx_s10 obx_s11 obx_s12 obx_s13 obx_s14 obx_s15))))))

		# A read of the slot 0 of `mz`: its object is that of the start, which has no slots
		(define g-bad `(yb_set (yb_set 0 1 (pr yo_any (yo_ofObj 0))) 2 ,(word64 0)))
		(define s-bad (state '(yb_set 0 0 (yo_object yo_refKind 0 0 0 0)) g-bad '(yb_let 3 (yo_readSlot 1 2) j)))
		(define (inj a b c d e) (list 'xInjD a b c d e))
		(define (vars n) (apply pS (map (λ (_) 'xSetS) (iota 0 1 n))))
		(define (zeros n) (apply pS (map (λ (_) Z) (iota 0 1 n))))
		(theorem F obx_badOp ((P V2 H2 M2 E class) (Q wff) (h m g a i set) (bound o k r b s d p x set))
			(string-append "(h = obx_start /\\ (g = " (str g-bad) " /\\ (a = u1 /\\ i = u2))) /\\ yo_op P (yo_readSlot a i) h m g V2 H2 M2 E -> Q")
			(lets ((h-is '(Lsyl anl (Lsyl anl anl))) (g-is '(Lsyl anl (Lsyl anr (Lsyl anl anl))))
					(a-is '(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anl))))) (i-is '(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anl)))))
					# the value of the name N, which is NM in the state, of the set WS, by P
					(at (λ (n nm ws p)
						`(Lsyl ,(let loop ((g g-bad))
								(if (= (caddr g) n) (list 'obx_hereE (num n) ws) (list 'obx_thereE (num n) ws (ne n (caddr g)) (loop (cadr g)))))
							(mpbid (Lsyl ,elC (iand (sylc xPairEq ,nm ,same) ,g-is)) ,p))))
					(any (setp 'yo_any)) (bv (pS Z (num 64)))
					(o-obj (pS N1 'xSetS))
					(objects `(mpbid (Lsyl ,elC (iand ,same ,h-is)) ,(pth 'anr 'anl 'anr)))
					(r-is (fst (inj 'xSetS (vars 3) Z (zeros 3)
						(snd (inj 'xSetS (vars 4) (num 7) (zeros 4) (snd `(Lsyl (obx_oneE xSetS ,(vars 5)) ,objects)))))))
					(p-is (snd (inj bv 'xSetS bv Z (at 2 i-is (pS bv 'xSetS) (pth 'anr 'anr 'anl))))))
				(named
					`(Lmpd (Lsyl anl (Lsyl obp_opReadSlotE anr)) (Lcom12
						,(foldr (λ (x k) `(!! eex ,x ,k))
							`(Lcom12 (exp
								(sylc absurd (La1i (ordIrrefl ,(nat 0)))
									(mpbid (Lsyl word_ltCongL ,p-is) (mpbid (Lsyl ordLtCongR ,r-is) ,(pth 'anr 'anr 'anr 'anl 'anl))))))
							'(o k r b s d p x)))))))
		(theorem F pub obx_stuck ((P class) (j s set)) (string-append "s = " (str s-bad) " -> run_ub (yo_step P) s")
			(named
				`(iand (mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i (xPairNe ,start-set)))
					(Lsyl (bi1i alnex) @ !! iald t @ mtd (La1i (! obx_no mz)) @ exp
						,(wits `((h ,start-set) (m ,Z) (g ,(setp g-bad)) (x ,(num 3)) (a ,N1) (i ,(num 2)) (f (xSetP ,(num 10) (xSetP ,(num 6) (xSetP ,N1 ,(num 2)))))
								(k (xSetP ,(num 5) (xSetP ,(num 3) (xSetP (xSetP ,(num 10) (xSetP ,(num 6) (xSetP ,N1 ,(num 2)))) xSetS)))))
							(λ (lf eq)
								`(Lmpd
									(sylc obp_letE ,(eq 'k '(yb_let x f j))
										(mpbid (Lsyl ,elC (iand (Lsyl xEq1 (mEqTrd (Lsyl anl ,(up 8)) ,(eq #f '(yo_state h m g k)))) ,same))
											(Lsyl anr ,(up 8))))
									(Lcom12 @ !! eex v @ !! eex n @ !! eex i2 @ !! eex e @ Lcom12 @ exp @ Lsyl (!! obx_badOp o k r b c d p y)
										(iand (Lsyl (iand ,(at 8 1) (iand ,(at 8 3) (iand ,(at 8 5) ,(at 8 6)))) anl)
											(mpbid
												(Lsyl congr_yo_op (iand ,same (iand (mEqTrd (Lsyl ,(at 8 7) anl) (Lsyl ,(eq #f '(yo_readSlot a i)) anl))
													(iand ,same (iand ,same (iand ,same (iand ,same (iand ,same (iand ,same ,same))))))))) anrl))))))))))
		))
