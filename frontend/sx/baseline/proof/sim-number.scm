# A number: the source makes its value bit by bit from the highest, the compiler gives its word to block 21
(define-library (frontend sx baseline proof sim-number)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx source tac) ialds)
		(only (frontend sx text rules) intro)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof placed) power-ty power-is)
		(only (frontend sx baseline proof queue-calls) calls)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts)
		(only (frontend sx baseline proof queue-run) exists)
		(only (frontend sx baseline proof sim-rel) closed spec val-set)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-go-pats) down)
		(only (frontend sx baseline proof sim-end-rows) end)
		(frontend sx baseline proof tac)
		(prefix (only (backend amd64-bootstrap proof sx lits) mul) lit-)
		(prefix (only (frontend sx baseline proof number) F) frontend/sx/baseline/proof/number:)
		(prefix (only (frontend sx baseline proof sim-rules) F) frontend/sx/baseline/proof/sim-rules:)
		(prefix (only (frontend sx baseline proof sim-end-rows) F) frontend/sx/baseline/proof/sim-end-rows:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-number"))
		(import-unit F frontend/sx/baseline/proof/number:F)
		(import-unit F frontend/sx/baseline/proof/sim-rules:F)
		(import-unit F frontend/sx/baseline/proof/sim-end-rows:F)
		(define V 'xSetS)
		(define any `(La1i ,V))
		(define (head-is p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		# Q from 2 heads of 1 term
		(define (clash s t p q) `(sylc absurd (La1i ,(sx-sym-ne s t)) ,(tr2 p q)))

		# -- `sk_number` by the heads of its argument

		(define (set x) (list 'ws_isSet x))
		(define (head x s) (list 'wceq (list 'sx_head x) (list s)))
		(define (no-head x s) (list 'wn (head x s)))
		(define (value name vars e . more)
			(list name (append vars '(R)) (append (list (list 'sx_sized e)) (map set vars) (list (set 'R)) more) (list 'sk_number e 'R)))
		(define (of-con name . more) (apply value (append (list name '(T B) '(sx_eCon T B)) more)))
		(define t1 '(sx_arg1 T))
		(define t2 '(sx_arg1 (sx_arg1 T)))
		(define rest '(sx_arg2 B))
		(generate F (λ (env mutation)
			(calls env '()
				(list
					(value 'sksNumNil '() '(sx_eNil)) (value 'sksNumVar '(X) '(sx_eVar X)) (value 'sksNumLet '(X A B) '(sx_eLet X A B))
					(value 'sksNumCall '(X A) '(sx_eCall X A)) (value 'sksNumMatch '(X A B) '(sx_eMatch X A B)) (value 'sksNumArg '(A B) '(sx_eArg A B))
					(of-con 'sksNumEnd (head 'T 'sym_Z) (head 'B 'sym_eNil))
					(of-con 'sksNumEndNo (head 'T 'sym_Z) (no-head 'B 'sym_eNil))
					(of-con 'sksNumOdd (head 'T 'sym_B1) (head t1 'sym_Z) (head 'B 'sym_eArg) (head rest 'sym_eNil))
					(of-con 'sksNumOddT (head 'T 'sym_B1) (no-head t1 'sym_Z))
					(of-con 'sksNumOddB (head 'T 'sym_B1) (head t1 'sym_Z) (no-head 'B 'sym_eArg))
					(of-con 'sksNumOddC (head 'T 'sym_B1) (head t1 'sym_Z) (head 'B 'sym_eArg) (no-head rest 'sym_eNil))
					(of-con 'sksNumEven (head 'T 'sym_B0) (head t1 'sym_B1) (head t2 'sym_Z) (head 'B 'sym_eArg) (head rest 'sym_eNil))
					(of-con 'sksNumEvenT (head 'T 'sym_B0) (no-head t1 'sym_B1))
					(of-con 'sksNumEvenU (head 'T 'sym_B0) (head t1 'sym_B1) (no-head t2 'sym_Z))
					(of-con 'sksNumEvenB (head 'T 'sym_B0) (head t1 'sym_B1) (head t2 'sym_Z) (no-head 'B 'sym_eArg))
					(of-con 'sksNumEvenC (head 'T 'sym_B0) (head t1 'sym_B1) (head t2 'sym_Z) (head 'B 'sym_eArg) (no-head rest 'sym_eNil))
					(of-con 'sksNumNo (no-head 'T 'sym_Z) (no-head 'T 'sym_B1) (no-head 'T 'sym_B0))))))

		(define F (congr-lemmas F '((sxm_con 2 #f) (sxm_arg 2 #f))))

		# -- The terms that have those heads

		(theorem F sksZeroIs ((X class)) #"sx_isNat X /\ sx_head X = sym_Z -> X = sx_Z"
			`(Lmpd (Lsyl sx_isNatInv anl) (eord (eord (exp anr) (exp ,(clash 'B0 'Z '(Lsyl anl anr) '(Lsyl anr anl)))) (exp ,(clash 'B1 'Z '(Lsyl anl anr) '(Lsyl anr anl))))))
		(define (even x) (string-append "(sx_head " x " = sym_B0 -> " x " = sx_B0 (sx_arg1 " x "))"))
		(theorem F sksEvenC ((X Y class)) (string-append "X = Y -> (" (even "X") " <-> " (even "Y") ")") (proof (by congr)))
		(theorem F sksEvenIs ((X class)) (string-append "sx_isNat X -> " (even "X"))
			(let ((in (λ (set p) `(sylc (!! sx_abI q v sksEvenC) (La1i ,set) (La1i ,p)))) (other (λ (s) (clash 'B0 s 'Lid '(La1i sx_headNode)))))
				`(Lsyl (!! sx_abE q v sksEvenC) (!! sx_isNatInd x (ax_mp tru ,(in 'sx_Z_set (other 'Z)))
					(exp (exp ,(in '(ax_mp xSetS sx_B0_set) '(La1i (ax_mp (ax_mp sx_arg1Node Teqcom) sx_B0_eq)))))
					(exp ,(in '(ax_mp xSetS sx_B1_set) (other 'B1)))))))
		(theorem F sksTwoIs ((X class)) #"sx_isNat X /\ (sx_head X = sym_B0 /\ (sx_head (sx_arg1 X) = sym_B1 /\ sx_head (sx_arg1 (sx_arg1 X)) = sym_Z)) -> X = sx_B0 (sx_B1 sx_Z)"
			`(Lmpd (Lsyl sx_isNatInv anl) (eord (eord
				(exp ,(clash 'B0 'Z (pth 'anl 'anr 'anl) (head-is 'anr)))
				(exp (mEqTrd (Lmpd ,(pth 'anl 'anr 'anl) (Lsyl sksEvenIs (Lsyl anl anl))) (Lsyl sx_B0_eq (Lsyl skqOne (iand ,(pth 'anr 'anr 'anl) ,(pth 'anl 'anr 'anr)))))))
				(exp ,(clash 'B0 'B1 (pth 'anl 'anr 'anl) '(Lsyl anl anr))))))
		(theorem F sksNilIs ((X class)) #"sx_isSExp X /\ sx_head X = sym_eNil -> X = sx_eNil"
			(let ((other (λ (names kind) (list names (clash 'eNil kind '(Lsyl anr anl) (head-is '(Lsyl anr anr)))))))
				(open '(Lsyl (!! sksSExp a b c m1 m2 m3) anl) (list '() 'anr)
					(other '(a) 'eVar) (other '(a b c) 'eLet) (other '(a b) 'eCon) (other '(a b) 'eCall) (other '(a b c) 'eMatch) (other '(a b) 'eArg))))
		(theorem F sksArgParts ((X A L class)) #"X = sx_eArg A L -> sx_arg1 X = A /\ sx_arg2 X = L"
			'(iand (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq Lid)) (La1i sx_arg1Node)) (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq Lid))) (La1i sx_arg2Node))))
		(define one-arg "(sx_head X = sym_eArg /\\ sx_head (sx_arg2 X) = sym_eNil)")
		(theorem F sksOneArg ((X class)) (string-append "sx_isSExp X /\\ " one-arg " -> srd_exp X = sxm_arg (srd_exp (sx_arg1 X)) sxm_nil")
			(let ((other (λ (names kind) (list names (clash 'eArg kind (pth 'anl 'anr 'anl) (head-is (if (null? names) 'anr '(Lsyl anr anr))))))))
				(open '(Lsyl (!! sksSExp a b c m1 m2 m3) anl)
					(other '() 'eNil) (other '(a) 'eVar) (other '(a b c) 'eLet) (other '(a b) 'eCon) (other '(a b) 'eCall) (other '(a b c) 'eMatch)
					(list '(a b) (note '(Lsyl sksArgParts (Lsyl anr anr)) (note `(Lsyl sksNilIs (iand ,(down (pth 'anr 'anl 'anr) 1) ,(tr2 '(Lsyl sx_headEq (Lsyl anr anr)) (down (pth 'anl 'anr 'anr) 1))))
						`(mEqTrd (Lsyl congr_srd_exp ,(down '(Lsyl anr anr) 2)) (mEqTrd (sylc srd_expArg ,(down (pth 'anr 'anl 'anl) 2) ,(down (pth 'anr 'anl 'anr) 2))
							(Lsyl congr_sxm_arg (iand (opsSym (Lsyl congr_srd_exp (Lsyl anl (Lsyl anr anl)))) (mEqTrd (Lsyl congr_srd_exp anr) (La1i srd_expNil))))))))))))

		# -- The source evaluates the expression E to the value X

		(define (runs x q g c) (string-append "(sksTo P " q " (sxm_ev (srd_exp E) " g " " c ") -> sksTo P " q " (sxm_rt " x " " c "))"))
		(def F local sksRuns ((P E X class) (dummy q g c set)) wff (string-append "A. q A. g A. c " (runs "X" "q" "g" "c")))
		(theorem F sksRunsC ((P E X F Y class)) "E = F /\\ X = Y -> (sksRuns P E X <-> sksRuns P F Y)" (proof (by congr)))
		(theorem F sksRunsAtC ((P E X Q G C R H D class)) (string-append "(Q = R /\\ G = H) /\\ C = D -> (" (runs "X" "Q" "G" "C") " <-> " (runs "X" "R" "H" "D") ")") (proof (by congr)))
		(theorem F sksRunsE ((P E X Q G C class) (bound q2 g2 c2 set) (hq #"xSet Q") (hg #"xSet G") (hc #"xSet C")) (string-append "sksRuns P E X -> " (runs "X" "Q" "G" "C"))
			(spec '(q2 g2 c2) 'sksRunsAtC '((La1i hq) (La1i hg) (La1i hc)) 'Lid))
		(theorem F sksRunsI ((P E X class) (bound q g c set)) (string-append "A. q A. g A. c " (runs "X" "q" "g" "c") " -> sksRuns P E X") 'Lid)
		(define nil-set (pS (num 5) (num 0)))
		# a run from the state with the expression that IS says
		(define (from is) `(mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl (Lsyl congr_sxm_ev (iand ,is (iand ,refl ,refl)))))) anr))
		(theorem F sksRunsZ ((P E class)) #"srd_exp E = sxm_con mz sxm_nil -> sksRuns P E sxm_Z"
			`(Lsyl (!! sksRunsI q g c) ,(ialds '(q g c) `(exp
				(Lsyl (sksRtCon ,(num 0) ,V ,(num 0)) (Lsyl (sksEvNil ,V (xSetP ,(pS (num 1) (num 0)) ,V)) (Lsyl (sksEvCon ,V ,V ,(num 0) ,nil-set) ,(from 'anl))))))))
		(theorem F sksRunsBit ((P E A N class) (x set) (hn #"xSet N"))
			#"srd_exp E = sxm_con N (sxm_arg (srd_exp A) sxm_nil) /\ sksRuns P A x -> sksRuns P E (pr N (pr x mz))"
			(let* ((k `(xSetP ,(pS (num 1) 'hn) ,V)) (k-arg (pS (num 4) nil-set V)))
				`(Lsyl (!! sksRunsI q g c) ,(ialds '(q g c) `(exp
					(Lsyl (sksRtCon (xSetP ,V ,(num 0)) ,V hn) (Lsyl (sksRtRest ,(num 0) ,k ,V) (Lsyl (sksEvNil ,V (xSetP ,(pS (num 5) V) ,k)) (Lsyl (sksRtArg ,V ,k ,nil-set ,V)
						(Lmpd (Lsyl (sksEvArg ,V ,k srd_expSet ,nil-set) (Lsyl (sksEvCon ,V ,V hn ,(pS (num 6) 'srd_expSet nil-set)) ,(from '(Lsyl anl anl))))
							(Lsyl (!! sksRunsE q2 g2 c2 ,V ,V (xSetP ,k-arg ,k)) (Lsyl anr anl))))))))))))

		# -- The bits of X after the number R give the number S

		(define (nums r s x v) (string-append "(skd_num " v " (natv " r ") " x " -> skd_num " v " (natv " s ") sxm_Z)"))
		(def F local sksNums ((R S X class) (dummy v set)) wff (string-append "A. v " (nums "R" "S" "X" "v")))
		(theorem F sksNumsC ((R S X Y class)) "X = Y -> (sksNums R S X <-> sksNums R S Y)" (proof (by congr)))
		(theorem F sksNumsI ((R S X class) (bound v set)) (string-append "A. v " (nums "R" "S" "X" "v") " -> sksNums R S X") 'Lid)
		(theorem F sksNumsZ ((R S class)) #"R = S -> sksNums R S sxm_Z"
			`(Lsyl (!! sksNumsI v) (!! iald v (exp (mpbid (Lsyl congr_skd_num (iand ,refl (iand (Lsyl natvEq anl) ,refl))) anr)))))
		(define num-at '(!! skdNumAt v1 r1 x1))
		# the rule of the bit I: the number N by IS, that it is the 1 of the premise with the bit
		(define (bit-rule i cong eq is)
			(intro 1 2 num-at '((Lsyl anr Lid)) `(La1i (xSetP ,V (xSetP sxd_natvSet ,V))) `((v1 ,any) (r1 (La1i sxd_natvSet)) (x1 ,any))
				(λ (is-name mem y g)
					(let ((v (is-name 'v1)) (r (is-name 'r1)) (x (is-name 'x1)))
						(list (if (= i 0) 'orld 'orrd)
							`(iand ,(mem 1 (sym (cong2 v (cong2 r `(Lsyl ,cong ,x))))) ,(y (cong2 v (cong2 (to `(Lsyl ,eq ,r) (g is)) x)))))))))
		(theorem F sksBitEven ((R class) (v u set)) #"sx_isNat R /\ skd_num v (natv R) (sxm_B0 u) -> skd_num v (natv (nat_dbl R)) u"
			(bit-rule 0 'congr_sxm_B0 'congr_Tb0 '(Lsyl sxa_dblV anl)))
		(theorem F sksBitOdd ((R class) (v u set)) #"sx_isNat R /\ skd_num v (natv R) (sxm_B1 u) -> skd_num v (natv (nat_inc (nat_dbl R))) u"
			(bit-rule 1 'congr_sxm_B1 'congr_Tb1 '(mEqTrd (Lsyl sxa_incV (Lsyl nat_dblTy anl)) (Lsyl Tsuceq (Lsyl sxa_dblV anl)))))
		(define (nums-bit thm) `(Lsyl (!! sksNumsI v) (!! iald v (exp (Lmpd (Lsyl ,thm (iand (Lsyl anl anl) anr)) (Lsyl (!! eal v) (Lsyl anr anl)))))))
		(theorem F sksNumsEven ((R S class) (x set)) #"sx_isNat R /\ sksNums (nat_dbl R) S x -> sksNums R S (sxm_B0 x)" (nums-bit 'sksBitEven))
		(theorem F sksNumsOdd ((R S class) (x set)) #"sx_isNat R /\ sksNums (nat_inc (nat_dbl R)) S x -> sksNums R S (sxm_B1 x)" (nums-bit 'sksBitOdd))

		# -- An expression that the compiler takes as a number

		(define (has r s) (string-append "(sx_isNat " r " /\\ sk_number E " r " = sx_Some " s " -> E. x (sksRuns P E x /\\ sksNums " r " " s " x))"))
		(def F local sksNumOk ((P E class) (dummy r s x set)) wff (string-append "A. r A. s " (has "r" "s")))
		(theorem F sksNumOkC ((P E F class)) "E = F -> (sksNumOk P E <-> sksNumOk P F)" (proof (by congr)))
		(theorem F sksNumOkI ((P E class) (bound r s x set)) (string-append "A. r A. s " (has "r" "s") " -> sksNumOk P E") 'Lid)
		(theorem F sksNumOkAtC ((P E R S T U class) (bound x set)) (string-append "R = T /\\ S = U -> (" (has "R" "S") " <-> " (has "T" "U") ")") (proof (by congr)))
		(theorem F sksNumOkE ((P E R S class) (bound r2 s2 x set) (hr #"xSet R") (hs #"xSet S")) (string-append "sksNumOk P E -> " (has "R" "S"))
			(spec '(r2 s2) '(!! sksNumOkAtC x) '((La1i hr) (La1i hs)) 'Lid))
		(theorem F sksNumHasC ((P E R S X Y class)) #"X = Y -> ((sksRuns P E X /\ sksNums R S X) <-> (sksRuns P E Y /\ sksNums R S Y))" (proof (by congr)))
		(theorem F sksNumHas ((P E R S X class) (bound x set) (hx #"xSet X")) #"sksRuns P E X /\ sksNums R S X -> E. x (sksRuns P E x /\ sksNums R S x)"
			(exists '(x) 'sksNumHasC '((La1i hx)) 'Lid))
		(def F local sksNumAll ((P E class)) wff "sksNumOk P E /\\ (sx_head E = sym_eArg -> sksNumOk P (sx_arg1 E))")
		(theorem F sksNumAllC ((P E F class)) "E = F -> (sksNumAll P E <-> sksNumAll P F)" (proof (by congr)))

		(define of-num '(!! sksNumOkI r s x))
		(theorem F sksNumCon ((P class) (t b set)) #"(sx_isNat t /\ sx_isSExp b) /\ sksNumAll P b -> sksNumOk P (sx_eCon t b)"
			(let*
				((t-ty (λ (n) (down (pth 'anl 'anl 'anl) n))) (b-ty (λ (n) (down (pth 'anl 'anl 'anr) n)))
					(sized (λ (n) `(Lsyl sx_isSExpSized (sylc sx_isSExp_eCon ,(t-ty n) ,(b-ty n)))))
					(r-ty (λ (n) (down '(Lsyl anl anr) n))) (is-s (λ (n) (down '(Lsyl anr anr) n)))
					# the value by THM after N facts, of which it takes all but the first FROM
					(value (λ (n from thm) `(Lsyl ,thm ,(apply facts (append (list (sized n) any any any) (map (λ (i) (at n i)) (iota (+ from 1) 1 (+ n 1))))))))
					(none (λ (n from thm) (clash-nodes 'Some 'None (tr2 (is-s n) (value n from thm)))))
					# a head more for each of FAILS, the theorem without it, then (K N)
					(heads (λ (n from fails k)
						(let loop ((n n) (fails fails))
							(if (null? fails) (k n) (split '(La1i em) (loop (+ n 1) (cdr fails)) (none (+ n 1) from (car fails)))))))
					(source (λ (n t-is b-is) `(mEqTrd (sylc srd_expCon ,(t-ty n) ,(b-ty n)) (Lsyl congr_sxm_con (iand ,t-is ,b-is)))))
					# the bit of the constant K; the last 2 facts are of the argument
					(bit (λ (from thm next-set next-ty k t-is nums)
						(λ (n)
							(uses '(y) `(Lmpd (iand ,(next-ty (r-ty n)) ,(tr2 (value n from thm) (is-s n)))
									(Lsyl (!! sksNumOkE r2 s2 y ,next-set ,V) (Lmpd ,(at n (- n 1)) ,(down (pth 'anl 'anr 'anr) n))))
								`(Lsyl (!! sksNumHas x (xSetP ,(num k) (xSetP ,V ,(num 0)))) (iand
									(Lsyl (sksRunsBit ,(num k)) (iand
										,(source (+ n 1) (down `(mEqTrd (Lsyl natvEq ,(t-is n)) (La1i ,(power-is (- k 1)))) 1)
											`(Lsyl sksOneArg (iand ,(b-ty (+ n 1)) (iand ,(at (+ n 1) (- n 1)) ,(at (+ n 1) n)))))
										(Lsyl anl anr)))
									(Lsyl ,nums (iand ,(r-ty (+ n 1)) (Lsyl anr anr))))))))))
				`(Lsyl ,of-num ,(ialds '(r s) `(exp
					,(split '(La1i em)
						(heads 1 0 '(sksNumEndNo) (λ (n)
							`(Lsyl (!! sksNumHas x (xSetP ,(num 0) ,(num 0))) (iand
								(Lsyl sksRunsZ ,(source n `(mEqTrd (Lsyl natvEq (Lsyl sksZeroIs (iand ,(t-ty n) ,(at n 1)))) (La1i natv_Z))
									`(mEqTrd (Lsyl congr_srd_exp (Lsyl sksNilIs (iand ,(b-ty n) ,(at n 2)))) (La1i srd_expNil))))
								(Lsyl sksNumsZ (Lsyl sx_Some_inj1 ,(tr2 (value n 0 'sksNumEnd) (is-s n))))))))
						(split '(La1i em)
							(heads 2 1 '(sksNumOddT sksNumOddB sksNumOddC)
								(bit 1 'sksNumOdd (closed 'nat_dblSet V) (λ (p) `(Lsyl nat_dblTy ,p)) 1
									(λ (n) `(Lsyl skqOne (iand ,(t-ty n) (iand ,(at n 2) ,(at n 3))))) 'sksNumsEven))
							(split '(La1i em)
								(heads 3 2 '(sksNumEvenT sksNumEvenU sksNumEvenB sksNumEvenC)
									(bit 2 'sksNumEven (closed 'nat_incSet (closed 'nat_dblSet V)) (λ (p) `(Lsyl nat_incTy (Lsyl nat_dblTy ,p))) 2
										(λ (n) `(Lsyl sksTwoIs (iand ,(t-ty n) (iand ,(at n 3) (iand ,(at n 4) ,(at n 5)))))) 'sksNumsOdd))
								(none 3 0 'sksNumNo)))))))))

		# no number, by the value THM of SETS sets for a type by TY
		(define (no-num thm sets ty)
			`(Lsyl ,of-num ,(ialds '(r s) `(exp ,(clash-nodes 'Some 'None (tr2 '(Lsyl anr anr)
				`(Lsyl ,thm ,(apply facts (cons `(Lsyl sx_isSExpSized ,(down ty 1)) (map (λ (i) any) (iota 0 1 (+ sets 1))))))))))))
		(define (not-arg kind) `(exp ,(clash 'eArg kind 'anr '(La1i sx_headNode))))
		(define (all-no thm sets kind) `(iand ,(no-num thm sets 'Lid) ,(not-arg kind)))
		(theorem F sksNumAll0 ((P class)) #"sx_isSExp sx_eNil -> sksNumAll P sx_eNil" (all-no 'sksNumNil 0 'eNil))
		(theorem F sksNumAll1 ((P class) (a set)) #"sx_isSExp (sx_eVar a) -> sksNumAll P (sx_eVar a)" (all-no 'sksNumVar 1 'eVar))
		(theorem F sksNumAll2 ((P class) (a e f set)) #"sx_isSExp (sx_eLet a e f) -> sksNumAll P (sx_eLet a e f)" (all-no 'sksNumLet 3 'eLet))
		(theorem F sksNumAll3 ((P class) (t b set)) #"(sx_isNat t /\ sx_isSExp b) /\ sksNumAll P b -> sksNumAll P (sx_eCon t b)" `(iand sksNumCon ,(not-arg 'eCon)))
		(theorem F sksNumAll4 ((P class) (a e set)) #"sx_isSExp (sx_eCall a e) -> sksNumAll P (sx_eCall a e)" (all-no 'sksNumCall 2 'eCall))
		(theorem F sksNumAll5 ((P class) (a e f set)) #"sx_isSExp (sx_eMatch a e f) -> sksNumAll P (sx_eMatch a e f)" (all-no 'sksNumMatch 3 'eMatch))
		(theorem F sksNumAll6 ((P class) (e f set)) #"sx_isSExp (sx_eArg e f) /\ sksNumAll P e -> sksNumAll P (sx_eArg e f)"
			`(iand ,(no-num 'sksNumArg 2 'anl) (exp (mpbird (Lsyl sksNumOkC (La1i sx_arg1Node)) (Lsyl anl (Lsyl anr anl))))))
		(theorem F sksNumEvery ((P X class)) #"sx_isSExp X -> sksNumAll P X"
			(let* ((in (λ (set p) `(sylc (!! sx_abI q v sksNumAllC) (La1i ,set) ,p))) (cong '(!! sx_abE q v sksNumAllC)) (by-ind (λ (p) `(Lsyl ,cong (Lsyl sx_elOf ,p))))
					(sets (λ (thm n) (apply closed (cons thm (map (λ (i) V) (iota 0 1 n))))))
					(exps (λ (n p) (fold (λ (p i) `(exp ,p)) p (iota 0 1 n))))
					# the hypothesis I of a case of N + 1
					(hyp (λ (n i) (if (= i 0) (up n) (at n i)))))
				`(Lsyl ,cong (!! sx_isSExpInd a1 b1 c1
					(ax_mp tru ,(in 'sx_eNil_set '(La1i (ax_mp sx_isSExp_eNil sksNumAll0))))
					,(in (sets 'sx_eVar_set 1) '(Lsyl sksNumAll1 sx_isSExp_eVar))
					,(exps 4 (in (sets 'sx_eLet_set 3) `(Lsyl sksNumAll2 (sxn_syl3 sx_isSExp_eLet ,(hyp 4 0) ,(hyp 4 1) ,(hyp 4 3)))))
					,(exps 2 (in (sets 'sx_eCon_set 2) `(Lsyl sksNumAll3 (iand (iand ,(hyp 2 0) ,(hyp 2 1)) ,(by-ind (hyp 2 2))))))
					,(exps 2 (in (sets 'sx_eCall_set 2) `(Lsyl sksNumAll4 (sylc sx_isSExp_eCall ,(hyp 2 0) ,(hyp 2 1)))))
					,(exps 4 (in (sets 'sx_eMatch_set 3) `(Lsyl sksNumAll5 (sxn_syl3 sx_isSExp_eMatch ,(hyp 4 0) ,(hyp 4 2) ,(hyp 4 3)))))
					,(exps 3 (in (sets 'sx_eArg_set 2) `(Lsyl sksNumAll6 (iand (sylc sx_isSExp_eArg ,(hyp 3 0) ,(hyp 3 2)) ,(by-ind (hyp 3 1))))))))))

		# -- The word of a number

		(theorem F sksNumsAtC ((R S X V W class)) (string-append "V = W -> (" (nums "R" "S" "X" "V") " <-> " (nums "R" "S" "X" "W") ")") (proof (by congr)))
		(theorem F sksNumsE ((R S X class) (v set) (bound v2 set)) (string-append "sksNums R S X -> " (nums "R" "S" "X" "v"))
			(spec '(v2) 'sksNumsAtC (list any) 'Lid))
		(theorem F sksBitOne ((x set)) #"skd_num x (natv (sx_B1 sx_Z)) x"
			`(ax_mp tru ,(intro 0 2 num-at '() `(La1i (xSetP ,V (xSetP sxd_natvSet ,V))) `((v1 ,any))
				(λ (is mem y g) (y (cong2 (is 'v1) (cong2 (sym `(La1i ,(power-is 0))) (is 'v1))))))))
		(theorem F sksNumValue ((P E class) (r set) (bound x set)) #"sx_isSExp E /\ sk_number E (sx_B1 sx_Z) = sx_Some r -> E. x (sksRuns P E x /\ skd_num x (natv r) sxm_Z)"
			(map-ex '(x) `(Lmpd (iand (La1i ,(power-ty 0)) anr) (Lsyl (!! sksNumOkE r2 s2 x (sx_indSet ,(power-ty 0)) ,V) (Lsyl anl (Lsyl sksNumEvery anl))))
				'(iand (Lsyl anl anr) (Lmpd (La1i sksBitOne) (Lsyl (!! sksNumsE v2) (Lsyl anr anr))))))
		(generate F (λ (env mutation)
			(calls env '(nat_pow2__1 nat_pow2__2 nat_pow2_p nat_pow2_q)
				'((sksPowZ () ((sx_isNat (sx_Z))) (nat_pow2 (sx_Z)))
					(sksPowEven (N) ((sx_isNat (sx_B0 N)) (ws_isSet N)) (nat_pow2 (sx_B0 N)))
					(sksPowOdd (N) ((sx_isNat (sx_B1 N)) (ws_isSet N)) (nat_pow2 (sx_B1 N)))))))
		(define square
			(let ((v '(Lsyl anl anr)) (ty '(Lsyl nat_pow2Ty (Lsyl anl anl))))
				`(mEqTrd (sylc sxa_mulV ,ty ,ty) (mEqTrd (Lsyl congr_pMul (iand ,v ,v)) (Lsyl anr anr)))))
		(define (digit-value thm) `(Lsyl ,thm (iand (Lsyl anr anl) (Lsyl sx_indSet (Lsyl anl anl)))))
		(theorem F sksPowSquare ((N V W class)) #"(sx_isNat N /\ sx_isNat (sx_B0 N)) /\ (natv (nat_pow2 N) = V /\ pMul V V = W) -> natv (nat_pow2 (sx_B0 N)) = W"
			`(mEqTrd (Lsyl natvEq ,(digit-value 'sksPowEven)) ,square))
		(theorem F sksPowTwice ((N V W class)) #"(sx_isNat N /\ sx_isNat (sx_B1 N)) /\ (natv (nat_pow2 N) = V /\ pMul V V = W) -> natv (nat_pow2 (sx_B1 N)) = Tb0 W"
			`(mEqTrd (Lsyl natvEq ,(digit-value 'sksPowOdd)) (mEqTrd (Lsyl sxa_dblV (sylc nat_mulTy (Lsyl nat_pow2Ty (Lsyl anl anl)) (Lsyl nat_pow2Ty (Lsyl anl anl)))) (Lsyl Tb0eq ,square))))
		# the value of 2 to the 2 to K
		(define (tower k)
			(if (= k 0)
				`(ax_mp (iani (iani sx_isNat_Z ,(power-ty 0)) (iani (mEqTr (ax_mp (ax_mp sx_isNat_Z sksPowZ) natvEq) ,(power-is 0)) ,(lit-mul 1 1))) sksPowTwice)
				(let ((root (expt 2 (expt 2 (- k 1)))))
					`(ax_mp (iani (iani ,(power-ty (- k 1)) ,(power-ty k)) (iani ,(tower (- k 1)) ,(lit-mul root root))) sksPowSquare))))
		(theorem F sksWordMod () #"natv (nat_pow2 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) = word_mod64" (tower 6))
		(theorem F sksWordLt ((W class)) #"sx_isNat W /\ nat_lt W (nat_pow2 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) = sx_True -> paLT (natv W) word_mod64"
			`(mpbid (Lsyl ordLtCongR (La1i sksWordMod)) (mpbid (sylc sxa_ltV anl (La1i (ax_mp ,(power-ty 6) nat_pow2Ty))) anr)))
		(theorem F sksNumWord ((E W class)) #"sx_isSExp E /\ sk_word E = sx_Some W -> (sx_isNat W /\ paLT (natv W) word_mod64) /\ sk_number E (sx_B1 sx_Z) = sx_Some W"
			(note '(Lsyl skqIf anr) (note '(Lsyl skqIf (Lsyl anr anr))
				(note `(Lsyl skqSome (iand (sylc sk_numberTy ,(down '(Lsyl anl anl) 1) (La1i ,(power-ty 0))) ,(down '(Lsyl anl anr) 1)))
					(let ((is '(Lsyl sx_Some_inj1 (Lsyl anr (Lsyl anr anl)))))
						(note `(mpbid (Lsyl congr_sx_isNat ,is) (Lsyl sx_isNat_elE (Lsyl anr anr)))
							`(iand (iand anr (Lsyl sksWordLt (iand anr (mEqTrd (sylc nat_ltEq ,(sym (down is 1)) ,refl) ,(down '(Lsyl anl (Lsyl anr anl)) 1)))))
								(mEqTrd (Lsyl anl (Lsyl anr anl)) (Lsyl sx_Some_eq ,(down is 1))))))))))

		# -- The end of its block

		(generate F (λ (env mutation)
			(calls env '(sk_eval sk_eval__1 sk_eval__2 sk_eval__3 sk_eval__4)
				(list (list 'sksWordStep '(E V K L A W) (list (head 'E 'sym_eCon) '(wceq (sk_word E) (sx_Some W))) '(sk_step (sx_dEval E V K) L A))))))
		(define given "((skd_rules I T (yod_prog Q) R B /\\ sksOn X Q A I T R B s) /\\ sks_sim Q A (sx_dEval e v k) z s)")
		(theorem F sksEndNumber ((X Q A I T R B N U J class) (C wff) (e v k l z s w set))
			(string-append "((" given " /\\ C) /\\ (skq_placed Q A N (sx_dEval e v k) l /\\ sk_step (sx_dEval e v k) l A = sx_mEnd U J)) /\\ "
				"(sx_head e = sym_eCon /\\ sk_word e = sx_Some w) -> skd_does I T (yod_prog Q) R B U z")
			(let* ((known (λ steps (down (apply pth (append '(anl anl anl) steps)) 4))) (placed (down (pth 'anl 'anr 'anl) 4)) (types (at 4 1)) (word (at 4 2)) (state (at 4 3)) (value 'anr))
				(end '(Lsyl sksWordStep anr) (pth 'anl 'anr 'anr)
					(note `(Lsyl skq_type ,(pth 'anl 'anr 'anl))
						(note `(Lsyl sksNumWord (iand (Lsyl anl (Lsyl anl (Lsyl sksdEvalTy ,(pth 'anr 'anl 'anl)))) ,(down '(Lsyl anr anr) 1)))
							(uses '(g0 c0) `(Lsyl (!! sks_evalE g0 c0) (Lsyl sks_eval_only ,(down (pth 'anl 'anl 'anl 'anr) 2)))
								(uses '(x) `(Lsyl (!! sksNumValue x) (iand (Lsyl anl (Lsyl anl (Lsyl sksdEvalTy ,(pth (at 3 1) 'anl 'anl)))) (Lsyl anr ,(at 3 2))))
									`(Lmpd (iand
											(iand (iand (iand ,(pth word 'anl 'anl) ,(pth types 'anl 'anr 'anl)) ,(pth word 'anl 'anr)) (Lsyl anr ,value))
											(Lsyl (sksOnLater ,(closed 'sx_dGive_set (closed 'sx_vAnon_set V) V) (xSetP ,(val-set V) ,V)) (iand ,(known 'anl 'anr)
												(iand (iand ,placed ,(down '(Lsyl sksWordStep anr) 4))
													(Lsyl (sksGoesI ,(pS (num 1) V V)) (iand
														(Lsyl sksOfGive (Lsyl ,(state-of 'sks_give V V V V V) (iand ,refl ,(pth state 'anr 'anr))))
														(Lmpd (mpbid (Lsyl congr_sksTo (iand ,refl (iand ,refl ,(pth state 'anl)))) (La1i (sksTo0 ,V)))
															(Lsyl (!! sksRunsE q2 g2 c2 ,V ,V ,V) (Lsyl anl ,value)))))))))
										(Lsyl (sksNumRule ,V ,V ,V ,V) ,(known 'anl 'anl))))))))))
		(define goes-on "A. n A. d A. l A. z A. s ((skq_placed Q A n d l /\\ sks_sim Q A d z s) /\\ sxm_to (srd_prog X) t s -> skd_goes I T (yod_prog Q) R B n z)")
		(theorem F sksOnIs ((X Q A I T R B class) (t set) (bound s n d l z set)) (string-append goes-on " -> sksOn X Q A I T R B t") 'Lid)
		(theorem F pub sks_number ((bound s n d l z v set) (X Q A N U J I T R B class) (t e g k m y w set))
			(string-append "(((skd_rules I T (yod_prog Q) R B /\\ sks_funs X Q A) /\\ (skq_placed Q A N (sx_dEval e g k) m /\\ sk_step (sx_dEval e g k) m A = sx_mEnd U J)) /\\ "
				"(sks_sim Q A (sx_dEval e g k) y t /\\ (" goes-on " /\\ "
				"A. v A. s (s = sxm_rt v mz /\\ sxm_to (srd_prog X) t s -> skd_goes I T (yod_prog Q) R B (Tb0 (Tb1 u2)) (pr (skd_val v) mz))))) /\\ "
				"(sx_head e = sym_eCon /\\ sk_word e = sx_Some w) -> skd_does I T (yod_prog Q) R B U y")
			`(Lsyl sksEndNumber (iand (iand (iand (iand (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl (!! sksOnIs s n d l z) ,(pth 'anl 'anr 'anr 'anl))) ,(pth 'anl 'anr 'anl))
				,(pth 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anr)) anr)))))
