# The outcomes of the ops of the bottom machine, 1 per form
(define-library (backend amd64-bootstrap proof ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) tac-orelse)
		(only (logic nat peano logic cong) congr-name congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof bottom) F) backend/amd64-bootstrap/proof/bottom:)
		(prefix (only (backend amd64-bootstrap proof sim wides) F) backend/amd64-bootstrap/proof/sim/wides:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/ops"))
		(import-unit F backend/amd64-bootstrap/proof/bottom:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/wides:F)
		(define F
			(congr-lemmas F
				'((yb_int2 4 #t) (yb_int1 4 #t) (yb_wide2 4 #t) (yb_wide1 4 #t) (yb_wide 1 #t)
					(yb_and 2 #f) (yb_or 2 #f) (yb_xor 2 #f) (yb_shlBy 2 #f) (yb_lshrBy 2 #f) (yb_ashrBy 2 #f) (yb_lts 2 #f)
					(yb_divs 2 #f) (yb_rems 2 #f) (yb_ashr 2 #f) (yb_sext 2 #f) (yb_sub 2 #f) (yb_eq 2 #f) (yb_ltu 2 #f) (yb_zext 2 #f) (yb_trunc 2 #f) (yb_shl 2 #f)
					(yb_lshr 2 #f) (yb_mul 2 #f) (yb_divu 2 #f) (yb_remu 2 #f)
					(yb_const 2 #f) (yb_addr 1 #f) (yb_code 1 #f) (code_ptr_word 1 #f) (code_ptr_code 2 #f)
					(yb_blockAt 5 #t) (mem_raw_load 2 #f) (mem_raw_store 3 #f) (mem_raw_forget 2 #f) (mem_raw_forgetRel 4 #t)
					(linux_amd64_read 3 #f) (linux_amd64_write 3 #f) (linux_amd64_list 3 #f) (linux_amd64_ask 5 #f) (linux_amd64_mmap 1 #f)
					(wasip1_read 3 #f) (wasip1_write 3 #f) (wasip1_readRel 7 #t) (wasip1_writeRel 6 #t) (wcel 2 #t) (paLT 2 #t) (pMul 2 #f))))
		(define m '(La1i mEqId))
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		# the disjunct I of N, left to right, of a left-nested disjunction
		(define (dis i n p) (if (= n 1) p (if (= i (- n 1)) `(orrd ,p) `(orld ,(dis i (- n 1) p)))))
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (dummies n) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ n 1))))
		# PRE with the bound names of the disjuncts not taken, as many as it leaves
		(define (named pre) (fold (λ (t n) (tac-orelse t (with-dummies ,(dummies n) pre))) (with-dummies ,(dummies 0) pre) (iota 1 1 13)))
		# Fresh names WS for the existentials, each equal to a variable: `(w v)`, or w is v and a last letter. BODY, given
		# `(lf T path ...)`, a proof of the wff T of the premise, at PATH, with the variables rewritten to the fresh names,
		# and `(eq T)`, of T rewritten = T, proves the body
		(define (wit* ws body)
			(let* ((d (length ws))
					(src (λ (w) (if (pair? w) (cadr w) (let ((s (symbol->string w))) (string->symbol (substring s 0 (- (string-length s) 1)))))))
					(name (λ (w) (if (pair? w) (car w) w)))
					(eqs (zip (λ (w i) (cons (src w) (at d i))) ws (iota 1 1 (+ d 1))))
					(has? (λ (t) (let loop ((t t)) (if (pair? t) (any loop (cdr t)) (assq t eqs)))))
					(rw (λ (t cls)
						(let loop ((t t) (cls cls))
							(cond
								((not (has? t)) (if cls m '(La1i Lbiid)))
								((symbol? t) (cdr (assq t eqs)))
								((eq? (car t) '=) `(Teqeqd ,(loop (cadr t) #t) ,(loop (caddr t) #t)))
								((eq? (car t) 'not) `(noteqd ,(loop (cadr t) #f)))
								((eq? (car t) 'and) `(aneqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								((eq? (car t) 'or) `(oreqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								(else `(Lsyl ,(congr-name (car t)) ,(ands (map (λ (a) (loop a #t)) (cdr t)))))))))
					(lf (λ (t . path) `(mpbird ,(rw t #f) ,(apply pth (cons (up d) path)))))
					(eq (λ (t) `(opsSym ,(rw t #t)))))
				(foldr (λ (w p) `(!! opsUse ,(name w) (La1i (! xSetS ,(src w))) ,p)) (body lf eq) ws)))
		(define (wit ws body) (wit* ws (λ (lf eq) (ex (map (λ (w) (if (pair? w) (car w) w)) ws) (body lf eq)))))
		(define (witN ws body) (named (wit ws body)))
		# the op of a pure dialect, I of core, int and code_ptr
		(define (pure i p) (named `(orld (orld (iand ,(dis i 3 p) (iand ,m ,m))))))
		(define (at2 o) (λ (lf eq) `(iand (iand ,(lf '(yb_at G a (yb_bv w) x) 'anl 'anl) ,(lf '(yb_at G b (yb_bv w) y) 'anl 'anr)) ,(o lf eq))))
		(theorem F pub abp_opInt ((P L F G M V class) (n z set))
			#"(V = pr (yb_bv n) z /\ yb_bits n z) /\ (yb_int2 F G n z \/ yb_int1 F G n z) -> yb_op P L F G M V M mz"
			(pure 1 (wit '(n1 z1) (λ (lf eq)
				`(iand (iand ,(lf '(= V (pr (yb_bv n) z)) 'anl 'anl) ,(lf '(yb_bits n z) 'anl 'anr))
					(orld (orld ,(lf '(or (yb_int2 F G n z) (yb_int1 F G n z)) 'anr))))))))
		(theorem F pub abp_int2Add ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ paRem (pAdd x y) (pow2 w) z -> yb_int2 (yb_add a b) G w z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 0 7 `(iand ,(eq '(yb_add a b)) (iand ,(eq 'w) ,(lf '(paRem (pAdd x y) (pow2 w) z) 'anr))))))))
		(theorem F pub abp_int2Sub ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ paRem (pAdd z y) (pow2 w) x -> yb_int2 (yb_sub a b) G w z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 1 7 `(iand ,(eq '(yb_sub a b)) (iand ,(eq 'w) ,(lf '(paRem (pAdd z y) (pow2 w) x) 'anr))))))))
		(theorem F pub abp_int2Eq ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (x = y /\ z = u1 \/ ~ x = y /\ z = mz) -> yb_int2 (yb_eq a b) G u1 z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 2 7 `(iand ,(eq '(yb_eq a b)) (iand ,m ,(lf '(or (and (= x y) (= z u1)) (and (not (= x y)) (= z mz))) 'anr))))))))
		(theorem F pub abp_int2Ltu ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ (paLT x y /\ z = u1 \/ ~ paLT x y /\ z = mz) -> yb_int2 (yb_ltu a b) G u1 z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 3 7 `(iand ,(eq '(yb_ltu a b)) (iand ,m ,(lf '(or (and (paLT x y) (= z u1)) (and (not (paLT x y)) (= z mz))) 'anr))))))))
		(theorem F pub abp_int2Mul ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ paRem (pMul x y) (pow2 w) z -> yb_int2 (yb_mul a b) G w z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 4 7 `(iand ,(eq '(yb_mul a b)) (iand ,(eq 'w) ,(lf '(paRem (pMul x y) (pow2 w) z) 'anr))))))))
		(theorem F pub abp_int2Divu ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ word_div x y z -> yb_int2 (yb_divu a b) G w z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 5 7 `(iand ,(eq '(yb_divu a b)) (iand ,(eq 'w) ,(lf '(word_div x y z) 'anr))))))))
		(theorem F pub abp_int2Remu ((G class) (a b w x y z set))
			#"(yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ paRem x y z -> yb_int2 (yb_remu a b) G w z"
			(witN '(a1 b1 w1 x1 y1) (at2 (λ (lf eq)
				(dis 6 7 `(iand ,(eq '(yb_remu a b)) (iand ,(eq 'w) ,(lf '(paRem x y z) 'anr))))))))
		(define (int1 i r) (witN '(a1 k1 w1 x1) (λ (lf eq) `(iand ,(lf '(yb_at G a (yb_bv w) x) 'anl) ,(dis i 4 (r lf eq))))))
		(theorem F pub abp_int1Zext ((G class) (a k w x set))
			#"yb_at G a (yb_bv w) x /\ ~ paLT k w -> yb_int1 (yb_zext k a) G k x"
			(int1 0 (λ (lf eq) `(iand ,(eq '(yb_zext k a)) (iand (iand ,(eq 'k) ,(lf '(not (paLT k w)) 'anr)) ,(eq 'x))))))
		(theorem F pub abp_int1Trunc ((G class) (a k w x z set))
			#"yb_at G a (yb_bv w) x /\ (~ paLT w k /\ paRem x (pow2 k) z) -> yb_int1 (yb_trunc k a) G k z"
			(int1 1 (λ (lf eq)
				`(iand ,(eq '(yb_trunc k a)) (iand (iand ,(eq 'k) ,(lf '(not (paLT w k)) 'anr 'anl)) ,(lf '(paRem x (pow2 k) z) 'anr 'anr))))))
		(theorem F pub abp_int1Shl ((G class) (a k w x z set))
			#"yb_at G a (yb_bv w) x /\ paRem (pMul x (pow2 k)) (pow2 w) z -> yb_int1 (yb_shl k a) G w z"
			(int1 2 (λ (lf eq) `(iand ,(eq '(yb_shl k a)) (iand ,(eq 'w) ,(lf '(paRem (pMul x (pow2 k)) (pow2 w) z) 'anr))))))
		(theorem F pub abp_int1Lshr ((G class) (a k w x z set))
			#"yb_at G a (yb_bv w) x /\ word_div x (pow2 k) z -> yb_int1 (yb_lshr k a) G w z"
			(int1 3 (λ (lf eq) `(iand ,(eq '(yb_lshr k a)) (iand ,(eq 'w) ,(lf '(word_div x (pow2 k) z) 'anr))))))
		(theorem F pub abp_opWide ((P L F G M V class) (n z set))
			#"(V = pr (yb_bv n) z /\ yb_bits n z) /\ (yb_wide2 F G n z \/ yb_wide1 F G n z) -> yb_op P L F G M V M mz"
			(pure 1 (wit '(n1 z1) (λ (lf eq)
				`(iand (iand ,(lf '(= V (pr (yb_bv n) z)) 'anl 'anl) ,(lf '(yb_bits n z) 'anl 'anr))
					(Lmpd ,(lf '(or (yb_wide2 F G n z) (yb_wide1 F G n z)) 'anr) (eord (exp (orld (orrd anr))) (exp (orrd anr)))))))))
		# The ops of 32 and 64 bits: the disjunct I, the op FORM, its width N and what it gives, REL
		(define (wide2 i form n rel)
			(witN '(a1 b1 w1 x1 y1) (λ (lf eq)
				`(iand
					(iand ,(lf '(yb_wide w) 'anl 'anr) (iand ,(lf '(yb_at G a (yb_bv w) x) 'anl 'anl 'anl) ,(lf '(yb_at G b (yb_bv w) y) 'anl 'anl 'anr)))
					,(dis i 9 `(iand ,(eq form) (iand ,(eq n) ,(lf rel 'anr))))))))
		(define (wide1 i form n rel)
			(witN '(a1 k1 w1 x1) (λ (lf eq)
				`(iand (iand ,(lf '(yb_wide w) 'anl 'anr) ,(lf '(yb_at G a (yb_bv w) x) 'anl 'anl)) ,(dis i 2 `(iand ,(eq form) (iand ,(eq n) ,(lf rel 'anr))))))))
		(define (wide2-stmt rel op n)
			(string-append #"((yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y) /\ yb_wide w) /\ " rel " w x y z -> yb_wide2 (" op " a b) G " n " z"))
		(theorem F pub abp_wide2And ((G class) (a b w x y z set)) (wide2-stmt "abp_isAnd" "yb_and" "w") (wide2 0 '(yb_and a b) 'w '(abp_isAnd w x y z)))
		(theorem F pub abp_wide2Or ((G class) (a b w x y z set)) (wide2-stmt "abp_isOr" "yb_or" "w") (wide2 1 '(yb_or a b) 'w '(abp_isOr w x y z)))
		(theorem F pub abp_wide2Xor ((G class) (a b w x y z set)) (wide2-stmt "abp_isXor" "yb_xor" "w") (wide2 2 '(yb_xor a b) 'w '(abp_isXor w x y z)))
		(theorem F pub abp_wide2ShlBy ((G class) (a b w x y z set)) (wide2-stmt "abp_isShl" "yb_shlBy" "w") (wide2 3 '(yb_shlBy a b) 'w '(abp_isShl w x y z)))
		(theorem F pub abp_wide2LshrBy ((G class) (a b w x y z set)) (wide2-stmt "abp_isLshr" "yb_lshrBy" "w") (wide2 4 '(yb_lshrBy a b) 'w '(abp_isLshr w x y z)))
		(theorem F pub abp_wide2AshrBy ((G class) (a b w x y z set)) (wide2-stmt "abp_isAshr" "yb_ashrBy" "w") (wide2 5 '(yb_ashrBy a b) 'w '(abp_isAshr w x y z)))
		(theorem F pub abp_wide2Lts ((G class) (a b w x y z set)) (wide2-stmt "abp_isLts" "yb_lts" "u1") (wide2 6 '(yb_lts a b) '(u1) '(abp_isLts w x y z)))
		(theorem F pub abp_wide2Divs ((G class) (a b w x y z set)) (wide2-stmt "abp_isDivs" "yb_divs" "w") (wide2 7 '(yb_divs a b) 'w '(abp_isDivs w x y z)))
		(theorem F pub abp_wide2Rems ((G class) (a b w x y z set)) (wide2-stmt "abp_isRems" "yb_rems" "w") (wide2 8 '(yb_rems a b) 'w '(abp_isRems w x y z)))
		(theorem F pub abp_wide1Ashr ((G class) (a k w x z set))
			#"(yb_at G a (yb_bv w) x /\ yb_wide w) /\ yb_sar w k x z -> yb_wide1 (yb_ashr k a) G w z"
			(wide1 0 '(yb_ashr k a) 'w '(yb_sar w k x z)))
		(theorem F pub abp_wide1Sext ((G class) (a k w x z set))
			#"(yb_at G a (yb_bv w) x /\ yb_wide w) /\ abp_isSext w k x z -> yb_wide1 (yb_sext k a) G k z"
			(wide1 1 '(yb_sext k a) 'k '(abp_isSext w k x z)))
		(theorem F pub abp_opConst ((P L G M class) (n x set))
			#"yb_bits n x -> yb_op P L (yb_const n x) G M (pr (yb_bv n) x) M mz"
			(pure 0 (wit* '(n1 x1) (λ (lf eq)
				`(orld ,(ex '(n1 x1) `(iand ,(eq '(yb_const n x)) (iand ,(lf '(yb_bits n x)) ,(eq '(pr (yb_bv n) x))))))))))
		(theorem F pub abp_opAddr ((P L G M class) (b s k w set))
			#"pr b (pr s k) e. P /\ pr b w e. L -> yb_op P L (yb_addr b) G M (pr (yb_code s) w) M mz"
			(pure 0 (wit* '(b1 s1 k1 w1) (λ (lf eq)
				`(orrd ,(ex '(b1 s1 k1 w1)
					`(iand ,(eq '(yb_addr b)) (iand (iand ,(lf '(wcel (pr b (pr s k)) P) 'anl) ,(lf '(wcel (pr b w) L) 'anr)) ,(eq '(pr (yb_code s) w))))))))))
		(theorem F pub abp_opWord ((P L G M class) (a s w set))
			#"yb_at G a (yb_code s) w -> yb_op P L (code_ptr_word a) G M (pr (yb_bv u40) w) M mz"
			(pure 2 (wit '(a1 s1 w1) (λ (lf eq)
				`(orld (iand ,(eq '(code_ptr_word a)) (iand ,(lf '(yb_at G a (yb_code s) w)) ,(eq '(pr (yb_bv u40) w)))))))))
		(theorem F pub abp_opCode ((P L G M class) (a s w k set))
			#"yb_at G a (yb_bv u40) w /\ yb_blockAt P L s w k -> yb_op P L (code_ptr_code s a) G M (pr (yb_code s) w) M mz"
			(pure 2 (wit* '(a1 s1 w1 k1) (λ (lf eq) (ex '(a1 s1 w1)
				`(orrd (iand ,(eq '(code_ptr_code s a))
					(iand ,(lf '(yb_at G a (yb_bv u40) w) 'anl) (iand (Lsyl (!! iex k1) ,(lf '(yb_blockAt P L s w k) 'anr)) ,(eq '(pr (yb_code s) w)))))))))))
		# the op of mem_raw, I of load, store and forget; B the name of each
		(define (mem i b r)
			(named `(orld (orrd (iand ,(wit `(a1 p1 ,(list 'k1 (if (= i 2) 'a 'k)) ,(list 'b1 b) x1)
				(λ (lf eq) `(iand ,(lf '(yb_at G a (yb_bv u40) p) 'anl) ,(dis i 3 (r lf eq))))) ,m)))))
		(theorem F pub abp_opLoad ((P L G M class) (a p k x set))
			#"yb_at G a (yb_bv u40) p /\ mem_raw_loadRel M p k x -> yb_op P L (mem_raw_load a k) G M (pr (yb_bv (pMul u8 k)) x) M mz"
			(mem 0 'a (λ (lf eq)
				`(iand ,(eq '(mem_raw_load a k)) (iand ,(lf '(mem_raw_loadRel M p k x) 'anr) (iand ,(eq '(pr (yb_bv (pMul u8 k)) x)) ,m))))))
		(theorem F pub abp_opStore ((P L G M M2 class) (a p k b x set))
			#"yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ mem_raw_storeRel M p k x M2) -> yb_op P L (mem_raw_store a k b) G M mz M2 mz"
			(mem 1 'b (λ (lf eq)
				`(iand ,(eq '(mem_raw_store a k b))
					(iand ,(lf '(yb_at G b (yb_bv (pMul u8 k)) x) 'anr 'anl) (iand ,(lf '(mem_raw_storeRel M p k x M2) 'anr 'anr) ,m))))))
		(theorem F pub abp_opForget ((P L G M M2 class) (a p b x set))
			#"yb_at G a (yb_bv u40) p /\ (yb_at G b (yb_bv u40) x /\ mem_raw_forgetRel M p x M2) -> yb_op P L (mem_raw_forget a b) G M mz M2 mz"
			(mem 2 'b (λ (lf eq)
				`(iand ,(eq '(mem_raw_forget a b))
					(iand ,(lf '(yb_at G b (yb_bv u40) x) 'anr 'anl) (iand ,(lf '(mem_raw_forgetRel M p x M2) 'anr 'anr) ,m))))))
		# a call with a file and an address, R its own disjunct, with the names MORE
		(define (sys more r)
			(named `(orrd (orld ,(wit* (append '(n1 c1 r1 f1 a1 x1 p1) more) (λ (lf eq)
				(ex '(n1 c1 r1)
					`(iand (iand ,(lf '(yb_at G n (yb_bv u40) c) 'anl 'anr) ,(eq '(pr (yb_bv u40) r)))
						(orld ,(ex '(f1 a1 x1 p1)
							`(iand (iand ,(lf '(yb_at G f (yb_bv u40) x) 'anl 'anl 'anl) ,(lf '(yb_at G a (yb_bv u40) p) 'anl 'anl 'anr))
								,(r lf eq))))))))))))
		(define (read-by op rel) (λ (lf eq) `(orld (iand ,(eq op) ,(lf rel 'anr)))))
		(define (write-by op rel) (λ (lf eq) `(orrd (iand ,(eq op) (iand ,(lf rel 'anr) ,m)))))
		(define (first-two r) (λ (lf eq) `(orld ,(r lf eq))))
		(define (last-two r) (λ (lf eq) `(orrd ,(r lf eq))))
		(theorem F pub abp_opRead ((P L G M M2 E class) (f a n x p c r set))
			#"((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ linux_amd64_readRel M x p c r M2 E -> yb_op P L (linux_amd64_read f a n) G M (pr (yb_bv u40) r) M2 E"
			(sys '() (first-two (read-by '(linux_amd64_read f a n) '(linux_amd64_readRel M x p c r M2 E)))))
		(theorem F pub abp_opWrite ((P L G M E class) (f a n x p c r set))
			#"((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ linux_amd64_writeRel M x p c r E -> yb_op P L (linux_amd64_write f a n) G M (pr (yb_bv u40) r) M E"
			(sys '() (first-two (write-by '(linux_amd64_write f a n) '(linux_amd64_writeRel M x p c r E)))))
		(theorem F pub abp_opList ((P L G M M2 E class) (f a n x p c r set))
			#"((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ linux_amd64_listRel M x p c r M2 E -> yb_op P L (linux_amd64_list f a n) G M (pr (yb_bv u40) r) M2 E"
			(sys '() (last-two (read-by '(linux_amd64_list f a n) '(linux_amd64_listRel M x p c r M2 E)))))
		(theorem F pub abp_opAsk ((P L G M E class) (k f a n j x p c y r set))
			#"((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ (yb_at G j (yb_bv u40) y /\ linux_amd64_askRel M k x p c y r E) -> yb_op P L (linux_amd64_ask k f a n j) G M (pr (yb_bv u40) r) M E"
			(sys '(k1 j1 y1) (last-two (λ (lf eq)
				`(orrd ,(ex '(k1 j1 y1) `(iand ,(lf '(yb_at G j (yb_bv u40) y) 'anr 'anl)
					(iand ,(eq '(linux_amd64_ask k f a n j)) (iand ,(lf '(linux_amd64_askRel M k x p c y r E) 'anr 'anr) ,m)))))))))
		# a call of WASIp1, R its own disjunct
		(define (fd r)
			(named `(orrd (orrd ,(wit '(f1 a1 n1 x1 p1 c1 r1) (λ (lf eq)
				`(iand
					(iand ,(lf '(and (yb_at G f (yb_bv u40) x) (yb_at G a (yb_bv u40) p)) 'anl 'anl)
						(iand ,(lf '(yb_at G n (yb_bv u40) c) 'anl 'anr) ,(eq '(pr (yb_bv u40) r))))
					,(r lf eq))))))))
		(theorem F pub abp_opFdRead ((P L G M M2 E class) (f a n x p c r set))
			#"((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ wasip1_readRel M x p c r M2 E -> yb_op P L (wasip1_read f a n) G M (pr (yb_bv u40) r) M2 E"
			(fd (read-by '(wasip1_read f a n) '(wasip1_readRel M x p c r M2 E))))
		(theorem F pub abp_opFdWrite ((P L G M E class) (f a n x p c r set))
			#"((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ wasip1_writeRel M x p c r E -> yb_op P L (wasip1_write f a n) G M (pr (yb_bv u40) r) M E"
			(fd (write-by '(wasip1_write f a n) '(wasip1_writeRel M x p c r E))))
		(theorem F pub abp_opMmap ((P L G M M2 class) (n c r set))
			#"yb_at G n (yb_bv u40) c /\ linux_amd64_mmapRel M c r M2 -> yb_op P L (linux_amd64_mmap n) G M (pr (yb_bv u40) r) M2 mz"
			(named `(orrd (orld ,(wit '(n1 c1 r1) (λ (lf eq)
				`(iand (iand ,(lf '(yb_at G n (yb_bv u40) c) 'anl) ,(eq '(pr (yb_bv u40) r)))
					(orrd (iand ,(eq '(linux_amd64_mmap n)) (iand ,(lf '(linux_amd64_mmapRel M c r M2) 'anr) ,m))))))))))))
