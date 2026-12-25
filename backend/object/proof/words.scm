# The ops of the output that a step of the program becomes
(define-library (backend object proof words)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul bkM-suc)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof run) F) backend/object/proof/run:)
		(prefix (only (backend amd64-bootstrap proof prog) F) backend/amd64-bootstrap/proof/prog:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/words"))
		(import-unit F backend/object/proof/run:F)
		(import-unit F backend/amd64-bootstrap/proof/prog:F)
		(import-unit F logic/word/lia:F)
		(define V 'xSetS)
		(def F obl_does ((P L F G M U X class)) wff #"abp_ybFunOp F /\ (yb_op P L F G M (pr U X) M mz /\ pNat X)")
		(define F (congr-lemmas F '((obl_does 7 #t) (abp_ybFunOp 1 #t))))

		# `abp_ybFunOp`, whose form I has NAMES, of (OP . ARGS), variables
		(define (fun i op . args)
			(let ((names (take '(c d e) (length args))))
				(named (dis i 17 (put-names '() (map (λ (n) (list n V)) names) (λ (lf eq) (lf `(= (,op . ,args) (,op . ,names)) same)))))))
		(theorem F obl_funConst ((a b set)) #"T. -> abp_ybFunOp (yb_const a b)" (fun 0 'yb_const 'a 'b))
		(theorem F obl_funWord ((a set)) #"T. -> abp_ybFunOp (code_ptr_word a)" (fun 2 'code_ptr_word 'a))
		(theorem F obl_funCode ((s a set)) #"T. -> abp_ybFunOp (code_ptr_code s a)" (fun 3 'code_ptr_code 's 'a))
		(theorem F obl_funAdd ((a b set)) #"T. -> abp_ybFunOp (yb_add a b)" (fun 4 'yb_add 'a 'b))
		(theorem F obl_funSub ((a b set)) #"T. -> abp_ybFunOp (yb_sub a b)" (fun 5 'yb_sub 'a 'b))
		(theorem F obl_funEq ((a b set)) #"T. -> abp_ybFunOp (yb_eq a b)" (fun 6 'yb_eq 'a 'b))
		(theorem F obl_funZext ((k a set)) #"T. -> abp_ybFunOp (yb_zext k a)" (fun 8 'yb_zext 'k 'a))
		(theorem F obl_funShl ((k a set)) #"T. -> abp_ybFunOp (yb_shl k a)" (fun 10 'yb_shl 'k 'a))
		(theorem F obl_funStore ((a k b set)) #"T. -> abp_ybFunOp (mem_raw_store a k b)" (fun 12 'mem_raw_store 'a 'k 'b))
		(theorem F obl_funLoad ((a k set)) #"T. -> abp_ybFunOp (mem_raw_load a k)" (fun 13 'mem_raw_load 'a 'k))
		(define (does f op nat) `(exp (iand (La1i (ax_mp tru ,f)) (iand ,op ,nat))))
		(define (int-op bits form) `(Lsyl abp_opInt (iand (iand ,same ,bits) ,form)))
		(define bits-nat '(Lsyl anl anr))

		# --Exact results are their remainders
		(theorem F obl_remExact ((T W Z class)) #"T = Z /\ yb_bits W Z -> paRem T (pow2 W) Z"
			`(mpbird (Lsyl congr_paRem (iand anl (iand ,same ,same)))
				(Lmpd (Lsyl (Lsyl anr anr) anr) (Lmpd (Lsyl ,bits-nat anr) (La1i (ax_mp word_powNat word_remSmall))))))
		(define (pow n)
			(if (= n 0) `(Teqtr (ax_mp tu2 word_powZero) ,(bkM-suc 0))
				`(Teqtr
					(Teqtr (Teqtr (ax_mp (Teqcom ,(bkM-suc (- n 1))) word_powIdx) (ax_mp ,(bkM-nat (- n 1)) (ax_mp tu2 word_powSucc)))
						(Tmuleq1 ,(pow (- n 1))))
					,(bkM-mul (expt 2 (- n 1)) 2))))
		(theorem F obl_pow1 () #"pow2 u1 = u2" (pow 1))
		(theorem F obl_pow3 () #"pow2 (Tb1 u1) = u8" (pow 3))
		(theorem F obl_times8 ((X Z class)) #"pNat X /\ pMul u8 X = Z -> pMul X u8 = Z" (proof (by lia :cert ((0 1)))))
		(theorem F obl_shl3 ((X Z class)) #"pNat X /\ pMul u8 X = Z -> pMul X (pow2 (Tb1 u1)) = Z"
			'(mEqTrd (La1i (Tmuleq2 obl_pow3)) obl_times8))

		# --The ops, on variables, then on sets
		(theorem F obl_doesConst1 ((P L G M class) (n x set)) #"yb_bits n x -> obl_does P L (yb_const n x) G M (yb_bv n) x"
			`(iand (La1i (ax_mp tru obl_funConst)) (iand abp_opConst ,bits-nat)))
		(theorem F pub obl_doesConst ((P L G M N X class) (hN #"xSet N") (hX #"xSet X")) #"yb_bits N X -> obl_does P L (yb_const N X) G M (yb_bv N) X"
			(of-names '((n hN) (x hX)) '(imp (yb_bits n x) (obl_does P L (yb_const n x) G M (yb_bv n) x)) 'obl_doesConst1))

		(define int2 '((a hA) (b hB) (x hX) (y hY) (z hZ)))
		(define w64 (list 'w (num 64)))
		(define (at2 w) `(and (yb_at G a (yb_bv ,w) x) (yb_at G b (yb_bv ,w) y)))
		(theorem F obl_doesAdd1 ((P L G M class) (a b w x y z set))
			#"yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y -> pAdd x y = z /\ yb_bits w z -> obl_does P L (yb_add a b) G M (yb_bv w) z"
			(does 'obl_funAdd (int-op '(Lsyl anr anr) '(orld (Lsyl abp_int2Add (iand anl (Lsyl obl_remExact anr))))) `(Lsyl ,bits-nat anrr)))
		(theorem F pub obl_doesAdd((P L G M A B X Y Z class) (hA #"xSet A") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> pAdd X Y = Z /\ yb_bits u40 Z -> obl_does P L (yb_add A B) G M (yb_bv u40) Z"
			(of-names (cons w64 int2)
				`(imp ,(at2 'w) (imp (and (= (pAdd x y) z) (yb_bits w z)) (obl_does P L (yb_add a b) G M (yb_bv w) z))) 'obl_doesAdd1))
		(theorem F obl_doesSub1 ((P L G M class) (a b w x y z set))
			#"yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y -> pAdd z y = x /\ (yb_bits w x /\ yb_bits w z) -> obl_does P L (yb_sub a b) G M (yb_bv w) z"
			(does 'obl_funSub
				(int-op '(Lsyl anr anrr) '(orld (Lsyl abp_int2Sub (iand anl (Lsyl obl_remExact (iand anrl (Lsyl anl anrr))))))) `(Lsyl ,bits-nat (Lsyl anr anrr))))
		(theorem F pub obl_doesSub ((P L G M A B X Y Z class) (hA #"xSet A") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> pAdd Z Y = X /\ (yb_bits u40 X /\ yb_bits u40 Z) -> obl_does P L (yb_sub A B) G M (yb_bv u40) Z"
			(of-names (cons w64 int2)
				`(imp ,(at2 'w) (imp (and (= (pAdd z y) x) (and (yb_bits w x) (yb_bits w z))) (obl_does P L (yb_sub a b) G M (yb_bv w) z)))
				'obl_doesSub1))
		(theorem F obl_oneLt () #"T. -> paLT mz u1" (proof (by lia)))
		(theorem F obl_oneLe () #"T. -> ~ paLT u40 u1" (proof (by lia)))
		(theorem F obl_oneLt2 ((Z class)) #"Z = u1 -> paLT Z u2" (proof (by lia :cert ((0 1)))))
		(theorem F obl_zeroLt2 ((Z class)) #"Z = mz -> paLT Z u2" (proof (by lia :cert ((0 1)))))
		(theorem F obl_bitOf ((X Y Z class)) #"X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz -> yb_bits u1 Z"
			(let ((below (λ (n lt) `(iand (mpbird (Lsyl abpD_natC anr) (La1i ,(bkM-nat n))) (mpbird (La1i (ordLtCongR obl_pow1)) (Lsyl ,lt anr))))))
				`(iand (La1i (iani (iani ,(bkM-nat 1) (ax_mp tru obl_oneLt)) (ax_mp tru obl_oneLe)))
					(eor ,(below 1 'obl_oneLt2) ,(below 0 'obl_zeroLt2)))))
		(theorem F obl_opInt ((P L F G M X N Z class) (hN #"xSet N") (hZ #"xSet Z"))
			#"(X = pr (yb_bv N) Z /\ yb_bits N Z) /\ (yb_int2 F G N Z \/ yb_int1 F G N Z) -> yb_op P L F G M X M mz"
			(of-names '((n hN) (z hZ))
				'(imp (and (and (= X (pr (yb_bv n) z)) (yb_bits n z)) (or (yb_int2 F G n z) (yb_int1 F G n z))) (yb_op P L F G M X M (mz)))
				'abp_opInt))
		(theorem F obl_doesEq1 ((P L G M class) (a b w x y z set))
			#"yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y -> x = y /\ z = u1 \/ ~ x = y /\ z = mz -> obl_does P L (yb_eq a b) G M (yb_bv u1) z"
			(does 'obl_funEq `(Lsyl (obl_opInt ,(num 1) ,V) (iand (iand ,same (Lsyl obl_bitOf anr)) (orld (Lsyl abp_int2Eq Lid)))) `(Lsyl (Lsyl ,bits-nat obl_bitOf) anr)))
		(theorem F pub obl_doesEq ((P L G M A B X Y Z class) (hA #"xSet A") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz -> obl_does P L (yb_eq A B) G M (yb_bv u1) Z"
			(of-names (cons w64 int2)
				`(imp ,(at2 'w) (imp (or (and (= x y) (= z (u1))) (and (not (= x y)) (= z (mz)))) (obl_does P L (yb_eq a b) G M (yb_bv (u1)) z)))
				'obl_doesEq1))
		(theorem F obl_doesZext1 ((P L G M class) (a w x set)) #"yb_at G a (yb_bv w) x -> yb_bits w x -> obl_does P L (yb_zext w a) G M (yb_bv w) x"
			(does 'obl_funZext (int-op 'anr '(orrd (Lsyl abp_int1Zext (iand anl (Lsyl ordIrrefl (Lsyl (Lsyl anl anll) anr)))))) `(Lsyl ,bits-nat anr)))
		(theorem F pub obl_doesZext ((P L G M A X class) (hA #"xSet A") (hX #"xSet X"))
			#"yb_at G A (yb_bv u40) X -> yb_bits u40 X -> obl_does P L (yb_zext u40 A) G M (yb_bv u40) X"
			(of-names (list w64 '(a hA) '(x hX)) '(imp (yb_at G a (yb_bv w) x) (imp (yb_bits w x) (obl_does P L (yb_zext w a) G M (yb_bv w) x))) 'obl_doesZext1))
		(theorem F obl_doesShl1 ((P L G M class) (a k w x z set))
			#"yb_at G a (yb_bv w) x -> pMul x (pow2 k) = z /\ yb_bits w z -> obl_does P L (yb_shl k a) G M (yb_bv w) z"
			(does 'obl_funShl (int-op '(Lsyl anr anr) '(orrd (Lsyl abp_int1Shl (iand anl (Lsyl obl_remExact anr))))) `(Lsyl ,bits-nat anrr)))
		(theorem F pub obl_doesShl3((P L G M A X Z class) (hA #"xSet A") (hX #"xSet X") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ pNat X -> pMul u8 X = Z /\ yb_bits u40 Z -> obl_does P L (yb_shl (Tb1 u1) A) G M (yb_bv u40) Z"
			`(exp (sylc
				,(of-names (list w64 (list 'k (num 3)) '(a hA) '(x hX) '(z hZ))
					'(imp (yb_at G a (yb_bv w) x) (imp (and (= (pMul x (pow2 k)) z) (yb_bits w z)) (obl_does P L (yb_shl k a) G M (yb_bv w) z))) 'obl_doesShl1)
				anll (iand (Lsyl obl_shl3 (iand anlr anrl)) anrr))))

		(theorem F obl_doesWord1 ((P L G M class) (a s w set)) #"yb_at G a (yb_code s) w -> pNat w -> obl_does P L (code_ptr_word a) G M (yb_bv u40) w"
			(does 'obl_funWord '(Lsyl abp_opWord anl) 'anr))
		(theorem F pub obl_doesWord ((P L G M A S W class) (hA #"xSet A") (hS #"xSet S") (hW #"xSet W"))
			#"yb_at G A (yb_code S) W -> pNat W -> obl_does P L (code_ptr_word A) G M (yb_bv u40) W"
			(of-names '((a hA) (s hS) (w hW)) '(imp (yb_at G a (yb_code s) w) (imp (pNat w) (obl_does P L (code_ptr_word a) G M (yb_bv (u40)) w))) 'obl_doesWord1))
		(theorem F obl_doesCode1 ((P L G M class) (a s w k set))
			#"yb_at G a (yb_bv u40) w /\ pNat w -> yb_blockAt P L s w k -> obl_does P L (code_ptr_code s a) G M (yb_code s) w"
			(does 'obl_funCode '(Lsyl abp_opCode (iand anll anr)) 'anlr))
		(theorem F pub obl_doesCode ((P L G M A S W K class) (hA #"xSet A") (hS #"xSet S") (hW #"xSet W") (hK #"xSet K"))
			#"yb_at G A (yb_bv u40) W /\ pNat W -> yb_blockAt P L S W K -> obl_does P L (code_ptr_code S A) G M (yb_code S) W"
			(of-names '((a hA) (s hS) (w hW) (k hK))
				'(imp (and (yb_at G a (yb_bv (u40)) w) (pNat w)) (imp (yb_blockAt P L s w k) (obl_does P L (code_ptr_code s a) G M (yb_code s) w)))
				'obl_doesCode1))
		(theorem F obl_doesLoad1 ((P L G M class) (a k p x set))
			#"yb_at G a (yb_bv u40) p -> mem_raw_loadRel M p k x -> obl_does P L (mem_raw_load a k) G M (yb_bv (pMul u8 k)) x"
			(does 'obl_funLoad '(Lsyl abp_opLoad Lid) '(Lsyl (Lsyl anl (Lsyl anr (Lsyl anl anr))) anr)))
		(theorem F pub obl_doesLoad ((P L G M A N X Y class) (hA #"xSet A") (hN #"xSet N") (hX #"xSet X") (hY #"xSet Y"))
			#"yb_at G A (yb_bv u40) X -> mem_raw_loadRel M X N Y -> obl_does P L (mem_raw_load A N) G M (yb_bv (pMul u8 N)) Y"
			(of-names '((a hA) (k hN) (p hX) (x hY))
				'(imp (yb_at G a (yb_bv (u40)) p) (imp (mem_raw_loadRel M p k x) (obl_does P L (mem_raw_load a k) G M (yb_bv (pMul (u8) k)) x)))
				'obl_doesLoad1))
		(theorem F obl_doesStore1 ((P L G M M2 class) (a k b p x set))
			#"yb_at G a (yb_bv u40) p /\ yb_at G b (yb_bv (pMul u8 k)) x -> mem_raw_storeRel M p k x M2 -> abp_ybFunOp (mem_raw_store a k b) /\ yb_op P L (mem_raw_store a k b) G M mz M2 mz"
			'(exp (iand (La1i (ax_mp tru obl_funStore)) (Lsyl abp_opStore (iand anll (iand anlr anr))))))
		(theorem F pub obl_doesStore ((P L G M A N B X Y M2 class) (hA #"xSet A") (hN #"xSet N") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv (pMul u8 N)) Y -> mem_raw_storeRel M X N Y M2 -> abp_ybFunOp (mem_raw_store A N B) /\ yb_op P L (mem_raw_store A N B) G M mz M2 mz"
			(of-names '((a hA) (k hN) (b hB) (p hX) (x hY))
				'(imp (and (yb_at G a (yb_bv (u40)) p) (yb_at G b (yb_bv (pMul (u8) k)) x)) (imp (mem_raw_storeRel M p k x M2)
					(and (abp_ybFunOp (mem_raw_store a k b)) (yb_op P L (mem_raw_store a k b) G M (mz) M2 (mz)))))
				'obl_doesStore1))))
