# abp_kOp from the facts that its definition has per form of op: the choice of the disjunct and the witnesses
(define-library (backend amd64-bootstrap proof sx opkb)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-bootstrap proof top) F) backend/amd64-bootstrap/proof/top:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/opkb"))
		(import-unit F backend/amd64-bootstrap/proof/top:F)
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(define (s . xs) (apply string-append xs))
		# a witness, a set whose value is the class A
		(theorem F pub abs_klExI ((A class) (bound x set) (P (wff x)) (q wff) (h #"x = A -> (P <-> q)")) #"ws_isSet A -> q -> E. x P"
			'(Lcom12 @ !! eximd x @ Lcom12 @ bi2d h))
		(theorem F pub abs_klO2 ((P L W Q X F T D V class)) #"abp_kOp2 P L W Q X F T D V -> abp_kOp P L W Q X F T D V" '(Lsyl orl orl))
		(theorem F pub abs_klO1 ((P L W Q X F T D V class)) #"abp_kOp1 W Q X F T D V -> abp_kOp P L W Q X F T D V" '(Lsyl orl orr))
		(theorem F pub abs_klOM ((P L W Q X F T D V class)) #"abp_kOpM W Q X F D V -> abp_kOp P L W Q X F T D V" 'orr)
		# the definitions with their bound variables written out
		(theorem F pub abs_klU2 ((P L W Q X F T D V class) (bound n c b w s k y z set))
			#"
  (E. n E. c (F = yb_const n c /\ ((D = Tb1 u8 /\ V = yb_bv n) /\
     (abp_kMovI W Q c /\ abp_kPut W (pAdd Q (Tb0 (Tb1 u2))) X))) \/
   E. b E. w E. s E. k (F = yb_addr b /\ (((pr b w e. L /\ pr b (pr s k) e. P) /\ (D = Tb1 (Tb1 u2) /\ V = yb_code s)) /\
     (abp_kPush32 W Q w /\ abp_kPop W (pAdd Q (Tb1 u2)) X)))) \/
  (E. y E. z E. n (F = yb_add y z /\ (((pr y (yb_bv n) e. T /\ V = yb_bv n) /\ (paLT mz n /\ ~ paLT u40 n)) /\
     ((abp_kGet W Q y /\ abp_kAdd W (pAdd Q (Tb1 (Tb1 u1))) z) /\ abp_kTail W Q (Tb0 (Tb1 (Tb1 u1))) X n D))) \/
   E. y E. z E. n (F = yb_sub y z /\ (((pr y (yb_bv n) e. T /\ V = yb_bv n) /\ (paLT mz n /\ ~ paLT u40 n)) /\
     ((abp_kGet W Q y /\ abp_kSub W (pAdd Q (Tb1 (Tb1 u1))) z) /\ abp_kTail W Q (Tb0 (Tb1 (Tb1 u1))) X n D)))) \/
  (E. y E. z (F = yb_eq y z /\ ((D = Tb1 (Tb1 (Tb0 (Tb1 u1))) /\ V = yb_bv u1) /\
     ((abp_kGet W Q y /\ abp_kCmp W (pAdd Q (Tb1 (Tb1 u1))) z) /\
      ((abp_kSete W (pAdd Q (Tb0 (Tb1 (Tb1 u1)))) /\ abp_cMovzx W (pAdd Q (Tb1 u8))) /\
       abp_kPut W (pAdd Q (Tb0 (Tb0 (Tb1 u2)))) X)))) \/
   E. y E. z (F = yb_ltu y z /\ ((D = Tb1 (Tb1 (Tb0 (Tb1 u1))) /\ V = yb_bv u1) /\
     ((abp_kGet W Q y /\ abp_kCmp W (pAdd Q (Tb1 (Tb1 u1))) z) /\
      ((abp_kSetb W (pAdd Q (Tb0 (Tb1 (Tb1 u1)))) /\ abp_cMovzx W (pAdd Q (Tb1 u8))) /\
       abp_kPut W (pAdd Q (Tb0 (Tb0 (Tb1 u2)))) X)))))
 -> abp_kOp2 P L W Q X F T D V"
			'Lid)
		(theorem F pub abs_klU1 ((W Q X F T D V class) (bound n k s y set))
			#"
  ((E. n E. y (F = yb_zext n y /\ (V = yb_bv n /\ abp_kMove W Q X y D)) \/
    E. y (F = code_ptr_word y /\ (V = yb_bv u40 /\ abp_kMove W Q X y D))) \/
   (E. s E. y (F = code_ptr_code s y /\ (V = yb_code s /\ abp_kMove W Q X y D)) \/
    E. n E. y (F = yb_trunc n y /\ ((V = yb_bv n /\ (paLT mz n /\ ~ paLT u40 n)) /\
      (abp_kGet W Q y /\ abp_kTail W Q (Tb1 (Tb1 u1)) X n D))))) \/
  (E. k E. y E. n (F = yb_shl k y /\ (((pr y (yb_bv n) e. T /\ V = yb_bv n) /\ (paLT mz n /\ ~ paLT u40 n)) /\
     (paLT k u40 /\ ((abp_kGet W Q y /\ abp_kShl W (pAdd Q (Tb1 (Tb1 u1))) k) /\ abp_kTail W Q (Tb1 (Tb1 u2)) X n D) \/
      (pNat k /\ ~ paLT k u40) /\ abp_kZero W Q X D))) \/
   E. k E. y (F = yb_lshr k y /\ (A. n (pr y (yb_bv n) e. T -> V = yb_bv n) /\
     (paLT k u40 /\ ((abp_kGet W Q y /\ abp_kShr W (pAdd Q (Tb1 (Tb1 u1))) k) /\ abp_kTail W Q (Tb1 (Tb1 u2)) X u40 D) \/
      (pNat k /\ ~ paLT k u40) /\ abp_kZero W Q X D))))
 -> abp_kOp1 W Q X F T D V"
			'Lid)
		(theorem F pub abs_klUM ((W Q X F D V class) (bound a n y v f set))
			#"
  ((E. y (F = mem_raw_load y u1 /\ ((D = Tb1 u8 /\ V = yb_bv u8) /\
      ((abp_kGet W Q y /\ abp_cMovzxInd W (pAdd Q (Tb1 (Tb1 u1)))) /\ abp_kPut W (pAdd Q (Tb0 (Tb1 u2))) X))) \/
    E. y (F = mem_raw_load y u8 /\ ((D = u10 /\ V = yb_bv u40) /\
      ((abp_kGet W Q y /\ abp_kPushInd W (pAdd Q (Tb1 (Tb1 u1)))) /\ abp_kPop W (pAdd Q (Tb0 (Tb1 u2))) X)))) \/
   (E. y E. v (F = mem_raw_store y u1 v /\ (D = Tb1 (Tb1 (Tb1 u1)) /\
      ((abp_kGet W Q y /\ abp_kMovCl W (pAdd Q (Tb1 (Tb1 u1))) v) /\ abp_cStoreCl W (pAdd Q (Tb1 (Tb0 (Tb1 u1))))))) \/
    E. y E. v (F = mem_raw_store y u8 v /\ (D = u10 /\
      ((abp_kGet W Q y /\ abp_kPush W (pAdd Q (Tb1 (Tb1 u1))) v) /\ abp_kPopInd W (pAdd Q (Tb1 (Tb0 (Tb1 u1))))))))) \/
  ((E. a E. n (F = mem_raw_forget a n /\ (D = Tb1 u1 /\ (abp_kPush8 W Q mz /\ abp_cPopRax W (pAdd Q u2)))) \/
    E. f E. a E. n (F = linux_amd64_read f a n /\ ((D = Tb1 u10 /\ V = yb_bv u40) /\ abp_kCall W Q X f a n mz))) \/
   (E. f E. a E. n (F = linux_amd64_write f a n /\ ((D = Tb1 u10 /\ V = yb_bv u40) /\ abp_kCall W Q X f a n u1)) \/
    E. n (F = linux_amd64_mmap n /\ ((D = Tb1 (Tb0 (Tb1 u4)) /\ V = yb_bv u40) /\ abp_kMmap W Q X n))))
 -> abp_kOpM W Q X F D V"
			'Lid)))
