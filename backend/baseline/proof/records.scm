# What the reader of the Lisp writes and the baseline compiler reads
(define-library (backend baseline proof records)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/records"))
		(import-unit F frontend/lisp/lower/proof/blocks:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)

		(def F blv_word ((O P J X class)) wff #"mem_raw_loadRel O (pAdd P (pMul u8 J)) u8 X")
		(def F blv_at ((P T class)) class #"pr P T")
		(def F blv_put ((I N A B C D V class)) class #"pr I (pr N (pr A (pr B (pr C (pr D V)))))")
		(def F blv_record ((O U R E V class) (dummy p t i n a b c d v set)) wff
			(flat #"E. p E. t (U = blv_at p t /\ V = blv_at (pAdd (pAdd p u40) (pMul u8 E)) (pAdd t (ms E)) /\
			E. i E. n E. a E. b E. c E. d E. v (R = blv_put i n a b c d v /\ (
			(blv_word O p mz i /\ blv_word O p u1 n) /\ (blv_word O p u2 E /\ blv_word O p (Tb1 u1) a) /\
			((blv_word O p u4 b /\ blv_word O p (Tb1 u2) c) /\ (blv_word O p (Tb0 (Tb1 u1)) d /\ blv_word O p (Tb1 (Tb1 u1)) v)))))"))
		(def F blv_item ((O U J X class) (dummy p t set)) wff #"E. p E. t (U = blv_at p t /\ blv_word O p (pAdd u8 J) X)")
		(def F blv_zeros ((O U J E class) (dummy k set)) wff #"A. k (paLT k E -> blv_item O U (pAdd J k) mz)")
		(def F blv_row ((A J E class) (dummy i k t w set)) wff #"A. i A. w (pr i w e. A -> E. k (paLT k E /\ i = pAdd J k)) /\ A. k (paLT k E -> E. t A. w (pr (pAdd J k) w e. A <-> w = t))")
		(def F blv_names ((O U F A J E class) (dummy k x set)) wff #"blv_row A J E /\ A. k (paLT k E -> E. x (blv_item O U (pAdd F k) x /\ pr (pAdd J k) x e. A))")
		(def F blv_isFew ((X class)) wff #"pNat X /\ ~ paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))) X")
		(def F blv_isMany ((X class)) wff #"pNat X /\ paLT X u8000000")
		(def F blv_isName ((X class)) wff #"pNat X /\ ~ paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) X")
		(def F blv_mostNames () class #"Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))")
		(def F blv_mostBlocks () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u1))))))))))))))))")
		(def F blv_most () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))))))))))))))))")
		(def F blv_small ((N T class)) wff #"~ paLT blv_mostBlocks N /\ ~ paLT blv_most T")
		(def F blv_up () class #"Tb1 (Tb0 (Tb1 u4))")
		(def F blv_width ((N class)) wff #"pNat N /\ (paLT mz N /\ ~ paLT u40 N)")
		(def F blv_kind ((H T X class) (dummy n s set)) wff #"E. n (T = yb_bv n /\ (X = n /\ blv_width n)) \/ (E. s T = yb_code s /\ X = mz \/ (H = blv_up /\ T = yo_any) /\ X = u8000000000000000)")
		(def F blv_op ((P H G X F R T class) (dummy a b c n m k s x set)) wff
			(flat #"E. n E. k ((F = yb_const n k /\ yb_bits n k) /\ (R = blv_put (pAdd H u1) n X mz mz mz k /\ T = yb_bv n)) \/
			E. b E. s E. k (F = yb_addr b /\ (pr b (pr s k) e. P /\ (R = blv_put (pAdd H u2) mz X b mz mz mz /\ T = yb_code s))) \/
			E. a E. b E. n ((pr a (yb_bv n) e. G /\ pr b (yb_bv n) e. G) /\ (
			F = yb_add a b /\ (R = blv_put (pAdd H (Tb1 u1)) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_sub a b /\ (R = blv_put (pAdd H u4) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_mul a b /\ (R = blv_put (pAdd H (Tb1 (Tb1 (Tb1 u2)))) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_eq a b /\ (R = blv_put (pAdd H (Tb1 u2)) mz X a b mz mz /\ T = yb_bv u1) \/
			F = yb_ltu a b /\ (R = blv_put (pAdd H (Tb0 (Tb1 u1))) mz X a b mz mz /\ T = yb_bv u1) \/
			F = yb_divu a b /\ (R = blv_put (pAdd H (Tb0 (Tb0 (Tb0 (Tb1 u1))))) mz X a b mz mz /\ T = yb_bv n) \/
			F = yb_remu a b /\ (R = blv_put (pAdd H (Tb1 (Tb0 (Tb0 (Tb1 u1))))) mz X a b mz mz /\ T = yb_bv n))) \/
			E. a E. b E. n (((pr a (yb_bv n) e. G /\ pr b (yb_bv n) e. G) /\ yb_wide n) /\ (
			F = yb_and a b /\ (R = blv_put (pAdd H (Tb0 (Tb1 (Tb0 (Tb1 u1))))) mz X a b mz mz /\ T = yb_bv n) \/
			F = yb_or a b /\ (R = blv_put (pAdd H (Tb1 (Tb1 (Tb0 (Tb1 u1))))) mz X a b mz mz /\ T = yb_bv n) \/
			F = yb_xor a b /\ (R = blv_put (pAdd H (Tb0 (Tb0 (Tb1 (Tb1 u1))))) mz X a b mz mz /\ T = yb_bv n) \/
			F = yb_shlBy a b /\ (R = blv_put (pAdd H (Tb1 (Tb0 (Tb1 (Tb1 u1))))) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_lshrBy a b /\ (R = blv_put (pAdd H (Tb0 (Tb1 (Tb1 (Tb1 u1))))) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_ashrBy a b /\ (R = blv_put (pAdd H (Tb1 (Tb1 (Tb1 (Tb1 u1))))) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_lts a b /\ (R = blv_put (pAdd H (Tb1 u10)) n X a b mz mz /\ T = yb_bv u1) \/
			F = yb_divs a b /\ (R = blv_put (pAdd H (Tb1 (Tb1 u8))) n X a b mz mz /\ T = yb_bv n) \/
			F = yb_rems a b /\ (R = blv_put (pAdd H (Tb0 (Tb0 (Tb1 u4)))) n X a b mz mz /\ T = yb_bv n))) \/
			E. a E. k E. n ((F = yb_ashr k a /\ (pr a (yb_bv n) e. G /\ yb_wide n)) /\ (R = blv_put (pAdd H u20) n X a mz mz k /\ T = yb_bv n)) \/
			E. a ((F = yb_sext u40 a /\ pr a (yb_bv u20) e. G) /\ (R = blv_put (pAdd H (Tb0 (Tb1 u8))) u40 X a mz mz mz /\ T = yb_bv u40)) \/
			E. a E. m E. n (pr a (yb_bv m) e. G /\ (
			(F = yb_zext n a /\ blv_width n) /\ (R = blv_put (pAdd H (Tb1 (Tb1 u1))) n X a mz mz mz /\ T = yb_bv n) \/
			(F = yb_trunc n a /\ blv_width n) /\ (R = blv_put (pAdd H u8) n X a mz mz mz /\ T = yb_bv n) \/
			F = yb_shl n a /\ (R = blv_put (pAdd H (Tb1 u4)) m X a mz mz n /\ T = yb_bv m) \/
			F = yb_lshr n a /\ (R = blv_put (pAdd H (Tb0 (Tb1 u2))) mz X a mz mz n /\ T = yb_bv m))) \/
			E. a (pr a (yb_bv u40) e. G /\ (
			E. k ((F = mem_raw_load a k /\ mem_raw_size k) /\ (R = blv_put (pAdd H (Tb1 (Tb0 (Tb1 u1)))) k X a mz mz mz /\ T = yb_bv (pMul u8 k))) \/
			F = linux_amd64_mmap a /\ (R = blv_put (pAdd H (Tb0 (Tb1 u4))) mz X a mz mz mz /\ T = yb_bv u40) \/
			E. b E. c ((pr b (yb_bv u40) e. G /\ pr c (yb_bv u40) e. G) /\ (
			F = linux_amd64_read a b c /\ (R = blv_put (pAdd H u10) mz X a b c mz /\ T = yb_bv u40) \/
			F = linux_amd64_write a b c /\ (R = blv_put (pAdd H (Tb1 u8)) mz X a b c mz /\ T = yb_bv u40))))) \/
			H = mz /\ (
			E. a E. s (F = code_ptr_word a /\ (pr a (yb_code s) e. G /\ (R = blv_put (Tb1 (Tb1 u2)) mz X a mz mz mz /\ T = yb_bv u40))) \/
			E. a E. s (F = code_ptr_code s a /\ (pr a (yb_bv u40) e. G /\ (R = blv_put (Tb0 (Tb0 (Tb1 u1))) mz X a mz mz mz /\ T = yb_code s)))) \/
			H = blv_up /\ (
			E. a (F = yo_toAny a /\ ((pr a yo_any e. G \/ E. s pr a (yb_code s) e. G) /\
			(R = blv_put (pAdd H (Tb1 (Tb1 u2))) mz X a mz mz mz /\ T = yo_any))) \/
			F = yo_refEmpty /\ (R = blv_put (Tb0 (Tb1 (Tb0 (Tb1 u4)))) mz X mz mz mz mz /\ T = yo_any) \/
			E. a (pr a yo_any e. G /\ (
			E. s (F = yo_cast s a /\ (R = blv_put (pAdd H (Tb0 (Tb0 (Tb1 u1)))) mz X a mz mz mz /\ T = yb_code s)) \/
			E. b (pr b yo_any e. G /\ (F = yo_eq a b /\ (R = blv_put (pAdd H (Tb1 u2)) mz X a b mz mz /\ T = yb_bv u1))) \/
			E. b (pr b (yb_bv u40) e. G /\ (
			F = yo_readSlot a b /\ (R = blv_put (Tb1 (Tb1 (Tb0 (Tb1 u4)))) mz X a b mz mz /\ T = yo_any) \/
			E. k ((F = yo_readOctets k a b /\ mem_raw_size k) /\ (R = blv_put (Tb1 (Tb0 (Tb1 (Tb1 u4)))) k X a b mz mz /\ T = yb_bv (pMul u8 k))))))))"))
		(def F blv_do ((H G F R class) (dummy a b c k set)) wff
			(flat #"E. a (pr a (yb_bv u40) e. G /\ (
			E. b E. k ((F = mem_raw_store a k b /\ mem_raw_size k) /\ (pr b (yb_bv (pMul u8 k)) e. G /\ R = blv_put (pAdd H (Tb0 (Tb1 (Tb1 u1)))) k mz a b mz mz)) \/
			E. b (F = mem_raw_forget a b /\ (pr b (yb_bv u40) e. G /\ R = blv_put (pAdd H (Tb1 (Tb1 (Tb1 u1)))) mz mz a b mz mz)))) \/
			H = blv_up /\ E. a E. b E. c ((pr a yo_any e. G /\ pr b (yb_bv u40) e. G) /\ (
			F = yo_writeSlot a b c /\ (pr c yo_any e. G /\ R = blv_put (Tb0 (Tb0 (Tb1 (Tb1 u4)))) mz mz a b c mz) \/
			E. k ((F = yo_writeOctets k a b c /\ mem_raw_size k) /\ (pr c (yb_bv (pMul u8 k)) e. G /\ R = blv_put (Tb0 (Tb1 (Tb1 (Tb1 u4)))) k mz a b c mz))))"))
		(def F blv_goes ((G A S E class) (dummy p x t set)) wff #"(blv_isFew E /\ blv_row S u1 E) /\ A. p A. x A. t (pr p x e. A /\ pr p t e. S -> pr x t e. G)")
		(def F blv_blockGoes ((P G B A E class) (dummy s k set)) wff #"E. s E. k (pr B (pr s k) e. P /\ blv_goes G A s E)")
		(def F blv_end ((O P U H G K V class) (dummy a b c d e j k m s x y set)) wff
			(flat #"E. a E. b E. e ((K = yb_jump b a /\ blv_blockGoes P G b a e) /\
			(blv_record O U (blv_put (pAdd H (Tb0 (Tb0 (Tb1 u2)))) mz mz b mz mz mz) e V /\ blv_names O U mz a u1 e)) \/
			E. a E. c E. s E. e ((K = yb_jumpInd c a /\ (pr c (yb_code s) e. G /\ blv_goes G a s e)) /\
			(blv_record O U (blv_put (pAdd H (Tb1 (Tb0 (Tb1 u2)))) mz mz c mz mz mz) e V /\ blv_names O U mz a u1 e)) \/
			E. c (K = linux_amd64_exit c /\ (pr c (yb_bv u40) e. G /\ blv_record O U (blv_put (pAdd H (Tb0 (Tb1 (Tb1 u2)))) mz mz c mz mz mz) mz V)) \/
			H = blv_up /\ E. x E. y E. j E. a E. c E. d E. e E. m ((K = yo_new x y j a c d /\ (pr x (yb_bv u40) e. G /\ pr y (yb_bv u40) e. G)) /\
			((blv_blockGoes P G j a (ms e) /\ (blv_blockGoes P G c d m /\ E. s E. k (pr j (pr s k) e. P /\ pr u1 yo_any e. s))) /\
			(blv_record O U (blv_put (Tb1 (Tb1 (Tb1 (Tb1 u4)))) mz x y j c e) (pAdd e m) V /\
			(blv_names O U mz a u2 e /\ blv_names O U e d u1 m))))"))
		(def F blv_isBody ((U G K V class)) class #"pr (pr U G) (pr K V)")
		(def F blv_bodyRule ((O P H class) (dummy i y u v w g k j x f r t set)) class
			(flat #"relationClass i y (
			E. u E. g E. k E. v (blv_end O P u H g k v /\ y = blv_isBody u g k v) \/
			E. u E. g E. x E. f E. k E. v E. w E. r E. t ((((blv_isName x /\ blv_op P H g x f r t) /\ blv_record O u r mz w) /\ blv_isBody w (yb_set g x t) k v e. i) /\
			y = blv_isBody u g (yb_let x f k) v) \/
			E. u E. g E. f E. k E. v E. w E. r (((blv_do H g f r /\ blv_record O u r mz w) /\ blv_isBody w g k v e. i) /\ y = blv_isBody u g (yb_do f k) v) \/
			E. u E. g E. x E. k E. j E. v E. w E. t (((pr x (yb_bv u1) e. g /\
			blv_record O u (blv_put (pAdd H (Tb1 (Tb1 u4))) mz mz x mz mz mz) mz w) /\ (blv_isBody w g k t e. i /\ blv_isBody t g j v e. i)) /\
			y = blv_isBody u g (yb_branch x k j) v))"))
		(def F blv_block ((O P H U B V class) (dummy s k e j t x w set)) wff
			(flat #"E. s E. k E. e E. w (
			(A. x (pr B x e. P <-> x = pr s k) /\ (blv_record O U (blv_put H mz mz B mz mz mz) e w /\ (blv_isFew e /\ blv_row s u1 e))) /\
			(A. j A. t (paLT j e /\ pr (ms j) t e. s -> E. x (blv_item O U j x /\ blv_kind H t x)) /\ sx_ind (blv_bodyRule O P H) (blv_isBody w s k V)))"))
		(def F blv_blocksRule ((O P H class) (dummy i y u v w b d set)) class
			(flat #"relationClass i y (
			E. u y = pr (pr u mz) u \/
			E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_block O P H u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v))"))
		(def F blv_blocks ((O P H N U V class) (dummy d k w set)) wff
			(flat #"E. w blv_record O U (blv_put H mz mz mz mz mz mz) mz w /\
			E. d (A. k (pr k mz e. d <-> paLT k N) /\ sx_ind (blv_blocksRule O P H) (pr (pr U d) V))"))
		(def F blv_slot ((O Y L U S X V class) (dummy a b d e n p r s t y z set)) wff
			(flat #"E. a (lz_small Y X a /\ blv_record O U (blv_put (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u2))))) mz mz mz S mz a) mz V) \/
			E. b E. d E. y E. z (((paLT b S /\ pr b y e. L) /\ (paLT d S /\ pr d z e. L)) /\ (
			X = lm_pair y z /\ blv_record O U (blv_put (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u2))))) mz mz b S d u1) mz V \/
			X = lp_typed y z /\ blv_record O U (blv_put (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u2))))) mz mz b S d (Tb1 (Tb1 u1))) mz V)) \/
			E. s E. n E. e E. r E. p E. t (((X = lp_bytes s /\ bytes_seq s n) /\ (pAdd n r = pMul u8 e /\ (paLT mz r /\ ~ paLT u8 r))) /\
			((U = blv_at p t /\ blv_record O U (blv_put (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) mz mz mz S mz n) e V) /\
			(bytes_slice O (pAdd p u40) n = s /\ bytes_slice O (pAdd (pAdd p u40) n) r = seq_rep mz r)))"))
		(def F blv_slotsRule ((O Y L N class) (dummy i y u v w s x set)) class
			(flat #"relationClass i y (
			E. u y = pr (pr u N) u \/
			E. u E. s E. v E. w E. x (((~ s = N /\ (pr s x e. L /\ blv_slot O Y L u s x w)) /\ pr (pr w (ms s)) v e. i) /\ y = pr (pr u s) v))"))
		(def F blv_slots ((O Y L N U V class)) wff #"sx_ind (blv_slotsRule O Y L N) (pr (pr U mz) V)")
		(def F blv_count ((Q X class) (dummy r n set)) wff #"E. r E. n (Q = ll_count r n /\ ((pNat n /\ (r = mz \/ r = u1)) /\ X = pAdd (pMul u2 n) r))")
		(def F blv_groupRule ((O C R X N Z class) (dummy i y u v w j q b a m set)) class
			(flat #"relationClass i y (
			E. u y = pr (pr u Z) u \/
			E. u E. j E. v E. w E. q E. b E. a E. m (((~ j = Z /\ pr j (pr q b) e. R) /\ ((pr b a e. C /\ blv_count q m) /\
			(blv_record O u (blv_put (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) mz mz a X (ms j) m) N w /\ blv_zeros O u mz N))) /\ pr (pr w (ms j)) v e. i /\
			y = pr (pr u j) v))"))
		(def F blv_lispOp ((O C L N U F V class) (dummy a b g i j m q r s w x e c set)) wff
			(flat #"E. c E. s (F = ll_const c /\ (pr s c e. L /\ blv_record O U (blv_put (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) mz N s mz mz mz) mz V)) \/
			E. g E. i E. j (F = ll_var g i j /\ (blv_record O U (blv_put (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) mz N g j mz mz) i V /\ blv_zeros O U mz i)) \/
			E. x (F = ll_isFalse x /\ blv_record O U (blv_put (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u2))))) mz N x mz mz mz) mz V) \/
			E. q E. b E. g E. a E. m (F = ll_closure q b g /\ ((pr b a e. C /\ blv_count q m) /\
			(blv_record O U (blv_put (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))) mz N a g mz m) N V /\ blv_zeros O U mz N))) \/
			E. r E. g E. m E. w (F = ll_rec r g /\ ((blv_row r mz m /\ (blv_record O U (blv_put (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) mz N g mz mz m) N w /\ blv_zeros O U mz N)) /\
			sx_ind (blv_groupRule O C r N (ms N) m) (pr (pr w mz) V))) \/
			E. g E. x (F = ll_bind g x /\ (blv_record O U (blv_put (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) mz N g x mz mz) N V /\ blv_zeros O U mz N)) \/
			E. b E. x E. a E. e (F = ll_frame b x /\ (pr b a e. C /\ (blv_record O U (blv_put (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz N a mz mz e) (pAdd e N) V /\
			(blv_names O U mz x u1 e /\ blv_zeros O U e N))))"))
		(def F blv_argsRule ((O U E class) (dummy i y j l x set)) class
			(flat #"relationClass i y (
			y = pr E mz \/ E. j E. l E. x (((~ j = E /\ blv_item O U j x) /\ pr (ms j) l e. i) /\ y = pr j (pr x l)))"))
		(def F blv_args ((O U E L class)) wff #"sx_ind (blv_argsRule O U E) (pr mz L)")
		(def F blv_isCode ((U N K V class)) class #"pr (pr U N) (pr K V)")
		(def F blv_codeRule ((O C L class) (dummy i y u v w n k j x f l e set)) class
			(flat #"relationClass i y (
			E. u E. n E. f E. k E. v E. w ((blv_lispOp O C L n u f w /\ blv_isCode w (ms n) k v e. i) /\ y = blv_isCode u n (yb_let n f k) v) \/
			E. u E. n E. x E. k E. j E. v E. w E. e ((blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x mz mz mz) mz w /\
			(blv_isCode w n k e e. i /\ blv_isCode e n j v e. i)) /\ y = blv_isCode u n (yb_branch x k j) v) \/
			E. u E. n E. k E. x E. v (blv_record O u (blv_put (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz k x mz mz) mz v /\ y = blv_isCode u n (ll_return k x) v) \/
			E. u E. n E. x E. l E. k E. e E. v ((blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz x k mz e) (pAdd e n) v /\
			(blv_args O u e l /\ blv_zeros O u e n)) /\ y = blv_isCode u n (ll_apply x l k) v))"))
		(def F blv_code ((O C L U N K V class)) wff #"sx_ind (blv_codeRule O C L) (blv_isCode U N K V)")
		(def F blv_lambdaTypes () class #"yb_types (ll_entry mz mz)")
		(def F blv_frameTypes ((N class) (dummy i t set)) class
			(flat #"relationClass i t (paLT i N /\
			((i = u1 /\ t = ll_env \/ i = u2 /\ t = ll_cont) \/ (~ i = u1 /\ ~ i = u2) /\ t = ll_value))"))
		(def F blv_codeBlock ((O W C L U B V class) (dummy a k e w set)) wff
			(flat #"E. a E. k E. w (pr B a e. C /\ (
			(pr B (pr blv_lambdaTypes k) e. W /\ blv_record O U (blv_put (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u2))))) mz mz a mz mz mz) mz w) /\ blv_code O C L w u2 k V \/
			E. e ((pr B (pr (blv_frameTypes (pAdd e (Tb1 u1))) k) e. W /\
			(blv_record O U (blv_put (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u2))))) mz mz a mz mz mz) e w /\ blv_zeros O U mz e)) /\ blv_code O C L w (pAdd e (Tb1 u1)) k V)))"))
		(def F blv_codeBlocksRule ((O W C L class) (dummy i y u v w b d set)) class
			(flat #"relationClass i y (
			E. u y = pr (pr u mz) u \/
			E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_codeBlock O W C L u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v))"))
		(def F blv_codeBlocks ((O W C L D U V class)) wff #"sx_ind (blv_codeBlocksRule O W C L) (pr (pr U D) V)")
		(def F blv_header ((O N R class)) wff
			(flat #"(blv_word O mz mz u1 /\ (blv_word O mz u1 N /\ blv_word O mz u2 R)) /\
			(blv_word O mz (Tb1 u1) mz /\ (blv_word O mz u4 mz /\ (blv_word O mz (Tb1 u2) mz /\ (blv_word O mz (Tb0 (Tb1 u1)) mz /\ blv_word O mz (Tb1 (Tb1 u1)) mz))))"))
		(def F blv_runtime ((P class)) wff #"(lz_hasRuntime P /\ lz_hasLinux P) /\ blv_row P mz lz_runtimeBlocks")
		(def F blv_started ((P class)) class "yb_set P lz_runtimeBlocks (pr (sxd_from1 (sxd_cons (yb_bv u40) mz)) lzb_1)")
		(def F blv_numbers ((W C N class) (dummy b c q k set)) wff
			(flat #"(A. b (E. q pr b q e. C <-> E. k pr b k e. W) /\ A. b A. q A. k (pr b q e. C /\ pr b k e. C -> q = k)) /\
			(A. b A. c A. q (pr b q e. C /\ pr c q e. C -> b = c) /\ A. q (E. b pr b q e. C <-> paLT lz_runtimeBlocks q /\ paLT q N))"))
		(def F blv_spells ((O K R P class) (dummy n t h set)) wff
			(flat #"E. n E. t ((blv_header O n R /\ (blv_small n t /\ blv_row P mz n)) /\
			E. h ((R = mz /\ h = mz \/ R = u1 /\ h = blv_up) /\ blv_blocks O P h n (blv_at u40 mz) (blv_at K t)))"))
		(def F blv_spellsLisp ((O K W class) (dummy n t p s y c l u v w x b d k set)) wff
			(flat #"E. n E. t E. p E. s E. y E. c E. l E. u E. v E. w E. x E. b E. d (
			((blv_header O n u2 /\ blv_small n t) /\ (blv_runtime p /\ blv_numbers W c n)) /\
			((lz_namesOf y /\ (lz_slotsOf l /\ (blv_row l mz s /\ ~ paLT s lz_knownSlots))) /\ (pr mz b e. c /\ A. k (pr k mz e. d <-> E. x pr k x e. W))) /\
			(blv_blocks O (blv_started p) blv_up lz_runtimeBlocks (blv_at u40 mz) u /\ blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u2))))) mz mz lz_runtimeBlocks mz mz s) mz v) /\
			((blv_slots O y l s v w /\ blv_record O w (blv_put (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) mz mz b mz mz mz) mz x) /\ blv_codeBlocks O W c l d x (blv_at K t)))"))
		(def F blv_bottom ((P class)) class #"pr mz P")
		(def F blv_objects ((P class)) class #"pr u1 P")
		(def F blv_lisp ((W class)) class #"pr u2 W")
		(def F blv_records ((M I N X class) (dummy o p set)) wff
			(flat #"E. o ((bytes_seq o N /\ bytes_slice M I N = o) /\
			(E. p (X = blv_bottom p /\ blv_spells o N mz p) \/ (E. p (X = blv_objects p /\ blv_spells o N u1 p) \/ E. p (X = blv_lisp p /\ blv_spellsLisp o N p))))"))
		(def F blv_isLambda ((W B class) (dummy k set)) wff #"E. k pr B (pr blv_lambdaTypes k) e. W")
		(def F blv_isFrame ((W B N class) (dummy k set)) wff #"~ paLT N (Tb1 u1) /\ E. k pr B (pr (blv_frameTypes N) k) e. W")
		(def F blv_closes ((W Q B class) (dummy r n set)) wff #"blv_isLambda W B /\ E. r E. n (Q = ll_count r n /\ ((r = mz \/ r = u1) /\ blv_isMany n))")
		(def F blv_fits ((W G F T class) (dummy a b c e g i j m p q r t x set)) wff
			(flat #"E. c (F = ll_const c /\ T = ll_value) \/
			E. g E. i E. j (F = ll_var g i j /\ ((pr g ll_env e. G /\ (blv_isFew i /\ blv_isMany j)) /\ T = ll_value)) \/
			E. x (F = ll_isFalse x /\ (pr x ll_value e. G /\ T = yb_bv u1)) \/
			E. q E. b E. g (F = ll_closure q b g /\ ((pr g ll_env e. G /\ blv_closes W q b) /\ T = ll_value)) \/
			E. r E. g (F = ll_rec r g /\ ((pr g ll_env e. G /\ (E. m (blv_isMany m /\ blv_row r mz m) /\ A. j A. q A. b (pr j (pr q b) e. r -> blv_closes W q b))) /\
			T = ll_env)) \/
			E. g E. x (F = ll_bind g x /\ ((pr g ll_env e. G /\ pr x ll_value e. G) /\ T = ll_env)) \/
			E. b E. a E. e (F = ll_frame b a /\ (((blv_isFew e /\ blv_row a u1 e) /\ (blv_isFrame W b (ms e) /\
			A. p A. x A. t (pr p x e. a /\ pr p t e. blv_frameTypes (ms e) -> pr x t e. G))) /\ T = ll_cont))"))
		(def F blv_valuesRule ((G class) (dummy i y n l x set)) class
			(flat #"relationClass i y (
			y = pr mz mz \/ E. n E. l E. x ((pr n l e. i /\ pr x ll_value e. G) /\ y = pr (ms n) (pr x l)))"))
		(def F blv_values ((G N L class)) wff #"sx_ind (blv_valuesRule G) (pr N L)")
		(def F blv_isFine ((N G K class)) class #"pr (pr N G) K")
		(def F blv_fineRule ((W class) (dummy i y n g f k j t x l e set)) class
			(flat #"relationClass i y (
			E. n E. g E. f E. k E. t (((paLT n blv_mostNames /\ blv_fits W g f t) /\ blv_isFine (ms n) (yb_set g n t) k e. i) /\ y = blv_isFine n g (yb_let n f k)) \/
			E. n E. g E. x E. k E. j ((pr x (yb_bv u1) e. g /\ (blv_isFine n g k e. i /\ blv_isFine n g j e. i)) /\ y = blv_isFine n g (yb_branch x k j)) \/
			E. n E. g E. k E. x ((pr k ll_cont e. g /\ pr x ll_value e. g) /\ y = blv_isFine n g (ll_return k x)) \/
			E. n E. g E. x E. l E. k E. e (((pr k ll_cont e. g /\ pr x ll_value e. g) /\ (blv_isFew e /\ blv_values g e l)) /\ y = blv_isFine n g (ll_apply x l k)))"))
		(def F blv_fine ((W N G K class)) wff #"sx_ind (blv_fineRule W) (blv_isFine N G K)")
		(def F blv_validLisp ((W class) (dummy b n s k t j set)) wff
			(flat #"(blv_isLambda W mz /\ A. b A. t A. j (pr b t e. W /\ pr b j e. W -> t = j)) /\
			A. b A. s A. k (pr b (pr s k) e. W ->
			s = blv_lambdaTypes /\ blv_fine W u2 s k \/ E. n ((~ paLT n (Tb1 u1) /\ blv_isFew n) /\ (s = blv_frameTypes n /\ blv_fine W n s k)))"))
		(def F blv_valid ((X class) (dummy w set)) wff #"A. w (X = blv_lisp w -> blv_validLisp w)")
	))
