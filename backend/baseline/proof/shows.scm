# What the items to come mean: the table of the ops of rank 0, and the bodies and blocks that the items are, with their code in the ELF
(define-library (backend baseline proof shows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend baseline proof items) wits ind-one ind-none)
		(prefix (only (backend baseline proof labels) F) backend/baseline/proof/labels:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shows"))
		(import-unit F backend/baseline/proof/labels:F)
		(define str string-append)

		# --The items of rank 0
		(def F blt_opTrunc () class "u8")
		(def F blt_opCode () class "Tb0 (Tb0 (Tb1 u1))")
		(def F blt_opForget () class "Tb1 (Tb1 (Tb1 u1))")
		(def F blt_opRead () class "u10")
		(def F blt_opWrite () class "Tb1 u8")
		(def F blt_isName ((X class)) wff #"sx_isNat X /\ bls_isName (natv X)")
		(def F blt_isWidth ((N class)) wff #"(pNat N /\ ~ N = mz) /\ ~ paLT u40 N")
		(def F blt_isSize ((N class)) wff #"N = u1 \/ N = u8")
		(def F blt_none ((I N B V G W class) (dummy m k set)) wff (flat #"E. m E. k (((sx_isNat m /\ natv m = N) /\ sx_isNat k) /\ (
			I = blc_op_const /\ ((blt_isWidth N /\ natv k = V) /\ (G = sx_bConst m k /\ W = N)) \/
			I = blc_op_addr /\ (natv k = B /\ (G = sx_bAddr k /\ W = mz))))"))
		(def F blt_unary ((D I N V Y G W class) (dummy m k t set)) wff (flat #"E. m E. k (((sx_isNat m /\ natv m = N) /\ (sx_isNat k /\ natv k = V)) /\ (
			I = blc_op_zext /\ (blt_isWidth N /\ (G = sx_bZext m Y /\ W = N)) \/ (
			I = blt_opTrunc /\ (blt_isWidth N /\ (G = sx_bTrunc m Y /\ W = N)) \/ (
			I = blc_op_shl /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (G = sx_bShl m k Y /\ W = N)) \/ (
			I = blc_op_lshr /\ (pr (natv Y) W e. D /\ G = sx_bLshr k Y) \/ (
			I = blc_op_ashr /\ ((yb_wide N /\ pr (natv Y) N e. D) /\ (G = sx_bAshr m k Y /\ W = N)) \/ (
			I = blc_op_sext /\ ((N = u40 /\ pr (natv Y) u20 e. D) /\ (G = sx_bSext m Y /\ W = N)) \/ (
			I = blc_op_to_word /\ (G = sx_bWord Y /\ W = u40) \/ (
			I = blt_opCode /\ (E. t (sx_isList sxt_BTy t /\ G = sx_bCode t Y) /\ W = mz) \/ (
			I = blc_op_load /\ (blt_isSize N /\ (G = sx_bLoad Y m /\ W = pMul u8 N)) \/
			I = blc_op_mmap /\ (G = sx_bMmap Y /\ W = u40)))))))))))"))
		(def F blt_binary ((D I N Y X G W class) (dummy m set)) wff (flat #"E. m ((sx_isNat m /\ natv m = N) /\ (
			I = blc_op_add /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (G = sx_bAdd m Y X /\ W = N)) \/ (
			I = blc_op_sub /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (G = sx_bSub m Y X /\ W = N)) \/ (
			I = blc_op_mul /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (G = sx_bMul m Y X /\ W = N)) \/ (
			I = blc_op_divu /\ (pr (natv Y) W e. D /\ G = sx_bDivu Y X) \/ (
			I = blc_op_remu /\ (pr (natv Y) W e. D /\ G = sx_bRemu Y X) \/ (
			(yb_wide W /\ pr (natv Y) W e. D) /\ (I = blc_op_and /\ G = sx_bAnd Y X \/ (I = blc_op_or /\ G = sx_bOr Y X \/ I = blc_op_xor /\ G = sx_bXor Y X)) \/ (
			(yb_wide N /\ pr (natv Y) N e. D) /\ (W = N /\ (I = blc_op_shl_by /\ G = sx_bShlBy m Y X \/ (I = blc_op_lshr_by /\ G = sx_bLshrBy m Y X \/
				(I = blc_op_ashr_by /\ G = sx_bAshrBy m Y X \/ (I = blc_op_divs /\ G = sx_bDivs m Y X \/ I = blc_op_rems /\ G = sx_bRems m Y X)))) \/
				I = blc_op_lts /\ (G = sx_bLts m Y X /\ W = u1)) \/ (
			I = blc_op_eq /\ (G = sx_bEq Y X /\ W = u1) \/
			I = blc_op_ltu /\ (G = sx_bLtu Y X /\ W = u1))))))))))"))
		(def F blt_ternary ((I Y X U G W class)) wff #"(I = blt_opRead /\ G = sx_bRead Y X U \/ I = blt_opWrite /\ G = sx_bWrite Y X U) /\ W = u40")
		(def F blt_let ((D F X G W class) (dummy i n b c d v y x u set)) wff
			(flat #"E. i E. n E. b E. c E. d E. v ((F = blt_put i n (natv X) b c d v /\ blt_isName X) /\ (
			blt_none i n b v G W \/ E. y ((blt_isName y /\ natv y = b) /\ (
				blt_unary D i n v y G W \/ E. x ((blt_isName x /\ natv x = c) /\ (
					blt_binary D i n y x G W \/ E. u ((blt_isName u /\ natv u = d) /\ blt_ternary i y x u G W)))))))"))
		(def F blt_do ((F G class) (dummy i n a d v m y x set)) wff
			(flat #"E. i E. n E. a E. d E. v E. m E. y E. x (((F = blt_put i n a (natv y) (natv x) d v /\
			(blt_isName y /\ blt_isName x)) /\ (sx_isNat m /\ natv m = n)) /\
			(i = blc_op_store /\ (blt_isSize n /\ G = sx_bStore y m x) \/ i = blt_opForget /\ G = sx_bForget y x))"))
		(def F blt_branch ((F X class) (dummy n a c d v set)) wff #"blt_isName X /\ E. n E. a E. c E. d E. v F = blt_put blc_op_branch n a (natv X) c d v")
		(def F blt_starts ((F B class) (dummy n a c d v set)) wff "E. n E. a E. c E. d E. v F = blt_put blc_op_block n a B c d v")
		(def F blt_opens ((F class) (dummy i r x set)) wff
			(flat #"E. i E. r E. x (F = pr (pr i r) x /\ (i = blc_op_block \/ (i = blc_any_block \/ (i = blc_op_start \/ (~ paLT i blc_op_program /\ ~ paLT blc_op_rest i)))))"))
		(def F blt_names ((E X S class) (dummy b x c set)) wff (flat #"(sx_isList sxt_Nat S /\ natv (list_len S) = E) /\
			A. b A. x A. c (S = list_append b (sx_Cons x c) -> pr (natv (list_len b)) (natv x) e. X /\ blt_isName x)"))
		(def F blt_end ((F E X T class) (dummy i n a b c d v m s set)) wff
			(flat #"E. i E. n E. a E. b E. c E. d E. v E. m ((F = blt_put i n a b c d v /\ (sx_isNat m /\ natv m = b)) /\ (
			E. s ((blt_names E X s /\ paLT E blc_names) /\ (i = blc_op_jump /\ T = sx_bJump m s \/ i = blc_op_jump_indirect /\ (bls_isName b /\ T = sx_bJumpInd m s))) \/
			i = blc_op_exit /\ (bls_isName b /\ T = sx_bExit m)))"))
		(def F blt_kind ((T X class) (dummy n s set)) wff
			#"E. n (T = sx_bBv n /\ (blt_isWidth X /\ natv n = X \/ X = blc_any_type /\ natv n = u40)) \/ E. s (T = sx_bCodeOf s /\ X = mz)")
		(def F blt_widthOf ((X W class)) wff
			#"~ paLT u40 X /\ W = X \/ (X = blc_any_type /\ W = u40 \/ (paLT u40 X /\ ~ X = blc_any_type) /\ W = Tb1 u20)")
		(def F blr_single ((Y class) (dummy x z w set)) wff #"A. x A. z A. w (pr x z e. Y /\ pr x w e. Y -> z = w)")
		(def F blt_params ((T E X D class) (dummy b t c x w n set)) wff
			(flat #"((sx_isList sxt_BTy T /\ natv (list_len T) = E) /\ A. b A. t A. c (T = list_append b (sx_Cons t c) ->
			E. x E. w ((pr (natv (list_len b)) x e. X /\ (blt_kind t x /\ blt_widthOf x w)) /\ pr (ms (natv (list_len b))) w e. D))) /\
			(pr mz mz e. D /\ (A. n ((pNat n /\ paLT E n) -> pr n mz e. D) /\ blr_single D))"))

		# --The bodies and the blocks
		(def F blt_text ((V Ls X I J class)) wff #"((pNat I /\ pNat J) /\ sx_isList abs_ins X) /\ abl_text V J (ab_puts X Ls sx_Nil) I mz")
		(def F blt_jcc ((J U class)) class "sx_Cons (sx_iRaw (sx_Cons (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))) (sx_Cons J sx_Nil))) (sx_Cons (sx_iQuad U) sx_Nil)")
		(def F blt_fork ((V Ls X J I C N class) (dummy m u set)) wff
			#"E. m E. u ((blt_text V Ls X I m /\ blt_text V Ls (blt_jcc J u) m C) /\ (sx_isNat u /\ pAdd C (natv u) = N))")
		(def F blt_is ((Q S D Y R I X Rn J class)) class "pr (pr (pr Q (pr S (pr D Y))) (pr R I)) (pr X (pr Rn J))")
		(def F blt_block ((F K T class) (dummy z o set)) class #"{z | E. o (blt_starts F o /\ z = pr o (pr K T))}")
		(define end-is #"(blt_end f e x t /\ ((sx_isNat p /\ natv p = pAdd Z b) /\ blt_text V Ls (bl_end s t Ls p) a b))")
		(define end-made "blt_is mz s d h (pr (blt_with f e x) r) a (pr t mz) r b")
		(define none-made "blt_is u1 s d h r a mz r a")
		(define rows
			(flat (str #"E. s E. d E. h E. f E. e E. x E. r E. a E. b E. t E. p (" end-is #" /\ y = " end-made #") \/ (
			E. s E. d E. h E. f E. e E. x E. r E. a E. b E. t E. g E. n E. o E. w E. c E. j (((blt_is mz (bl_after s n o) (yb_set d (natv n) w) h r c (pr t g) j b e. i /\
				(blt_let d f n o w /\ bl_fuse n o t = sx_Z)) /\ blt_text V Ls (bl_op s o) a c) /\ y = blt_is mz s d h (pr (blt_with f e x) r) a (pr (sx_bLet n o t) g) j b) \/ (
			E. s E. d E. h E. f E. e E. x E. r E. a E. b E. t E. g E. o E. c E. j (((blt_is mz s d h r c (pr t g) j b e. i /\ blt_do f o) /\ blt_text V Ls (bl_op s o) a c) /\
				y = blt_is mz s d h (pr (blt_with f e x) r) a (pr (sx_bDo o t) g) j b) \/ (
			E. s E. d E. h E. f E. e E. x E. r E. a E. b E. t E. g E. n E. c E. j E. k E. l E. m E. p E. q E. u E. v (
				((blt_is mz s d h r c (pr t g) j k e. i /\ (blt_is u1 s d h j k q l m e. i /\ blt_is mz s d h l m (pr u v) p b e. i)) /\ blt_branch f n) /\
				(blt_fork V Ls (bl_test s (sx_bWord n)) (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) a c m /\
					y = blt_is mz s d h (pr (blt_with f e x) r) a (pr (sx_bBranch n t u) (blm_and g (blm_and q v))) p b)) \/ (
			E. s E. d E. h E. f E. e E. x E. r E. a E. b E. t E. g E. n E. o E. w E. j E. u (
				(blt_is u2 (pr s (pr n o)) d h r a (pr (sx_bLet n o (sx_bBranch n t u)) g) j b e. i /\ (blt_let d f n o w /\ ~ bl_fuse n o (sx_bBranch n t u) = sx_Z)) /\
				y = blt_is mz s d h (pr (blt_with f e x) r) a (pr (sx_bLet n o (sx_bBranch n t u)) g) j b) \/ (
			E. s E. d E. h E. z E. r E. a E. b E. t E. g E. n E. o E. c E. j E. k E. l E. m E. p E. q E. u E. v (
				((blt_is mz (bl_set s n (sx_pConst (sx_B1 sx_Z))) (yb_set d (natv n) u1) h r c (pr t g) j k e. i /\
					(blt_is u1 s d h j k q l m e. i /\ blt_is mz (bl_set s n (sx_pConst sx_Z)) (yb_set d (natv n) u1) h l m (pr u v) p b e. i)) /\
					(blt_branch z n /\ ~ bl_fuse n o (sx_bBranch n t u) = sx_Z)) /\
				(blt_fork V Ls (bl_test s o) (bl_fuse n o (sx_bBranch n t u)) a c m /\
					y = blt_is u2 (pr s (pr n o)) d h (pr (blt_with z mz mz) r) a (pr (sx_bLet n o (sx_bBranch n t u)) (blm_and g (blm_and q v))) p b)) \/ (
			E. s E. d E. h E. f E. r E. a E. b E. c E. j E. k E. q E. x ((blt_is q s d k c a x j b e. i /\ (pr (pr h (pr f r)) (pr k c) e. Rr /\ (q = u1 <-> blt_opens f))) /\ y = blt_is q s d h (pr f r) a x j b) \/ (
			E. s E. d E. h E. r E. a (pNat a /\ y = " none-made #") \/
			E. s E. d E. h E. f E. e E. x E. r E. a E. b E. t E. g E. n E. c E. j E. k E. l E. m E. v (
				((blt_is mz (bl_enter k) l v r a (pr t g) j c e. i /\ blt_is u1 s d h j c m n b e. i) /\ ((E. o (blt_starts f o /\ blt_address Ls o (pAdd Z a)) /\ blt_params k e x l) /\
					pr (pr h (blt_with f e x)) v e. En)) /\ y = blt_is u1 s d h (pr (blt_with f e x) r) a (blm_and (blt_block f k t) (blm_and g m)) n b))))))))")))
		(def F blt_showsRule ((V Ls Z Rr En class) (dummy i y s d h f e x r a b t g n o w c j k l m p q u v z set)) class (str "relationClass i y (" rows ")"))
		(def F blt_shows ((V Ls Z Rr En X class)) wff "sx_ind (blt_showsRule V Ls Z Rr En) X")
		(def F local blt_showsRow ((V Ls Z Rr En class) (i y set) (dummy s d h f e x r a b t g n o w c j k l m p q u v z set)) wff rows)
		(theorem F blt_showsRowC ((V Ls Z Rr En class) (i y j z set)) #"i = j /\ y = z -> (blt_showsRow V Ls Z Rr En i y <-> blt_showsRow V Ls Z Rr En j z)" (proof (by congr)))
		(theorem F blt_showsAt ((V Ls Z Rr En class) (i y set)) #"iterEdge i y (blt_showsRule V Ls Z Rr En) <-> blt_showsRow V Ls Z Rr En i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24)
				`(!! relationAt i1 y1 @ exp @ Lsyl blt_showsRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		# that `blt_is Q s d h R a X r b` is a set, from that for R and X
		(define (made q r x) (pS (pS (pS (num q) 'xSetS 'xSetS 'xSetS) r 'xSetS) x 'xSetS 'xSetS))
		(define (deep n p) (if (= n 0) p `(orrd ,(deep (- n 1) p))))
		(theorem F blt_noneShows ((V Ls Z Rr En class) (i y set) (bound s d h r a set)) (str #"pNat a /\ y = " none-made " -> blt_showsRow V Ls Z Rr En i y")
			(named (deep 7 `(orld ,(ex '(s d h r a) 'Lid)))))
		(theorem F pub blt_showsNone ((V Ls Z Rr En class) (bound s d h r a set)) (str "pNat a -> blt_shows V Ls Z Rr En (" none-made ")")
			`(Lmpd (La1i ,(made 1 'xSetS (num 0)))
				(!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i blt_showsAt) (Lsyl (!! blt_noneShows s d h r a) Lid)))))))
		(theorem F blt_endShows ((V Ls Z Rr En class) (i y set) (bound s d h f e x r a b t p set)) (str end-is #" /\ y = " end-made " -> blt_showsRow V Ls Z Rr En i y")
			(named `(orld ,(ex '(s d h f e x r a b t p) 'Lid))))
		(theorem F pub blt_showsEnd ((V Ls Z Rr En class) (bound s d h f e x r a b t p set)) (str end-is " -> blt_shows V Ls Z Rr En (" end-made ")")
			`(Lmpd (La1i ,(made 0 '(xSetP (xSetP xSetS (xSetP xSetS xSetS)) xSetS) `(xSetP xSetS ,(num 0))))
				(!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i blt_showsAt) (Lsyl (!! blt_endShows s d h f e x r a b t p) Lid)))))))

		# --What the items cost
		(define sum-rows #"y = pr mz mz \/ E. f E. r E. v E. w (((pr r w e. i /\ pr f v e. C) /\ (pNat v /\ pNat w)) /\ y = pr (pr f r) (pAdd v w))")
		(def F blt_sumRule ((C class) (dummy i y f r v w set)) class (str "relationClass i y (" sum-rows ")"))
		(def F blt_sum ((C R N class)) wff "sx_ind (blt_sumRule C) (pr R N)")
		(def F local blt_sumRow ((C class) (i y set) (dummy f r v w set)) wff sum-rows)
		(theorem F blt_sumRowC ((C class) (i y j z set)) #"i = j /\ y = z -> (blt_sumRow C i y <-> blt_sumRow C j z)" (proof (by congr)))
		(theorem F blt_sumAt ((C class) (i y set)) #"iterEdge i y (blt_sumRule C) <-> blt_sumRow C i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl blt_sumRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blt_sumNoneRow ((C class) (i y set)) "y = pr mz mz -> blt_sumRow C i y" (named 'orl))
		(theorem F pub blt_sumNone ((C class)) "blt_sum C mz mz" `(ax_mp tru ,(ind-none 'blt_sumAt (pS (num 0) (num 0)) 'blt_sumNoneRow)))
		(theorem F blt_sumMoreRow ((C class) (i y set) (bound f r v w set)) #"((pr r w e. i /\ pr f v e. C) /\ (pNat v /\ pNat w)) /\ y = pr (pr f r) (pAdd v w) -> blt_sumRow C i y"
			(named `(orrd ,(ex '(f r v w) 'Lid))))
		(theorem F pub blt_sumMore ((C class) (bound f r v w set)) #"(blt_sum C r w /\ pr f v e. C) /\ (pNat v /\ pNat w) -> blt_sum C (pr f r) (pAdd v w)"
			(ind-one 'blt_sumAt '(xSetP (xSetP xSetS xSetS) blm_addSet) '(Lsyl anl anl)
				`(Lsyl (!! blt_sumMoreRow f r v w) (iand (iand (iand (Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)) (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(Lsyl anr anl)))))
	))
