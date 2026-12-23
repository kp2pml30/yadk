# Bodies without a step of the program, and those that the lowering refuses
(define-library (backend object proof nones)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(backend object proof simtac)
		(prefix (only (backend object proof effects) F) backend/object/proof/effects:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/nones"))
		(import-unit F backend/object/proof/effects:F)
		(define let-none (pth (at 1 1) 'anr 'anl))
		(theorem F pub obl_noLet ((P D Q L f O class) (x k set) (bound h0 n0 g0 v2 n2 i2 e2 set) (hO #"xSet O") (yod #"yod_op f = O")
				(nv #"yo_op Q O h0 n0 g0 v2 i2 n2 e2 -> v2 = mz")) #"obl_sims P D Q L (sx_oLet x f k)"
			`(ax_mp tru ,(sim-let 'hO '(La1i yod) `(sylc absurd ,let-none (Lsyl nv ,(let-op 1))))))
		(theorem F pub obl_noDo ((P D Q L f O class) (k set) (bound h0 n0 g0 v2 n2 i2 e2 set) (hO #"xSet O") (yod #"yod_op f = O")
				(nv #"yo_op Q O h0 n0 g0 v2 i2 n2 e2 -> ~ v2 = mz")) #"obl_sims P D Q L (sx_oDo f k)"
			`(ax_mp tru ,(sim-do 'hO '(La1i yod) `(sylc absurd (Lsyl nv ,(let-op 1)) ,let-none))))
		(define fits-are (states-of 0 'anl 'anl 'anr))
		(define (refused p) `(sylc absurd (La1i obq_neFT) (mEqTrd (La1i (ax_mp no Teqcom)) ,(fst p))))
		(theorem F pub obl_refusedLet ((P D Q L f class) (x k set) (no #"ol_fits_op f = sx_False")) #"obl_sims P D Q L (sx_oLet x f k)"
			`(ax_mp tru ,(sims (refused `(Lsyl obl_ifThen ,(snd `(Lsyl obl_ifNot (mEqTrd (opsSym (Lsyl obq_fitsLet ,(typed 0))) ,fits-are))))))))
		(theorem F pub obl_refusedDo ((P D Q L f class) (k set) (no #"ol_fits_op f = sx_False")) #"obl_sims P D Q L (sx_oDo f k)"
			`(ax_mp tru ,(sims (refused `(Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_fitsDo ,(typed 0))) ,fits-are))))))

		# A value is a pair, of a type with the set T
		(define (value t p) `(mpbird (noteqd (Lsyl Teqeq1 ,p)) (La1i (xPairNe ,t))))
		(define bv (pS (num 0) V))
		(define code (pS (num 1) V))
		(define any-ty (pS (num 2) (num 0)))
		(theorem F obl_bvValue ((N X V class) (bound n set)) #"pNat N -> V = pr (yb_bv N) X -> ~ V = mz"
			`(!! opsUseNat n Lid (exp ,(value bv `(mEqTrd anr (sylc xPairEq (sylc xPairEq ,same (opsSym (Lsyl anrr anl))) ,same))))))
		(define (tagged by names p) (named `(exp (Lmpd ,(fst `(Lmpd anr (Lsyl ,by anl))) ,(elim names p)))))
		(theorem F pub obl_intValue ((P F H M G V H2 M2 E X class)) #"F = pr u1 X -> yo_op P F H M G V H2 M2 E -> ~ V = mz"
			(tagged 'obp_opIntE '(n1 z1) (value bv (pth 'anr 'anl 'anl))))
		(theorem F pub obl_sysValue ((P F H M G V H2 M2 E X class)) #"F = pr u4 X -> yo_op P F H M G V H2 M2 E -> ~ V = mz"
			(tagged 'obp_opSysE '(n1 c1 r1) (value (pS (num 0) (num 64)) (pth 'anr 'anl 'anr))))
		(define (by inv names p) `(Lmpd ,(fst `(!! ,inv . ,names)) ,(elim names p)))
		(theorem F pub obl_constValue ((P H M G V H2 M2 E class) (n x set)) #"yo_op P (yb_const n x) H M G V H2 M2 E -> ~ V = mz"
			(value bv (pth 'obp_opConstE 'anl 'anr)))
		(theorem F pub obl_addrValue ((P H M G V H2 M2 E class) (b set)) #"yo_op P (yb_addr b) H M G V H2 M2 E -> ~ V = mz"
			(by 'obp_opAddrE '(s1 k1) (value code 'anrr)))
		(theorem F pub obl_emptyValue ((P H M G V H2 M2 E class)) #"yo_op P yo_refEmpty H M G V H2 M2 E -> ~ V = mz" (value any-ty (fst 'obp_opEmptyE)))
		(theorem F pub obl_toAnyValue ((P H M G V H2 M2 E class) (a set)) #"yo_op P (yo_toAny a) H M G V H2 M2 E -> ~ V = mz"
			`(Lmpd ,(fst '(!! obp_opToAnyE x1 s1 b1)) (eord ,(elim '(x1) (value any-ty 'anrr)) ,(elim '(s1 b1) (value any-ty 'anrr)))))
		(theorem F pub obl_castValue ((P H M G V H2 M2 E class) (s a set)) #"yo_op P (yo_cast s a) H M G V H2 M2 E -> ~ V = mz"
			(by 'obp_opCastE '(b1) (value code 'anrr)))
		(theorem F pub obl_eqValue ((P H M G V H2 M2 E class) (a c set)) #"yo_op P (yo_eq a c) H M G V H2 M2 E -> ~ V = mz"
			(by 'obp_opEqE '(x1 y1 z1) (value (pS (num 0) (num 1)) (pth 'anr 'anr 'anr 'anl))))
		(define bounds '(o1 k1 r1 b1 s1 d1 p1 x1))
		(theorem F pub obl_getValue ((P H M G V H2 M2 E class) (a i set)) #"yo_op P (yo_readSlot a i) H M G V H2 M2 E -> ~ V = mz"
			(by 'obp_opReadSlotE bounds (value any-ty (pth 'anr 'anr 'anr 'anr))))
		(define (sized rel is) (mps 'obl_bvValue `(Lsyl obl_bitsNat ,(pth rel 'anl 'anl)) is))
		(theorem F pub obl_loadValue ((P H M G V H2 M2 E class) (n a i set)) #"yo_op P (yo_readOctets n a i) H M G V H2 M2 E -> ~ V = mz"
			(named (by 'obp_opReadOctetsE bounds (sized (pth 'anr 'anr 'anr 'anl) (pth 'anr 'anr 'anr 'anr)))))
		(theorem F pub obl_setNone ((P H M G V H2 M2 E class) (a i c set)) #"yo_op P (yo_writeSlot a i c) H M G V H2 M2 E -> V = mz"
			(pth `(!! obp_opWriteSlotE . ,bounds) 'anr 'anl))
		(theorem F pub obl_storeNone ((P H M G V H2 M2 E class) (n a i c set)) #"yo_op P (yo_writeOctets n a i c) H M G V H2 M2 E -> V = mz"
			(pth `(!! obp_opWriteOctetsE ,@bounds e1) 'anr 'anl))
		(define (raw by) `(Lsyl ,by ,(fst (mps '(! obl_memDown P P) same 'Lid))))
		(theorem F pub obl_rawLoadValue ((P H M G V H2 M2 E class) (a k set)) #"yo_op P (mem_raw_load a k) H M G V H2 M2 E -> ~ V = mz"
			(named `(Lmpd ,(snd (raw `(!! obl_loadOf p1 x1 ,V ,V))) ,(elim '(p1 x1) (sized (pth 'anr 'anl 'anr) 'anrr)))))
		(theorem F pub obl_rawStoreNone ((P H M G V H2 M2 E class) (a k b set)) #"yo_op P (mem_raw_store a k b) H M G V H2 M2 E -> V = mz"
			(named (pth (raw `(!! obl_storeOf p1 x1 ,V ,V ,V)) 'anl 'anl)))
		(theorem F pub obl_rawForgetNone ((P H M G V H2 M2 E class) (a b set)) #"yo_op P (mem_raw_forget a b) H M G V H2 M2 E -> V = mz"
			(named (pth (raw `(!! obl_forgetOf p1 x1 ,V ,V)) 'anl 'anl)))
		))
