# What runs without the code in memory runs with it, to the same place and registers, and keeps the code
(define-library (backend amd64-bootstrap proof data)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth named)
		(prefix (only (model linux elf) F) model/linux/elf:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:))
	(export F out)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/data"))
		(import-unit F model/linux/elf:F)
		(import-unit F model/yair/bottom/example:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define iff-refl '(La1i Lbiid))
		(define edge '(bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)))
		(define win '(Lsyl seq_winCong anl))

		(def F abp_back ((K N D class) (dummy i b set)) class
			#"relationClass i b (seq_win u400000 N i /\ bytes_at K i b \/ ~ seq_win u400000 N i /\ bytes_at D i b)")
		(theorem F pub abp_dataAt ((K N class) (i b set)) #"bytes_at (elf_data K N) i b <-> bytes_at K i b /\ ~ seq_win u400000 N i"
			`(!! relationAt x y (exp (aneqd ,edge (noteqd ,win)))))
		(theorem F abp_dataIn ((K N A W class) (i j set) (bound b k set))
			#"mem_raw_readable (elf_data K N) A W /\ (word_below W j /\ pAdd A j = i) -> ~ seq_win u400000 N i"
			`(Lmpd (sylc (!! seq_total b) (Lsyl (bi1i seq_bytes) anl) ,(pth 'anr 'anl))
				(Lcom12 (!! eex b (Lcom12 (exp (Lmpd (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt k)) anr))
					(Lcom12 (!! eex k (Lcom12 (exp (mpbid (noteqd (Lsyl seq_winCong (Lsyl (bi1i mSetEq) (mEqTrd (opsSym ,(pth 'anr 'anl)) ,(pth 'anl 'anl 'anr 'anr)))))
						(Lsyl anr (Lsyl (bi1i abp_dataAt) ,(pth 'anr 'anr)))))))))))))))
		(theorem F pub abp_dataWin ((K N A W class) (i set)) #"mem_raw_readable (elf_data K N) A W /\ seq_win A W i -> ~ seq_win u400000 N i"
			'(imp (Lcom12 (!! eex j (Lcom12 (exp (!! abp_dataIn b k)))))))

		# 2 memories with the same octets from A on, at each place J of the W
		(theorem F abp_sliceSame ((G wff) (S T A W class) (bound t i b j set)
				(h #"G /\ (word_below W i /\ pAdd A i = j) -> (bytes_at S j b <-> bytes_at T j b)"))
			#"G -> bytes_slice S A W = bytes_slice T A W"
			`(!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (seq_guardIff (La1i anl) (La1i anl) (exp (aneqd ,iff-refl
				(!! exeqd j (seq_guardIff (La1i anl) (La1i anl) (exp (aneqd ,iff-refl (Lsyl h (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr) anr)))))))))))))))
		(theorem F abp_dataSlice ((K N A W class)) #"mem_raw_readable (elf_data K N) A W -> bytes_slice K A W = bytes_slice (elf_data K N) A W"
			'(!! abp_sliceSame t i b j (Lsyl bicom (bitrd (La1i abp_dataAt) (Lsyl bian2 (!! abp_dataIn b2 k2))))))
		(theorem F abp_dataRead ((K N A W class)) #"mem_raw_readable (elf_data K N) A W -> mem_raw_readable K A W"
			'(mpbird (Lsyl xSeqC abp_dataSlice) Lid))
		(theorem F pub abp_dataLoad ((K N A W X class)) #"mem_raw_loadRel (elf_data K N) A W X -> mem_raw_loadRel K A W X"
			`(iand (iand ,(pth 'anl 'anl) (Lsyl abp_dataRead ,(pth 'anl 'anr)))
				(iand ,(pth 'anr 'anl) (mEqTrd (Lsyl abp_dataSlice ,(pth 'anl 'anr)) ,(pth 'anr 'anr)))))

		# And what lies outside of the code can be used without it
		(theorem F abp_dataBit ((K N class) (t set) (bound i e set))
			#"t ec. elf_data K N -> E. i E. e (zOp i e t /\ (bytes_at K i e /\ ~ seq_win u400000 N i))"
			'(bi1i relationBit))
		(theorem F abp_dataSet ((N class) (k set)) #"xSet (elf_data k N)"
			`(ax_mp (ax_gen (Lsyl ,(binds 'eex '(i e) `(Lsyl (bi1i mMember) (sylc bsAtMember anl (Lsyl anl anr)))) (!! abp_dataBit i e))) (!! bsSep s t)))
		(theorem F abp_winOf ((A W class) (i set) (bound j set)) #"word_below W j /\ pAdd A j = i -> seq_win A W i" '(!! iex j))
		(theorem F abp_dataSpecJ ((N A W class) (i x set))
			#"(seq_win A W i -> ~ seq_win u400000 N i) -> i =s x -> (seq_win A W x -> ~ seq_win u400000 N x)"
			'(exp @ mpbid (imeqd (Lsyl seq_winCong anr) (noteqd (Lsyl seq_winCong anr))) anl))
		(theorem F abp_dataSpec ((N A W class) (bound i set) (x set))
			#"A. i (seq_win A W i -> ~ seq_win u400000 N i) -> seq_win A W x -> ~ seq_win u400000 N x"
			'(Lsyl (eex Lid) (Lmpd (La1i ax_6) (Lsyl exim (alimi abp_dataSpecJ)))))
		(theorem F abp_dataHas ((K N A W D class) (bound i set))
			#"D = elf_data K N /\ A. i (seq_win A W i -> ~ seq_win u400000 N i) -> bytes_slice D A W = bytes_slice K A W"
			`(mEqTrd (Lsyl xSliceC anl) (Lsyl (!! abp_sliceSame t j b x (bitrd (La1i abp_dataAt)
				(Lsyl bian2 (Lmpd (Lsyl (!! abp_winOf j) anr) (Lsyl (!! abp_dataSpec i) anl))))) anr)))
		(theorem F abp_dataHasRead ((K N A W D class) (bound i set))
			#"(D = elf_data K N /\ A. i (seq_win A W i -> ~ seq_win u400000 N i)) /\ mem_raw_readable K A W -> mem_raw_readable D A W"
			'(mpbird (Lsyl xSeqC (Lsyl (!! abp_dataHas i) anl)) anr))
		(theorem F abp_dataHasLoad ((K N A W X D class) (bound i set))
			#"(D = elf_data K N /\ A. i (seq_win A W i -> ~ seq_win u400000 N i)) /\ mem_raw_loadRel K A W X -> mem_raw_loadRel D A W X"
			`(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl (!! abp_dataHasRead i) (iand anl ,(pth 'anr 'anl 'anr))))
				(iand ,(pth 'anr 'anr 'anl) (mEqTrd (Lsyl (!! abp_dataHas i) anl) ,(pth 'anr 'anr 'anr)))))
		(theorem F abp_elfDataC ((K M N class)) #"K = M -> elf_data K N = elf_data M N" (proof (by congr)))
		(theorem F abp_dataInsC ((V P R K M Q S D class)) #"K = M -> (cpu_ins V P R K Q S D <-> cpu_ins V P R M Q S D)" (proof (by congr)))
		(theorem F abp_dataRun ((G wff) (V P R N class) (k set) (bound d q s m set) (h #"G /\ d = elf_data k N -> E. q E. s E. m cpu_ins V P R d q s m"))
			#"G -> E. q E. s E. m cpu_ins V P R (elf_data k N) q s m"
			`(!! opsUse d (La1i abp_dataSet) (Lmpd h ,(binds 'eximd '(q s m) `(exp (mpbid (Lsyl abp_dataInsC ,(pth 'anl 'anr)) anr))))))

		(theorem F abp_backAt ((K N D class) (i b set))
			#"bytes_at (abp_back K N D) i b <-> seq_win u400000 N i /\ bytes_at K i b \/ ~ seq_win u400000 N i /\ bytes_at D i b"
			`(!! relationAt x y (exp (oreqd (aneqd ,win ,edge) (aneqd (noteqd ,win) ,edge)))))
		(theorem F abp_backIn ((K N D class) (i b set)) #"seq_win u400000 N i -> (bytes_at (abp_back K N D) i b <-> bytes_at K i b)"
			'(bitrd (La1i abp_backAt) abp_orYes))
		(theorem F abp_backOut ((K N D class) (i b set)) #"~ seq_win u400000 N i -> (bytes_at (abp_back K N D) i b <-> bytes_at D i b)"
			'(bitrd (La1i abp_backAt) abp_orNot))
		(theorem F abp_backImage ((K N D class)) #"elf_image (abp_back K N D) N = elf_image K N"
			'(ax_mp tru (!! abp_sliceSame t i b j (Lsyl abp_backIn (Lsyl (!! iex i) anr)))))
		(theorem F abp_backWrite ((K N A W L D class) (i b set) (bound j set))
			#"mem_raw_readable (elf_data K N) A W /\ D = seq_write (elf_data K N) A L W -> (bytes_at (abp_back K N D) i b <-> bytes_at (seq_write K A L W) i b)"
			`(casesda
				(bitrd (Lsyl abp_backIn anr) (Lsyl bicom (Lsyl seq_writeOut (Lmpd anr (con2d (exp (Lsyl abp_dataWin (iand ,(pth 'anl 'anl 'anl) anr))))))))
				(bitrd (Lsyl abp_backOut anr) (bitrd (Lsyl xEdgeC ,(pth 'anl 'anr)) (bitrd (La1i (!! seq_writeAt j)) (bitrd
					(oreqd ,iff-refl (aneqd ,iff-refl (bitrd (La1i abp_dataAt) (Lsyl bian2 anr)))) (La1i (bicom (!! seq_writeAt j)))))))))
		(theorem F abp_dataPut ((K N A W X D class)) #"mem_raw_storeRel (elf_data K N) A W X D -> mem_raw_storeRel K A W X (abp_back K N D)"
			`(iand (iand ,(pth 'anl 'anl) (Lsyl abp_dataRead ,(pth 'anl 'anr))) (iand ,(pth 'anr 'anl)
				(!! mAbsCond t (!! exeqd i (!! exeqd b (aneq2d (bitrd (La1i (bicom abp_backAt))
					(bitrd (Lsyl (!! abp_backWrite j) (iand ,(pth 'anl 'anr) ,(pth 'anr 'anr))) (La1i (!! seq_writeAt j)))))))))))
		(theorem F abp_backBit ((K N D class) (t set) (bound i e set))
			#"t ec. abp_back K N D -> E. i E. e (zOp i e t /\ (seq_win u400000 N i /\ bytes_at K i e \/ ~ seq_win u400000 N i /\ bytes_at D i e))"
			'(bi1i relationBit))
		(theorem F abp_backSet ((N class) (k d set)) #"xSet (abp_back k N d)"
			(let ((from (λ (up) `(exp (Lsyl zUnionI (iand (Lsyl (bi1i mMember) (sylc bsAtMember ,(fst (at 4 3)) ,(snd (at 4 4)))) (Lsyl ,up ,(at 4 1))))))))
				`(ax_mp tru (!! opsUse u (La1i (! pairExists k d u)) (Lmpd
					(!! iald t (exp (Lmpd (Lsyl (!! abp_backBit i e) anr) (Lcom12 ,(binds 'eex '(i e)
						`(Lcom12 (exp (Lmpd ,(pth 'anr 'anr) (eord ,(from 'upLeft) ,(from 'upRight))))))))))
					(exp (!! opsUse U (La1i (! ax_un U t w u)) (Lsyl (!! bsSep x t) (Lsyl (alimi (exp (Lmpd (Lmpd anr ,(pth 'anl 'anl)) ,(pth 'anl 'anr))))
						(Lsyl (bi2i alan) (iand ,(pth 'anl 'anr) anr)))))))))))
		(theorem F pub abp_dataStore ((N A W X class) (k d set) (bound m set))
			#"mem_raw_storeRel (elf_data k N) A W X d -> E. m (mem_raw_storeRel k A W X m /\ elf_image m N = elf_image k N)"
			(let ((put '(Lsyl abp_dataPut anl)))
				`(!! xPut m abp_backSet (iand (iand ,(fst put) (iand ,(fst (snd put)) (mEqTrd anr ,(snd (snd put)))))
					(mEqTrd (Lsyl xSliceC anr) (La1i abp_backImage))))))
		(theorem F abp_dataSame ((N class) (k d set) (bound m set)) #"d = elf_data k N -> E. m (m = k /\ elf_image m N = elf_image k N)"
			'(!! xPut m xSetS (iand anr (Lsyl xSliceC anr))))

		# The memory M after an instruction, taken out of its form: A2 is A with the code, B says M of the rest and I that it has the code
		(theorem F abp_outAnd ((A A2 P wff) (bound m set) (B I (wff m)) (a #"A -> A2") (h #"P -> E. m (B /\ I)")) #"A /\ P -> E. m ((A2 /\ B) /\ I)"
			`(Lmpd (Lsyl h anr) (!! eximd m (exp (iand (iand (Lsyl a ,(pth 'anl 'anl)) ,(pth 'anr 'anl)) ,(pth 'anr 'anr))))))
		(theorem F abp_outAndr ((A A2 P wff) (bound m set) (B I (wff m)) (h #"P -> E. m (B /\ I)") (a #"A -> A2")) #"P /\ A -> E. m ((B /\ A2) /\ I)"
			`(Lmpd (Lsyl h anl) (!! eximd m (exp (iand (iand ,(pth 'anr 'anl) (Lsyl a ,(pth 'anl 'anr))) ,(pth 'anr 'anr))))))
		(theorem F abp_outOr ((P Q wff) (bound m set) (B C I (wff m)) (h1 #"P -> E. m (B /\ I)") (h2 #"Q -> E. m (C /\ I)")) #"P \/ Q -> E. m ((B \/ C) /\ I)"
			'(eori (Lsyl (!! eximi m (anim1 orl)) h1) (Lsyl (!! eximi m (anim1 orr)) h2)))
		(theorem F abp_outEx ((bound x m set) (P (wff x)) (B (wff x m)) (I (wff m)) (h #"P -> E. m (B /\ I)")) #"E. x P -> E. m (E. x B /\ I)"
			'(Lsyl (!! eximi m (iand (!! eximi x anl) (!! eex x anr))) (Lsyl (!! excom x m) (!! eximi x h))))
		# A form is `same`, a part without memory, `load`, the memory after it as `keep` or `store`, a theorem, or `and`, `or` and `ex`
		# of these. (OUT S) takes the memory after it out of the form S
		(define (out s)
			(define (has? s)
				(cond ((symbol? s) (not (memq s '(same load)))) ((eq? (car s) 'ex) (has? (caddr s))) (else (or (has? (cadr s)) (has? (caddr s))))))
			(define (in s)
				(cond
					((eq? s 'same) 'Lid) ((eq? s 'load) 'abp_dataLoad)
					((eq? (car s) 'and) `(anim ,(in (cadr s)) ,(in (caddr s))))
					((eq? (car s) 'or) `(orim ,(in (cadr s)) ,(in (caddr s))))
					(else (binds 'eximi (cadr s) (in (caddr s))))))
			(cond
				((eq? s 'keep) '(!! abp_dataSame m)) ((eq? s 'store) '(!! abp_dataStore m)) ((symbol? s) `(!! ,s m))
				((eq? (car s) 'or) `(!! abp_outOr m ,(out (cadr s)) ,(out (caddr s))))
				((eq? (car s) 'ex) (foldr (λ (x p) `(!! abp_outEx ,x m ,p)) (out (caddr s)) (cadr s)))
				((has? (caddr s)) `(!! abp_outAnd m ,(in (cadr s)) ,(out (caddr s))))
				(else `(!! abp_outAndr m ,(out (cadr s)) ,(in (caddr s))))))

		(theorem F abp_dataPush ((N R X S class) (k d set) (bound m set))
			#"cpu_push (elf_data k N) R X d S -> E. m (cpu_push k R X m S /\ elf_image m N = elf_image k N)"
			(named (out '(ex (t) (and same (and store same))))))
		(define pop '(and load same))
		(define load-op '(and (and same load) (and same keep)))
		(define (runs form) (string-append form " V P R (elf_data k N) Q S d -> E. m (" form " V P R k Q S m /\\ elf_image m N = elf_image k N)"))
		(theorem F abp_dataPushM ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_pushM")
			(named (out '(ex (a j b x) (and same (and same (and load abp_dataPush)))))))
		(theorem F abp_dataPopM ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_popM")
			(named (out `(ex (a j b x t) (and same (and same (and (and ,pop same) store)))))))
		(theorem F abp_dataMovCl ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_movCl")
			(named (out '(ex (a j x) (and same (and (and same keep) (and load same)))))))
		(theorem F abp_dataQuad ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_quad")
			(named (out `(ex (a x) (or (or (or (or ,load-op (and same (and store same))) ,load-op) ,load-op) ,load-op)))))
		(theorem F abp_dataQuadImm ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_quadImm")
			(named (out `(ex (a x y) (or (and (and same load) (and store same)) ,load-op)))))
		(theorem F abp_dataPushI ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_pushI")
			(named (out '(ex (w x) (and same (and same abp_dataPush))))))
		(theorem F abp_dataMovI ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_movI")
			(named (out '(and same (and same keep)))))
		(theorem F abp_dataJcc ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_jcc")
			(named (out '(ex (o e) (and same (and (and same (and same keep)) same))))))
		(theorem F abp_dataShift ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_shift")
			(named (out '(and same (and (and same keep) same)))))
		(theorem F abp_dataSetcc ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_setcc")
			(named (out '(ex (b) (and same (and same (and same (and (and same keep) same))))))))
		(theorem F abp_dataMovzx ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_movzx")
			(named (out '(ex (x) (and same (and (and same keep) (and same (or same (and same load)))))))))
		(theorem F abp_dataStoreCl ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_storeCl")
			(named (out '(and same (and same (ex (o) (and same store)))))))
		(theorem F abp_dataPopR ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_popR")
			(named (out `(ex (j x t) (and same (and (and ,pop keep) same))))))
		(theorem F abp_dataXor ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_xor")
			(named (out '(ex (j) (and same (and same keep))))))
		(theorem F abp_dataMov32 ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_mov32")
			(named (out '(ex (j i) (and same (and same (and same keep)))))))
		(theorem F abp_dataRet ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_ret")
			(named (out `(and same (ex (x t) (and ,pop (and (and same keep) same)))))))
		(theorem F pub abp_dataIns ((V P R N Q S class) (k d set) (bound m set)) (runs "cpu_ins")
			(out '(or (or
				(or (or abp_dataPushM abp_dataPopM) (or abp_dataMovCl abp_dataQuad))
				(or (or abp_dataQuadImm abp_dataPushI) (or abp_dataMovI abp_dataJcc)))
				(or (or (or abp_dataShift abp_dataSetcc) (or abp_dataMovzx abp_dataStoreCl))
					(or (or abp_dataPopR abp_dataXor) (or abp_dataMov32 abp_dataRet))))))))
