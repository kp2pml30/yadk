# The code before a system call: the arguments come to their registers, and all names keep their values
(define-library (backend amd64-baseline proof callops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-bootstrap proof sx lits) nat lt add)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof letops) word-type)
		(prefix (only (backend amd64-baseline proof spills) F) backend/amd64-baseline/proof/spills:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/callops"))
		(import-unit F backend/amd64-baseline/proof/spills:F)
		(define same '(La1i mEqId))

		# -- The registers that a system call destroys have no names

		(define (regs p) `(Lsyl (bi1i abl_regsParts) ,p))
		(define (places p) `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(pth (regs p) 'anl 'anl)))))
		(define (queue p) `(Lsyl anr (Lsyl anr (Lsyl sx_isRegsInv ,(pth (regs p) 'anl 'anl)))))
		# a place that is a cell by EQ is no register, as HEAD says
		(define (no-reg eq head) `(sylc absurd (La1i ,(sx-sym-ne 'pCell 'pReg)) ,(tr '(opsSym (La1i sx_headNode)) `(Lsyl sx_headEq (opsSym ,eq)) head)))
		(theorem F abl_freeAt ((S N class))
			#"abl_regsOk S /\ sx_isNat N -> bl_place (sx_arg1 (bl_free S)) N = ws_if (abl_spilled (sx_arg2 S) (bl_place (sx_arg1 S) N) N) sx_pCell (bl_place (sx_arg1 S) N)"
			(tr `(sylc bl_placeEq (La1i sx_arg1Node) ,same) (mp* 'abl_evictsAt 'anr (queue 'anl) (places 'anl))))
		(theorem F abl_freeVacant ((S D class) (bound n set)) #"abl_regsOk S /\ (sx_isNat D /\ bl_has bl_lost D = sx_True) -> abl_vacant (sx_arg1 (bl_free S)) (natv D)"
			(let* ((ok (pth (up 2) 'anl)) (nN (pth 'anl 'anr 'anl)) (head (pth 'anl 'anr 'anr)) (is (λ (branch) (tr `(Lsyl abl_freeAt (iand ,ok ,nN)) `(Lsyl ,branch anr))))
					(is-old (is 'ws_ifF)) (old-head (tr `(opsSym (Lsyl sx_headEq ,is-old)) head))
					(eta `(Lsyl abl_regEta (iand (sylc bl_placeTy ,(places ok) ,nN) ,old-head)))
					# if it were in D
					(reg (tr `(Lsyl sxx_arg1Eq (opsSym (Lsyl ,is-old anl))) (mp* 'natvInj
						`(mpbird (Lsyl sx_indCong (Lsyl sxx_arg1Eq (Lsyl ,is-old anl))) (Lsyl ,(snd eta) anl)) `(Lsyl ,(pth (up 2) 'anr 'anl) anl) 'anr))))
				`(Lsyl (bi2i (!! abl_vacantIs n)) (!! ialda n (casesd
					(exp ,(no-reg (is 'ws_ifT) head))
					(exp (mtd anr (exp (iand
						(iand (Lsyl ,old-head anl) ,(tr `(sylc bl_hasEq ,same ,reg) `(Lsyl ,(pth (up 2) 'anr 'anr) anl)))
						(Lsyl (Lsyl abl_homesAt (iand ,(pth (regs ok) 'anr 'anl) (iand (iand (Lsyl sx_indSet ,(snd eta)) ,nN) ,(fst eta)))) anl))))))))))
		(theorem F abl_evictVacant ((E D A X class) (bound n set)) #"abl_vacant E D /\ ((sx_isPlaces E /\ sx_isNat A) /\ sx_isNat X) -> abl_vacant (bl_evict E A X) D"
			(let* ((nN (pth 'anl 'anr 'anl)) (head (pth 'anl 'anr 'anr)) (is (λ (branch) (tr `(Lsyl abl_evictAt (iand ,(pth (up 2) 'anr) ,nN)) `(Lsyl ,branch anr)))) (old (is 'ws_ifF)))
				`(Lsyl (bi2i (!! abl_vacantIs n)) (!! ialda n (casesd
					(exp ,(no-reg (is 'ws_ifT) head))
					(exp (mpbird (noteqd (Lsyl Teqeq1 (Lsyl natvEq (Lsyl sxx_arg1Eq ,old))))
						(Lmpd (iand ,nN ,(tr `(opsSym (Lsyl sx_headEq ,old)) head)) (Lsyl (!! eal n) (Lsyl (bi1i (!! abl_vacantIs n)) ,(pth (up 2) 'anl)))))))))))
		(theorem F abl_vacantOf ((E D A class)) "D = A -> (abl_vacant E D <-> abl_vacant E A)" '(:steps (by congr)))
		(def F abl_openFor ((E class)) wff
			(string-append #"((abl_vacant E x_rdi /\ abl_vacant E x_rsi) /\ (abl_vacant E x_rdx /\ abl_vacant E cpu_r10)) /\ "
				#"((abl_vacant E cpu_r8 /\ abl_vacant E cpu_r9) /\ abl_vacant E x_r11)"))
		(define ways '((7 anl anl anl) (6 anl anl anr) (2 anl anr anl) (10 anl anr anr) (8 anr anl anl) (9 anr anl anr) (11 anr anr)))
		(define (lost n) (string->symbol (string-append "abl_lost" (number->string n))))
		(theorem F pub abl_leftOpen ((S class)) "abl_regsOk S -> abl_openFor (abl_left (bl_free S))"
			(let* ((next '(Lsyl abl_firstOk abl_freeOk))
					(open (λ (n) `(mpbid (Lsyl abl_vacantOf ,(sxb-natv n)) (Lsyl (!! abl_evictVacant n) (iand
						(Lsyl (!! abl_freeVacant n) (iand Lid (La1i (iani ,(sxb-isnat n) ,(lost n)))))
						(iand (iand ,(places 'abl_freeOk) ,(pth next 'anr 'anl)) ,(pth next 'anr 'anr))))))))
				`(iand (iand (iand ,(open 7) ,(open 6)) (iand ,(open 2) ,(open 10))) (iand (iand ,(open 8) ,(open 9)) ,(open 11)))))

		# -- A run of moves

		(theorem F abl_movLike ((R S J L V W class)) #"J = L /\ V = W -> (x_movEffect R S J V <-> x_movEffect R S L W)" '(:steps (by congr)))
		(theorem F abl_movNow ((N V Ls E H M R S K D J U class))
			#"((abl_now N V Ls E H M R K /\ abl_vacant E D) /\ (abl_free J D /\ pNat U)) /\ x_movEffect R S J U -> abl_now N V Ls E H M S K"
			(let ((now (λ path (apply pth (append '(anl anl anl) path)))) (vacant (pth 'anl 'anl 'anr)) (spare '(Lsyl abl_spareMov (iand (Lsyl anr anl) anr))))
				`(iand (iand (Lsyl abl_knownSpare (iand (iand ,(now 'anl 'anl) ,vacant) ,spare)) (Lsyl abl_wordsSpare (iand (iand ,(now 'anl 'anr) ,vacant) ,spare)))
					(iand ,(now 'anr 'anl) (Lmpd ,(now 'anr 'anr) (Lsyl abl_spareRax ,spare))))))
		(define (is-num n) `(La1i (iani ,(sxb-isnat n) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv n)) (La1i ,(lt n 16)))))))
		# In a context with 1 move after the other over G, from NOW and OPEN in G, for the MOVES (register . value), a value being
		# (EQ . NUMBER?): with I of them done, the state, and the value of the J-th register
		(define (move ms i) (lref ms (- i 1)))
		(define (effect ms i) (let ((m (move ms i))) `(mpbid (Lsyl abl_movLike (iand ,(sxb-natv (car m)) ,(cadr m))) anr)))
		(define (now-after ms now open i)
			(if (= i 0) now
				(let* ((m (move ms i)) (r (car m)))
					`(Lsyl abl_movNow (iand (iand
						(iand (Lsyl ,(now-after ms now open (- i 1)) anl) (Lsyl ,(apply pth (cons open (cdr (assv (if (= r 0) 7 r) ways)))) ,(up i)))
						(iand (La1i ,(if (= r 0) '(orr (orl mEqId)) '(orl mEqId))) ,(caddr m))) ,(effect ms i))))))
		(define (value ms j i)
			(if (= i j) `(Lsyl abl_movHas ,(effect ms i))
				(let ((r (car (move ms j))))
					(tr `(Lsyl abl_movKeep (iand ,(effect ms i) (La1i (iani ,(nat r) ,(bkM-ne r (car (move ms i))))))) `(Lsyl ,(value ms j (- i 1)) anl)))))
		# what is known of a name of the type TYPE and in the environment by AT, both in G, after I moves
		(define (held now i type at)
			`(Lsyl anr (Lsyl abl_knownAt (iand ,(pth now 'anl 'anl) (iand (iand (Lsyl ,type ,(up i)) (iand (La1i ,word-type) (La1i xSetS))) (Lsyl ,at ,(up i)))))))
		(define (word-of held) `(Lsyl ,(pth held 'anl 'anl) anl))

		(def F abl_sys ((D class)) class
			(string-append "ab_raw (sx_Cons (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))) (sx_Cons (sx_B1 (sx_B0 (sx_B1 sx_Z))) sx_Nil)) "
				"(bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) D sx_Z sx_Nil)"))
		# the moves of `bl_io` after the moves MS, which start at the sets SETS; the 3 names are at PATH of `ht` and `hv`, and
		# OUT makes what `hx` needs of the values of the registers
		(define (io-moves ms path out)
			(let* ((now (pth 'hr 'anl 'anl)) (open (pth 'hr 'anl 'anr)) (nI (pth 'hr 'anr)) (n (length ms))
					(name (λ (ms . to) (let ((to (append path to))) (held (now-after ms now open (length ms)) (length ms) (apply pth (cons 'ht to)) (apply pth (cons 'hv to))))))
					(h0 (name ms 'anl 'anl)) (m1 (append ms (list (list 7 same (word-of h0)))))
					(h1 (name m1 'anl 'anr)) (m2 (append m1 (list (list 6 same (word-of h1)))))
					(h2 (name m2 'anr)) (m3 (append m2 (list (list 2 same (word-of h2)))))
					(m4 (append m3 (list (list 0 same `(Lsyl natvNat (Lsyl (Lsyl anl ,nI) ,(up (+ n 4))))))))
					(v (λ (j) (value m4 j (+ n 4)))))
				`(!! abl_doOpMov a (iand ,(is-num 7) ,h0) (!! abl_doOpMov b (iand ,(is-num 6) ,h1) (!! abl_doOpMov d (iand ,(is-num 2) ,h2)
					(!! abl_doLow s (iand ,(is-num 0) (Lsyl abl_fourQuad (Lsyl ,nI ,(up (+ n 3)))))
						(Lsyl hx (iand ,(up (+ n 4)) (iand ,(now-after m4 now open (+ n 4))
							,(out v `(iand (iand ,(v (+ n 1)) ,(v (+ n 2))) (iand ,(v (+ n 3)) ,(v (+ n 4))))))))))))))
		(theorem F pub abl_doIo ((G wff) (N X V E Ls T Q D H M Y C Z I class) (r k x p c set) (bound a b d s set)
				(hr #"G -> (abl_now N V Ls Q H M r k /\ abl_openFor Q) /\ (sx_isNat I /\ paLT (natv I) u100000000)")
				(ht #"G -> (sx_isNat Y /\ sx_isNat C) /\ sx_isNat Z")
				(hv #"G -> (yb_at H (natv Y) (yb_bv u40) x /\ yb_at H (natv C) (yb_bv u40) p) /\ yb_at H (natv Z) (yb_bv u40) c")
				(hx #"G /\ (abl_now N V Ls Q H M s k /\ ((x_reg s x_rdi = x /\ x_reg s x_rsi = p) /\ (x_reg s x_rdx = c /\ x_reg s x_rax = natv I))) -> abl_does N X V E Ls T (abl_sys D) s k"))
			"G -> abl_does N X V E Ls T (bl_io Q I Y C Z D) r k"
			(io-moves '() '() (λ (v io) io)))
		# with a 4th word
		(theorem F pub abl_doAsk ((G wff) (N X V E Ls T Q D H M Y C Z W I class) (r k x p c t set) (bound a b d e s set)
				(hr #"G -> (abl_now N V Ls Q H M r k /\ abl_openFor Q) /\ (sx_isNat I /\ paLT (natv I) u100000000)")
				(ht #"G -> ((sx_isNat Y /\ sx_isNat C) /\ sx_isNat Z) /\ sx_isNat W")
				(hv #"G -> ((yb_at H (natv Y) (yb_bv u40) x /\ yb_at H (natv C) (yb_bv u40) p) /\ yb_at H (natv Z) (yb_bv u40) c) /\ yb_at H (natv W) (yb_bv u40) t")
				(hx #"G /\ (abl_now N V Ls Q H M s k /\ (((x_reg s x_rdi = x /\ x_reg s x_rsi = p) /\ (x_reg s x_rdx = c /\ x_reg s x_rax = natv I)) /\ x_reg s cpu_r10 = t)) -> abl_does N X V E Ls T (abl_sys D) s k"))
			"G -> abl_does N X V E Ls T (bl_mov Q (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) W (bl_io Q I Y C Z D)) r k"
			(let ((h (held (pth 'hr 'anl 'anl) 0 '(Lsyl anr ht) '(Lsyl anr hv))))
				`(!! abl_doOpMov e (iand ,(is-num 10) ,h)
					,(io-moves (list (list 10 same (word-of h))) '(anl) (λ (v io) `(iand ,io ,(v 1)))))))
		(theorem F pub abl_doMmap ((G wff) (N X V E Ls T Q D H M Y class) (r k c set) (bound a b d e f g s set)
				(hr #"G -> abl_now N V Ls Q H M r k /\ abl_openFor Q") (ht "G -> sx_isNat Y") (hv "G -> yb_at H (natv Y) (yb_bv u40) c")
				(hx #"G /\ (abl_now N V Ls Q H M s k /\ ((x_reg s x_rax = Tb1 u4 /\ elf_mmapAsk s) /\ x_reg s x_rsi = c)) -> abl_does N X V E Ls T (abl_sys D) s k"))
			"G -> abl_does N X V E Ls T (bl_to Q D (sx_bMmap Y)) r k"
			(let* ((now '(Lsyl anl hr)) (open '(Lsyl anr hr)) (h0 (held now 0 'ht 'hv))
					(put (λ (r n) (list r (sxb-natv n) `(La1i ,(nat n)))))
					(const (λ (r n) `(iand ,(is-num r) (La1i (iani ,(sxb-isnat n) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv n)) (La1i ,(lt n (expt 2 64))))))))))
					(ms (list (list 6 same (word-of h0)) (put 7 0) (put 2 3) (put 10 #x4022) (put 8 #xFFFFFFFFFFFFFFFF) (put 9 0) (put 0 9)))
					(v (λ (j) (value ms j 7))))
				`(mpbird (Lsyl abl_letOf (La1i abl_toIsMmap))
					(!! abl_doOpMov a (iand ,(is-num 6) ,h0) (!! abl_doConst b ,(const 7 0) (!! abl_doConst d ,(const 2 3) (!! abl_doConst e ,(const 10 #x4022)
						(!! abl_doConst f ,(const 8 #xFFFFFFFFFFFFFFFF) (!! abl_doConst g ,(const 9 0)
							(!! abl_doLow s (iand ,(is-num 0) (Lsyl abl_fourQuad (La1i (iani ,(sxb-isnat 9) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv 9)) (La1i ,(lt 9 (expt 2 32)))))))))
								(Lsyl hx (iand ,(up 7) (iand ,(now-after ms now open 7) (iand (iand ,(v 7) (iand (iand ,(v 2) ,(v 3))
									(iand ,(tr (v 4) `(opsSym (La1i (mEqTr (ax_mp ,(add #x20 2) Taddeq2) ,(add #x4000 #x22))))) ,(v 6)))) ,(v 1)))))))))))))))
))
