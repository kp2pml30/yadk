# How the code of a body lies in the file: `abl_lies` by the forms of the body
(define-library (backend amd64-baseline proof lies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (bootstrap sx-compiler decode nat lcase) F) bootstrap/sx-compiler/decode/nat/lcase:)
		(prefix (only (backend amd64-baseline proof rel) F) backend/amd64-baseline/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/lies"))
		(import-unit F backend/amd64-baseline/proof/rel:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lcase:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define (exs names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))

		# -- Congruence that leaves the compiler's functions closed

		(theorem F congr_bl_op ((A B C D class)) #"A = C /\ B = D -> bl_op A B = bl_op C D" (mp* 'bl_opEq 'anl 'anr))
		(theorem F congr_bl_test ((A B C D class)) #"A = C /\ B = D -> bl_test A B = bl_test C D" (mp* 'bl_testEq 'anl 'anr))
		(theorem F congr_bl_set ((A B C D E G class)) #"A = D /\ (B = E /\ C = G) -> bl_set A B C = bl_set D E G" (mp* 'bl_setEq 'anl 'anrl 'anrr))
		(theorem F congr_bl_after ((A B C D E G class)) #"A = D /\ (B = E /\ C = G) -> bl_after A B C = bl_after D E G" (mp* 'bl_afterEq 'anl 'anrl 'anrr))
		(theorem F congr_bl_fuse ((A B C D E G class)) #"A = D /\ (B = E /\ C = G) -> bl_fuse A B C = bl_fuse D E G" (mp* 'bl_fuseEq 'anl 'anrl 'anrr))
		(theorem F congr_bl_end ((A B C H D E G K class)) #"A = D /\ (B = E /\ (C = G /\ H = K)) -> bl_end A B C H = bl_end D E G K"
			(mp* 'bl_endEq 'anl 'anrl (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr)))
		(define F (congr-lemmas F '((abl_span 5 #t) (abl_jcc 2 #f) (abl_layEnd 5 #t) (abl_layOp 7 #t) (abl_layFork 10 #t) (abl_layLet 8 #t) (abl_layFuse 8 #t) (abl_layBody 6 #t))))

		# -- The rule keeps its edges on larger sets

		(define more #"A. z (z es. r -> z ec. P)")
		(theorem F abl_inMore ((r set) (T P class) (bound z set)) (s more #" /\ T e. r -> T e. P")
			`(!! opsUse u (Lsyl (bi1i (!! df_clel u)) anr) (Lsyl (bi2i (!! df_clel u)) (Lsyl (!! iex u) (iand ,(pth 'anr 'anl)
				(sylc (!! sx_hypAt z) ,(pth 'anl 'anl) (Lsyl (bi1i mMember) ,(pth 'anr 'anr))))))))
		(define (op-lies m) (s "abl_span V Ls X I " m #" /\ pr J (pr S " m ") e. P"))
		(theorem F abl_layOpIs ((V Ls P X J S I class) (bound m set)) (s "abl_layOp V Ls P X J S I <-> E. m (" (op-lies "m") ")") 'biid)
		(theorem F abl_layOpMore ((r set) (V Ls P X J S I class) (bound m z set)) (s more #" /\ abl_layOp V Ls r X J S I -> abl_layOp V Ls P X J S I")
			`(Lsyl (bi2i (!! abl_layOpIs m)) (Lmpd (Lsyl (bi1i (!! abl_layOpIs m)) anr) (!! eximd m (exp
				(iand ,(pth 'anr 'anl) (Lsyl (!! abl_inMore z) (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr)))))))))
		(define (fork-spans c u m n)
			(s "((abl_span V Ls X I " c #" /\ abl_span V Ls (abl_jcc K " u ") " c " " m #") /\ ((sx_isNat " u #" /\ pAdd " m " (natv " u ") = " n #") /\ paLT (pAdd u400000 " n ") elf_codeEnd))"))
		(define (fork-lies c u m n) (s (fork-spans c u m n) #" /\ (pr U (pr S " m #") e. P /\ pr W (pr R " n ") e. P)"))
		(theorem F abl_layForkIs ((V Ls P X K U S W R I class) (bound c u m n set))
			(s "abl_layFork V Ls P X K U S W R I <-> E. c E. u E. m E. n (" (fork-lies "c" "u" "m" "n") ")") 'biid)
		(theorem F abl_layForkMore ((r set) (V Ls P X K U S W R I class) (bound c u m n z set))
			(s more #" /\ abl_layFork V Ls r X K U S W R I -> abl_layFork V Ls P X K U S W R I")
			(let ((in (λ (side) `(Lsyl (!! abl_inMore z) (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr side))))))
				`(Lsyl (bi2i (!! abl_layForkIs c u m n)) (Lmpd (Lsyl (bi1i (!! abl_layForkIs c u m n)) anr) ,(exs '(c u m n) `(exp (iand ,(pth 'anr 'anl) (iand ,(in 'anl) ,(in 'anr)))))))))
		(define let-is #"sx_head (bl_fuse X F J) = sym_Z /\ abl_layOp V Ls P (bl_op S F) J (bl_after S X F) I")
		(define fuse-is (s #"~ sx_head (bl_fuse X F J) = sym_Z /\ abl_layFork V Ls P (bl_test S F) (bl_fuse X F J) "
			"(sx_arg2 J) (bl_set S X (sx_pConst (sx_B1 sx_Z))) (sx_arg3 J) (bl_set S X (sx_pConst sx_Z)) I"))
		(theorem F abl_layLetIs ((V Ls P X F J S I class)) (s "abl_layLet V Ls P X F J S I <-> " let-is) 'biid)
		(theorem F abl_layFuseIs ((V Ls P X F J S I class)) (s "abl_layFuse V Ls P X F J S I <-> " fuse-is) 'biid)
		(theorem F abl_layEndIs ((V Ls J S I class) (bound q e set))
			#"abl_layEnd V Ls J S I <-> E. q E. e ((sx_isNat q /\ (natv q = pAdd u400000 e /\ paLT (natv q) elf_codeEnd)) /\ abl_span V Ls (bl_end S J Ls q) I e)" 'biid)
		(theorem F abl_layNat ((A B class)) "A = B -> (pNat A <-> pNat B)" '(:steps (by congr)))
		(define octet-84"(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define is-end #"(sx_head J = sym_bJump \/ (sx_head J = sym_bJumpInd \/ sx_head J = sym_bExit))")
		(theorem F abl_layBodyIs ((V Ls P J S I class))
			(s "abl_layBody V Ls P J S I <-> (" is-end #" /\ abl_layEnd V Ls J S I \/ "
				#"sx_head J = sym_bLet /\ (abl_layLet V Ls P (sx_arg1 J) (sx_arg2 J) (sx_arg3 J) S I \/ abl_layFuse V Ls P (sx_arg1 J) (sx_arg2 J) (sx_arg3 J) S I)) \/ "
				#"(sx_head J = sym_bDo /\ abl_layOp V Ls P (bl_op S (sx_arg1 J)) (sx_arg2 J) S I \/ "
				#"sx_head J = sym_bBranch /\ abl_layFork V Ls P (bl_test S (sx_bWord (sx_arg1 J))) " octet-84 " (sx_arg2 J) S (sx_arg3 J) S I)") 'biid)
		(theorem F abl_layBodyMore ((r set) (V Ls P J S I class) (bound c u m n z set)) (s more #" /\ abl_layBody V Ls r J S I -> abl_layBody V Ls P J S I")
			(let* ((op '(exp (!! abl_layOpMore m z))) (fork '(exp (!! abl_layForkMore c u m n z)))
					(by (λ (is p) `(exp (Lsyl (bi2i ,is) (Lmpd (Lsyl (bi1i ,is) anr) (Lsyl ,p anl)))))))
				`(Lsyl (bi2i abl_layBodyIs) (Lmpd (Lsyl (bi1i abl_layBodyIs) anr) (Lsyl
					(orimd (orimd (La1i Lid) (anim2d (orimd ,(by 'abl_layLetIs `(anim2d ,op)) ,(by 'abl_layFuseIs `(anim2d ,fork))))) (orimd (anim2d ,op) (anim2d ,fork)))
					anl)))))

		(define (edge j t a) (s "Y = pr " j " (pr " t " " a #") /\ abl_layBody V Ls P " j " " t " " a))
		(theorem F abl_layEdgeIs ((V Ls P Y class) (bound j t a set)) (s "abl_layEdge V Ls P Y <-> E. j E. t E. a (" (edge "j" "t" "a") ")") 'biid)
		(theorem F abl_layEdgeC ((V Ls P Q Y Z class)) #"P = Q /\ Y = Z -> (abl_layEdge V Ls P Y <-> abl_layEdge V Ls Q Z)" '(:steps (by congr)))
		(theorem F abl_layEdgeAt ((V Ls class) (i y set)) "iterEdge i y (abl_layRule V Ls) <-> abl_layEdge V Ls i y"
			'(!! relationAt i1 y1 (exp (Lsyl abl_layEdgeC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))))
		(theorem F abl_layEdgeMore ((r p y set) (V Ls class) (bound j t a c u m n z set)) #"A. z (z es. r -> z ec. p) /\ abl_layEdge V Ls r y -> abl_layEdge V Ls p y"
			`(Lsyl (bi2i (!! abl_layEdgeIs j t a)) (Lmpd (Lsyl (bi1i (!! abl_layEdgeIs j t a)) anr) ,(exs '(j t a)
				`(exp (iand ,(pth 'anr 'anl) (Lsyl (!! abl_layBodyMore c u m n z) (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr)))))))))
		(theorem F abl_layMono ((V Ls class) (bound j t a c u m n z set)) "sx_mono (abl_layRule V Ls)"
			`(!! ax_gen r1 (!! ax_gen s1 (!! iald y1 (exp (Lsyl (bi2i abl_layEdgeAt) (Lsyl (!! abl_layEdgeMore j t a c u m n z)
				(iand (Lsyl (bi2i (!! aleqi z (imeq2i mMember))) anl) (Lsyl (bi1i abl_layEdgeAt) anr)))))))))

		# -- What lies there, by the form of the body

		(def F local abl_layAll ((V Ls class) (dummy x set)) class "{x | sx_ind (abl_layRule V Ls) x}")
		(theorem F abl_layAllAt ((V Ls T class)) "T e. abl_layAll V Ls -> sx_ind (abl_layRule V Ls) T" '(!! sx_abE x v sx_indCong))
		(theorem F abl_layAllIn ((V Ls class) (j set) (bound z set)) "A. z (z es. j -> sx_ind (abl_layRule V Ls) z) -> A. z (z es. j -> z ec. abl_layAll V Ls)"
			'(bi2i (!! aleqi z (imeq2i (ax_mp mEqId (!! indBeta x sx_indCong))))))
		(theorem F abl_layBodyC ((V Ls P J S I O R K class)) #"J = O /\ (S = R /\ I = K) -> (abl_layBody V Ls P J S I <-> abl_layBody V Ls P O R K)" '(:steps (by congr)))
		(theorem F abl_liesC ((V Ls J S I O R K class)) #"J = O /\ (S = R /\ I = K) -> (abl_lies V Ls J S I <-> abl_lies V Ls O R K)" '(:steps (by congr)))
		(theorem F abl_layInvS ((V Ls class) (j t a set) (bound x i z j2 t2 a2 c u m n set)) "abl_lies V Ls j t a -> abl_layBody V Ls (abl_layAll V Ls) j t a"
			(let* ((two '(xSetP xSetS xSetS)) (is (tr (sym (pth 'anl 'anl 'anr)) (pth 'anr 'anl))) (first `(xInjD xSetS ,two xSetS ,two ,is)) (rest `(xInjD xSetS xSetS xSetS xSetS ,(snd first))))
				`(Lmpd (ax_mp (!! abl_layMono j2 t2 a2 c u m n z) (!! sx_indInv x i z)) (!! opsElim x (impd (exp (!! opsElim i (exp
					(Lmpd (Lsyl (bi1i (!! abl_layEdgeIs j2 t2 a2)) (Lsyl (bi1i abl_layEdgeAt) ,(pth 'anr 'anr))) (!! opsElim j2 (!! opsElim t2 (!! opsElim a2 (exp
						(mpbird (Lsyl abl_layBodyC (iand ,(fst first) ,rest))
							(Lsyl (!! abl_layBodyMore c u m n z) (iand (Lsyl (!! abl_layAllIn z) ,(pth 'anl 'anr 'anl)) anrr))))))))))))))))
		(define sets #"(xSet J /\ (xSet S /\ xSet I))")
		(theorem F abl_layInv ((V Ls J S I class) (bound j t a x i z j2 t2 a2 c u m n set)) (s sets #" /\ abl_lies V Ls J S I -> abl_layBody V Ls (abl_layAll V Ls) J S I")
			(let ((eqs `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
				`(!! opsUse j ,(pth 'anl 'anl) (!! opsUse t (Lsyl ,(pth 'anl 'anr 'anl) anl) (!! opsUse a (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2))
					(mpbid (Lsyl abl_layBodyC ,eqs) (Lsyl (!! abl_layInvS x i z j2 t2 a2 c u m n) (mpbird (Lsyl abl_liesC ,eqs) (Lsyl anr ,(up 3))))))))))
		# G -> anything, from the heads P and Q of 1 body
		(define (clash a b p q) `(sylc absurd (La1i ,(sx-sym-ne a b)) ,(tr (sym p) q)))
		(define (no-end con p) `(Lmpd ,p (eord (exp ,(clash con 'bJump (pth 'anl 'anl 'anl) 'anr)) (exp (Lmpd anr (eord (exp ,(clash con 'bJumpInd (pth (up 2) 'anl 'anl) 'anr)) (exp ,(clash con 'bExit (pth (up 2) 'anl 'anl) 'anr))))))))
		(define (end-no con) `(exp (Lmpd ,(pth 'anl 'anl) (eord (exp ,(clash 'bJump con 'anr (pth 'anl 'anr 'anl)))
			(exp (Lmpd anr (eord (exp ,(clash 'bJumpInd con 'anr (pth (up 2) 'anr 'anl))) (exp ,(clash 'bExit con 'anr (pth (up 2) 'anr 'anl))))))))))
		# the case of CON among those of `abl_layBody`, its proof in the context (its head /\ the body) /\ the case
		(define (case-of con)
			(let ((no (λ (other) (clash con other (pth 'anl 'anl) (pth 'anr 'anl)))) (yes 'anrr))
				`(Lmpd (Lsyl (bi1i abl_layBodyIs) anr) (eord
					(eord (exp ,(no-end con (pth 'anr 'anl))) (exp ,(if (eq? con 'bLet) yes (no 'bLet))))
					(eord (exp ,(if (eq? con 'bDo) yes (no 'bDo))) (exp ,(if (eq? con 'bBranch) yes (no 'bBranch))))))))
		(theorem F abl_layIsLet ((V Ls P J S I class))
			#"sx_head J = sym_bLet /\ abl_layBody V Ls P J S I -> abl_layLet V Ls P (sx_arg1 J) (sx_arg2 J) (sx_arg3 J) S I \/ abl_layFuse V Ls P (sx_arg1 J) (sx_arg2 J) (sx_arg3 J) S I" (case-of 'bLet))
		(theorem F abl_layIsDo ((V Ls P J S I class)) #"sx_head J = sym_bDo /\ abl_layBody V Ls P J S I -> abl_layOp V Ls P (bl_op S (sx_arg1 J)) (sx_arg2 J) S I" (case-of 'bDo))
		(theorem F abl_layIsBranch ((V Ls P J S I class))
			(s #"sx_head J = sym_bBranch /\ abl_layBody V Ls P J S I -> abl_layFork V Ls P (bl_test S (sx_bWord (sx_arg1 J))) " octet-84 " (sx_arg2 J) S (sx_arg3 J) S I") (case-of 'bBranch))
		(theorem F abl_layIsEnd ((V Ls P J S I class)) (s is-end #" /\ abl_layBody V Ls P J S I -> abl_layEnd V Ls J S I")
			`(Lmpd (Lsyl (bi1i abl_layBodyIs) anr) (eord (eord (exp anrr) ,(end-no 'bLet)) (eord ,(end-no 'bDo) ,(end-no 'bBranch)))))
		(define all "(abl_layAll V Ls)")
		(theorem F abl_opAll ((V Ls X J S I class) (bound m set)) (s "abl_layOp V Ls " all #" X J S I -> E. m (abl_span V Ls X I m /\ abl_lies V Ls J S m)")
			`(Lsyl (!! eximi m (iand anl (Lsyl abl_layAllAt anr))) (bi1i (!! abl_layOpIs m))))
		(define (fork-of x k u st w rt) (s "abl_layFork V Ls " all " " x " " k " " u " " st " " w " " rt " I"))
		(define (fork-out x k u st w rt)
			(s "E. c E. u E. m E. n (((abl_span V Ls " x #" I c /\ abl_span V Ls (abl_jcc " k #" u) c m) /\ ((sx_isNat u /\ pAdd m (natv u) = n) /\ paLT (pAdd u400000 n) elf_codeEnd)) /\ "
				"(abl_lies V Ls " u " " st #" m /\ abl_lies V Ls " w " " rt " n))"))
		(theorem F abl_forkAll ((V Ls X K U S W R I class) (bound c u m n set)) (s (fork-of "X" "K" "U" "S" "W" "R") " -> " (fork-out "X" "K" "U" "S" "W" "R"))
			`(Lsyl ,(foldr (λ (x p) `(!! eximi ,x ,p)) `(iand anl (iand (Lsyl abl_layAllAt ,(pth 'anr 'anl)) (Lsyl abl_layAllAt ,(pth 'anr 'anr)))) '(c u m n)) (bi1i (!! abl_layForkIs c u m n))))
		(theorem F abl_layOpC ((V Ls P X J S I Y O R class)) #"X = Y /\ (J = O /\ S = R) -> (abl_layOp V Ls P X J S I <-> abl_layOp V Ls P Y O R I)" '(:steps (by congr)))
		(theorem F abl_layForkC ((V Ls P S R I X K U W Y O A B class))
			#"(X = Y /\ K = O) /\ (U = A /\ W = B) -> (abl_layFork V Ls P X K U S W R I <-> abl_layFork V Ls P Y O A S B R I)" '(:steps (by congr)))
		(theorem F abl_layLetC ((V Ls P S I X F J Y G O class)) #"X = Y /\ (F = G /\ J = O) -> (abl_layLet V Ls P X F J S I <-> abl_layLet V Ls P Y G O S I)" '(:steps (by congr)))
		(theorem F abl_layFuseC ((V Ls P S I X F J Y G O class)) #"X = Y /\ (F = G /\ J = O) -> (abl_layFuse V Ls P X F J S I <-> abl_layFuse V Ls P Y G O S I)" '(:steps (by congr)))
		(define args3 '(iand (La1i sx_arg1Node) (iand (La1i sx_arg2Node) (La1i sx_arg3Node))))
		(define dummies '(j t a x i z j2 t2 a2 c u m n))
		(define inv `(Lsyl (!! abl_layInv ,@dummies) anl))
		(define (at-body j) (s "((xSet " j #" /\ (xSet S /\ xSet I)) /\ abl_lies V Ls " j " S I)"))
		(define a-let "(sx_bLet X F J)")
		(define both `(Lsyl abl_layIsLet (iand (La1i sx_headNode) ,inv)))
		(theorem F pub abl_liesLet ((V Ls X F J S I class) (bound m set))
			(s (at-body a-let) #" /\ sx_head (bl_fuse X F J) = sym_Z -> E. m (abl_span V Ls (bl_op S F) I m /\ abl_lies V Ls J (bl_after S X F) m)")
			`(Lsyl (!! abl_opAll m) (Lmpd ,both (eord
				(exp (Lsyl (Lsyl anr (bi1i abl_layLetIs)) (mpbid (Lsyl abl_layLetC ,args3) anr)))
				(exp (sylc absurd (Lsyl (Lsyl anl (bi1i abl_layFuseIs)) (mpbid (Lsyl abl_layFuseC ,args3) anr)) ,(pth 'anl 'anr)))))))
		(define a-fused "(sx_bLet X F (sx_bBranch C U W))")
		(define set1 "(bl_set S X (sx_pConst (sx_B1 sx_Z)))")
		(define set0 "(bl_set S X (sx_pConst sx_Z))")
		(define (its-fuse c) (s "(bl_fuse X F (sx_bBranch " c " U W))"))
		(theorem F pub abl_liesFuse ((V Ls X F C U W S I class) (bound c u m n set))
			(s (at-body a-fused) #" /\ ~ sx_head " (its-fuse "C") " = sym_Z -> " (fork-out "(bl_test S F)" (its-fuse "C") "U" set1 "W" set0))
			`(Lsyl (!! abl_forkAll c u m n) (Lmpd ,both (eord
				(exp (sylc absurd ,(pth 'anl 'anr) (Lsyl (Lsyl anl (bi1i abl_layLetIs)) (mpbid (Lsyl abl_layLetC ,args3) anr))))
				(exp (mpbid (Lsyl abl_layForkC (iand (iand ,same ,same) (iand (La1i sx_arg2Node) (La1i sx_arg3Node))))
					(Lsyl (Lsyl anr (bi1i abl_layFuseIs)) (mpbid (Lsyl abl_layFuseC ,args3) anr))))))))
		(theorem F pub abl_liesDo ((V Ls F J S I class) (bound m set)) (s (at-body "(sx_bDo F J)") #" -> E. m (abl_span V Ls (bl_op S F) I m /\ abl_lies V Ls J S m)")
			`(Lsyl (!! abl_opAll m) (mpbid (Lsyl abl_layOpC (iand (sylc bl_opEq ,same (La1i sx_arg1Node)) (iand (La1i sx_arg2Node) ,same)))
				(Lsyl abl_layIsDo (iand (La1i sx_headNode) (!! abl_layInv ,@dummies))))))
		(define word-is `(sylc bl_testEq ,same (Lsyl sx_bWord_eq (La1i sx_arg1Node))))
		(theorem F pub abl_liesBranch ((V Ls C U W S I class) (bound c u m n set))
			(s (at-body "(sx_bBranch C U W)") " -> " (fork-out "(bl_test S (sx_bWord C))" octet-84 "U" "S" "W" "S"))
			`(Lsyl (!! abl_forkAll c u m n) (mpbid (Lsyl abl_layForkC (iand (iand ,word-is ,same) (iand (La1i sx_arg2Node) (La1i sx_arg3Node))))
				(Lsyl abl_layIsBranch (iand (La1i sx_headNode) (!! abl_layInv ,@dummies))))))
		(theorem F pub abl_liesEnd ((V Ls J S I class) (bound q e set))
			(s (at-body "J") #" /\ " is-end #" -> E. q E. e ((sx_isNat q /\ (natv q = pAdd u400000 e /\ paLT (natv q) elf_codeEnd)) /\ abl_span V Ls (bl_end S J Ls q) I e)")
			`(Lsyl (bi1i (!! abl_layEndIs q e)) (Lsyl abl_layIsEnd (iand anr ,inv))))

		# -- It lies there if its parts do

		(theorem F abl_atSetC ((J S I O R K class)) #"J = O /\ (S = R /\ I = K) -> (xSet (pr J (pr S I)) <-> xSet (pr O (pr R K)))" '(:steps (by congr)))
		(theorem F abl_atSet ((J S I class) (bound j t a set)) (s sets " -> xSet (pr J (pr S I))")
			`(!! opsUse j anl (!! opsUse t ,(pth 'anl 'anr 'anl) (!! opsUse a (Lsyl ,(pth 'anr 'anr) ,(up 2))
				(mpbid (Lsyl abl_atSetC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i (xSetP xSetS (xSetP xSetS xSetS))))))))
		(theorem F abl_layEdgeI ((V Ls J S I class) (i y set) (bound j t a set))
			(s "(" sets #" /\ y = pr J (pr S I)) /\ abl_layBody V Ls i J S I -> iterEdge i y (abl_layRule V Ls)")
			(let ((eqs `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (own (λ (k . path) `(Lsyl ,(apply pth (append '(anl anl) path)) ,(up k)))))
				`(Lsyl (bi2i abl_layEdgeAt) (Lsyl (bi2i (!! abl_layEdgeIs j t a)) (!! abl_put j ,(own 0 'anl) (!! abl_put t ,(own 1 'anr 'anl) (!! abl_put a ,(own 2 'anr 'anr)
					(iand ,(tr (pth (up 3) 'anl 'anr) `(sylc xPairEq ,(sym (at 3 1)) (sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3)))))
						(mpbird (Lsyl abl_layBodyC ,eqs) (Lsyl anr ,(up 3)))))))))))
		(theorem F abl_lies0 ((G wff) (V Ls J S I class) (bound i y j t a set) (hs #"G -> xSet J /\ (xSet S /\ xSet I)") (h "G -> abl_layBody V Ls i J S I")) "G -> abl_lies V Ls J S I"
			`(Lmpd (Lsyl (!! abl_atSet j t a) hs) (!! sx_indI0c y (exp (!! iald i (Lsyl (!! abl_layEdgeI j t a) (iand (iand (Lsyl hs anl) anr) (Lsyl h anl))))))))
		# X, which Y is, is in the set I of the edge
		(define (member eq p) `(sylc xElL ,eq (Lsyl sx_elOf (Lsyl (bi2i mMember) ,p))))
		(theorem F abl_lies1 ((G wff) (V Ls J S I X class) (bound i x y j t a set) (hs #"G -> xSet J /\ (xSet S /\ xSet I)") (hx "G -> sx_ind (abl_layRule V Ls) X")
				(h #"G /\ X e. i -> abl_layBody V Ls i J S I")) "G -> abl_lies V Ls J S I"
			`(Lmpd (Lsyl (!! abl_atSet j t a) hs) (Lmpd hx (!! sx_indI1c x y (exp (exp (!! iald i (exp
				(Lsyl (!! abl_layEdgeI j t a) (iand (iand (Lsyl hs ,(up 3)) ,(at 3 2)) (Lsyl h (iand ,(up 3) ,(member (at 3 1) 'anr)))))))))))))
		(theorem F abl_lies2 ((G wff) (V Ls J S I X Z class) (bound i x z y j t a set) (hs #"G -> xSet J /\ (xSet S /\ xSet I)") (hx "G -> sx_ind (abl_layRule V Ls) X") (hz "G -> sx_ind (abl_layRule V Ls) Z")
				(h #"G /\ (X e. i /\ Z e. i) -> abl_layBody V Ls i J S I")) "G -> abl_lies V Ls J S I"
			`(Lmpd (Lsyl (!! abl_atSet j t a) hs) (Lmpd hz (Lmpd hx (!! sx_indI2c x z y (exp (exp (exp (!! iald i (exp (exp
				(Lsyl (!! abl_layEdgeI j t a) (iand (iand (Lsyl hs ,(up 5)) ,(at 5 3)) (Lsyl h (iand ,(up 5) (iand ,(member (at 5 1) (at 5 4)) ,(member (at 5 2) 'anr)))))))))))))))))
		(theorem F abl_layOpTo ((V Ls P X J S I M N class)) (s "M = N -> (" (op-lies "M") " <-> " (op-lies "N") ")") '(:steps (by congr)))
		(theorem F abl_layOpI ((V Ls P X J S I M class) (bound m set)) (s (op-lies "M") " -> abl_layOp V Ls P X J S I")
			`(Lsyl (bi2i (!! abl_layOpIs m)) (!! abl_put m (Lsyl abl_natSet ,(pth 'anl 'anl 'anl 'anr)) (mpbird (Lsyl abl_layOpTo anr) anl))))
		(theorem F abl_layForkTo ((V Ls P X K U S W R I C Q M N A B D E class))
			(s #"((C = A /\ Q = B) /\ (M = D /\ N = E)) -> (" (fork-lies "C" "Q" "M" "N") " <-> " (fork-lies "A" "B" "D" "E") ")") '(:steps (by congr)))
		(theorem F abl_layForkI ((V Ls P X K U S W R I C Q M N class) (bound c u m n set)) (s (fork-lies "C" "Q" "M" "N") " -> abl_layFork V Ls P X K U S W R I")
			(let* ((nats (pth 'anl 'anl 'anr 'anl 'anl)) (dist (pth 'anl 'anr 'anl)) (nN `(mpbid (Lsyl abl_layNat ,(snd dist)) (sylc pAddNat ,(snd nats) (Lsyl natvNat ,(fst dist))))))
				`(Lsyl (bi2i (!! abl_layForkIs c u m n)) (!! abl_put c (Lsyl abl_natSet ,(fst nats)) (!! abl_put u (Lsyl (Lsyl sx_indSet ,(fst dist)) anl)
					(!! abl_put m (Lsyl (Lsyl abl_natSet ,(snd nats)) ,(up 2)) (!! abl_put n (Lsyl (Lsyl abl_natSet ,nN) ,(up 3))
						(mpbird (Lsyl abl_layForkTo (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) ,(up 4)))))))))
		(define (sets-of j) (s "(xSet " j #" /\ (xSet S /\ xSet I))"))
		(define head '(La1i sx_headNode))
		# the body in the case of its form
		(define (in-case lemma p) `(Lsyl (bi2i abl_layBodyIs) ,(case lemma ((end) `(orld (orld ,p))) ((let) `(orld (orrd (iand ,head ,p)))) ((do) `(orrd (orld (iand ,head ,p)))) (else `(orrd (orrd (iand ,head ,p)))))))
		(theorem F pub abl_liesEndI ((V Ls J S I class)) (s "(" (sets-of "J") #" /\ " is-end #") /\ abl_layEnd V Ls J S I -> abl_lies V Ls J S I")
			`(!! abl_lies0 i y j t a ,(pth 'anl 'anl) ,(in-case 'end `(iand ,(pth 'anl 'anr) anr))))
		(theorem F pub abl_liesLetI ((V Ls X F J S I M class))
			(s "(" (sets-of a-let) #" /\ sx_head (bl_fuse X F J) = sym_Z) /\ (abl_span V Ls (bl_op S F) I M /\ abl_lies V Ls J (bl_after S X F) M) -> abl_lies V Ls " a-let " S I")
			`(!! abl_lies1 i x y j t a ,(pth 'anl 'anl) ,(pth 'anr 'anr) ,(in-case 'let
				`(orld (mpbird (Lsyl abl_layLetC ,args3) (Lsyl (bi2i abl_layLetIs) (iand ,(pth 'anl 'anl 'anr) (Lsyl (!! abl_layOpI m) (iand ,(pth 'anl 'anr 'anl) anr)))))))))
		(theorem F pub abl_liesDoI ((V Ls F J S I M class))
			(s (sets-of "(sx_bDo F J)") #" /\ (abl_span V Ls (bl_op S F) I M /\ abl_lies V Ls J S M) -> abl_lies V Ls (sx_bDo F J) S I")
			`(!! abl_lies1 i x y j t a anl ,(pth 'anr 'anr) ,(in-case 'do
				`(mpbird (Lsyl abl_layOpC (iand (sylc bl_opEq ,same (La1i sx_arg1Node)) (iand (La1i sx_arg2Node) ,same))) (Lsyl (!! abl_layOpI m) (iand ,(pth 'anl 'anr 'anl) anr))))))
		(define (fork-in x k u st w rt)
			(s "((abl_span V Ls " x #" I A /\ abl_span V Ls (abl_jcc " k #" Q) A M) /\ ((sx_isNat Q /\ pAdd M (natv Q) = N) /\ paLT (pAdd u400000 N) elf_codeEnd)) /\ "
				"(abl_lies V Ls " u " " st #" M /\ abl_lies V Ls " w " " rt " N)"))
		(define its-fork `(Lsyl (!! abl_layForkI c u m n) (iand ,(pth 'anl 'anr 'anl) anr)))
		(define arms '(iand (La1i sx_arg2Node) (La1i sx_arg3Node)))
		(theorem F pub abl_liesBranchI ((V Ls C U W S I A Q M N class))
			(s (sets-of "(sx_bBranch C U W)") #" /\ (" (fork-in "(bl_test S (sx_bWord C))" octet-84 "U" "S" "W" "S") ") -> abl_lies V Ls (sx_bBranch C U W) S I")
			`(!! abl_lies2 i x z y j t a anl ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr) ,(in-case 'branch
				`(mpbird (Lsyl abl_layForkC (iand (iand ,word-is ,same) ,arms)) ,its-fork))))
		(theorem F pub abl_liesFusedI ((V Ls X F J S I A Q M N class))
			(s "(" (sets-of a-let) #" /\ ~ sx_head (bl_fuse X F J) = sym_Z) /\ (" (fork-in "(bl_test S F)" "(bl_fuse X F J)" "(sx_arg2 J)" set1 "(sx_arg3 J)" set0) ") -> abl_lies V Ls " a-let " S I")
			`(!! abl_lies2 i x z y j t a ,(pth 'anl 'anl) ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr) ,(in-case 'let
				`(orrd (mpbird (Lsyl abl_layFuseC ,args3) (Lsyl (bi2i abl_layFuseIs) (iand ,(pth 'anl 'anl 'anr) ,its-fork)))))))
		(theorem F pub abl_liesFuseI ((V Ls X F C U W S I A Q M N class))
			(s "(" (sets-of a-fused) #" /\ ~ sx_head " (its-fuse "C") #" = sym_Z) /\ (" (fork-in "(bl_test S F)" (its-fuse "C") "U" set1 "W" set0) ") -> abl_lies V Ls " a-fused " S I")
			`(!! abl_lies2 i x z y j t a ,(pth 'anl 'anl) ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr) ,(in-case 'let
				`(orrd (mpbird (Lsyl abl_layFuseC ,args3) (Lsyl (bi2i abl_layFuseIs) (iand ,(pth 'anl 'anl 'anr)
					(mpbird (Lsyl abl_layForkC (iand (iand ,same ,same) ,arms)) ,its-fork))))))))

		# -- The code of a body behind no instructions

		(theorem F abl_noOctets () "natv (list_len sx_Nil) = mz" '(mEqTr (ax_mp (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_SlotSized sx_isListSized)) sxa_lenN) natvEq) natv_Z))
		(theorem F pub abl_textNone ((V E Ls I K class)) #"(xSet Ls /\ (pNat I /\ pNat K)) /\ abl_text V E (ab_puts sx_Nil Ls sx_Nil) I K -> pAdd I K = E"
			(let ((nIK `(sylc pAddNat ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr))))
				(tr (sym `(Dadd02 ,nIK)) `(sylc pAddEq ,same (La1i (ax_mp abl_noOctets Teqcom)))
					`(Lsyl anr (Lsyl anr (mpbid (Lsyl abl_textEq (sylc abs_oxPutsN ,(pth 'anl 'anl) (La1i sx_Nil_set))) anr))))))
		(theorem F abl_noWindow ((V I K class) (bound j set)) "T. -> abs_win V I K sx_Nil"
			`(!! iald j (exp (sylc absurd (Lsyl ordZeroLeast ,(pth 'anr 'anl)) (mpbid (Lsyl ordLtCongR (La1i abl_noOctets)) ,(pth 'anr 'anr))))))
		(theorem F pub abl_textHere ((V Ls I class)) #"xSet Ls /\ pNat I -> abl_text V I (ab_puts sx_Nil Ls sx_Nil) I mz"
			`(mpbird (Lsyl abl_textEq (sylc abs_oxPutsN anl (La1i sx_Nil_set))) (iand (La1i sx_isList_Nil) (iand (La1i (ax_mp tru (!! abl_noWindow j)))
				,(tr `(sylc pAddEq (Dadd02 anr) (La1i abl_noOctets)) '(Dadd02 anr))))))
		(define (code-at js i k m) (s "abl_text V " m " (ab_puts " js " Ls sx_Nil) " i " " k #" /\ abl_lies V Ls J S " m))
		(theorem F abl_codeIs ((V Ls Js J S I K class) (bound m set)) (s #"abl_code V Ls Js J S I K <-> sx_isList abs_ins Js /\ E. m (" (code-at "Js" "I" "K" "m") ")") 'biid)
		(theorem F abl_codeTo ((V Ls Js J S I K M N class)) (s "M = N -> (" (code-at "Js" "I" "K" "M") " <-> " (code-at "Js" "I" "K" "N") ")") '(:steps (by congr)))
		(theorem F pub abl_codeI ((V Ls Js J S I K M class)) (s #"(sx_isList abs_ins Js /\ pNat M) /\ (" (code-at "Js" "I" "K" "M") ") -> abl_code V Ls Js J S I K")
			`(Lsyl (bi2i (!! abl_codeIs m)) (iand ,(pth 'anl 'anl) (!! abl_put m (Lsyl abl_natSet ,(pth 'anl 'anr)) (mpbird (Lsyl abl_codeTo anr) (Lsyl anr anl))))))
		(theorem F pub abl_codeHere ((V Ls J S I class)) #"(xSet Ls /\ pNat I) /\ abl_lies V Ls J S I -> abl_code V Ls sx_Nil J S I mz"
			`(Lsyl abl_codeI (iand (iand (La1i sx_isList_Nil) ,(pth 'anl 'anr)) (iand (Lsyl abl_textHere anl) anr))))
		(theorem F pub abl_codeLies ((V Ls J S I class)) #"(xSet Ls /\ pNat I) /\ abl_code V Ls sx_Nil J S I mz -> abl_lies V Ls J S I"
			`(Lmpd (Lsyl anr (Lsyl (bi1i (!! abl_codeIs m)) anr)) (!! opsElim m (exp (mpbird (Lsyl abl_liesC (iand ,same (iand ,same
				,(tr (sym `(Dadd02 ,(pth 'anl 'anl 'anr))) `(Lsyl abl_textNone (iand (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr) (La1i pZeroNat))) ,(pth 'anr 'anl))))))) anrr)))))
))
