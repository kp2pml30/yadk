# What the 2 jumps at a block's end have in common: the arguments, and what the bottom asks of them
(define-library (backend amd64-baseline proof jumpargs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-ne)
		(backend amd64-baseline proof tac)
		(prefix (only (backend amd64-baseline proof arrive) F) backend/amd64-baseline/proof/arrive:)
		(prefix (only (backend amd64-baseline proof arglist) F) backend/amd64-baseline/proof/arglist:)
		(prefix (only (backend amd64-baseline proof exits) F) backend/amd64-baseline/proof/exits:)
		(prefix (only (backend amd64-baseline proof leap) F) backend/amd64-baseline/proof/leap:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/jumpargs"))
		(import-unit F backend/amd64-baseline/proof/arrive:F)
		(import-unit F backend/amd64-baseline/proof/arglist:F)
		(import-unit F backend/amd64-baseline/proof/exits:F)
		(import-unit F backend/amd64-baseline/proof/leap:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define args "(sxd_from1 (sxd_nats X))")

		# -- The memories that agree with the bottom's

		(def F local abl_mems ((N V M R class) (dummy h set)) class "{h | abl_mem N V M R h}")
		(theorem F abl_memsCg ((N V M R K H class)) "K = H -> (abl_mem N V M R K <-> abl_mem N V M R H)" '(:steps (by congr)))
		(theorem F abl_memsE ((N V M R K class)) "K e. abl_mems N V M R -> abl_mem N V M R K" '(!! sx_abE x v abl_memsCg))
		(theorem F abl_memsI ((N V M R K class)) "ws_isSet K -> abl_mem N V M R K -> K e. abl_mems N V M R" '(!! sx_abI x v abl_memsCg))
		(theorem F abl_freeIs ((W class) (bound k y u m set))
			#"abj_free W <-> A. k A. y A. u A. m ((k e. W /\ (pNat y /\ paLT y u2000)) /\ mem_raw_storeRel k (abp_cell y) u8 u m -> m e. W)" 'biid)
		(theorem F abl_memsFree ((N V M R class)) #"pNat N /\ ~ paLT elf_codeEnd (pAdd u400000 N) -> abj_free (abl_mems N V M R)"
			`(Lsyl (bi2i (!! abl_freeIs k y u m)) (!! iald k (!! iald y (!! iald u (!! ialda m (sylc abl_memsI (La1i ws_setSet)
				(Lsyl abl_memStore (iand (iand (Lsyl abl_memsE ,(pth 'anr 'anl 'anl)) anl) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr)))))))))))

		# -- The registers S and the memory H behind the arguments

		(theorem F abl_rcxOut () "abj_out u1 bl_order"
			(let ((list-t (λ (ns) (foldr (λ (n l) `(ax_mp ,l (ax_mp (ax_mp ,(sxb-isnat n) sx_isNat_el) sx_isList_Cons))) 'sx_isList_Nil ns))))
				(let out ((ns '(3 5 13 14 15 6 7 2 8 9 10 11)))
					(if (null? ns) 'abj_outNone
						`(ax_mp (iani (iani ,(sxb-isnat (car ns)) ,(list-t (cdr ns)))
							(iani (xSetN ,(nat 1)) (iani (ax_mp tru (mtbird (Lsyl Teqeq2 ,(sxb-natv (car ns))) (La1i ,(bkM-ne 1 (car ns))))) ,(out (cdr ns))))) abj_outMore)))))
		(define (stays n) (s "((pNat " n " /\\ ~ " n " = mz) /\\ abj_out " n " bl_order -> x_reg S " n " = x_reg R " n ")"))
		(theorem F abl_staysCg ((R S I J class)) (s "I = J -> (" (stays "I") " <-> " (stays "J") ")") '(:steps (by congr)))
		(theorem F abl_landedRcx ((L Q R K X S H class)) "abj_landed L Q R K X S H -> x_reg S x_rcx = x_reg R x_rcx"
			`(!! opsUse n (La1i (xSetN ,(nat 1))) (Lmpd (La1i (iani (iani ,(nat 1) ,(bkM-ne 1 0)) abl_rcxOut))
				(mpbid (Lsyl abl_staysCg anr) (Lsyl (!! eal n) (Lsyl (Lsyl ,(pth 'anl 'anr) (bi1i (!! abl_landedIs n))) anl))))))
		(theorem F abl_landedRax ((L Q R K X S H class)) "abj_landed L Q R K X S H -> pNat (x_reg R x_rax) -> pNat (x_reg S x_rax)" `(Lsyl ,(pth 'anl 'anl) (bi1i (!! abl_landedIs n))))
		(theorem F pub abl_jumpArgs ((G wff) (N V C E2 L T E M D X J class) (r k set) (bound q t set)
				(hs #"G -> (abl_mem N V M r k /\ (pNat N /\ ~ paLT elf_codeEnd (pAdd u400000 N))) /\ (sx_isPlaces E /\ ws_isSet J)")
				(hk #"G -> (abl_known L E r k D /\ abl_typed D) /\ ((sx_isList sxt_Nat X /\ paLT (natv (list_len X)) u1000) /\ yb_argsOk D (sxd_from1 (sxd_nats X)))")
				(h #"G /\ ((abl_mem N V M q t /\ x_reg q x_rcx = x_reg r x_rcx) /\ abl_placed L q t (yb_args D (sxd_from1 (sxd_nats X)))) -> abl_does N C V E2 L T J q t"))
			"G -> abl_does N C V E2 L T (bl_args E X J) r k"
			(let ((landed '(Lsyl anr anr)) (mem '(Lsyl abj_memE (Lsyl abl_memsE (Lsyl anl anr)))))
				`(!! abj_argsDo q t
					(iand ,(pth 'hs 'anr) (iand (Lsyl abl_memsFree ,(pth 'hs 'anl 'anr)) (sylc abl_memsI (La1i ws_setSet) ,(pth 'hs 'anl 'anl))))
					(iand (Lsyl abj_argList (iand ,(pth 'hk 'anl) (iand ,(pth 'hk 'anr 'anl 'anl) ,(pth 'hk 'anr 'anr)))) ,(pth 'hk 'anr 'anl 'anr))
					(Lsyl h (iand anl (iand
						(iand (Lsyl abj_memI (iand ,(fst mem) (Lmpd ,(snd mem) (Lsyl abl_landedRax ,landed)))) (Lsyl abl_landedRcx ,landed))
						(Lsyl abl_landedPlaced (iand (iand (Lsyl ,(pth 'hk 'anl 'anl) anl) (Lsyl ,(pth 'hk 'anr 'anl) anl)) ,landed))))))))

		# -- What the bottom asks of the arguments

		(theorem F abl_natsOf ((X Y class)) "X = Y -> (sx_isList sxt_Nat X <-> sx_isList sxt_Nat Y)" '(:steps (by congr)))
		(theorem F abl_argsBool ((U class)) #"sx_isList sxt_Nat U /\ ab_args U = sx_True -> paLT (natv (list_len U)) u1000"
			(let ((few (sxb-isnat 4096)) (len '(sylc list_lenTy anl (La1i sxt_NatSized))))
				`(mpbid (Lsyl ordLtCongR ,(sxb-natv 4096)) (mpbid (sylc sxa_ltV ,len (La1i ,few)) (Lsyl anr (sylc abs_boolT (Lsyl ab_namesTy anl) anr))))))
		(theorem F abl_stateCg ((M G J T class) (b set)) #"b = yb_state M G J /\ J = T -> b = yb_state M G T" (tr 'anl '(Lsyl abj_restCg anr)))
		(theorem F abl_jumpSame ((A B C D class)) #"A = B /\ C = D -> yb_jump A C = yb_jump B D" '(:steps (by congr)))
		(theorem F abl_jumpIndOf ((A B C D class)) #"A = B /\ C = D -> yb_jumpInd A C = yb_jumpInd B D" '(:steps (by congr)))
		(theorem F abl_argsOkCg ((G A B class)) "A = B -> (yb_argsOk G A <-> yb_argsOk G B)" '(:steps (by congr)))
		(theorem F abl_setCg ((X Y class)) "X = Y -> (ws_isSet X <-> ws_isSet Y)" '(:steps (by congr)))
		(theorem F abl_natsSetCg ((X Y class)) "X = Y -> (ws_isSet (sxd_nats X) <-> ws_isSet (sxd_nats Y))" '(:steps (by congr)))
		(theorem F abl_natsSetAll ((X class)) "T. -> sx_isList sxt_Nat X -> ws_isSet (sxd_nats X)"
			(by-list 'abl_natsSetCg '(mpbird (Lsyl abl_setCg (La1i sxd_natsNil)) (La1i sx_nilSet))
				`(mpbird (Lsyl abl_setCg (sylc sxd_natsCons (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at 3 1))) ,(at 3 2))) (sylc sxd_consSet (La1i sxd_natvSet) ,(ih 'abl_natsSetCg 3)))))
		(theorem F abl_argsSet ((X class)) (s "sx_isList sxt_Nat X -> xSet " args) '(Lsyl sxd_from1Set (sylc abl_natsSetAll (La1i tru) Lid)))
		(define args-set `(Lsyl abl_argsSet ,(pth 'anl 'anl 'anr)))
		(define types-set '(ax_mp abj_argsSet abj_typesSet))
		# in the contexts /\ n = natv C /\ x = the arguments
		(define old (pth (up 2) 'anl))
		(define (term-is lemma cg) `(Lsyl abl_stateCg (iand ,(pth (up 2) 'anr) ,(tr `(sylc ,lemma ,(pth (up 2) 'anl 'anl) ,(pth (up 2) 'anl 'anr)) `(Lsyl ,cg (iand ,(sym 'anlr) ,(sym 'anr)))))))
		(theorem F abl_jumpAsks ((P L C X class) (m g b set) (bound d w set))
			(s #"(sx_isNat C /\ sx_isList sxt_Nat X) /\ b = yb_state m g (sxd_term (sx_bJump C X)) -> E. w pr b w e. yb_step P L -> yb_argsOk g " args " /\\ E. d pr (natv C) d e. P")
			`(!! opsUse n (La1i sxd_natvSet) (!! opsUse x ,args-set (!! opsElim w (exp
				(Lmpd (Lsyl (!! abj_stepJump j) (mpbid (Lsyl abj_posCg (Lsyl ,(term-is 'sxd_termJump 'abl_jumpSame) anl)) anr)) (!! opsElim j (exp (iand
					(mpbid (Lsyl abl_argsOkCg ,(at 4 2)) ,(pth 'anr 'anr 'anl))
					(!! xPut d (xSetP ,types-set xSetS) (mpbird (Lsyl abj_edge (iand ,(sym (at 5 1)) anr)) ,(pth 'anl 'anr 'anr 'anr))))))))))))
		(theorem F abl_codeAt ((G A B S T V W class)) #"(A = B /\ S = T) /\ V = W -> (yb_at G A (yb_code S) V <-> yb_at G B (yb_code T) W)" '(:steps (by congr)))
		(theorem F abl_jumpIndAsks ((P L C X class) (m g b set) (bound c w u set))
			(s #"(sx_isNat C /\ sx_isList sxt_Nat X) /\ b = yb_state m g (sxd_term (sx_bJumpInd C X)) -> E. w pr b w e. yb_step P L -> yb_argsOk g " args " /\\ E. c E. u yb_at g (natv C) (yb_code c) u")
			`(!! opsUse n (La1i sxd_natvSet) (!! opsUse x ,args-set (!! opsElim w (exp
				(Lmpd (Lsyl (!! abj_stepJumpInd j v) (mpbid (Lsyl abj_posCg (Lsyl ,(term-is 'sxd_termJumpInd 'abl_jumpIndOf) anl)) anr)) (!! opsElim j (!! opsElim v (exp (iand
					(mpbid (Lsyl abl_argsOkCg ,(at 4 2)) ,(pth 'anr 'anr 'anl))
					(!! xPut c ,types-set (!! xPut u xSetS (mpbird (Lsyl abl_codeAt (iand (iand ,(sym (at 6 1)) anlr) anr)) ,(pth (up 2) 'anr 'anr 'anr 'anl))))))))))))))

		# -- The instruction of a jump, where the process is compared

		(define (leaps w a j) (s "((abl_jumps N V P R K " w " /\\ (abl_placed Ls R K (yb_args G " a ") /\\ abl_typed (yb_args G " a "))) /\\ " j ")"))
		(define (to-block b w a) (s "(J = yb_jump " b " " a " /\\ pr " b " " w " e. L)"))
		(define (to-code c t w a) (s "(J = yb_jumpInd " c " " a " /\\ yb_at G " c " (yb_code " t ") " w ")"))
		(define (either w a) (s "(E. b " (to-block "b" w a) " \\/ E. c E. s " (to-code "c" "s" w a) ")"))
		(theorem F abl_atJumpIs ((N V L Ls G J P R K class) (bound a b c s w set)) (s "abl_atJump N V L Ls G J P R K <-> E. a E. w " (leaps "w" "a" (either "w" "a"))) 'biid)
		(theorem F abl_leapCg ((N V L Ls G J P R K W U A B class) (bound b c s set)) (s "A = B /\\ W = U -> (" (leaps "W" "A" (either "W" "A")) " <-> " (leaps "U" "B" (either "U" "B")) ")") '(:steps (by congr)))
		(theorem F abl_toBlockCg ((L J A B D W class)) (s "B = D -> (" (to-block "B" "W" "A") " <-> " (to-block "D" "W" "A") ")") '(:steps (by congr)))
		(theorem F abl_toCodeCg ((G J A C D S T W class)) (s "C = D /\\ S = T -> (" (to-code "C" "S" "W" "A") " <-> " (to-code "D" "T" "W" "A") ")") '(:steps (by congr)))
		(define (put-leap arm) `(!! opsUse z anl (Lsyl (bi2i (!! abl_atJumpIs a b c s w)) (!! xPut a xSetS (!! xPut w hw (mpbird (Lsyl (!! abl_leapCg b c s) (iand ,(tr (at 3 2) (at 3 1)) anr)) (iand ,(pth (up 3) 'anr 'anl) ,arm)))))))
		(theorem F abl_atJumpTo ((N V L Ls G J P R K W A C class) (hw "xSet W") (hc "xSet C")) (s "xSet A /\\ " (leaps "W" "A" (to-block "C" "W" "A")) " -> abl_atJump N V L Ls G J P R K")
			(put-leap `(orld (!! xPut b hc (mpbird (Lsyl abl_toBlockCg anr) ,(pth (up 4) 'anr 'anr))))))
		(theorem F abl_atJumpCode ((N V L Ls G J P R K W A C T class) (hw "xSet W") (hc "xSet C") (ht "xSet T")) (s "xSet A /\\ " (leaps "W" "A" (to-code "C" "T" "W" "A")) " -> abl_atJump N V L Ls G J P R K")
			(put-leap `(orrd (!! xPut c hc (!! xPut s ht (mpbird (Lsyl abl_toCodeCg (iand anlr anr)) ,(pth (up 5) 'anr 'anr)))))))
))
