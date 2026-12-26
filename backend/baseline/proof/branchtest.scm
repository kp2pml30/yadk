# The rest of `sink-branch` behind `fetch`, where no comparison waits: the test of the register Ro for 0, and the state where it jumps to `first-arm`
(define-library (backend baseline proof branchtest)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) sym)
		(only (backend baseline proof common) field ok-goal arena-size)
		(only (backend baseline proof ways) way-steps)
		(only (backend baseline proof relate) core-of writes)
		(only (backend baseline proof regions) region-far)
		(only (backend baseline proof links) args-text add-linked)
		(only (backend baseline proof chains) via-emission has pool)
		(only (backend baseline proof fetches) reg-parts reg-nat reg-is low-text)
		(only (backend baseline proof branchways) branch-test)
		(prefix (only (backend baseline proof fetches) F) backend/baseline/proof/fetches:)
		(prefix (only (backend baseline proof rests) F) backend/baseline/proof/rests:)
		(prefix (only (backend baseline proof rewound) F) backend/baseline/proof/rewound:)
		(prefix (only (backend baseline proof branchways) F) backend/baseline/proof/branchways:))
	(export F test-steps fetched)
	(begin
		(define F (unit "backend/baseline/proof/branchtest"))
		(import-unit F backend/baseline/proof/fetches:F)
		(import-unit F backend/baseline/proof/rests:F)
		(import-unit F backend/baseline/proof/rewound:F)
		(import-unit F backend/baseline/proof/branchways:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (is k) `(La1i ,(sxb-isnat k)))

		# --The end of a text without instructions
		(theorem F blr_noText ((V E P Ls class)) #"(ws_isSet Ls /\ ws_isSet sx_Nil) /\ (pNat P /\ abl_text V E (ab_puts sx_Nil Ls sx_Nil) P mz) -> P = E"
			(let* ((none `(mEqTrd (Lsyl natvEq (Lsyl list_lenEq (sylc abs_oxPutsN anll anlr))) (mEqTrd (Lsyl natvEq (La1i abs_lenNil)) (La1i natv_Z)))) (nat (on 'anr 'anl)))
				`(mEqTrd (mEqTrd (Lsyl blm_zero ,nat) (Lsyl blm_zero (sylc pAddNat ,nat ,(n 0)))) (mEqTrd (sylc pAddEq ,same (opsSym ,none)) ,(on 'anr 'anr 'anr 'anr)))))
		(theorem F blr_noRoom ((Q class)) "pNat Q -> pAdd mz Q = Q" (proof (by lia)))

		# --What is given
		(define seven (number-text 7))
		(define (held m) (str "mem_raw_loadRel " m " (pAdd A blf_held) u8 mz"))
		(define (core x i q) (str "bls_core J V " x " A B C O S G " i " " q " H (sx_arg1 Sr) D Mi "))
		(define done
			(str #"((blr_all J V Vf y A B C O S G (pAdd I " seven #") Qq H Sr D W Z F (ms Rn) mz Ls Ad Nb K /\ pAdd I " seven #" = Mi) /\ (" (held "y") #" /\ (blm_same (bls_writes A C S) M y /\ blr_blocks M y A Nb)))"))
		(define goal (str "blp_ok P L R bln_first_arm y " (args-text (list "A" (number-text #x84) "mz")) " b N"))
		(define classes '(J V Vf M A B C O S G I Qq H Sr D W Z F Rn Ls Ad Nb K Mi P L R N))
		(define then (str "blr_afterTest" (foldr (λ (c r) (str " " (symbol->string c) r)) " b" classes)))
		(def F local blr_afterTest ((J V Vf M A B C O S G I Qq H Sr D W Z F Rn Ls Ad Nb K Mi P L R N class) (b set) (dummy y set)) wff (str "A. y (" done " -> " goal ")"))
		(theorem F blr_afterTestAt ((J V Vf M A B C O S G I Qq H Sr D W Z F Rn Ls Ad Nb K Mi P L R N class) (b set) (bound y set)) (str then " -> " done " -> " goal) (named '(!! eal y)))
		(define fetched
			(str #"(blm_ready P L M A N /\ (" (core "M" "I" (str "(pAdd " seven " Qq)")) #"(bl_ri (sx_B1 (sx_B1 (sx_B1 sx_Z))) Ro (sx_iQuad sx_Z) sx_Nil) Ls sx_Nil /\ pNat Qq)) /\ "
				#"(((bls_more W M A B C O Z F (ms Rn) (sx_arg2 Sr) mz /\ ((abl_regsOk Sr /\ natv (list_len (sx_arg2 Sr)) = " (number-text 12) #") /\ blr_labels (sx_arg1 Sr) Ls Nb)) /\ "
				#"blr_rest J V Vf M A B O I H Ls Ad Nb K) /\ (abl_num Ro /\ " (held "M") "))"))
		(define given (str "(" fetched #") /\ " then))
		(define g (λ path (apply on (cons 'anl path))))
		(define ready (g 'anl 'anl))
		(define core-0 (g 'anl 'anr 'anl))
		(define rest-0 (g 'anr 'anl 'anr))
		(define start
			(list (cons 'mem 'hM) (cons 'own (field "args")) (cons 'room 7) (cons 'next 0) (cons 'proofs '(core nat-q nat-n same nat-0 ahead area layout has more old regs rest num held then)) (cons 'size arena-size)
				(cons 'field field) (cons 'words '()) (cons 'core core-0) (cons 'nat-q (g 'anl 'anr 'anr)) (cons 'nat-n (pth ready 'anl 'anr)) (cons 'same #false) (cons 'ahead #false)
				(cons 'nat-0 (core-of core-0 'nat-i)) (cons 'area (snd ready)) (cons 'layout (pth ready 'anl 'anl 'anl)) (cons 'has (pth ready 'anl 'anl 'anr)) (cons 'more (g 'anr 'anl 'anl 'anl))
				(cons 'left 0) (cons 'old core-0) (cons 'regs (g 'anr 'anl 'anl 'anr)) (cons 'rest rest-0) (cons 'num (g 'anr 'anr 'anl)) (cons 'held (g 'anr 'anr 'anr)) (cons 'then 'anr)))

		# --The test
		(define small7
			`(iand (iand ,(is 7) (mpbird (Lsyl word_ltCongL ,(sxb-natv 7)) (La1i ,(bkM-lt 7 16))))
				(mpbird (sylc sxa_ltV ,(is 7) ,(is 8)) (mpbird (sylc abs_oxLtCg ,(sxb-natv 7) ,(sxb-natv 8)) (La1i ,(bkM-lt 7 8))))))
		(define octets-is
			(let ((then (λ (p) `(sylc pAddEq ,same (sylc pMulEq ,same ,p)))))
				(then (then `(sylc pAddEq (sylc pAddEq ,same (sylc pAddEq (sylc pMulEq ,same ,(sxb-natv 7)) ,same)) (sylc pMulEq ,same (La1i natv_Z)))))))
		(define test-steps (apply way-steps branch-test))
		(define ends
			(λ (st)
				(let* ((old (λ (k) (core-of (has st 'old) k))) (now (λ (k) (core-of (has st 'core) k))) (ord (old 'order)) (step `(Lsyl blm_sameLess (iand (Lsyl bls_turnsWrites ,ord) ,(has st 'same)))) (rest (has st 'rest)) (to (now 'to))
						(is-end `(Lsyl blr_noText (iand ,(pth to 'anr 'anl 'anr) (iand ,(now 'nat-i) ,(pth to 'anr 'anr)))))
						(core `(mpbid ,(apply congr (cons 'congr_bls_core (map (λ (i) (case i ((10) `(Lsyl blr_noRoom ,(has st 'nat-q))) ((14) `(opsSym ,is-end)) (else same))) (iota 0 1 18)))) ,(has st 'core)))
						(rests `(Lsyl blr_restOn (iand (iand (iand ,ord ,step) (iand (iand ,(old 'nat-i) ,(now 'nat-i)) ,(has st 'ahead))) ,rest)))
						(still `(Lsyl blr_noneWaits (iand ,(pth (has st 'more) 'anl 'anr) ,same)))
						(blocks `(Lsyl blr_blocksFar (iand (iand ,ord (iand ,(region-far ord writes '(("arena" B))) ,step)) ,(pth rest 'anr 'anl)))))
					(list `(Lmpd (iand (iand (iand (iand (iand ,core ,(has st 'more)) ,(has st 'regs)) ,rests) ,is-end) (iand ,still (iand ,step ,blocks))) (Lsyl (!! blr_afterTestAt ,(has st 'here)) ,(has st 'then)))
						'() (+ (has st 'next) 1)))))
		(define used 3)
		(define F
			(add-linked F "blr_testFor0" `((,@classes Ro class) (b set) (bound ,@(take pool used) set) (hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z"))
				(str given " -> blp_ok P L R bln_sink_branch_49 M " (args-text '("A" "(natv Ro)")) " b (pAdd " (number-text test-steps) " N)")
				test-steps used (list `(Lsyl bls_natA ,(core-of core-0 'order)) (reg-nat (g 'anr 'anr 'anl))) (list #false (sym (reg-is (g 'anr 'anr 'anl)))) (pth ready 'anl 'anr) start
				(via-emission branch-test (λ (st) (reg-parts (has st 'num) 'U 'V))
					(λ (in) (λ (to post) `(Lsyl blo_doRI (iand (iand ,to (iand (iand ,small7 ,(has in 'num)) (La1i sx_isNat_Z))) ,(low-text (post 1) octets-is)))))
					ends)))
))
