# The contract of `signed`, as `bl_sx`: a name of 32 bits with its sign, by MOVSXD, or one of another width as `move` has it
(define-library (backend baseline proof signeds)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go way-steps sum-text)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof links) name-at pool passing has word-at)
		(only (backend baseline proof fetches) reg-parts reg-nat reg-is reg-below as-parts low-text)
		(only (backend baseline proof fewnames) few few-names fetch-few move-few)
		(only (backend baseline proof chains) via-way via-emission returned retext)
		(only (backend baseline proof anychains) add-any any-binders any-text via-any finish-any)
		(prefix (only (backend baseline proof compares) F) backend/baseline/proof/compares:)
		(prefix (only (backend baseline proof fewnames) F) backend/baseline/proof/fewnames:))
	(export F signed-few)
	(begin
		(define F (unit "backend/baseline/proof/signeds"))
		(import-unit F backend/baseline/proof/compares:F)
		(import-unit F backend/baseline/proof/fewnames:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (is k) `(La1i ,(sxb-isnat k)))
		(define (lit-text k) (if (= k 0) "sx_Z" (str "(" (if (even? k) "sx_B0 " "sx_B1 ") (lit-text (quotient k 2)) ")")))
		(define opcode 99)

		# --The ways
		(define frame '(load A "signed-frame" W))
		(define within '(span A "head-frame" "signed-frame"))
		(define third 65536)
		(define rr-text (str "(blo_rr " (number-text opcode) " U V S T)"))
		(theorem F blw_signedLow ((U V S T class))
			(str #"pNat U /\ (pNat V /\ (pNat S /\ pNat T)) -> " (sum-text (+ 72 (+ (* 256 opcode) (* 192 third))) '(4 U) (list (* 8 third) 'V) '(1 S) (list third 'T)) " = " rr-text) (proof (by lia)))
		(define signed-fetch
			(list "blw_signedFetch" "signed" `((below Rv 16) (below Y 4096) ,frame) '((at A 0) Rv Y 32) '() within
				`((load A "fetch-frame" (word "signed+36")) (load A ,(saved "fetch" 1) Rv) ,frame) (ok-goal "fetch" '("A" "Y" "Rv"))))
		(define signed-text
			(list "blw_signedText" "signed+36" `((below U 2) (below V 8) (below S 2) (below T 8) (load A ,(saved "fetch" 1) (lin 0 (8 U) (1 V))) (here 16) ,frame)
				'((at A 0) (lin 0 (8 S) (1 T))) '() '(out 16) `((low 0 3 ,rr-text blw_signedLow (U V S T)) (load A "pos" (at O 3))) (leads-goal '("A"))))
		(define signed-move
			(list "blw_signedMove" "signed" `((below Rv 16) (below Y 4096) (below Wv 256) (fact (eq Wv 32) no ,(str "~ Wv = " (number-text 32))) ,frame) '((at A 0) Rv Y Wv) '() within
				`((load A "move-frame" (word "signed+49")) ,frame) (ok-goal "move" '("A" "Rv" "Y"))))
		(define signed-back (list "blw_signedBack" "signed+49" (list frame) '((at A 0)) '() within '() (leads-goal '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list signed-fetch signed-text signed-move signed-back)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list signed-text signed-back)))

		# --By the width
		(define is32 (str "Wn = " (lit-text 32)))
		(define sx-text "(bl_sx U Wn Rg Y X)")
		(theorem F blr_sxOf32 ((U Wn Rg Y X class)) (str is32 " -> " sx-text " = bl_load U Y Rg (bl_rr " (lit-text opcode) " Rg (bl_reg U Y Rg) X)")
			`(Lsyl ws_ifT (mpbird (sylc sxa_eqV (mpbird sx_indCong ,(is 32)) ,(is 32)) Lid)))
		(theorem F blr_sxOther ((U Wn Rg Y X class)) (str #"sx_isNat Wn /\ ~ " is32 " -> " sx-text " = bl_mov U Rg Y X")
			`(Lsyl ws_ifF (mtbird (sylc sxa_eqV anl ,(is 32)) anr)))
		(theorem F blr_not32 ((Wn class)) (str #"sx_isNat Wn /\ ~ " is32 " -> ~ natv Wn = " (number-text 32))
			`(mtd anr (exp (Lmpd ,(tr 'anr (sym (sxb-natv 32))) (sylc natvInj anll ,(is 32))))))

		# --signed
		(define args '("A" "(natv Rg)" "(natv Y)" "(natv Wn)"))
		(define classes '(Y Rg Wn))
		(define pre #"(blr_named U Y /\ abl_num Rg) /\ (sx_isNat Wn /\ paLT (natv Wn) u100)")
		(define (steps . xs) (fold (λ (n x) (+ n (if (number? x) x (apply way-steps x)))) 0 xs))
		(define most (max (steps signed-fetch (list-ref fetch-few 3) signed-text) (steps signed-move (list-ref move-few 3) signed-back)))
		(define used 30)
		(define signed-named (list 'blr_signedAny "signed" 13 most used))
		(define signed-few (few 'blr_signedFew signed-named))
		# from a proof of PRE with its case
		(define (named-in p) (pth p 'anl 'anl 'anl))
		(define (num-in p) (pth p 'anl 'anl 'anr))
		(define (width-in p) (pth p 'anl 'anr))
		(define (operand st) (let ((p (has st 'pre))) `(iand ,(named-in p) ,(num-in p))))
		(define nats (list (λ (p) (reg-nat (num-in p))) (λ (p) `(Lsyl natvNat ,(pth (named-in p) 'anl 'anl))) (λ (p) `(Lsyl natvNat ,(fst (width-in p))))))
		(define (start-items st) (let ((p (has st 'pre))) (list (cons '(below Rv) (reg-below (num-in p))) (cons '(below Y) (pth (named-in p) 'anl 'anr)))))
		(define (own st) (num-in (has st 'pre)))
		(define (fetched st)
			`(Lsyl (!! blr_regNum ,@(map (λ (i) (name-at st i)) (iota 0 1 8))) (iand (iand ,(core-of (has st 'core) 'places) ,(named-in (has st 'pre))) ,(own st))))
		(define (signed-case F name extra equal chain) (add-any F name classes "signed" args 13 sx-text '("A") (str "(" pre #") /\ " extra) most used nats equal chain))
		(define F
			(signed-case F "blr_signedAny_32" is32 (list #false #false #false (λ (p) (sym (tr `(Lsyl natvEq ,(snd p)) (sxb-natv 32)))))
				(retext (λ (st) `(Lsyl blr_sxOf32 ,(snd (has st 'pre))))
					(via-way signed-fetch start-items
						(via-any fetch-few operand
							(returned signed-text (passing (list #false (λ (st) (reg-is (fetched st))))
								(via-emission signed-text
									(λ (st) (append (reg-parts (own st) 'U 'V) (append (reg-parts (fetched st) 'S 'T)
										(list (cons (list 'load 'A (saved "fetch" 1)) (as-parts (own st) (word-at st (saved "fetch" 1))))))))
									(λ (in) (λ (to post) `(Lsyl blo_doRR (iand (iand ,to (iand ,(own in) ,(fetched in))) ,(low-text (post 1) (congr 'congr_blo_rr (sxb-natv opcode) same same same same))))))
									(finish-any (list #false))))))))))
		(define (other st) (let ((p (has st 'pre))) `(iand ,(fst (width-in p)) ,(snd p))))
		(define F
			(signed-case F "blr_signedAny_other" (str "~ " is32) (list #false #false #false #false)
				(retext (λ (st) `(Lsyl blr_sxOther ,(other st)))
					(via-way signed-move
						(λ (st) (let ((width (width-in (has st 'pre))))
							(append (start-items st) (list (cons '(below Wv) `(iand (Lsyl natvNat ,(fst width)) ,(snd width))) (cons '(fact (eq Wv 32)) `(Lsyl blr_not32 ,(other st)))))))
						(via-any move-few operand
							(returned signed-back (via-way signed-back (λ (st) '()) (finish-any (list #false)))))))))
		(define F
			(add-theorem F 'blr_signedAny (any-binders classes used) (any-text "signed" args 13 sx-text most '("A") pre)
				(let ((by (λ (name) `(exp (Lsyl (!! ,name ,@(take pool used) hM hA hB hC hO hG hV hK) (iand (Lsyl anl anl) (iand ,(on 'anl 'anr 'anl) (iand ,(on 'anl 'anr 'anr) anr))))))))
					`(casesd ,(by 'blr_signedAny_32) ,(by 'blr_signedAny_other)))))
		(define F (few-names F 'blr_signedFew signed-named classes args sx-text '("A") pre))
))
