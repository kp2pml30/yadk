# Rows of rank 0 that end a body, by chains.scm: as add-emit-run, but on to `ended`, with the registers and the places as they were
#
# (add-last-run F NAME CLASSES HYPS BLOCK ITEM PRE TEXT MOST USED CHAIN) has the item opened, which is at Pi: ITEM has the texts of the 7 words. CHAIN has to write TEXT,
# and (has STATE 'pre) proves PRE
#   (finish-last STATE)                   on to `ended`, where no text is left
# (add-last-row F NAME RUN CLASSES HYPS SETS BLOCK ITEM PRE TEXT MOST USED HEAD) is `blr_last` from the run of that name: HEAD proves by SETS that the 7 words are sets
(define-library (backend baseline proof lastchains)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset arena-size)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof links) args-text add-linked name-at set-all has pool)
		(only (backend baseline proof anychains) settled)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:)
		(prefix (only (backend baseline proof loopshapes) F) backend/baseline/proof/loopshapes:)
		(prefix (only (backend baseline proof comes) F) backend/baseline/proof/comes:)
		(prefix (only (backend baseline proof branchtest) F) backend/baseline/proof/branchtest:))
	(export F last-hyps add-last-run add-last-row finish-last)
	(begin
		(define F (unit "backend/baseline/proof/lastchains"))
		(import-unit F backend/baseline/proof/rowchains:F)
		(import-unit F backend/baseline/proof/loopshapes:F)
		(import-unit F backend/baseline/proof/comes:F)
		(import-unit F backend/baseline/proof/branchtest:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define most-octets (offset "blc_most-octets"))

		# --The text that is given
		(theorem F blr_lastOn ((I L E class)) #"(pNat I /\ pNat L) /\ pAdd (pAdd I mz) L = E -> ~ paLT E I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_lastGrows ((V Ls X I J class)) #"blt_text V Ls X I J -> pNat J /\ ~ paLT J I"
			`(iand ,(on 'anl 'anl 'anr) (Lsyl blr_lastOn (iand (iand ,(on 'anl 'anl 'anl) (Lsyl natvNat (sylc list_lenTy ,(on 'anr 'anl) (La1i abs_byteSized)))) ,(on 'anr 'anr 'anr)))))

		# --What `ended` is given: the state S and D behind the row
		(define args (args-text '("A")))
		(define (behind m v k s d)
			(str "(blr_all J " v " Vf " m " A B C O S G In Qn H " s " " d " W Z F Rn mz Ls Ad Nb " k #" /\ (blm_same (blt_writes A B C S) E " m #" /\ blr_blocks E " m " A Nb)) -> blp_ok P L R bln_ended " m " " args " b N"))
		(define after-classes '(J Vf E A B C O S G In Qn H W Z F Rn Ls Ad Nb P L R N))
		(define (after-text e) (str "blr_afterLast J Vf " e " A B C O S G In Qn H W Z F Rn Ls Ad Nb P L R N b"))
		(define vars '(m v k s d))
		(define all-texts (str "A. m A. v A. k A. s A. d (" (behind "m" "v" "k" "s" "d") ")"))
		(def F local blr_afterLast ((J Vf E A B C O S G In Qn H W Z F Rn Ls Ad Nb P L R N class) (b set) (dummy m v k s d set)) wff all-texts)
		(define F
			(add-theorem F 'blr_afterLastC `((,@after-classes Mm Vv Kk Ss Dd class) (b ,@vars set))
				(str #"(((m = Mm /\ v = Vv) /\ k = Kk) /\ s = Ss) /\ d = Dd -> ((" (behind "m" "v" "k" "s" "d") ") <-> (" (behind "Mm" "Vv" "Kk" "Ss" "Dd") "))") '(:steps (by congr))))
		(define F
			(add-theorem F 'blr_afterLastIs `((,@after-classes class) (b set) (bound ,@vars set)) (str all-texts " -> " (after-text "E")) (named 'Lid)))
		(define F
			(add-theorem F 'blr_afterLastAt `((,@after-classes Mm Vv Kk Ss Dd class) (b set) (bound ,@vars set) (hM "xSet Mm") (hV "xSet Vv") (hK "xSet Kk") (hS "xSet Ss") (hD "xSet Dd"))
				(str (after-text "E") " -> " (behind "Mm" "Vv" "Kk" "Ss" "Dd"))
				(named (wits '((m hM) (v hV) (k hK) (s hS) (d hD))
					`(mpbid (Lsyl blr_afterLastC ,(fold (λ (p i) (if p `(iand ,p ,(at 5 i)) (at 5 i))) #false (iota 1 1 6)))
						(Lsyl ,(fold (λ (p v) (if p `(Lsyl (!! eal ,v) ,p) `(!! eal ,v))) #false vars) ,(up 5)))))))

		# --The start
		(define classes '(J V Vf M A B C O S G I Q H Sr D W Z F Ls Ad Nb K In Qn Rn P L R N))
		(define places '("op" "n" "a" "b" "c" "d" "v"))
		(define (words-text item)
			(let ((w (λ (i) (str "blt_at M Ti Pi blf_work_" (list-ref places i) " " (list-ref item i)))))
				(str "((" (w 0) #" /\ " (w 1) #") /\ (" (w 2) #" /\ " (w 3) #")) /\ ((" (w 4) #" /\ " (w 5) #") /\ " (w 6) ")")))
		(define (given item)
			(str #"((blm_ready P L M A N /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rn mz Ls Ad Nb K) /\ (((mem_raw_loadRel M (pAdd A blf_item) u8 Pi /\ blm_far (blr_behind A S) Ti) /\ ("
				(words-text item) #")) /\ (((pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ pNat Rn) /\ " (after-text "M") ")))"))
		(define proof-keys '(core nat-q nat-n same nat-0 ahead area layout has pre more nat-r item was sums then rest labels past nat-start))
		(define was (on 'anl 'anl 'anr))
		(define old-core (pth was 'anl 'anl 'anl))
		(define start
			(let* ((ready (on 'anl 'anl 'anl)) (sums (on 'anl 'anr 'anr 'anl 'anl)) (text (on 'anr 'anr)) (grown `(Lsyl blr_lastGrows ,text)) (nat-i (core-of old-core 'nat-i)) (rest (snd was))
					(room `(Lsyl blr_rowRoom (iand (iand (iand (iand (iand ,nat-i ,(fst (core-of old-core 'room))) (iand ,(fst grown) ,(pth sums 'anr 'anl))) ,(fst sums)) ,(snd grown)) ,(pth sums 'anr 'anr))))
					(cut `(Lsyl bls_coreCut (iand (iand ,old-core (sylc pAddNat ,(n most-octets) (La1i pZeroNat))) ,room))))
				(list (cons 'mem 'hM) (cons 'own (field "args")) (cons 'room most-octets) (cons 'next 0) (cons 'proofs proof-keys) (cons 'size arena-size) (cons 'field field) (cons 'words '())
					(cons 'core `(Lsyl blr_coreComes (iand (iand ,cut ,(pth rest 'anl 'anl 'anl)) ,text))) (cons 'nat-q '(La1i pZeroNat)) (cons 'nat-n (pth ready 'anl 'anr))
					(cons 'same #false) (cons 'ahead #false) (cons 'nat-0 nat-i) (cons 'area (snd ready)) (cons 'layout (pth ready 'anl 'anl 'anl)) (cons 'has (pth ready 'anl 'anl 'anr))
					(cons 'more (pth was 'anl 'anl 'anr)) (cons 'nat-r (on 'anl 'anr 'anr 'anl 'anr)) (cons 'left 0) (cons 'pre (on 'anr 'anl))
					(cons 'item (on 'anl 'anr 'anl)) (cons 'was was) (cons 'sums sums) (cons 'then (on 'anl 'anr 'anr 'anr))
					(cons 'row #true) (cons 'rest rest) (cons 'labels (pth was 'anl 'anr 'anr)) (cons 'past #false) (cons 'nat-start nat-i) (cons 'hv 'hV) (cons 'hk 'hK))))
		(define last-hyps '((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hV "xSet V") (hK "xSet K") (hS "xSet Sr") (hD "xSet D")))
		(define (run-goal block item pre text most)
			(str (given item) #" /\ ((" pre #") /\ blt_text Vf Ls " text " I In) -> blp_ok P L R bln_" (mm0-name block) " M " args " b (pAdd " (number-text most) " N)"))
		(define (add-last-run F name more hyps block item pre text most used chain)
			(add-linked F name `((,@classes Pi Ti ,@more class) (b set) (bound ,@(take pool used) set) ,@last-hyps ,@hyps) (run-goal block item pre text most)
				most used (list `(Lsyl bls_natA ,(core-of old-core 'order))) '(#false) (on 'anl 'anl 'anl 'anl 'anr) start chain))

		# --The row
		(define (add-last-row F name run more hyps sets block item pre text most used head)
			(let* ((x (λ steps (apply on (append '(anl anr anl) steps)))) (rg (x 'anr 'anr)) (does (string->symbol (str run "_does"))) (hyp-names (append (map car last-hyps) (map car hyps)))
					(all `(Lsyl blr_allLeft (iand ,rg ,(x 'anl 'anr))))
					(context `(iand (iand ,(x 'anl 'anl 'anl) ,all) (iand (iand ,(on 'anr 'anl) ,(snd `(Lsyl (blr_headWords ,@head) ,(on 'anr 'anr))))
						(iand (iand ,(x 'anr 'anl) ,(snd rg)) (Lsyl (!! blr_afterLastIs m v k s d) ,(on 'anl 'anr 'anr)))))))
				(add-theorem
					# without the names, as there would be too many
					(add-theorem F does `((,@classes Pi Ti ,@more class) (b set) ,@last-hyps ,@hyps) (run-goal block item pre text most)
						(named `(!! ,(string->symbol run) ,@(take pool used) ,@hyp-names)))
					(string->symbol name) `((,@classes Rg E X ,@more class) (b set) (bound p t m v k s d set) ,@last-hyps ,@hyps ,@sets)
					(str "(" pre #") /\ blt_text Vf Ls " text " I In -> blr_last J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K (blt_put" (foldr (λ (x r) (str " " x r)) "" item) ") E X In Qn Rn "
						(number-text most) " mz bln_" (mm0-name block) " P L R N b")
					`(exp (Lmpd (Lsyl (!! blr_itemOut p t) ,(on 'anr 'anl 'anl 'anl 'anr 'anl)) (!! opsElim p (!! opsElim t (exp (Lsyl (,does ,@hyp-names) (iand ,context ,(on 'anl 'anl)))))))))))

		# --The end
		(define (finish-last st)
			(let* ((now (λ (k) (core-of (has st 'core) k))) (to (now 'to)) (is `(Lsyl blr_noText (iand ,(pth to 'anr 'anl 'anr) (iand ,(now 'nat-i) ,(pth to 'anr 'anr)))))
					(old (pth (has st 'was) 'anl 'anl 'anl)) (ord (core-of old 'order)) (sums (has st 'sums)) (ahead (has st 'ahead))
					(core `(mpbid ,(apply congr (cons 'congr_bls_core (map (λ (i) (if (= i 9) is same)) (iota 0 1 18)))) ,(has st 'core)))
					(st (set-all st 'core core 'ahead (and ahead `(mtbird (Lsyl word_ltCongL (opsSym ,is)) ,ahead)))) (now (λ (k) (core-of core k)))
					(done (settled st (map (λ (i) (name-at st i)) '(3 4 5 6))))
					(room `(iand ,(pth sums 'anr 'anl) (Lsyl blr_rowEnd (iand (iand (iand (iand (iand ,(core-of old 'nat-i) ,(fst (core-of old 'room))) (iand ,(now 'nat-i) ,(pth sums 'anr 'anl)))
						(iand ,(core-of old 'nat-o) (Lsyl bls_natEnd ,ord))) ,(fst sums)) ,(snd (core-of old 'room))))))
					(whole `(iand ,(now 'ground) (iand (iand ,(now 'to) ,(now 'pos)) (iand ,room (iand ,(now 'places-type) ,(now 'places)))))))
				(list `(Lmpd (iand (iand (iand (iand ,whole ,(has st 'more)) ,(pth (has st 'was) 'anl 'anr)) ,(car done)) (Lsyl blr_rowDone (iand ,ord ,(cdr done))))
						(Lsyl (!! blr_afterLastAt ,@(map (λ (i) (name-at st i)) (iota 0 1 5)) xSetS ,(has st 'hv) ,(has st 'hk) hS hD) ,(has st 'then)))
					'() (+ (has st 'next) 9))))
))
