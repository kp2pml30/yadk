# Contracts of procedures that may write labels, by the steps of chains.scm and 2 more. Behind such a call the ELF `V`, what waits for a block `K` and the words of the
# blocks may be others than before, so `same` and `ahead` of the state start again there; PAST has all changes up to it
#   (via-any CONTRACT PRE NEXT)   the call of a procedure that may write labels
#   (finish-any RESULTS)          as `finish`, for a chain with the state of `start-any`
#   (relabel LABELS NEXT)         (LABELS STATE) proves `blr_labels` of the places that a step has put
# In the state are besides: `rest`, that is `blr_rest` as it was behind the last such call, `labels`, `nat-start`, and HV and HK, that V and K are sets. ROW says that
# it is that of rowchains.scm: `same` is of what `bls_turns` has there, and PAST of all that a row may write
(define-library (backend baseline proof anychains)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) field)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof regions) region-far region-far-word)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof turns) turns-far)
		(only (backend baseline proof calls) core-text)
		(only (backend baseline proof links) args-text with-results set-all has word-at name-at words-behind area-behind link)
		(only (backend baseline proof going) going-text rest-text)
		(only (backend baseline proof chains) order-of chain-binders start add-by less split rest-nat contract-frame bound))
	(export any-text any-given start-any settled relabel via-any finish-any any-binders add-any)
	(begin
		(define str string-append)
		(define sets '(hA hB hC hO hG))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define blocks '("arena" B))
		(define (emits f) (list '("pos" "out-end") (list "head-frame" f) '(O End)))
		(define (nat-i core) (core-of core 'nat-i))
		(define (names st from) (map (λ (i) (name-at st i)) (iota from 1 (+ from 4))))

		# --The state
		(define (any-given k) (case k ((rest) (pth 'Lid 'anr 'anl 'anl)) ((labels) (pth 'Lid 'anr 'anl 'anr)) (else (pth 'Lid 'anr 'anr))))
		(define (start-any own-name room)
			(let ((st (start own-name room)))
				(set-all st 'rest (any-given 'rest) 'labels (any-given 'labels) 'pre (any-given 'pre) 'row #false 'past #false 'nat-start (has st 'nat-0) 'hv 'hV 'hk 'hK
					'proofs (append '(rest labels past nat-start) (has st 'proofs)))))
		# the change STEP from the number of octets MID to NEW, behind PAST
		(define (grown st past mid new step xs)
			(if past `(Lsyl (!! blr_changeThen ,@xs) (iand (iand (iand ,(has st 'nat-start) ,mid) ,new) (iand ,past ,step))) step))
		# `blr_rest` as it is here, and all changes up to here, or #false if there are none; XS are 4 names that can be bound
		(define (settled st xs)
			(let ((same (has st 'same)) (rest (has st 'rest)) (past (has st 'past)))
				(if (not same) (cons rest past)
					(let* ((ord (order-of st)) (own (has st 'own)) (was (has st 'nat-0)) (now (nat-i (has st 'core))) (ahead (or (has st 'ahead) `(Lsyl ordIrrefl ,was)))
							(row? (has st 'row)) (writes (if row? 'bls_turnsWrites 'bls_emitsWrites))
							(wide (if row? same `(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_emitsMore own (field "args")) ,ord) ,same)))))
						(cons
							`(Lsyl blr_restOn (iand (iand (iand ,ord (Lsyl blm_sameLess (iand (Lsyl ,writes ,ord) ,wide))) (iand (iand ,was ,now) ,ahead)) ,rest))
							(grown st past was now
								`(iand (iand (Lsyl blm_sameLess (iand (Lsyl blm_lessRight (Lsyl ,(if row? writes (less 'bls_emitsMore own own)) ,ord)) ,same)) ,ahead)
									(Lsyl blr_blocksFar (iand (iand ,ord (iand ,(if row? (turns-far ord "args" (list blocks)) (region-far ord (emits "args") (list blocks))) ,wide)) ,(pth rest 'anr 'anl))))
								xs))))))
		# the labels of the places, where a step has changed these
		(define (relabel labels next) (λ (st) (next (set-all st 'labels (labels st)))))

		# --Steps
		(define (via-any contract pre next)
			(let* ((room (list-ref contract 2)) (count (list-ref contract 4)) (f (field (contract-frame contract))) (change (pth 'Lid 'anr 'anr)) (same (pth change 'anl 'anl)) (core (pth 'Lid 'anr 'anl 'anl)) (ord (core-of core 'order)))
				(link (list-ref contract 3) (max count 12)
					(λ (st) (λ (in)
						(let* ((past (cdr (settled in (names st 4)))) (args-region (list (list f "args"))) (own (has in 'own)) (i (nat-i core)) (more (has in 'more))
								(wider (λ (lemma p) `(Lsyl blr_changeLess (iand (iand ,ord (Lsyl ,lemma ,ord)) ,p)))) (owned (wider (less 'bls_emitsMore f own) change)))
							(set-all in 'more (and more `(Lsyl (blr_moreAny hZ) (iand (iand ,ord ,(pth owned 'anl 'anl)) ,more)))
								'mem 'xSetS 'hv 'xSetS 'hk 'xSetS 'here (name-at st 0) 'core core 'rest (pth 'Lid 'anr 'anl 'anr) 'same #false 'ahead #false 'nat-0 i
								'past (grown in past (nat-i (has in 'core)) i (if (has in 'row) (wider 'bls_emitsWrites owned) owned) (names st 8))
								'area (area-behind in same) 'room (- (has st 'room) room) 'next (+ (has st 'next) 4)
								'words (words-behind in (name-at st 4) (λ (k) (>= k f)) same
									(λ (k) `(iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,ord) ,(n k))) ,(region-far-word ord k (region-far ord (cons blocks (emits f)) args-region) args-region))))))))
					(λ (st ready rest)
						`(Lsyl (!! ,(car contract) ,@(bound st count) ,(has st 'mem) ,@sets ,(has st 'hv) ,(has st 'hk))
							(iand (iand (iand ,ready ,(foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,rest) (names st 0)))
								(iand (iand ,(split st room) ,(rest-nat st room)) ,(word-at st (contract-frame contract))))
								(iand (iand ,(car (settled st (names st 4))) ,(has st 'labels)) ,(pre st)))))
					next)))
		(define (finish-any results)
			(λ (st)
				(let* ((nq (has st 'nat-q)) (cut `(Lsyl bls_coreCut (iand (iand ,(has st 'core) ,nq) (Lsyl blr_roomOver (iand ,(n (has st 'room)) ,nq))))) (now (settled st (names st 0))))
					(list (with-results (map (λ (r) (and r (r st))) results)
							`(Lsyl (!! blr_goingTo ,(has st 'here) ,(name-at st 0) ,(name-at st 1) ,(name-at st 2) ,(has st 'hv) ,(has st 'hk)) (iand ,(has st 'back) (iand (iand ,cut ,(car now)) ,(cdr now)))))
						'() (+ (has st 'next) 4)))))

		# --The shape of a contract
		(define (any-text block args room text steps results pre)
			(let ((frame (number-text (field (str block "-frame")))))
				(str #"((blm_ready P L M A N /\ " (going-text (str "(bls_emits A O S " frame ")") "X" (args-text results)) #") /\ ((" (core-text "M" "I" (str "(pAdd " (number-text room) " Q)") text)
					#" /\ pNat Q) /\ mem_raw_loadRel M (pAdd A " frame #") u8 W)) /\ ((" (rest-text "V" "M" "I" "K") #" /\ blr_labels U Ls Nb) /\ (" pre
					")) -> blp_ok P L R bln_" (mm0-name block) " M " (args-text args) " b (pAdd " (number-text steps) " N)")))
		(define (any-binders classes used)
			(let ((all (chain-binders classes used))) (cons (append '(Vf Ad Nb K) (car all)) (append (cdr all) (list '(hV "xSet V") '(hK "xSet K"))))))
		# as `add-chain`
		(define (add-any F name classes block args room text results pre most used nats equal chain)
			(add-by F name (any-binders classes used) (any-text block args room text most results pre) most used nats equal (any-given 'pre) (start-any (str block "-frame") room) chain))
))
