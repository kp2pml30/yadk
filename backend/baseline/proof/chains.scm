# Contracts of procedures and rows from ways and other contracts, 1 step after another: links.scm with the state of the compiler
#
# The state has the proofs of the parts of `bls_core` besides; ROOM is the number of octets that may still be written besides Q, and OWN the frame of the procedure
#   (via-way WAY KEYED NEXT)              a way that writes only to frames before OWN; (KEYED STATE) proves its items as in `needs`, without words and fields
#   (via-emission WAY KEYED TEXT NEXT)    one that emits: ((TEXT STATE) TO POST) proves the rest of the text from TO, `blo_to` before, and (POST I), its ends
#   (via-call CONTRACT PRE NEXT)          the call of a procedure, (PRE STATE) its condition; (returned WAY ..) in front of the next way
#   (retext EQ NEXT)                      the text to come, with ((EQ STATE)) equal to it
#   (finish RESULTS)                      back to the caller; RESULTS prove, or #false, that the results are those that it expects
# A state with `more`, that is `bls_more`, is that of a procedure that takes registers, or of a row. Its LEFT is how many places may still be assigned, and it has
#   (via-store WAY KEYED MORE NEXT)       a way that writes to the ring too: ((MORE STATE) POST) proves `bls_more` behind it
#   (via-assign VALUE-SET FRESH NEXT)     the call of `assign` with a value that VALUE-SET proves to be a set, (FRESH STATE) as `blr_assign` wants it
#   (via-turn CONTRACT PRE NEXT)          the call of a procedure that takes registers
#   (replace SLOT EQ NEXT)                as `retext`, for any argument of `bls_core`; (requeue EQ NEXT) for the queue
(define-library (backend baseline proof chains)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field arena-size)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof regions) region-far region-far-word region-less)
		(only (backend baseline proof relate) core-of marks)
		(only (backend baseline proof turns) turns-far)
		(only (backend baseline proof assigns) assign-steps)
		(only (backend baseline proof calls) call-text given-of core-text)
		(only (backend baseline proof links) args-text with-results pool set-all has word-at name-at words-behind area-behind joined via link passing returned known with-extra exchange add-linked))
	(export via-way via-emission via-call via-store via-assign via-turn passing returned retext replace requeue known with-extra word-at finish has order-of add-chain add-turn add-quiet chain-binders turn-binders
		turn-text turn-text-as turn-given pool start start-turn quiet-far add-by less split rest-nat contract-frame bound behind taken idle-to framed-by)
	(begin
		(define str string-append)
		(define sets '(hA hB hC hO hG))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define frames-end (field "args"))

		# --The state
		(define proof-keys '(core nat-q nat-n back same nat-0 ahead area layout has pre more nat-r))
		(define (order-of st) (core-of (has st 'core) 'order))
		(define (start own-name room)
			(let ((ready (given-of 'ready)))
				(list (cons 'mem 'hM) (cons 'own (field own-name)) (cons 'room room) (cons 'next 0) (cons 'proofs proof-keys) (cons 'size arena-size) (cons 'field field)
					(cons 'core (given-of 'core)) (cons 'nat-q (given-of 'nat-q)) (cons 'nat-n (pth ready 'anl 'anr)) (cons 'back (given-of 'back)) (cons 'same #false) (cons 'ahead #false)
					(cons 'nat-0 (core-of (given-of 'core) 'nat-i)) (cons 'area (snd ready)) (cons 'layout (pth ready 'anl 'anl 'anl)) (cons 'has (pth ready 'anl 'anl 'anr))
					(cons 'more #false) (cons 'nat-r #false) (cons 'left 0) (cons 'pre 'anr) (cons 'words (list (cons own-name (given-of 'word)))))))
		(define (turn-given k) (case k ((more) (pth 'Lid 'anr 'anl 'anl)) ((nat-r) (pth 'Lid 'anr 'anl 'anr)) (else (pth 'Lid 'anr 'anr))))
		(define (start-turn own-name room left)
			(set-all (start own-name room) 'more (turn-given 'more) 'nat-r (turn-given 'nat-r) 'pre (turn-given 'pre) 'left left))
		(define (less lemma f to) `(,lemma ,(bkM-nat f) ,(bkM-nat to) ,(le f to)))
		# a quiet procedure writes neither the ring nor `spare`: from the lemma for `bls_turns` that for `blr_quietSpans`, and `blm_far` of that and T
		(define (quiet? st) (let ((p (assq 'quiet st))) (and p (cdr p))))
		(define (by-region st lemma)
			(if (quiet? st) (cdr (assq lemma '((bls_emitsTurns . blr_emitsQuiet) (bls_marksTurns . blr_marksQuiet) (bls_turnsMore . blr_quietMore) (blr_turnTo . blr_quietTo)))) lemma))
		(define (quiet-far p f t)
			`(Lsyl blm_farAnd (iand ,(region-far p (list '("pos" "out-end") (list "head-frame" f) '(O End)) t) ,(region-far p (cons (list "head-frame" f) marks) t))))
		# that there are no less octets than at the start, behind a step from IN to CORE where MORE says so, or is #false as none are written
		(define (onward in core more)
			(cond ((not more) (has in 'ahead)) ((not (has in 'ahead)) more)
				(else `(Lsyl blr_further (iand (iand (iand ,(has in 'nat-0) ,(core-of (has in 'core) 'nat-i)) ,(core-of core 'nat-i)) (iand ,(has in 'ahead) ,more))))))
		# AFTER, a step from IN that has emitted by STEP: what `bls_more` says stays
		(define (turned in after step)
			(if (not (has in 'more)) after
				(let ((ord (order-of in)) (own (has in 'own)))
					(define (to lemma f k) `(Lsyl blm_sameLess (iand (Lsyl ,(less lemma f k) ,ord) ,step)))
					(set-all after 'more `(Lsyl (bls_moreStays hZ) (iand (iand ,ord ,(to 'bls_emitsMore own frames-end)) ,(has in 'more))) 'same (joined in (to (by-region in 'bls_emitsTurns) own own))))))
		# behind a step from IN to the memory HERE, a name, that gives CORE. STEP is `blm_same` for the area, and OWN-STEP for the caller; FIRST is that of what FAR proves apart
		# from the words from F on, before which none stays
		(define (behind st in here f core step own-step first far grows)
			(let ((args-region (list (list f "args"))) (ord (order-of in)))
				(set-all in 'mem 'xSetS 'here here 'core core 'same (joined in own-step) 'ahead (onward in core grows) 'area (area-behind in step)
					'words (words-behind in (name-at st 2) (λ (k) (>= k f)) first
						(λ (k) `(iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,ord) ,(n k))) ,(region-far-word ord k (far ord args-region) args-region)))))))
		# the same where STEP is of what `bls_emits` has for the own frame
		(define (moved st in here core step f first grows)
			(turned in (behind st in here f core step step first (λ (ord args-region) (region-far ord (list '("pos" "out-end") (list "head-frame" f) '(O End)) args-region)) grows) step))
		(define (taken st k) (set-all st 'next (+ (has st 'next) k)))
		# the words of the ENDS of a way, which (POST I) prove
		(define (new-words ends post) (zip (λ (e i) (cons (caddr e) (post i))) ends (iota 1 1 (+ 1 (length ends)))))
		(define (with-words st new) (let ((keys (map car new))) (set-all st 'words (append new (filter (λ (w) (not (member (car w) keys))) (has st 'words))))))
		# the state with the room K for the next step and the rest for later
		(define (split st k)
			(let ((rest (- (has st 'room) k)))
				(if (< rest 0) (error "chains: no room for" k))
				`(Lsyl (blr_split ,(bkM-nat k) ,(bkM-nat rest) ,(bkM-add k rest)) (iand ,(has st 'core) ,(has st 'nat-q)))))
		(define (rest-nat st k) `(sylc pAddNat ,(n (- (has st 'room) k)) ,(has st 'nat-q)))
		(define (own-word st) `(iani ,(bkM-nat (has st 'own)) ,(le (has st 'own) frames-end)))
		(define (with-gen keyed) (λ (st) (append (keyed st) (list (cons '(load A "gen") (core-of (has st 'core) 'gen))))))

		# behind a step from CORE that writes only to frames before that of ST: `bls_core`, and what stays
		(define (framed-by st core step)
			(let ((own (has st 'own)) (first (field "head-frame")))
				`(Lsyl (bls_framed ,@sets (iani ,(bkM-nat first) ,(le first first)) (iani ,(bkM-nat own) ,(le own own)) ,(own-word st)) (iand ,core ,step))))

		# --Steps
		(define (via-way way keyed next)
			(via way (with-gen keyed)
				(λ (st) (λ (in m post)
					(let* ((own (has st 'own)) (framed (framed-by st (has in 'core) (post 0))))
						(with-words (taken (moved st in m (fst framed) (snd framed) own (snd framed) #false) 1) (new-words (list-ref way 6) post)))))
				next))
		(define (via-emission way keyed text next)
			(let* ((ends (list-ref way 6)) (width (cadr (list-ref way 5))) (width-p `(iani ,(bkM-nat width) ,(le width 16))) (k (caddr (cadddr (list-ref ends (- (length ends) 1)))))
					(frames? (pair? (cddr (list-ref way 5)))) (here (λ (st) `(Lsyl (bls_here ,width-p) ,(has st 'core)))))
				(via way
					(λ (st) (append ((with-gen keyed) st) (list (cons '(base O) (fst (here st))) (cons '(apart A 0) (snd (here st))) (cons '(load A "pos") (core-of (has st 'core) 'pos)))))
					(λ (st) (λ (in m post)
						(let* ((to `(Lsyl ,(if frames? `(bls_wroteText ,(own-word st)) 'bls_textStays) (iand ,(has in 'core) ,(post 0))))
								(emitted `(Lsyl (,(if frames? 'bls_wrote 'bls_emitted) ,@sets ,width-p ,(own-word st)) (iand (iand ,(split in k) (iand ,(n k) ,(rest-nat in k)))
									(iand (iand ,(post 0) ,(post (length ends))) ,((text in) to post)))))
								(stored (filter (λ (w) w) (zip (λ (e i) (and (eq? (car e) 'load) (not (equal? (caddr e) "pos")) (cons (caddr e) (post i)))) ends (iota 1 1 (+ 1 (length ends))))))
								(after (moved st in m (fst emitted) (snd emitted) (has st 'own) (snd emitted) `(Lsyl blr_onward (iand ,(core-of (has in 'core) 'nat-i) ,(n k))))))
							(set-all (taken after 1) 'room (- (has st 'room) k) 'words (append stored (has after 'words))))))
					next)))
		# what is given behind a call: the octets that stay, and that there are no less
		(define the-same '(Lsyl anl (Lsyl anr anr)))
		(define the-growth '(Lsyl anr (Lsyl anr anr)))
		# a contract is (THEOREM BLOCK ROOM STEPS BOUND)
		(define (contract-frame contract) (str (cadr contract) "-frame"))
		(define (bound st k) (map (λ (i) (name-at st i)) (iota 0 1 k)))
		(define (via-call contract pre next)
			(let ((room (list-ref contract 2)) (f (field (contract-frame contract))) (core '(Lsyl anl anr)))
				(link (list-ref contract 3) (list-ref contract 4)
					(λ (st) (λ (in)
						(let ((step `(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_emitsMore f (has st 'own)) ,(core-of core 'order)) ,the-same))))
							(set-all (taken (moved st in (name-at st 0) core step f the-same the-growth) 2) 'room (- (has st 'room) room)))))
					(λ (st ready rest)
						`(Lsyl (!! ,(car contract) ,@(bound st (list-ref contract 4)) ,(has st 'mem) ,@sets)
							(iand (iand (iand ,ready (!! iald ,(name-at st 0) (!! iald ,(name-at st 1) (exp ,rest))))
								(iand (iand ,(split st room) ,(rest-nat st room)) ,(word-at st (contract-frame contract)))) ,(pre st))))
					next)))
		(define (idle-to f) (list (list "head-frame" f) '("held" "order") '("head" "rows")))
		(define (via-store way keyed more next)
			(via way (with-gen keyed)
				(λ (st) (λ (in m post)
					(let* ((own (has st 'own)) (ord (order-of in)) (written (list-ref way 5)) (spans (if (eq? (car written) 'span) (list (cdr written)) (cdr written)))
							(to-idle (λ (span) (if (and (equal? (car span) 'A) (string? (cadr span))) (region-less ord (list (cdr span)) (idle-to own)) ((cadddr span) in))))
							(step `(Lsyl blm_sameLess (iand ,(foldr (λ (s r) (let ((p (to-idle s))) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p))) #false spans) ,(post 0))))
							(after (behind st in m own `(Lsyl (bls_idled ,@sets ,(own-word st)) (iand ,(has in 'core) ,step)) step
								`(Lsyl blm_sameLess (iand (Lsyl ,(less 'bls_idleTurns own own) ,ord) ,step)) step (λ (ord args-region) (region-far ord (idle-to own) args-region)) #false)))
						(with-words (set-all (taken after 3) 'area (area-behind in (post 0)) 'more ((more in) post)) (new-words (list-ref way 6) post)))))
				next))
		# the room for R changes more is `ms` of that for those behind the next one
		(define (left-nat st k) (let loop ((k k)) (if (= k 0) (has st 'nat-r) `(Lsyl pSuccNat ,(loop (- k 1))))))
		(define (spend st k) (let ((left (- (has st 'left) k))) (if (< left 0) (error "chains: no changes left for" k) left)))
		# behind a call that assigns places
		(define the-core '(Lsyl anl (Lsyl anl anr)))
		(define the-more '(Lsyl anr (Lsyl anl anr)))
		(define (via-assign value-set fresh next)
			(let ((f (field "assign-frame")) (step '(Lsyl anr anr)))
				(link assign-steps 14
					(λ (st) (λ (in)
						(set-all (taken (behind st in (name-at st 0) f the-core step `(Lsyl blm_sameLess (iand (Lsyl ,(less (by-region in 'bls_marksTurns) f (has st 'own)) ,(order-of in)) ,step)) step
								(λ (ord args-region) (region-far ord (cons (list "head-frame" f) marks) args-region)) #false) 3)
							'more the-more 'left (spend st 1))))
					(λ (st ready rest)
						`(Lsyl (!! blr_assign ,@(bound st 14),(has st 'mem) ,@sets hZ blm_addSet ,value-set blm_wordSet)
							(iand (iand (iand ,ready (!! iald ,(name-at st 0) (exp ,rest)))
								(iand (iand ,(has st 'core) ,(word-at st "assign-frame")) (iand ,(has st 'more) ,(left-nat st (spend st 1))))) ,(fresh st))))
					next)))
		# a contract as for `via-call`, with the number of its changes behind
		(define (via-turn contract pre next)
			(let* ((room (list-ref contract 2)) (frame-name (contract-frame contract)) (f (field frame-name)) (changes (list-ref contract 5)))
				(link (list-ref contract 3) (list-ref contract 4)
					(λ (st) (λ (in)
						(set-all (taken (behind st in (name-at st 0) f the-core the-same `(Lsyl blm_sameLess (iand (Lsyl ,(less (by-region in 'bls_turnsMore) f (has st 'own)) ,(order-of in)) ,the-same)) the-same
								(λ (ord args-region) ((if (quiet? in) quiet-far turns-far) ord frame-name args-region)) the-growth) 3)
							'more the-more 'room (- (has st 'room) room) 'left (spend st changes))))
					(λ (st ready rest)
						`(Lsyl (!! ,(car contract) ,@(bound st (list-ref contract 4)) ,(has st 'mem) ,@sets hZ)
							(iand (iand (iand ,ready (!! iald ,(name-at st 0) (!! iald ,(name-at st 1) (exp ,rest))))
								(iand (iand ,(split st room) ,(rest-nat st room)) ,(word-at st frame-name))) (iand (iand ,(has st 'more) ,(left-nat st (spend st changes))) ,(pre st)))))
					next)))
		(define core-slots '((places . 12) (widths . 13) (text . 15)))
		(define (replace slot eq next) (exchange 'core 'congr_bls_core (cdr (assq slot core-slots)) 18 eq next))
		(define (retext eq next) (replace 'text eq next))
		(define (requeue eq next) (exchange 'more 'congr_bls_more 9 11 eq next))
		(define (finish results)
			(λ (st)
				(let* ((nq (has st 'nat-q)) (cut `(Lsyl bls_coreCut (iand (iand ,(has st 'core) ,nq) (Lsyl blr_roomOver (iand ,(n (has st 'room)) ,nq)))))
						(more (and (has st 'more) (if (= (has st 'left) 0) (has st 'more) `(Lsyl bls_moreLess (iand ,(has st 'more) (iand ,(has st 'nat-r) (Lsyl bls_natO ,(order-of st))))))))
						(step `(iand ,(has st 'same) ,(or (has st 'ahead) `(Lsyl ordIrrefl ,(has st 'nat-0)))))
						(back (if more `(Lsyl (!! ,(by-region st 'blr_turnTo) ,(has st 'here) ,(name-at st 0)) (iand ,(has st 'back) (iand (iand ,cut ,more) ,step)))
							`(Lsyl (!! blr_backTo ,(has st 'here) ,(name-at st 0)) (iand ,(has st 'back) (iand ,cut ,step))))))
					(list (with-results (map (λ (r) (and r (r st))) results) back) '() (+ (has st 'next) 2)))))

		# --A contract by a chain
		(define (chain-binders classes used)
			(list (append '(P L R J V M A B C O S G I Q H U D E X Ls T W N) (append classes '(class))) '(b set) (cons 'bound (append (take pool used) '(set)))
				'(hM "xSet M") '(hA "xSet A") '(hB "xSet B") '(hC "xSet C") '(hO "xSet O") '(hG "xSet G")))
		# the theorem NAME: BLOCK with ARGS emits at most ROOM octets, TEXT, and gives RESULTS, from PRE in at most MOST steps. From a proof of PRE each of NATS proves that
		# an argument behind A is a number, and each of EQUAL, or #false, that the number of CHAIN is the argument. All cases of a contract bind USED names
		(define (add-by F name binders text most used nats equal pre first chain)
			(add-linked F name binders text most used (cons `(Lsyl bls_natA ,(core-of (given-of 'core) 'order)) (map (λ (p) (p pre)) nats)) (map (λ (e) (and e (e pre))) equal)
				(given-of 'nat-n) first chain))
		(define (add-chain F name classes block args room text results pre most used nats equal chain)
			(add-by F name (chain-binders classes used) (call-text block args room text most results pre) most used nats equal 'anr (start (str block "-frame") room) chain))
		# the same for a procedure that takes registers: it has the places U and leaves (car TO), and so for the widths (cadr TO) from D and the queue (caddr TO) from
		# QUEUE, for at most LEFT changes
		(define (turn-binders classes used)
			(let ((all (chain-binders classes used))) (cons (append '(Wo Zo Fo Rl Hw) (car all)) (append (cdr all) (list '(hZ "xSet Zo"))))))
		(define (turn-text-as goal block args room text queue to left steps results pre)
			(define f (number-text (field (str block "-frame"))))
			(define (more r q) (str "bls_more Wo M A B C O Zo Fo " r " " q " Hw"))
			(define (more-left k) (if (= k 0) "Rl" (str "(ms " (more-left (- k 1)) ")")))
			(str #"((blm_ready P L M A N /\ " goal " J V M A B C O S G I Q H " (car to) " " (cadr to) " E X Ls T " f " P L R W " (args-text results) " N Wo Zo Fo Rl " (caddr to) #" Hw b) /\ (("
				(core-text "M" "I" (str "(pAdd " (number-text room) " Q)") text) #" /\ pNat Q) /\ mem_raw_loadRel M (pAdd A " f #") u8 W)) /\ ((" (more (more-left left) queue) #" /\ pNat Rl) /\ (" pre "))"
				" -> blp_ok P L R bln_" (mm0-name block) " M " (args-text args) " b (pAdd " (number-text steps) " N)"))
		(define (turn-text . args) (apply turn-text-as (cons "blr_turn" args)))
		(define (add-turn F name classes block args room text queue to left results pre most used nats equal chain)
			(add-by F name (turn-binders classes used) (turn-text block args room text queue to left most results pre) most used nats equal (turn-given 'pre)
				(start-turn (str block "-frame") room left) chain))
		# the same for one that is quiet, where `blr_quietly` takes the place of `blr_turn`
		(define (add-quiet F name classes block args room text queue to left results pre most used nats equal chain)
			(add-by F name (turn-binders classes used) (turn-text-as "blr_quietly" block args room text queue to left most results pre) most used nats equal (turn-given 'pre)
				(set-all (start-turn (str block "-frame") room left) 'quiet #true) chain))
))
