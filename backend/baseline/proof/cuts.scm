# A row of rank 2 that splits its block, whole: from its ways and the list of its items to its lift. `cut-row` does it for any such row whose list is of 0 alone
(define-library (backend baseline proof cuts)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof ways) needs below-word sum-text way-steps)
		(only (backend baseline proof zeros) current at-work turn-steps)
		(only (backend baseline proof cutways) size-of last-name)
		(only (backend baseline proof objects) add-public)
		(only (core form) def-text)
		(backend baseline proof regions)
		(only (backend baseline proof splits) pushed-chain made-text stored-text splitting-spans recording-spans grouping-spans)
		(prefix (only (backend baseline proof splits) F) backend/baseline/proof/splits:)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F cut-row)
	(begin
		(define F (unit "backend/baseline/proof/cuts"))
		(import-unit F backend/baseline/proof/splits:F)
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (under first) (λ steps (apply on (append first steps))))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		(define order "bls_order A B C O S")
		(define item (offset "blc_size_work"))
		(define names (offset "blc_names"))
		(define arena (offset "blc_size_arena"))
		(define blocks (expt 2 40))
		(define (at-field p name) `(Lsyl blr_fieldNat (iand ,p ,(n (field name)))))
		(define (hyp-of v) (string->symbol (str "h" (symbol->string v))))
		(define (set-of v) (list (hyp-of v) (str "xSet " (symbol->string v))))
		(define (joined xs) (foldr (λ (x r) (if r (str x " " r) x)) #false xs))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x " /\\ " r ")") x)) #false xs))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define (index-of same? xs) (if (same? (car xs)) 0 (+ 1 (index-of same? (cdr xs)))))
		(define (without x xs) (filter (λ (y) (not (eq? y x))) xs))

		(define next-names "(blr_namesFrom (pAdd u1 Nn) u2)")
		(theorem F blr_fromPairs ((E S class) (bound t a c i v set)) "pNat S -> blr_allPairs (blr_namesFrom E S)"
			(let* ((was 'anrr))
				(named `(!! iald t (exp (Lmpd (Lsyl (bi1i (!! relationBit a c)) anr) (!! opsElim a (!! opsElim c (exp
					(!! opsUseNat i ,(pth was 'anl 'anl) (!! opsUseNat v (Lsyl (mpbird (Lsyl bNatCong ,(snd was)) (sylc pAddNat ,(pth was 'anl 'anl) ,(on 'anl 'anl))) anl) (Lsyl (!! blr_pairOf i v)
						(iand (iand ,(on 'anl 'anr 'anl) anrl) (mEqTrd (Lsyl (bi1i xOp) ,(on 'anl 'anl 'anr 'anl)) (sylc xPairEq (opsSym ,(on 'anl 'anr 'anr)) (opsSym anrr))))))))))))))))
		(theorem F blr_namesSetC ((A B class) (a b set)) #"a = A /\ b = B -> (xSet (pr a b) <-> xSet (pr A B))" (proof (by congr)))
		(theorem F blr_namesSet ((A B class) (bound a b set)) #"xSet A /\ xSet B -> xSet (pr A B)"
			(named '(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (mpbid (Lsyl blr_namesSetC (iand anlr anr)) (La1i (xSetP xSetS xSetS)))))))
		(define from-set '(ax_mp (ax_mp tu2 (!! blr_fromPairs t a c i v)) (!! blr_pairsSet t i v o p q s)))

		# --What is known of the item at work
		(define (load m f v) (str "mem_raw_loadRel " m " (pAdd A " (number-text (current f)) ") u8 " v))
		(define item-load (str "mem_raw_loadRel M (pAdd A " (number-text (field "item")) ") u8 (pAdd A " (number-text (field "current")) ")"))
		(define (place-name f) (string->symbol (str "blr_place_" f)))
		(define F (fold (λ (F f) (add-theorem F (place-name f) '((A class))
				(str "pNat A -> pAdd (pAdd A " (number-text (field "current")) ") " (number-text (offset (str "blf_work_" f))) " = pAdd A " (number-text (current f))) '(:steps (by lia))))
			F '("e" "a" "b" "c" "d" "v" "front" "list" "shift")))
		(define (placed f p) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(place-name f) anl) same same) ,p))

		# --What the state has to know of the blocks: there is room for 1 more, and with it the items to come are right for the same labels
		(define (word-at m f v) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " v))
		(define (splits-off group?)
			(str #"(((" (word-at "M" "block_count" "Bc") #" /\ (pNat Bc /\ paLT Bc " (number-text blocks) #")) /\ (" (word-at "M" "shift" "Sh") #" /\ (pNat Lv /\ pAdd Lv Sh = Bc))) /\ "
				"(" (word-at "M" "blocks_end" "Be") #" /\ paLT Bc Be)) /\ A. m ((blm_same (" (if group? "blr_grouping" "blr_splitting") #" A) M m /\ (" (word-at "m" "block_count" "(pAdd u1 Bc)") #" /\ "
				(if group? (str "((" (word-at "m" "lambda" "La") #" /\ " (word-at "m" "lambda_end" "Le") #") /\ blr_lispBook m A Nx Tx)") "blr_lispBook m A Nx Tx")
				")) -> pr m (pr Un Js) e. Lo)"))
		(def F pub blr_splitsOff ((Lo M A Un Js Nx Tx Bc Sh Be Lv class) (dummy m set)) wff (splits-off #false))
		(def F pub blr_splitsGroup ((Lo M A Un Js Nx Tx Bc Sh Be Lv La Le class) (dummy m set)) wff (splits-off #true))
		(theorem F blr_splitsOffAll ((Lo M A Un Js Nx Tx Bc Sh Be Lv class) (bound m set)) (str "blr_splitsOff Lo M A Un Js Nx Tx Bc Sh Be Lv -> " (splits-off #false)) (named 'Lid))
		(theorem F blr_splitsGroupAll ((Lo M A Un Js Nx Tx Bc Sh Be Lv La Le class) (bound m set)) (str "blr_splitsGroup Lo M A Un Js Nx Tx Bc Sh Be Lv La Le -> " (splits-off #true)) (named 'Lid))

		# --Numbers
		(define k-now "(pAdd u2 Nn)")
		(define types-at (str "(pAdd A " (number-text (field "types")) ")"))
		(define last (number-text last-name))
		(theorem F blr_smallNat ((K class)) "pNat K -> pNat (pAdd u1 K)" (proof (by lia)))
		(theorem F blr_belowLast ((C N class)) (str #"((pNat C /\ pNat N) /\ paLT C N) /\ paLT N " last " -> paLT C " (number-text names)) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_nextLe ((N class)) (str #"pNat N /\ paLT N " last " -> ~ paLT " (number-text names) " (pAdd u1 N)") (proof (by lia :cert ((0 1)))))
		(theorem F blr_typeSum ((A N class)) (str #"pNat A /\ pNat N -> pAdd " types-at " (pAdd u10 (pMul u8 N)) = pAdd " types-at " (pMul u8 (pAdd u2 N))") (proof (by lia)))
		(theorem F blr_typeAbove ((A K class)) (str #"pNat A /\ pNat K -> ~ paLT (pAdd " types-at " (pMul u8 K)) A") (proof (by lia)))
		(theorem F blr_typeEnd ((A K class)) (str #"(pNat A /\ pNat K) /\ paLT K " (number-text names) " -> ~ paLT (pAdd A " (number-text arena) ") (pAdd (pAdd " types-at " (pMul u8 K)) u8)") (proof (by lia :cert ((0 8)))))
		(theorem F blr_typeOver ((A K class)) (str #"pNat A /\ pNat K -> ~ paLT (pAdd (pAdd " types-at " (pMul u8 K)) mz) (pAdd A " (number-text (field "numbers")) ")") (proof (by lia)))
		(theorem F blr_labelBelow ((L S B class)) (str #"((pNat L /\ pNat S) /\ pAdd L S = B) /\ paLT B " (number-text blocks) " -> paLT L " (number-text blocks)) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_startPlus ((A class)) "pNat A -> ~ paLT (pAdd A mz) A" (proof (by lia)))
		(theorem F blr_belowNames ((K class)) (str #"pNat K /\ paLT K " last " -> paLT K " (number-text names)) (proof (by lia :cert ((0 1)))))
		(theorem F blr_typesLess ((A B C O S K class))
			(str order #" /\ (pNat K /\ paLT K blc_names) -> blm_less (blm_span (pAdd A blf_types) (pAdd (pAdd A blf_types) (pMul u8 K))) (blm_span (pAdd A blf_types) (pAdd A blf_places))")
			(let* ((nat-a '(Lsyl bls_natA anl)) (nats `(iand ,nat-a anrl)) (types (at-field nat-a "types")))
				`(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand ,types (Lsyl blr_endNat ,nats)) (iand ,types ,(at-field nat-a "places")))
					(iand (Lsyl ordIrrefl ,types) (Lsyl blr_endBelow (iand ,nats (Lsyl blr_leOf anr)))))))))
		(define bottom "(pAdd A blf_stack)")
		(define run "(sxd_from1 (cgr_w A mz))")

		# --The row of SPEC, by name:
		#   row op        its name and that of its op            named   whether it makes a new name of the type `any`
		#   fields        the names of n a b c d v in its item, `Nn` for the new name
		#   limits        what is known of these numbers: (V K), V is below K, a number or `Nn`, or (KEY TEXT)
		#   nonzero       from (NUM V), the proof of a limit, that some number is below that of the words
		#   items vars    what it pushes, and the names there besides `Is`, in the order of the definition blr_ROWItems
		#   kind          what it writes besides: `plain`, `lambda` or `group` for the lambdas that are still to come, `args`
		#   more state    more names; the words (FIELD V) of the arena that it reads besides
		#   news          the words (FIELD VALUE) that it leaves besides, 2 for a lambda or a group
		#   start end     its ways, and `start-facts` `end-facts` from (NUM V) the proofs (ITEM . PROOF) of what else they are given
		#   loop-at next-at    the blocks of the loop over the words
		#   kept          only of a row whose words are `En`, `Vv` names and then `Nn` of 0: the steps of its 3 ways by `savings`. It has the limits `sum` and `some` and
		#                 `Yn` in `vars` and `more`, the names, which are the words of its first item with a list, from `op-fill` on. Its unit imports `savings` and `keeping`
		#   handed        only of a row of the kind `args`: the 4 values that it puts there, for its first item with a list, then the text of these words and that they are a set,
		#                 by `typed` and `typed-set` of `steadies`, which its unit imports
		(define (cut-row F spec)
			(define (the k) (let ((p (assq k spec))) (if p (cadr p) (error "cuts: the row lacks" k))))
			(define row (the 'row))
			(define (sym s) (string->symbol (str "blr_" row s)))
			(define (called s) (symbol->string (sym s)))
			(define named? (the 'named))
			(define kind (the 'kind))
			(define group? (memq kind '(lambda group)))
			(define items (the 'items))
			(define vars (the 'vars))
			(define fields (the 'fields))
			(define more (the 'more))
			(define op (offset (str "blc_" (the 'op))))
			(define op-id (str "blc_" (mm0-name (the 'op))))
			(define octets (size-of items))
			(define octets-set (num octets))
			(define end-way (the 'end))
			(define end-steps (apply way-steps end-way))
			(define start-steps (apply way-steps (the 'start)))
			(define kept (let ((p (assq 'kept spec))) (if p (cadr p) #false)))
			(define (if-kept xs) (if kept xs '()))
			(define words-count (if kept "En" "Nn"))
			(define handed (let ((p (assq 'handed spec))) (if p (cdr p) #false)))
			(define (if-handed xs) (if handed xs '()))
			(define kept-words (append (if-handed '(Ws)) (if-kept '(Yn))))

			(define (with-words items lists)
				(cond ((null? items) '()) ((> (length (car items)) 7) (cons (append (car items) (list (car lists))) (with-words (cdr items) (cdr lists)))) (else (cons (car items) (with-words (cdr items) lists)))))
			(define pushed-items (with-words items (append kept-words '(Xt Xn))))
			(define post-items (str "(" (called "Items") " " (joined (map symbol->string vars)) " Is)"))
			(define (value-text v) (cond ((symbol? v) (symbol->string v)) ((number? v) (number-text v)) (else (apply sum-text (cdr v)))))

			# the item
			(define field-names '("n" "a" "b" "c" "d" "v"))
			(define put-text (str "(blt_put " op-id " " (joined (map symbol->string fields)) ")"))
			(define item-loads (append (list item-load (load "M" "e" words-count)) (zip (λ (f v) (load "M" f (symbol->string v))) (cdr field-names) (cdr fields))))
			(define own-loads
				(append item-loads
					(if-kept (list (load "M" "front" "mz") (load "M" "list" "Lk") (load "M" "shift" "Hs") #"(blt_words M (blr_outside A S) (pAdd A blf_current) mz Lk Hs En X /\ Hs = mz)" "blr_saves X Vv Nn" "blr_keeps Yn Vv X"))))
			(define (kept-load i p) (part (+ (length item-loads) i) (length own-loads) p))
			(define loads (conj own-loads))
			(define high (str "blr_high M A S " put-text " " words-count " X"))
			(define field-classes (foldr (λ (v r) (if (memq v r) r (cons v r))) '() fields))
			(define item-sets (map set-of field-classes))
			(define item-classes (append (if (memq 'Nn field-classes) field-classes (cons 'Nn field-classes)) (if-kept '(En))))
			# those that the item itself has
			(define own-classes (if kept (append field-classes '(En)) item-classes))
			(define count-sets (if (memq 'Nn field-classes) '() (list (set-of 'Nn))))
			(define listing
				(str "((" (load "M" "front" "mz") #" /\ (" (load "M" "list" "l") #" /\ " (load "M" "shift" "s") #")) /\ blt_words M (blr_apart A (pAdd A blf_stack) S) (pAdd A blf_current) mz l s " words-count " X)"))
			# the number of the load of the field F
			(define (load-at f) (+ 1 (index-of (λ (g) (equal? f g)) (cons "e" (cdr field-names)))))
			(define (loaded f p) (part (load-at f) (length own-loads) p))

			# the limits, those before the last one to the left
			(define limits (the 'limits))
			(define (limit-text l) (if (string? (cadr l)) (cadr l) (str "(pNat " (symbol->string (car l)) #" /\ paLT " (symbol->string (car l)) " " (value-text (cadr l)) ")")))
			(define nums (let ((ts (map limit-text limits))) (fold (λ (l t) (str "(" l #" /\ " t ")")) (car ts) (cdr ts))))
			(define (num-in p) (λ (v)
				(let* ((k (length limits)) (i (index-of (λ (l) (equal? (car l) v)) limits)))
					(apply pth (cons p (append (map (λ (_) 'anl) (iota 0 1 (- k (+ i 1)))) (if (= i 0) '() '(anr))))))))

			# the names behind it
			(define new-types (if named? (str "(blr_lispTyped Xt " k-now " blc_any_type)") "Xt"))
			(define new-count (if named? "(pAdd u1 Nn)" "Nn"))
			(define new-names (str "(pr " new-count " " new-types ")"))
			(define old-names "(pr Nn Xt)")
			(define news (the 'news))
			(define state (the 'state))
			(define off-now
				(str (if group? "blr_splitsGroup" "blr_splitsOff") " Lo M A Un " post-items " " new-count " " new-types " Bc Sh Be Lv" (if group? (str " " (value-text (cadr (car news))) " " (value-text (cadr (cadr news)))) "")))
			(define (field-id f) (mm0-name f))
			(define off (if (null? state) off-now (str "(" (conj (map (λ (s) (word-at "M" (field-id (car s)) (value-text (cadr s)))) state)) #" /\ " off-now ")")))
			(define (off-in p) (if (null? state) p (snd p)))
			(define off-all (if group? '(!! blr_splitsGroupAll m) '(!! blr_splitsOffAll m)))

			# what it writes, from the order and that K is below the names
			(define lambda-span (case kind ((lambda) '("lambda" "lambda-end")) ((group) '("lambda" "body")) (else #false)))
			(define still-spans (append (if lambda-span (list lambda-span) '()) '(("top" "stack") ("stack" "blocks") ("block-count" "blocks-seen")) (if (eq? kind 'args) '(("args" "numbers")) '())))
			(define wrote
				(cond ((not named?) (region-text still-spans)) (lambda-span (str "(blm_and " (region-text (list lambda-span)) " (blr_wrote A " k-now "))")) (else (str "(blr_wrote A " k-now ")"))))
			(define (wrote-less target ordered fits)
				(let* ((spans (case target ((splitting) splitting-spans) ((recording) recording-spans) (else grouping-spans)))
						(typed `(Lsyl ,(case target ((splitting) 'blr_wroteSplit) ((recording) 'blr_wroteRecording) (else 'blr_wroteGrouping)) (iand ,ordered ,fits))))
					(cond ((not named?) (region-less ordered still-spans spans)) (lambda-span `(Lsyl blm_lessAnd (iand ,(region-less ordered (list lambda-span) spans) ,typed))) (else typed))))
			(define (wrote-spares ordered fits)
				(let* ((whole `(iand ,ordered ,fits)) (typed `(Lsyl blr_wroteSpares ,whole)) (numbers '(("numbers" "types")))
						(far-types (λ (spans) `(Lsyl blm_farLess (iand ,(region-far ordered spans '(("types" "places"))) (Lsyl blr_typesLess ,whole))))))
					(cond ((not named?) `(iand ,(region-far ordered still-spans numbers) ,(far-types still-spans)))
						(lambda-span `(iand (Lsyl blm_farAnd (iand ,(region-far ordered (list lambda-span) numbers) ,(fst typed))) (Lsyl blm_farAnd (iand ,(far-types (list lambda-span)) ,(snd typed)))))
						(else typed))))

			# --The item at work
			(define F1
				(let* ((F (pushed-chain F (sym "Pushed") pushed-items (append vars (cons 'Xn (append (if-kept '(Lk)) (if-handed '(Ws)))))))
						(F (put F 'decls
							(cons (list 'def (sym "Items") 'pub (def-text (sym "Items") `((,@vars Is class)) 'class (made-text (with-words items (append (if handed (list (string->symbol (cadr handed))) '()) (append (if-kept '(Yn)) (list 'Xt (string->symbol next-names))))))) #false) (get F 'decls '()))))
						(F (add-theorem F (sym "Loads") `((M A S ,@own-classes X class) ,@item-sets) (str #"pNat A /\ " high " -> " (conj item-loads))
							(let* ((puts `(Lsyl (blr_headAt ,(num op) ,@(map hyp-of fields)) (iand ,(at-field 'anl "current") ,(on 'anr 'anr 'anl))))
									(field-at (λ (f i) (placed f (apply pth (append (cons puts (map (λ (_) 'anr) (iota 0 1 i))) (if (= i 7) '() '(anl))))))))
								(named `(iand ,(on 'anr 'anl) (iand ,(field-at "e" 2) (iand ,(field-at "a" 3) (iand ,(field-at "b" 4) (iand ,(field-at "c" 5) (iand ,(field-at "d" 6) ,(field-at "v" 7)))))))))))
						(F (add-theorem F (sym "List") `((M A S ,@own-classes X W class) (bound l s set)) (str #"(pNat A /\ " high #") /\ (pNat W /\ paLT W " words-count ") -> E. l E. s " listing)
							(let ((at (λ (f p) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(place-name f) (Lsyl anl (Lsyl anl anl))) same same) ,p))))
								(named `(Lmpd ,(on 'anl 'anr 'anr 'anr) (eord
									(exp (sylc absurd (Lsyl blr_notBelow ,(on 'anl 'anr 'anl)) (mpbid ,(congr 'congr_paLT same (on 'anr 'anl 'anl)) ,(on 'anl 'anr 'anr))))
									(!! eximd l (!! eximd s (exp (iand
										(iand ,(at "front" (on 'anr 'anl 'anl)) (iand ,(at "list" (on 'anr 'anl 'anr 'anl)) ,(at "shift" (on 'anr 'anl 'anr 'anr)))) ,(on 'anr 'anr 'anl))))))))))))
					F))

			# --The end, from any memory that differs in no octet
			(define type-at (str "(pAdd (pAdd A blf_types) (pMul u8 " k-now "))"))
			(define top-then (str "(pAdd " bottom " " (number-text octets) ")"))
			(define post
				(str #"((blm_same (blr_recording A) M m /\ (mem_raw_loadRel m (pAdd A blf_top) u8 " top-then #" /\ blr_grows m A S Zs (blr_lispPlaces A) " bottom " " top-then " Is " post-items
					#")) /\ ((pr m " new-names #" e. (blr_lispNames A) /\ pr " old-names #" (pr M m) e. (blr_lispLater A)) /\ pr m (pr Un " post-items ") e. Lo))"))
			(define way-in
				(str "(mem_raw_loadRel M (pAdd A blf_top) u8 " bottom #" /\ (blr_fitsIn A " bottom " " (number-text octets) #" /\ (blm_area M " bottom " " (number-text octets) #" /\ blm_apart (pAdd A mz) (pAdd A blf_stack) (pAdd "
					bottom " mz) " top-then ")))"))
			(define ends (str "A. m (" post " -> blp_ok P L R bln_next m " run " b N)"))
			(define next-classes (append '(P L R N M A S Zs Lo Un Is) (if (memq 'Nn vars) vars (cons 'Nn vars))))
			(define goes-on (str (called "Ending") " " (joined (map symbol->string next-classes)) " b"))
			(define given (str #"(((blm_ready P L M A N /\ " order #") /\ " loads #") /\ ((" nums #" /\ (blr_lispBook M A Nn Xt /\ " off #")) /\ (" way-in #" /\ " goes-on ")))"))
			(define changed
				(append '(top stack) (if named? '(type wide) '()) '(count) (if group? '(lambda) '()) (if (eq? kind 'args) '(args) '())))
			(define changed-in
				(append (if group? '(lambda) '()) (if named? '(type) '()) '(top stack count) (if named? '(wide args) '()) (if (and (not named?) (eq? kind 'args)) '(args) '())))
			(define (names-of-span key) (case key ((top) '("top" "stack")) ((wide) '("wide" "opens")) ((count) '("block-count" "blocks-seen")) ((lambda) lambda-span) (else '("args" "numbers"))))
			(define changes
				(let* ((span (λ (b f t) (str "(blm_span (pAdd " b " " (number-text f) ") (pAdd " b " " (number-text t) "))")))
						(one (λ (key) (case key ((stack) (span bottom 0 octets)) ((type) (span type-at 0 8)) (else (let ((p (names-of-span key))) (span "A" (field (car p)) (field (cadr p)))))))))
					(foldr (λ (x r) (if r (str "(blm_and " x " " r ")") x)) #false (map one changed))))
			(define F2
				(let* ((F (put F1 'decls (cons (list 'def (sym "Ending") 'local (def-text (sym "Ending") `((,@next-classes class) (b set) (dummy m set)) 'wff ends) #false) (get F1 'decls '()))))
						(F (add-theorem F (sym "EndingAll") `((,@next-classes class) (b set) (bound m set)) (str goes-on " -> " ends) (named 'Lid)))
						(F (add-theorem F (sym "EndingOf") `((,@next-classes class) (b set) (bound m set)) (str ends " -> " goes-on) (named 'Lid)))
						(F (add-theorem F (sym "StackPast") '((A class)) (str #"pNat A -> ~ paLT (pAdd A " (number-text (field "blocks")) ") (pAdd (pAdd A " (number-text (field "stack")) ") " (number-text octets) ")") '(:steps (by lia))))
						(F (add-theorem F (sym "TypePast") '((A K class))
							(str #"pNat A /\ pNat K -> ~ paLT (pAdd (pAdd " types-at " (pMul u8 K)) mz) (pAdd (pAdd A " (number-text (field "stack")) ") " (number-text octets) ")") '(:steps (by lia)))))
					# what the way writes is what the names allow
					(add-theorem F (sym "Writes") '((A Nn class)) (str #"pNat A /\ pNat Nn -> blm_less " changes " " wrote)
						(let* ((f (λ (name) (at-field 'anl name))) (own `(Lsyl blr_endNat (iand anl (Lsyl blr_twoNat anr)))) (plus (λ (p k) `(Lsyl blr_fieldNat (iand ,p ,(n k)))))
								(in (λ (key p) (let ((k (index-of (λ (x) (eq? x key)) changed-in)))
									`(Lsyl blm_lessSpan ,(foldr (λ (_ p) `(Lsyl blm_underRight ,p)) (if (= k (- (length changed-in) 1)) p `(Lsyl blm_underLeft ,p)) (iota 0 1 k))))))
								(one (λ (key) (in key
									(case key
										((stack) `(Lsyl blm_underEnds (iand (iand (iand ,(plus (f "stack") 0) ,(plus (f "stack") octets)) (iand ,(f "stack") ,(f "blocks")))
											(iand (Lsyl blr_startPlus ,(f "stack")) (Lsyl ,(sym "StackPast") anl)))))
										((type) `(Lsyl blm_underEnds (iand (iand (iand ,(plus own 0) ,(plus own 8)) (iand ,own ,(plus own 8))) (iand (Lsyl blr_startPlus ,own) (Lsyl ordIrrefl ,(plus own 8))))))
										(else (let* ((p (names-of-span key)) (a (f (car p))) (b (f (cadr p)))) `(Lsyl blm_underEnds (iand (iand (iand ,a ,b) (iand ,a ,b)) (iand (Lsyl ordIrrefl ,a) (Lsyl ordIrrefl ,b)))))))))))
							(named (foldr (λ (p r) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p)) #false (map one changed)))))))

			(define lift-sets-too (append (map set-of '(M A Is Xt)) count-sets item-sets (cons (set-of 'Lv) (if-kept (list (set-of 'Yn))))))
			(define all-sets (append lift-sets-too (if-kept (list (set-of 'Lk)))))
			(define end-classes (append '(P L R N M A B C O S Zs Lo Un Is) item-classes '(Xt Bc Sh Be Lv) more (if-kept '(X Lk Hs))))
			(define set-names (map car all-sets))
			(define left
				(append (list (str "mem_raw_loadRel m (pAdd A blf_top) u8 " top-then) (str "mem_raw_loadRel m (pAdd A blf_wide) u8 " new-count) "mem_raw_loadRel m (pAdd A blf_block_count) u8 (pAdd u1 Bc)")
					(if named? (list (str "mem_raw_loadRel m " type-at " u8 blc_any_type")) '())
					(map (λ (w) (word-at "m" (field-id (car w)) (value-text (cadr w)))) news)
					(if handed (zip (λ (k v) (str "mem_raw_loadRel m (pAdd A " (number-text (+ (field "args") (* 8 k))) ") u8 " (value-text v))) (iota 0 1 (length (car handed))) (car handed)) '())
					(list (stored-text pushed-items))))
			(define many (length left))
			(define F3
				(add-theorem F2 (sym "Post") `((,@end-classes class) (b set) (bound m q g l s j w k z i t a c v o p x n u h d f set) ,@all-sets)
					(str "((" given #" /\ blm_same " wrote #" M m) /\ " (conj left) ") -> " post)
					(let* ((g (under '(anl anl))) (ordered (g 'anl 'anl 'anr)) (ready (g 'anl 'anl 'anl)) (nn ((num-in (g 'anr 'anl 'anl)) 'Nn)) (book (g 'anr 'anl 'anr 'anl))
							(off (off-in (g 'anr 'anl 'anr 'anr))) (wrote-m (on 'anl 'anr)) (got (λ (i) (part i many 'anr))) (first-new (if named? 4 3))
							(k-nat `(Lsyl blr_twoNat ,(fst nn))) (k-fits `(iand ,k-nat (Lsyl blr_twoBelow ,nn))) (to (λ (target) `(Lsyl blm_sameLess (iand ,(wrote-less target ordered k-fits) ,wrote-m)))) (recorded (to 'recording))
							(before `(iand (iand (iand ,ordered ,nn) ,(pth ready 'anr 'anl 'anr)) (iand (iand ,wrote-m ,(wrote-spares ordered k-fits)) ,book)))
							(after (if named? `(iand ,before (iand ,(got 1) ,(got 3))) `(iand ,before ,(got 1))))
							(grown (if named? `(Lsyl (!! blr_lispGrown j w k z) ,after) `(Lsyl blr_stillBook ,after)))
							(count (pth off 'anl 'anl 'anl))
							(firm `(Lsyl (blr_recordFirm blm_addSet) (iand (iand ,ordered ,recorded) (iand (iand ,(fst count) ,(got 2)) (Lsyl blr_notLess ,(pth count 'anr 'anl))))))
							(names-stay (λ (r)
								(if kept
									`(iand (Lsyl (!! blr_keptWords j w k z x u) (iand (iand (iand ,ordered ,recorded) ,(kept-load 3 (g 'anl 'anr))) ,(kept-load 5 (g 'anl 'anr)))) ,r)
									r)))
							(args-put (λ (r)
								(if handed
									`(iand (Lsyl (!! blr_argsStay j w k z) (iand ,ordered
											(Lsyl (!! blr_argWords_4 j w x z) (iand (iand ,ordered ,(pth ready 'anr 'anl 'anr)) ,(foldr (λ (i r) (if r `(iand ,(got i) ,r) (got i))) #false (iota first-new 1 (+ first-new 4))))))) ,r)
									r)))
							(new-n (if named? 'blm_addSet 'hNn)) (new-set (if named? `(Lsyl (!! blr_typedSet t a c i v k w j z o p q s) ,after) '(La1i hXt))))
						(named `(iand
							(iand ,recorded (iand ,(got 0) (Lsyl (!! ,(sym "Pushed") g l s j k hIs ,@(map hyp-of vars) ,from-set ,@(if-kept '(hLk)) ,@(if handed (list (caddr handed)) '())) (iand
								(iand ,ordered ,(args-put (names-stay `(iand
									(Lsyl blr_wordsFrom (iand (Lsyl blr_typesStayed ,before) (Lsyl blr_typesIn (iand ,ordered (iand ,k-nat (Lsyl blr_leOf ,k-fits))))))
									(Lsyl (!! blr_namesFromWords j w c h z) (iand (iand ,(pth grown 'anr 'anl) (Lsyl blr_numbersIn ,ordered))
										(iand (iand (iand ,(n names) (Lsyl blr_smallNat ,(fst nn))) (Lsyl blr_nextLe ,nn)) ,(n 2))))))))
								,(got (- many 1))))))
							(iand
								(iand (Lmpd ,grown (Lsyl (!! blr_lispSays n x) (iand (La1i xSetS) (iand (iand (La1i ,new-n) ,new-set) (Lsyl (!! blr_namesSet f h) (iand (La1i ,new-n) ,new-set))))))
									(Lsyl (!! ,(if named? 'blr_lispLast 'blr_stillLast) d f u v i j k w x hM xSetS hNn) (iand (iand (La1i (xSetP hNn hXt)) ,firm) ,after)))
								(Lmpd (iand ,(to (if group? 'grouping 'splitting)) (iand ,(got 2) ,(if group? `(iand (iand ,(got first-new) ,(got (+ first-new 1))) ,grown) grown)))
									(Lsyl (!! eal m) (Lsyl anr (Lsyl ,off-all ,off))))))))))

			# the proofs of the numbers that a way is given
			(define (below-keyed num nn keep-n)
				(foldr (λ (l r)
						(cond ((string? (cadr l)) r) ((eq? (car l) 'Nn) (cons (cons '(below Nn) keep-n) r))
							((eq? (cadr l) 'Nn) (let ((p (num (car l)))) (cons (cons (list 'below (car l)) `(iand ,(fst p) (Lsyl blr_belowLast (iand (iand (iand ,(fst p) ,(fst nn)) ,(snd p)) ,(snd nn))))) r)))
							(else (cons (cons (list 'below (car l)) (num (car l))) r))))
					'() limits))
			(define zeros-block (str "bln_" (mm0-name (str "row-" row (the 'loop-at)))))
			(define end-count (number-text end-steps))
			(define rest-steps (str "(pAdd " end-count " N)"))
			(define (times i v) (str "(pMul " (number-text (list-ref kept i)) " " v ")"))
			(define turns
				(if kept (str "(pAdd " (times 0 "Vv") " (pAdd " (number-text (cadr kept)) " " (times 2 "Nn") "))") (str "(pMul " (number-text (turn-steps row (the 'loop-at) (the 'next-at))) " Nn)")))
			# the steps from the first word on, in the form of the loops
			(define from-first (if kept (str "(pAdd " (times 0 "Vv") " (pAdd " (number-text (cadr kept)) " (pAdd " (times 2 "Nn") " " rest-steps ")))") (str "(pAdd " turns " " rest-steps ")")))
			(define (all-w i) (str "A. w (blm_same mz M w -> blp_ok P L R " zeros-block " w (sxd_from1 (cgr_w " i " (cgr_w A (cgr_w Nn mz)))) b " rest-steps ")"))
			(define F4
				(add-theorem F3 (sym "Ends") `((,@end-classes class) (b set) (bound w m y q g l s j k z i t a c v o p x n u h d f set) ,@all-sets) (str given " -> " (all-w words-count))
					(let* ((g (under '(anl))) (ready (g 'anl 'anl 'anl)) (same-w (on 'anr)) (nat-a (pth ready 'anr 'anl 'anl 'anl)) (own-item (g 'anl 'anr)) (num (num-in (g 'anr 'anl 'anl)))
							(nn (num 'Nn)) (book (g 'anr 'anl 'anr 'anl)) (off-whole (g 'anr 'anl 'anr 'anr)) (off `(Lsyl ,off-all ,(off-in off-whole))) (way (g 'anr 'anr 'anl))
							(k-nat `(Lsyl blr_twoNat ,(fst nn))) (k-fits `(iand ,k-nat (Lsyl blr_twoBelow ,nn))) (a-k `(iand ,nat-a ,k-nat)) (a-low `(iand ,a-k ,(snd k-fits)))
							(ready-w `(Lsyl (blr_readyStays hA) (iand (iand ,ready ,(pth ready 'anl 'anr)) ,same-w))) (own `(Lsyl blr_endNat ,a-k))
							(stays (λ (k p) `(Lmpd ,p (Lsyl (!! blr_noneStays x u q blm_addSet) (iand ,same-w (Lsyl blr_fieldNat (iand ,nat-a ,(n k)))))))) (in-arena (λ (f p) (stays (field f) p)))
							(area-t `(Lsyl blk_part (iand ,(snd ready-w) (iand (iand ,own ,(n 8)) (iand (Lsyl blr_typeAbove ,a-k) (Lsyl blr_typeEnd ,a-low))))))
							(area-p `(Lsyl (blm_sameArea blm_addSet ,octets-set) (iand ,same-w ,(pth way 'anr 'anr 'anl))))
							(bc (pth off 'anl 'anl 'anl)) (sh (pth off 'anl 'anl 'anr)) (be (pth off 'anl 'anr)) (nat-sh (fst (snd `(Lsyl blm_loadBits ,(fst sh)))))
							(lv `(iand ,(pth sh 'anr 'anl) (Lsyl blr_labelBelow (iand (iand (iand ,(pth sh 'anr 'anl) ,nat-sh) ,(pth sh 'anr 'anr)) ,(pth bc 'anr 'anr)))))
							(stack-at (λ (k) (if (= k 0) `(Lsyl blm_baseBits ,area-p) `(Lsyl (blm_atBits ,(bkM-nat k) ,(le k octets)) ,area-p))))
							(slot-sum (λ (k) (if (= k 0) same `(opsSym (Lsyl blr_slotSum (iand (iand ,nat-a (iand ,(n k) ,(n item))) (La1i ,(bkM-add k item))))))))
							(backs (map (λ (i) (cons (take i 3) (let ((k (caddr (caddr i)))) `(iand ,(slot-sum k) (iand ,(stack-at (+ k item)) ,(stack-at k))))))
								(filter (λ (i) (and (eq? (car i) 'fact) (pair? (cadr i)) (eq? (car (cadr i)) 'sub) (pair? (caddr i)) (eq? (car (caddr i)) 'at) (eq? (cadr (caddr i)) 'Pv))) (list-ref end-way 2)))))
						(named `(!! iald w (exp (Lsyl (!! ,(sym "_end_in") m xSetS) (iand ,ready-w (iand
							(!! iald m (exp (Lmpd
								(Lsyl (!! ,(sym "Post") m q g l s j w k z i t a c v o p x n u h d f ,@set-names) (iand
									(iand ,(on 'anl 'anl) (Lsyl blm_sameThen (iand (Lsyl (!! blr_sameNone x y u) ,(on 'anl 'anr)) (Lsyl blm_sameLess (iand (Lsyl ,(sym "Writes") (iand (Lsyl ,nat-a anl) (Lsyl ,(fst nn) anl))) ,(on 'anr 'anl))))))
									,(on 'anr 'anr)))
								(Lsyl (!! eal m) (Lsyl (Lsyl (!! ,(sym "EndingAll") m) ,(g 'anr 'anr 'anr)) anl)))))
							,(needs (list-ref end-way 2)
								(append backs (below-keyed num nn nn) ((the 'end-facts) num)
									(map (λ (f) (cons (list 'load 'A (current f)) (stays (current f) (loaded f own-item)))) (cons "e" (cdr field-names)))
									(if-kept (list (cons (list 'load 'A (current "list")) (stays (current "list") (kept-load 1 own-item)))))
									(map (λ (i) (let ((f (car (list-ref state i)))) (cons (list 'load 'A f) (in-arena f (part i (length state) (fst off-whole)))))) (iota 0 1 (length state)))
									(list (cons at-work (in-arena "item" (fst own-item))) (cons '(load A "wide") (in-arena "wide" (fst book)))
										(cons '(fact (ltu Nn Nn)) `(Lsyl ordIrrefl ,(fst nn))) (cons '(fact (eq Nn Nn)) same) (cons (list 'fact (list 'ltu 'Nn last-name)) (snd nn))
										(cons '(base Tv) area-t)
										(cons (list 'fact (list 'add (list 'at 'A (field "types")) '(lin 16 (8 Nn)))) `(iand (Lsyl blr_typeSum (iand ,nat-a ,(fst nn))) (Lsyl blm_baseBits ,area-t)))
										(cons '(apart A 0 "numbers") `(orrd (Lsyl blr_typeOver ,a-k)))
										(cons '(below Bc) (snd bc)) (cons '(load A "block-count") (in-arena "block-count" (fst bc))) (cons '(load A "shift") (in-arena "shift" (fst sh))) (cons '(load A "blocks-end") (in-arena "blocks-end" (fst be)))
										(cons '(word Lv) (below-word blocks lv)) (cons '(fact (sub Bc Sh)) `(iand ,(pth sh 'anr 'anr) (iand ,(below-word blocks (snd bc)) ,(below-word blocks lv)))) (cons '(fact (ltu Bc Be)) (snd be))
										(cons '(load A "top") (in-arena "top" (fst way))) (cons '(base Pv) area-p) (cons '(apart A 0 "stack") (pth way 'anr 'anr 'anr))
										(cons '(apart A "blocks" "args") `(orld (Lsyl ,(sym "StackPast") ,nat-a))) (cons '(apart A "blocks" "numbers") `(orld (Lsyl ,(sym "StackPast") ,nat-a))) (cons '(apart Tv 0 8) `(orld (Lsyl ,(sym "TypePast") ,a-k)))))))))))))))

			# --The whole block
			(define row-steps (str "(pAdd " (number-text start-steps) " (pAdd " turns " " end-count "))"))
			(define block-id (str "bln_row_" (mm0-name row)))
			(define (row-ok k) (str "blp_ok P L R " block-id " M " run " b " k))
			(define walked (str "(pAdd " (number-text start-steps) " " from-first ")"))
			(define total (str "(pAdd " row-steps " N)"))
			(define counts (append (if-kept '(Vv)) '(Nn N)))
			(define counts-nat (if kept #"(pNat Vv /\ pNat Nn) /\ pNat N" #"pNat Nn /\ pNat N"))
			(define (counted num p) (if kept `(iand (iand ,(fst (num 'Vv)) ,(fst (num 'Nn))) ,p) `(iand ,(fst (num 'Nn)) ,p)))
			# in the theorem of the row GIVEN is alone, as the words are in it
			(define over (if kept '() '(anl anl)))
			(define F5
				(let* ((F (add-theorem F4 (sym "Sum") `((,@counts class)) (str counts-nat " -> " walked " = " total) '(:steps (by lia))))
						(F (add-theorem F (sym "Ahead") `((,@counts class)) (str counts-nat " -> pNat " from-first) '(:steps (by lia))))
						(F (add-theorem F (sym "Rest") '((N class)) (str "pNat N -> pNat " rest-steps) '(:steps (by lia))))
						(F (add-theorem F (sym "StepsC") '((P L R M A K J class) (b set)) (str "K = J -> (" (row-ok "K") " <-> " (row-ok "J") ")") '(:steps (by congr)))))
					(add-theorem F (sym "Row") `((,@end-classes ,@(if kept '() '(X)) class) (b set) (bound l s w m y q g j k z i t a c v o p x n u h d f set) ,@all-sets)
						(if kept (str given " -> " (row-ok total)) (str "((" given #" /\ blr_zeros X) /\ " listing ") -> " (row-ok total)))
						(let* ((g (under over)) (ready (g 'anl 'anl 'anl)) (nat-a (pth ready 'anr 'anl 'anl 'anl)) (nat-n (pth ready 'anl 'anr)) (own-item (g 'anl 'anr)) (num (num-in (g 'anr 'anl 'anl))) (words (on 'anr))
								(nn (num 'Nn)) (book (g 'anr 'anl 'anr 'anl)) (off-whole (g 'anr 'anl 'anr 'anr)) (nn-low `(iand ,(fst nn) (Lsyl blr_belowNames ,nn))) (bits-n (below-word names nn-low))
								(with-steps (λ (p) `(Lsyl (blr_readyStays hA) (iand (iand ,ready ,p) (La1i (ax_mp tru blm_same0))))))
								(ends `(Lsyl (!! ,(sym "Ends") w m y q g l s j k z i t a c v o p x n u h d f ,@set-names) ,(apply on over)))
								(rest-ready (λ () (with-steps `(Lsyl ,(sym "Rest") ,nat-n)))) (vv (λ () (num 'Vv))) (kept-at (λ (i) (kept-load i own-item))))
							(named `(mpbid (Lsyl ,(sym "StepsC") (Lsyl ,(sym "Sum") ,(counted num nat-n)))
								(Lsyl (!! ,(sym "_start_in") m hM) (iand ,(with-steps `(Lsyl ,(sym "Ahead") ,(counted num nat-n))) (iand
									,(if kept
										`(Lsyl (!! blr_rangeAtAll m) (Lsyl (!! ,(sym "_loops") i k w j m v h z x u q y hA hVv) (iand
											(iand (iand
													(iand ,(fst own-item) (iand ,(loaded "e" own-item) (iand ,(loaded "v" own-item) (iand ,(kept-at 0) (iand ,(kept-at 1) ,(kept-at 2))))))
													(iand (iand (iand ,(fst (vv)) ,(fst nn)) (iand ,(snd (vv)) ,(snd nn-low))) (iand (iand ,(fst (kept-at 3)) ,(kept-at 4)) ,(num 'sum))))
												,(rest-ready))
											(Lsyl (!! blr_rangeAtOf w) ,ends))))
										`(!! iald m (Lsyl (!! ,(sym "_loop") m i c d j w v h z x u q hA) (iand
											(iand (iand (iand ,(fst own-item) (iand ,(loaded "e" own-item) (iand ,(pth words 'anl 'anl) ,(pth words 'anl 'anr)))) (iand ,nn-low (iand ,(snd words) ,(on 'anl 'anr))))
												,(rest-ready))
											,ends))))
									,(needs (list-ref (the 'start) 2)
										(append (below-keyed num nn nn-low) ((the 'start-facts) num)
											(map (λ (f) (cons (list 'load 'A (current f)) (loaded f own-item))) (cons "e" (cdr field-names)))
											(map (λ (i) (cons (list 'load 'A (car (list-ref state i))) (part i (length state) (fst off-whole)))) (iota 0 1 (length state)))
											(list (cons at-work (fst own-item)) (cons '(load A "wide") (fst book))
												(cons '(fact (ltu Nn 0)) `(Lsyl blr_notBelow ,(fst nn))) (cons '(fact (sub Nn 0)) `(iand (opsSym (Lsyl blm_zero ,(fst nn))) (iand ,bits-n ,bits-n)))
												(cons '(fact (eq Nn Nn)) same)))))))))))))

			# --The row
			(define at-work-text (str "(pr (blt_with " put-text " " words-count " X) Is)"))
			(define splits-text
				(str "blr_splits M A S Zs (blr_lispPlaces A) Is " post-items " " (number-text octets) " (blr_lispNames A) (blr_lispLater A) Lo " old-names " " new-names " Un " block-id " " row-steps " P L R N b"))
			(define lift-classes (append '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Lo X Is Un Rn P L R N) item-classes '(Xt Bc Sh Be Lv) more))
			(define lift-sets (append lift-sets-too (map set-of '(B C O G Z))))
			# the list of the item and its shift, which are classes of a row that has its words in the end
			(define own-list (if kept 'e 'l))
			(define own-shift (if kept 'r 's))
			(define lift-bound (append '(w m y q g l s j k z i t a c v o p x n u h d f) (if-kept (list own-list own-shift))))
			(define lift-text
				(str "(" nums #" /\ (" (if kept #"(blr_saves X Vv Nn /\ blr_keeps Yn Vv X)" "blr_zeros X") #" /\ (pr M (pr Un " at-work-text ") e. Lo -> " off "))) -> blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (blr_lispNames A) (blr_lispLater A) Lo "
					put-text " " words-count " X Is " old-names " Un " post-items " " new-names " Rn " row-steps " mz " block-id " P L R N b"))
			(let* ((F (add-theorem F5 (sym "Split") `((,@next-classes class) (b set) (bound m set)) (str "(" way-in " -> " ends " -> " (row-ok total) ") -> " splits-text) (named 'Lid)))
					(F (add-theorem F (sym "Lift") `((,@lift-classes class) (b set) (bound ,@lift-bound set) ,@lift-sets) lift-text
						(let* ((op-set (num op)) (rest (apply pS (map hyp-of fields))) (in (under '(anl anl anl anr)))
								(ready (in 'anl 'anl)) (nat-a (λ (p) (pth p 'anr 'anl 'anl 'anl))) (high (in 'anl 'anr)) (num (num-in (on 'anl 'anl 'anl 'anl 'anl))) (given-words (on 'anl 'anl 'anl 'anl 'anr 'anl))
								(listed (under '(anl anl anr))) (one-load `(Lsyl (,(sym "Loads") ,@(map car item-sets)) (iand ,(nat-a ready) ,high)))
								(placed-back (λ (f p) `(mpbird ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(place-name f) ,(nat-a ready)) same same) ,p)))
								# the words of the item at work, which are not in the arena, and then without a shift
								(own-words (λ ()
									`(Lmpd (iand ,(placed-back "list" (listed 'anl 'anr 'anl)) ,(placed-back "shift" (listed 'anl 'anr 'anr)))
										(Lsyl (!! eal ,own-shift) (Lsyl (!! eal ,own-list) (Lsyl (!! blr_ownAll ,own-list ,own-shift) (Lsyl (!! blr_outerOwn i k q g j w) (iand ,high ,(in 'anr 'anr 'anr 'anr)))))))))
								(all-loads (λ ()
									(foldr (λ (p r) (if r `(iand ,p ,r) p)) #false
										(append (map (λ (i) (part i (length item-loads) one-load)) (iota 0 1 (length item-loads)))
											(list (listed 'anl 'anl) (listed 'anl 'anr 'anl) (listed 'anl 'anr 'anr)
												`(iand ,(own-words) (Lsyl (!! blr_keptShift i v h z) (iand (iand (iand (iand ,(own-words) ,(fst given-words)) ,(fst (snd `(Lsyl blm_loadBits ,(listed 'anl 'anr 'anr)))))
													(iand (iand ,(fst (num 'Vv)) ,(fst (num 'Nn))) ,(num 'sum))) ,(num 'some))))
												(fst given-words) (snd given-words)))))))
							(named `(Lsyl (blr_liftFirst hA hB hC hO hG hZ hIs) (iand
								(iand (La1i (ax_mp (ax_mp (iani ,(le (offset "blc_op-program") op) ,(bkM-lt op (offset "blc_op-fill"))) (blr_recordOf ,op-set ,rest)) (blr_recordFirst ,op-set ,rest ,(le (offset "blc_up") op))))
									(iand ,(n octets) (La1i ,(le octets (* item (offset "blc_most-pushes"))))))
								(exp (Lmpd
									(Lsyl (!! ,(sym "List") ,own-list ,own-shift) (iand (iand ,(nat-a (on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr)) ,((the 'nonzero) (num-in (on 'anl 'anl)))))
									(!! opsElim ,own-list (!! opsElim ,own-shift (exp (Lsyl (!! ,(sym "Split") m) (exp (exp
										(Lsyl (!! ,(sym "Row") l s w m y q g j k z i t a c v o p x n u h d f ,@(map (λ (h) (if (eq? h 'hLk) 'xSetS h)) set-names))
											,(let ((given
													`(iand (iand (iand ,ready ,(in 'anr 'anl)) ,(if kept (all-loads) one-load))
														(iand (iand ,(on 'anl 'anl 'anl 'anl 'anl) (iand (Lsyl (!! blr_lispKnows n x hM hNn hXt) ,(in 'anr 'anr 'anl)) (Lmpd ,(in 'anr 'anr 'anr 'anl) ,(on 'anl 'anl 'anl 'anl 'anr 'anr))))
															(iand anlr (Lsyl (!! ,(sym "EndingOf") m) anr))))))
												(if kept given `(iand (iand ,given ,given-words) ,(on 'anl 'anl 'anr))))))))))))))))))))
				(add-public F (string->symbol (str "blr_" row)) `((,@lift-classes class) (b set) ,@lift-sets) lift-text (with-dummies ,(names-of (length lift-bound)) (cons (sym "Lift") (map car lift-sets))))))
	))
