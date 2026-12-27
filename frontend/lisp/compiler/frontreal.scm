# The octets `lct_file` in front of a text are the runtime: the header, then the records of all its blocks
(define-library (frontend lisp compiler frontreal)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-suc bkM-add bkM-mul)
		(only (model yair link tac) note)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend lisp lower proof code) runtime-code)
		(only (frontend lisp lower proof blocks) shared-blocks platform-blocks)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(only (frontend lisp compiler frontoctets) block-records rest-size all-words)
		(only (frontend lisp compiler frontfacts) bits-names seq-proof list-row)
		(prefix (only (frontend lisp compiler frontfile) F) frontend/lisp/compiler/frontfile:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/frontreal"))
		(import-unit F frontend/lisp/compiler/frontfile:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define by-congr '(:steps (by congr)))
		(define (sym s n) (string->symbol (str s n)))

		# -- From the first record on, all blocks
		(theorem F lctSpanAll ((D N class) (bound k set)) "lct_span D mz N -> A. k (pr k mz e. D <-> paLT k N)"
			'(!! iald k (bitrd (!! lctSpanAt k) (La1i (ax_mp (ax_mp tru (casesd (exp (Lsyl blsNone anr)) (exp anr))) bian1)))))
		(theorem F lctBehindC ((O U R V class) (w set)) "w = V -> (blv_record O U R mz w <-> blv_record O U R mz V)" by-congr)
		(theorem F lctSpanC ((O P U N V D class) (d set) (bound k set))
			#"d = D -> ((A. k (pr k mz e. d <-> paLT k N) /\ sx_ind (blv_blocksRule O P blv_up) (pr (pr U d) V)) <-> (A. k (pr k mz e. D <-> paLT k N) /\ sx_ind (blv_blocksRule O P blv_up) (pr (pr U D) V)))"
			by-congr)
		(define first-record "(lct_record blv_up mz mz mz mz mz mz mz Q)")
		(theorem F lctFirstBlock ((O NO Q class) (bound i b m j k w set) (hO "bytes_seq O NO") (hH "yb_bits u40 blv_up"))
			(str "lct_at O u40 mz " first-record " -> E. w blv_record O (blv_at u40 mz) (blv_put blv_up mz mz mz mz mz mz) mz w")
			(let ((z 'lctZeroBits))
				`(!! xPut w (xSetP ,(num 128) ,(num 1)) (mpbird (Lsyl lctBehindC anr) (Lsyl anl
					(Lsyl (!! lctReadNone i b m j k hO hH ,z ,z ,z ,z ,z ,z ,(bkM-nat 128) ,(bkM-add 64 64) ,(bkM-add 0 1)) (iand anl (La1i ,(bkM-nat 0)))))))))
		(define F
			(add-theorem F 'lctAllBlocks
				`((O NO P N D Q X U R class) (bound i b m j k w d set) (hO "bytes_seq O NO") (hH "yb_bits u40 blv_up") (h ,(str "lct_tells O P N mz D u40 mz " first-record " X U R")))
				(str "lct_at O u40 mz " first-record " -> blv_blocks O P blv_up N (blv_at u40 mz) (blv_at X U)")
				(named (note 'h `(iand (Lsyl (!! lctFirstBlock i b m j k w hO hH) anl)
					(!! sxrPut d ,(on 'anr 'anl 'anl 'anl) (mpbird (Lsyl (!! lctSpanC k) anr)
						(iand (Lsyl (!! lctSpanAll k) ,(on 'anl 'anr 'anl 'anl 'anr)) ,(on 'anl 'anr 'anl 'anr)))))))))

		# -- The header
		(define header (foldr (λ (x r) (str "(lct_word " x " " r ")")) "R" '("u1" "B" "u1" "mz" "E" "mz" "mz" "mz")))
		(theorem F lctHeader ((O NO B E R class) (bound i b m j k set) (hO "bytes_seq O NO") (bB "yb_bits u40 B") (bE "yb_bits u40 E") (b1 "yb_bits u40 u1"))
			(str "lct_at O mz mz " header #" -> ((blv_word O mz mz u1 /\ blv_word O mz u1 B) /\ (blv_word O mz u2 u1 /\ blv_word O mz u4 E)) /\ lct_at O u40 mz R")
			(let*
				((at (λ (n) (let loop ((i 0) (p 'Lid)) (if (= i n) p (loop (+ i 1) `(Lsyl (!! lctNext i b m j k ,(bkM-suc i)) ,p))))))
					(word (λ (n b) `(Lsyl (lctRead hO) (iand ,(at n) (La1i ,b))))))
				`(iand (iand (iand ,(word 0 'b1) ,(word 1 'bB)) (iand ,(word 2 'b1) ,(word 4 'bE)))
					(Lsyl (!! lctMove i b k (Teqtr (ax_mp ,(bkM-mul 8 8) Taddeq2) ,(bkM-add 0 64))) ,(at 8)))))

		# -- The program has the blocks of the runtime and no others
		(define count (length runtime-code))
		(define (conj ps) (foldr (λ (p r) (if r (list 'iani p r) p)) #false ps))
		(define (blocks-in ns) (conj (map (λ (n) (sym "lctIn_" n)) ns)))
		(theorem F lctIsRuntime () "blv_runtime lct_blocks"
			`(iani (iani ,(blocks-in (shared-blocks count)) ,(blocks-in platform-blocks))
				(ax_mp ,(list-row (map (λ (n) `(ax_mp ,(sym "lctIn_" n) skv_set)) (iota 0 1 count))) anr)))

		# -- How many octets there are: SIZES has those from each block on
		(define (records n) (block-records n (list-ref runtime-code n)))
		(define sizes (foldr (λ (n r) (cons (+ (rest-size (records n)) (car r)) r)) '(0) (iota 0 1 count)))
		(define (seq-text n) (str "bytes_seq " (if (= n count) "mz" (str "(lct_from_" n " mz)")) " " (number-text (list-ref sizes n))))
		(theorem F lctNoOctets () "bytes_seq mz mz" (named 'bytes_emptySeq))
		(define (seq-name n) (if (= n count) 'lctNoOctets (sym "lctOctets_" n)))
		(define F (fold (λ (u n) (add-theorem u (seq-name n) '() (seq-text n) (seq-proof (records n) (list-ref sizes (+ n 1)) (seq-name (+ n 1))))) F (reverse (iota 0 1 count))))
		(define size (+ 64 (car sizes)))
		(define N (number-text size))
		(define F
			(add-theorem F 'lctFileOctets '() (str "bytes_seq lct_file " N)
				(car (foldr (λ (x d) (cons `(lctSeq ,(bits-names x) ,(bkM-add 8 (cdr d)) ,(car d)) (+ 8 (cdr d)))) (cons (seq-name 0) (car sizes)) (take all-words 8)))))

		(define instructions (fold (λ (t n) (fold (λ (t r) (+ t (+ 1 (length (list-ref r 7))))) t (records n))) 0 (iota 0 1 count)))
		(theorem F lctFileAt ((bound i b k set)) "lct_at lct_file mz mz lct_file" '(!! lctStart i b k))
		(theorem F lctSizeIs ((R class) (r set)) (str "r = R -> ((blv_word lct_file mz u4 r /\\ " N #" = pAdd u40 r) <-> (blv_word lct_file mz u4 R /\ " N " = pAdd u40 R))") by-congr)
		(theorem F lctEndIs ((T class) (t set)) (str "t = T -> (blv_blocks lct_file (blv_started lct_blocks) blv_up lz_runtimeBlocks (blv_at u40 mz) (blv_at " N " t) <-> "
			"blv_blocks lct_file (blv_started lct_blocks) blv_up lz_runtimeBlocks (blv_at u40 mz) (blv_at " N " T))") by-congr)
		(theorem F lctFileHeader ((bound i b m j k set))
			(str "((blv_word lct_file mz mz u1 /\\ blv_word lct_file mz u1 " (number-text count) #") /\ (blv_word lct_file mz u2 u1 /\ blv_word lct_file mz u4 " (number-text (car sizes)) #")) /\ lct_at lct_file u40 mz (lct_from_0 mz)")
			`(ax_mp (!! lctFileAt i b k) (!! lctHeader i b m j k lctFileOctets ,(bits-names count) ,(bits-names (car sizes)) ,(bits-names 1))))
		(theorem F lctFileWords ((bound i b m j k r set))
			(str "(blv_word lct_file mz mz u1 /\\ blv_word lct_file mz u1 lz_runtimeBlocks) /\\ (blv_word lct_file mz u2 u1 /\\ E. r (blv_word lct_file mz u4 r /\\ " N " = pAdd u40 r))")
			`(ax_mp (ax_mp (!! lctFileHeader i b m j k) anl) (iand anl (iand (Lsyl anl anr)
				(!! xPut r ,(num (car sizes)) (mpbird (Lsyl lctSizeIs anr) (iand ,(on 'anl 'anr 'anr) (La1i (Teqcom ,(bkM-add 64 (car sizes)))))))))))
		(theorem F lctFileBlocks ((bound i b m j k w d x t y set)) (str "blv_blocks lct_file (blv_started lct_blocks) blv_up lz_runtimeBlocks (blv_at u40 mz) (blv_at " N " " (number-text instructions) ")")
			`(ax_mp (ax_mp (!! lctFileHeader i b m j k) anr) (!! lctAllBlocks i b m j k w d lctFileOctets ,(bits-names 37) (!! lctTells_0 i b m j k x t y lctFileOctets))))
		(theorem F pub lct_fileReads ((bound r t set))
			(str "((bytes_seq lct_file " N #" /\ blv_runtime lct_blocks) /\ ((blv_word lct_file mz mz u1 /\ blv_word lct_file mz u1 lz_runtimeBlocks) /\ "
				#"(blv_word lct_file mz u2 u1 /\ E. r (blv_word lct_file mz u4 r /\ " N #" = pAdd u40 r)))) /\ "
				"E. t blv_blocks lct_file (blv_started lct_blocks) blv_up lz_runtimeBlocks (blv_at u40 mz) (blv_at " N " t)")
			(named `(iani (iani (iani lctFileOctets lctIsRuntime) (!! lctFileWords i1 b1 m1 j1 k1 r))
				(ax_mp (!! lctFileBlocks i1 b1 m1 j1 k1 w1 d1 x1 t1 y1) (!! xPut t ,(num instructions) (mpbird (Lsyl lctEndIs anr) anl))))))
	))
