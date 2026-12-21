# The decoder of `wasmcc.sh`, untrusted: a WASM binary module → the IN text of `ya-prove sx work/SX/cmd/cc.scm`, the
# SX `Module` of bootstrap/sx-compiler/src/fe/wasm.scm on its lines, then `Args B K` on 1 line. The theorem is about that text's
# term, not about the binary: audit the text. The subset is the frontend's (R2.2-zf.1b `ws_valid`):
# - sections type, function, memory, export, code, data, datacount; custom sections are skipped (no semantics);
#   import, table, global, element sections only empty; start, tag and other sections refused
# - value types i32, i64; functions and blocks with at most 1 parameter (blocks none) and 1 result
# - instructions block loop br br_if return call local.get local.set i32.load8_u i32.store8 (alignment 0)
#   memory.size i32/i64.const add sub eq eqz; br and return only last in their block (no dead code)
# - at most 1 memory, at most 65536 pages (a maximum is accepted: without memory.grow it is never read)
# - at most 1 data segment, active, in memory 0, at offset `i32.const 0`, within the memory
# - the entry is function 0, which the invocation calls (`fe_cInvoke`); if functions are exported, 1 export is it
# The annotated peak of each function is computed from the typing rules (`ws_rule`). Any other feature is refused
# with its name, exit 1; truncated or malformed input too. B must be below 2^64, K below 20, the ARGs 1 per
# parameter of function 0 and of its width
#   ya-lisp work/SX/cmd/wasm.scm IN.wasm OUT.in B K [ARG ...]

(define opcodes
	'((#x00 . "unreachable") (#x01 . "nop") (#x02 . "block") (#x03 . "loop") (#x04 . "if") (#x05 . "else")
		(#x06 . "try") (#x07 . "catch") (#x08 . "throw") (#x09 . "rethrow") (#x0a . "throw_ref") (#x0b . "end")
		(#x0c . "br") (#x0d . "br_if") (#x0e . "br_table") (#x0f . "return") (#x10 . "call") (#x11 . "call_indirect")
		(#x12 . "return_call") (#x13 . "return_call_indirect") (#x14 . "call_ref") (#x15 . "return_call_ref")
		(#x18 . "delegate") (#x19 . "catch_all") (#x1a . "drop") (#x1b . "select") (#x1c . "select (typed)")
		(#x1f . "try_table") (#x20 . "local.get") (#x21 . "local.set") (#x22 . "local.tee") (#x23 . "global.get")
		(#x24 . "global.set") (#x25 . "table.get") (#x26 . "table.set")
		(#x28 . "i32.load") (#x29 . "i64.load") (#x2a . "f32.load") (#x2b . "f64.load") (#x2c . "i32.load8_s")
		(#x2d . "i32.load8_u") (#x2e . "i32.load16_s") (#x2f . "i32.load16_u") (#x30 . "i64.load8_s")
		(#x31 . "i64.load8_u") (#x32 . "i64.load16_s") (#x33 . "i64.load16_u") (#x34 . "i64.load32_s")
		(#x35 . "i64.load32_u") (#x36 . "i32.store") (#x37 . "i64.store") (#x38 . "f32.store") (#x39 . "f64.store")
		(#x3a . "i32.store8") (#x3b . "i32.store16") (#x3c . "i64.store8") (#x3d . "i64.store16")
		(#x3e . "i64.store32") (#x3f . "memory.size") (#x40 . "memory.grow") (#x41 . "i32.const")
		(#x42 . "i64.const") (#x43 . "f32.const") (#x44 . "f64.const")
		(#x45 . "i32.eqz") (#x46 . "i32.eq") (#x47 . "i32.ne") (#x48 . "i32.lt_s") (#x49 . "i32.lt_u")
		(#x4a . "i32.gt_s") (#x4b . "i32.gt_u") (#x4c . "i32.le_s") (#x4d . "i32.le_u") (#x4e . "i32.ge_s")
		(#x4f . "i32.ge_u") (#x50 . "i64.eqz") (#x51 . "i64.eq") (#x52 . "i64.ne") (#x53 . "i64.lt_s")
		(#x54 . "i64.lt_u") (#x55 . "i64.gt_s") (#x56 . "i64.gt_u") (#x57 . "i64.le_s") (#x58 . "i64.le_u")
		(#x59 . "i64.ge_s") (#x5a . "i64.ge_u") (#x5b . "f32.eq") (#x5c . "f32.ne") (#x5d . "f32.lt")
		(#x5e . "f32.gt") (#x5f . "f32.le") (#x60 . "f32.ge") (#x61 . "f64.eq") (#x62 . "f64.ne") (#x63 . "f64.lt")
		(#x64 . "f64.gt") (#x65 . "f64.le") (#x66 . "f64.ge")
		(#x67 . "i32.clz") (#x68 . "i32.ctz") (#x69 . "i32.popcnt") (#x6a . "i32.add") (#x6b . "i32.sub")
		(#x6c . "i32.mul") (#x6d . "i32.div_s") (#x6e . "i32.div_u") (#x6f . "i32.rem_s") (#x70 . "i32.rem_u")
		(#x71 . "i32.and") (#x72 . "i32.or") (#x73 . "i32.xor") (#x74 . "i32.shl") (#x75 . "i32.shr_s")
		(#x76 . "i32.shr_u") (#x77 . "i32.rotl") (#x78 . "i32.rotr") (#x79 . "i64.clz") (#x7a . "i64.ctz")
		(#x7b . "i64.popcnt") (#x7c . "i64.add") (#x7d . "i64.sub") (#x7e . "i64.mul") (#x7f . "i64.div_s")
		(#x80 . "i64.div_u") (#x81 . "i64.rem_s") (#x82 . "i64.rem_u") (#x83 . "i64.and") (#x84 . "i64.or")
		(#x85 . "i64.xor") (#x86 . "i64.shl") (#x87 . "i64.shr_s") (#x88 . "i64.shr_u") (#x89 . "i64.rotl")
		(#x8a . "i64.rotr")
		(#x8b . "f32.abs") (#x8c . "f32.neg") (#x8d . "f32.ceil") (#x8e . "f32.floor") (#x8f . "f32.trunc")
		(#x90 . "f32.nearest") (#x91 . "f32.sqrt") (#x92 . "f32.add") (#x93 . "f32.sub") (#x94 . "f32.mul")
		(#x95 . "f32.div") (#x96 . "f32.min") (#x97 . "f32.max") (#x98 . "f32.copysign") (#x99 . "f64.abs")
		(#x9a . "f64.neg") (#x9b . "f64.ceil") (#x9c . "f64.floor") (#x9d . "f64.trunc") (#x9e . "f64.nearest")
		(#x9f . "f64.sqrt") (#xa0 . "f64.add") (#xa1 . "f64.sub") (#xa2 . "f64.mul") (#xa3 . "f64.div")
		(#xa4 . "f64.min") (#xa5 . "f64.max") (#xa6 . "f64.copysign")
		(#xa7 . "i32.wrap_i64") (#xa8 . "i32.trunc_f32_s") (#xa9 . "i32.trunc_f32_u") (#xaa . "i32.trunc_f64_s")
		(#xab . "i32.trunc_f64_u") (#xac . "i64.extend_i32_s") (#xad . "i64.extend_i32_u")
		(#xae . "i64.trunc_f32_s") (#xaf . "i64.trunc_f32_u") (#xb0 . "i64.trunc_f64_s") (#xb1 . "i64.trunc_f64_u")
		(#xb2 . "f32.convert_i32_s") (#xb3 . "f32.convert_i32_u") (#xb4 . "f32.convert_i64_s")
		(#xb5 . "f32.convert_i64_u") (#xb6 . "f32.demote_f64") (#xb7 . "f64.convert_i32_s")
		(#xb8 . "f64.convert_i32_u") (#xb9 . "f64.convert_i64_s") (#xba . "f64.convert_i64_u")
		(#xbb . "f64.promote_f32") (#xbc . "i32.reinterpret_f32") (#xbd . "i64.reinterpret_f64")
		(#xbe . "f32.reinterpret_i32") (#xbf . "f64.reinterpret_i64") (#xc0 . "i32.extend8_s")
		(#xc1 . "i32.extend16_s") (#xc2 . "i64.extend8_s") (#xc3 . "i64.extend16_s") (#xc4 . "i64.extend32_s")
		(#xd0 . "ref.null") (#xd1 . "ref.is_null") (#xd2 . "ref.func") (#xd3 . "ref.eq") (#xd4 . "ref.as_non_null")
		(#xd5 . "br_on_null") (#xd6 . "br_on_non_null")))

# the 0xfc prefix (saturating truncation, bulk memory, tables)
(define opcodes-fc
	'((0 . "i32.trunc_sat_f32_s") (1 . "i32.trunc_sat_f32_u") (2 . "i32.trunc_sat_f64_s") (3 . "i32.trunc_sat_f64_u")
		(4 . "i64.trunc_sat_f32_s") (5 . "i64.trunc_sat_f32_u") (6 . "i64.trunc_sat_f64_s") (7 . "i64.trunc_sat_f64_u")
		(8 . "memory.init") (9 . "data.drop") (10 . "memory.copy") (11 . "memory.fill") (12 . "table.init")
		(13 . "elem.drop") (14 . "table.copy") (15 . "table.grow") (16 . "table.size") (17 . "table.fill")))

(define value-types
	'((#x7f . I32) (#x7e . I64) (#x7d . "f32") (#x7c . "f64") (#x7b . "v128 (SIMD)") (#x70 . "funcref")
		(#x6f . "externref")))

(define (hex n) (string-append "0x" (number->string n 16)))

(define (str* parts) (string-concatenate (map (λ (x) (if (string? x) x (str x))) parts)))

(define two32 4294967296)
(define two64 18446744073709551616)

# the section order of the binary format: custom anywhere, the others ascending in this rank
(define ranks '((1 . 1) (2 . 2) (3 . 3) (4 . 4) (5 . 5) (13 . 6) (6 . 7) (7 . 8) (8 . 9) (9 . 10) (12 . 11) (10 . 12)
	(11 . 13)))
(define section-names '((0 . "custom") (1 . "type") (2 . "import") (3 . "function") (4 . "table") (5 . "memory")
	(6 . "global") (7 . "export") (8 . "start") (9 . "element") (10 . "code") (11 . "data") (12 . "datacount")
	(13 . "tag")))

# The module of BV as (values FUNCS PAGES DATA), FUNCS a list of (PARAMS RESULTS LOCALS BODY), BODY a list of
# instructions in the SX syntax with Block/Loop as (Block RESULTS BODY); FAIL never returns
(define (decode bv fail)
	(define size (bytevector-length bv))
	(define (byte p lim what)
		(if (< p lim) (values (bytevector-u8-ref bv p) (+ p 1)) (fail "truncated: " what " at offset " (hex p))))
	# LEB128 of at most N bits: at most ceil(N/7) octets, the value in range (so unused bits are 0, or the sign)
	(define (leb p lim n signed what)
		(let loop ((p p) (v 0) (shift 0))
			(if (>= shift (* 7 (quotient (+ n 6) 7)))
				(fail "malformed LEB128: " what " longer than " (quotient (+ n 6) 7) " octets at offset " (hex p))
				(lets ((b p2 (byte p lim what)) (v (+ v (* (remainder b 128) (expt 2 shift)))))
					(cond
						((>= b 128) (loop p2 v (+ shift 7)))
						((not signed)
							(if (< v (expt 2 n)) (values v p2) (fail "malformed LEB128: " what " above 2^" n " at offset " (hex p))))
						(else
							(let ((s (if (>= b 64) (- v (expt 2 (+ shift 7))) v)))
								(if (and (<= (- 0 (expt 2 (- n 1))) s) (< s (expt 2 (- n 1))))
									(values s p2)
									(fail "malformed LEB128: " what " out of the signed " n "-bit range at offset " (hex p))))))))))
	(define (u32 p lim what) (leb p lim 32 #f what))
	# a vector: its count, then F (λ (p i) (values X p)) per element; each element takes at least 1 octet
	(define (vec p lim what f)
		(lets ((n p (u32 p lim (string-append what " count"))))
			(if (> n (- lim p))
				(fail "truncated: " n " " what " in " (- lim p) " octets at offset " (hex p))
				(let loop ((i 0) (p p) (out '()))
					(if (= i n)
						(values (reverse out) p)
						(lets ((x p (f p i))) (loop (+ i 1) p (cons x out))))))))
	(define (value-type p lim what)
		(lets ((b p2 (byte p lim what)) (t (assv b value-types)))
			(cond
				((not t) (fail "unknown value type " (hex b) " in " what " at offset " (hex p)))
				((string? (cdr t)) (fail (cdr t) " values (" what "): outside the subset, which has i32 and i64"))
				(else (values (cdr t) p2)))))
	(define (types p lim what) (vec p lim what (λ (p i) (value-type p lim what))))
	(define (name p lim what) (vec p lim what (λ (p i) (byte p lim what))))
	(define (expect-end p lim what) (if (= p lim) p (fail what ": " (- lim p) " octets left over at offset " (hex p))))
	(define (empty-section id p lim)
		(lets ((n p2 (u32 p lim (string-append (cdr (assv id section-names)) " count"))))
			(if (= n 0)
				(expect-end p2 lim "the empty section")
				(fail n " "
					(cdr (assv id '((2 . "imports: the subset is a closed module") (4 . "tables: outside the subset")
						(6 . "globals: outside the subset") (9 . "element segments: outside the subset"))))))))
	(define (limits p lim)
		(lets ((flag p (byte p lim "memory limits")))
			(cond
				((= flag 0) (lets ((lo p (u32 p lim "memory minimum"))) (values lo p)))
				((= flag 1)
					(lets ((lo p (u32 p lim "memory minimum")) (hi p (u32 p lim "memory maximum")))
						(cond
							((< hi lo) (fail "memory maximum " hi " below its minimum " lo))
							((> hi 65536) (fail "memory maximum of " hi " pages, more than 65536"))
							(else (values lo p)))))
				((or (= flag 2) (= flag 3)) (fail "shared memory (threads): outside the subset"))
				((<= 4 flag 7) (fail "64-bit memory (memory64): outside the subset"))
				(else (fail "unknown memory limits flag " (hex flag))))))
	(define (blocktype p lim tys fn)
		(lets ((b p2 (byte p lim "block type")))
			(cond
				((= b #x40) (values '() p2))
				((assv b value-types) (lets ((t p (value-type p lim (string-append "a block of function " (str fn))))) (values (list t) p)))
				(else
					(lets ((i p (leb p lim 33 #t "block type index")))
						(if (or (< i 0) (>= i (vector-length tys)))
							(fail "function " fn ": block type " i " is no type")
							(lets ((t (vector-ref tys i)))
								(cond
									((pair? (car t)) (fail "function " fn ": a block with parameters: outside the subset"))
									((> (length (cadr t)) 1)
										(fail "function " fn ": a block with " (length (cadr t)) " results: the subset allows at most 1"))
									(else (values (cadr t) p))))))))))
	(define (memarg p lim fn what)
		(lets ((a p (u32 p lim (string-append what " alignment"))) (o p (u32 p lim (string-append what " offset"))))
			(cond
				((>= a 64) (fail "function " fn ": " what " with a memory index (multiple memories): outside the subset"))
				((> a 0) (fail "function " fn ": " what " with alignment 2^" a ": invalid for 1 octet"))
				(else (values (list a o) p)))))
	(define (op-name b p lim)
		(if (= b #xfc)
			(lets ((s _ (u32 p lim "0xfc opcode")) (x (assv s opcodes-fc)))
				(if x (cdr x) (str* (list "0xfc " s))))
			(let ((x (assv b opcodes)))
				(cond
					(x (cdr x))
					((= b #xfb) "a GC instruction (0xfb)")
					((= b #xfd) "a SIMD instruction (0xfd)")
					((= b #xfe) "an atomic instruction (0xfe)")
					(else (string-append "the unknown opcode " (hex b)))))))
	# instructions up to `end` as (values CODE P)
	(define (code p lim tys fn)
		(let loop ((p p) (out '()))
			(lets ((b p2 (byte p lim (string-append "the code of function " (str fn)))))
				(define (next i p) (loop p (cons i out)))
				(define (idx k) (lets ((n p (u32 p2 lim (string-append (cdr (assv b opcodes)) " index")))) (next (list k n) p)))
				(cond
					((= b #x0b) (values (reverse out) p2))
					((or (= b #x02) (= b #x03))
						(lets ((rs p (blocktype p2 lim tys fn)) (body p (code p lim tys fn)))
							(next (list (if (= b #x02) 'Block 'Loop) rs body) p)))
					((= b #x0c) (idx 'Br))
					((= b #x0d) (idx 'BrIf))
					((= b #x0f) (next 'Ret p2))
					((= b #x10) (idx 'Call))
					((= b #x20) (idx 'Get))
					((= b #x21) (idx 'Set))
					((= b #x2d) (lets ((m p (memarg p2 lim fn "i32.load8_u"))) (next (cons 'Load m) p)))
					((= b #x3a) (lets ((m p (memarg p2 lim fn "i32.store8"))) (next (cons 'Store m) p)))
					((= b #x3f)
						(lets ((m p (byte p2 lim "memory.size index")))
							(if (= m 0) (next 'Size p) (fail "function " fn ": memory.size of memory " m ": outside the subset"))))
					((= b #x41) (lets ((v p (leb p2 lim 32 #t "i32.const"))) (next (list 'C32 (if (< v 0) (+ v two32) v)) p)))
					((= b #x42) (lets ((v p (leb p2 lim 64 #t "i64.const"))) (next (list 'C64 (if (< v 0) (+ v two64) v)) p)))
					((assv b '((#x45 . Z32) (#x46 . E32) (#x50 . Z64) (#x51 . E64) (#x6a . A32) (#x6b . S32) (#x7c . A64) (#x7d . S64)))
						=> (λ (x) (next (cdr x) p2)))
					(else
						(fail "function " fn ": instruction " (op-name b p2 lim) " (opcode " (hex b) " at offset " (hex p)
							"): outside the subset"))))))
	(define (body p lim i tys)
		(lets ((n p (u32 p lim "body size")) (end (+ p n)))
			(if (> end lim)
				(fail "truncated: the body of function " i " is " n " octets, " (- lim p) " left")
				(lets ((groups p (vec p end (string-append "local groups of function " (str i))
								(λ (p j) (lets ((k p (u32 p end "local count")) (t p (value-type p end "a local"))) (values (cons k t) p)))))
						(total (fold + 0 (map car groups))))
					(if (> total 65536)
						(fail "function " i ": " total " locals, more than 65536")
						(lets ((c p (code p end tys i)))
							(values (cons (foldr (λ (g out) (append (make-list (car g) (cdr g)) out)) '() groups) c)
								(expect-end p end (string-append "the body of function " (str i))))))))))
	(define (export p lim nfuncs mems)
		(lets ((nm p (name p lim "export name")) (kind p (byte p lim "export kind")) (i p (u32 p lim "export index")))
			(cond
				((= kind 0) (if (< i nfuncs) (values (cons nm i) p) (fail "export of function " i ": no such function")))
				((= kind 2) (if (< i mems) (values (cons nm #f) p) (fail "export of memory " i ": no such memory")))
				(else
					(fail "export of a " (cdr (or (assv kind '((1 . "table") (3 . "global") (4 . "tag"))) (cons 0 (string-append "kind " (str kind)))))
						": outside the subset")))))
	(define (data-segment p lim pages)
		(lets ((flag p (u32 p lim "data segment flags")))
			(define (active p)
				(lets ((op p (byte p lim "data offset")))
					(if (not (= op #x41))
						(fail "data segment offset by " (op-name op p lim) ": the subset places data at offset i32.const 0")
						(lets ((v p (leb p lim 32 #t "data offset")) (e p (byte p lim "data offset end")))
							(cond
								((not (= e #x0b)) (fail "data segment offset: a constant expression of more than 1 instruction"))
								((not (= v 0)) (fail "data segment at offset " v ": the subset places data at offset 0"))
								(else
									(lets ((octets p (name p lim "data octets")))
										(if (> (length octets) (* pages 65536))
											(fail "data segment of " (length octets) " octets past the memory of " pages " pages")
											(values octets p)))))))))
			(cond
				((= flag 0) (active p))
				((= flag 1) (fail "passive data segment: outside the subset"))
				((= flag 2) (lets ((m p (u32 p lim "data memory"))) (if (= m 0) (active p) (fail "data segment in memory " m))))
				(else (fail "unknown data segment flags " flag)))))
	(if (not (and (>= size 8) (equal? (bytevector->list (bytevector-copy bv 0 8)) '(0 97 115 109 1 0 0 0))))
		(fail (if (and (>= size 4) (equal? (bytevector->list (bytevector-copy bv 0 4)) '(0 97 115 109)))
			"not WASM version 1 (a component or another version)"
			"not a WASM binary module (no \\0asm header)")))
	(let loop ((p 8) (rank 0) (tys (list->vector '())) (fns '()) (mems 0) (pages 0) (exports '()) (bodies #f) (data #f) (dcount #f))
		(if (= p size)
			(cond
				((null? fns) (fail "no function: the module needs function 0, the entry"))
				((not bodies) (fail "no code section for " (length fns) " functions"))
				((and dcount (not (= dcount (if data 1 0)))) (fail "datacount " dcount " but " (if data 1 0) " data segments"))
				((and (any cdr exports) (not (any (λ (e) (eqv? (cdr e) 0)) exports)))
					(fail "function 0 is the entry but not exported; exported are functions "
						(map cdr (filter cdr exports))))
				(else
					(values
						(zip (λ (t b) (list (car t) (cadr t) (car b) (cdr b))) (map (λ (i) (vector-ref tys i)) fns) bodies)
						pages (or data '()))))
			(lets ((id p (byte p size "section id")) (n p (u32 p size "section size")) (end (+ p n)))
				(cond
					((> end size) (fail "truncated: section " id " of " n " octets, " (- size p) " left"))
					((= id 0) (lets ((_ p (name p end "custom section name"))) (loop end rank tys fns mems pages exports bodies data dcount)))
					((not (assv id ranks)) (fail "unknown section id " id))
					((<= (cdr (assv id ranks)) rank) (fail "the " (cdr (assv id section-names)) " section out of order or repeated"))
					(else
						(let ((rank (cdr (assv id ranks))) (sec (cdr (assv id section-names))))
							(define (done p) (expect-end p end (string-append "the " sec " section")))
							(case id
								((1)
									(lets ((ts p (vec p end "types"
													(λ (p i)
														(lets ((form p (byte p end "type form")))
															(if (not (= form #x60))
																(fail "type " i " of form " (hex form) ": not a function type (GC types are outside the subset)")
																(lets ((ps p (types p end "parameters")) (rs p (types p end "results")))
																	(values (list ps rs) p))))))))
										(loop (done p) rank (list->vector ts) fns mems pages exports bodies data dcount)))
								((3)
									(lets ((fs p (vec p end "functions"
													(λ (p i) (lets ((t p (u32 p end "type index")))
															(if (< t (vector-length tys)) (values t p) (fail "function " i ": type " t " is no type")))))))
										(let check ((ts fs) (i 0))
											(if (pair? ts)
												(lets ((t (vector-ref tys (car ts))))
													(cond
														((> (length (car t)) 1) (fail "function " i " has " (length (car t)) " parameters: the subset allows at most 1"))
														((> (length (cadr t)) 1) (fail "function " i " has " (length (cadr t)) " results: the subset allows at most 1"))
														(else (check (cdr ts) (+ i 1)))))))
										(loop (done p) rank tys fs mems pages exports bodies data dcount)))
								((5)
									(lets ((ms p (vec p end "memories" (λ (p i) (limits p end)))))
										(cond
											((> (length ms) 1) (fail (length ms) " memories: the subset has 1"))
											((and (pair? ms) (> (car ms) 65536)) (fail "memory of " (car ms) " pages, more than 65536"))
											(else (loop (done p) rank tys fns (length ms) (if (pair? ms) (car ms) 0) exports bodies data dcount)))))
								((7)
									(lets ((nf (length fns)) (es p (vec p end "exports" (λ (p i) (export p end nf mems)))))
										(let dup ((names (map (λ (e) (string->symbol (list->string (car e)))) es)) (seen empty))
											(cond
												((null? names) (loop (done p) rank tys fns mems pages es bodies data dcount))
												((get seen (car names) #f) (fail "export name " (car names) " used twice"))
												(else (dup (cdr names) (put seen (car names) #t)))))))
								((8) (fail "a start function: outside the subset (the invocation calls function 0)"))
								((13) (fail "tags (exception handling): outside the subset"))
								((12) (lets ((k p (u32 p end "datacount"))) (loop (done p) rank tys fns mems pages exports bodies data k)))
								((10)
									(lets ((bs p (vec p end "function bodies" (λ (p i) (body p end i tys)))))
										(if (= (length bs) (length fns))
											(loop (done p) rank tys fns mems pages exports bs data dcount)
											(fail (length bs) " function bodies for " (length fns) " functions"))))
								((11)
									(lets ((ds p (vec p end "data segments" (λ (p i) (data-segment p end pages)))))
										(cond
											((> (length ds) 1) (fail (length ds) " data segments: the subset has at most 1, at offset 0"))
											((and (pair? ds) (= mems 0)) (fail "a data segment without a memory"))
											(else (loop (done p) rank tys fns mems pages exports bodies (if (pair? ds) (car ds) #f) dcount)))))
								(else (loop (empty-section id p end) rank tys fns mems pages exports bodies data dcount))))))))))

# The annotated peak of function F under `ws_rule`: the most operand slots in use, a block's body counted above the
# stack it starts on; FUNCS a vector of all (PARAMS RESULTS LOCALS BODY), MEM whether there is a memory. A stack is
# (HEIGHT . TYPES), top first
(define (peak funcs f mem fail)
	(lets ((fun (vector-ref funcs f)) (rs (cadr fun)) (locals (list->vector (append (car fun) (caddr fun)))))
		(define (show a)
			(lets ((l (cdr a)) (shown (take l (min 8 (car a)))))
				(str* (list "[" (if (null? shown) "" (fold (λ (s t) (string-append s " " (str t))) (str (car shown)) (cdr shown)))
					(if (> (car a) 8) " ..." "") "]"))))
		(define (bad what a) (fail "function " f ": " what " on the operand stack " (show a) " (top first)"))
		(define (pop a ts what)
			(let loop ((l (cdr a)) (ts* ts))
				(cond
					((null? ts*) (cons (- (car a) (length ts)) l))
					((and (pair? l) (eq? (car l) (car ts*))) (loop (cdr l) (cdr ts*)))
					(else (bad what a)))))
		(define (push a ts) (cons (+ (car a) (length ts)) (append ts (cdr a))))
		(define (local i what)
			(if (< i (vector-length locals)) (vector-ref locals i) (fail "function " f ": " what " " i " is no local")))
		(define (label g d) (if (< d (length g)) (list-ref g d) (fail "function " f ": br " d " past " (length g) " labels")))
		(define (memory what) (if (not mem) (fail "function " f ": " what " without a memory")))
		# the stack after the simple instruction I on A
		(define (step i a g)
			(let ((k (if (pair? i) (car i) i)))
				(case k
					((C32) (push a '(I32)))
					((C64) (push a '(I64)))
					((A32 S32 E32) (push (pop a '(I32 I32) k) '(I32)))
					((A64 S64) (push (pop a '(I64 I64) k) '(I64)))
					((E64) (push (pop a '(I64 I64) k) '(I32)))
					((Z32) (push (pop a '(I32) k) '(I32)))
					((Z64) (push (pop a '(I64) k) '(I32)))
					((Get) (push a (list (local (cadr i) "local.get"))))
					((Set) (pop a (list (local (cadr i) "local.set")) "local.set"))
					((BrIf) (let ((l (label g (cadr i)))) (push (pop a (cons 'I32 l) "br_if") l)))
					((Call)
						(if (< (cadr i) (vector-length funcs))
							(let ((c (vector-ref funcs (cadr i)))) (push (pop a (car c) "call") (cadr c)))
							(fail "function " f ": call " (cadr i) ": no such function")))
					((Load) (memory "i32.load8_u") (push (pop a '(I32) "i32.load8_u") '(I32)))
					((Store) (memory "i32.store8") (pop a '(I32 I32) "i32.store8"))
					((Size) (memory "memory.size") (push a '(I32))))))
		(define (last-in rest what) (if (pair? rest) (fail "function " f ": code after " what " (unreachable code): outside the subset")))
		(define (tc c a z g)
			(if (null? c)
				(if (equal? (cdr a) z) (car a) (bad (str* (list "the end of a block with results " (show (cons (length z) z)) " but")) a))
				(lets ((i (car c)) (rest (cdr c)) (k (if (pair? i) (car i) i)))
					(case k
						((Ret) (last-in rest "return") (pop a rs "return") (car a))
						((Br) (last-in rest "br") (pop a (label g (cadr i)) "br") (car a))
						((Block Loop)
							(lets ((bs (cadr i)) (h (tc (caddr i) '(0) bs (cons (if (eq? k 'Block) bs '()) g))) (q (tc rest (push a bs) z g)))
								(max (+ (car a) h) q)))
						(else (lets ((u (step i a g))) (max (car a) (tc rest u z g))))))))
		(tc (cadddr fun) '(0) rs (list rs))))

(define (seq xs) (foldr (λ (x s) (list 'SCons x s)) 'SNil xs))

(define (code-term c)
	(foldr
		(λ (i s) (list 'CCons (if (and (pair? i) (memq (car i) '(Block Loop))) (list (car i) (seq (cadr i)) (code-term (caddr i))) i) s))
		'CNil c))

(define (depth t) (if (pair? t) (+ 1 (fold max 0 (map depth t))) 0))

# The layout of elab/tests/sx/data/mods: a term that fits in 120 columns (tabs of 2) on 1 line; else a cons chain
# whose elements each fit as `(CCons X` filled into lines, continued 1 tab deeper; another chain as `(CCons`, its
# element 1 tab deeper, the rest at its depth; else the head and the leading arguments that fit, then each other
# argument on its own line 1 tab deeper. With fewer than 40 columns left, a term stays on 1 line
(define width 120)

(define (flat t) (if (pair? t) (string-append "(" (fold (λ (s x) (string-append s " " (flat x))) (flat (car t)) (cdr t)) ")") (str t)))

# the length of T on 1 line, or #false past N
(define (flat-len t n)
	(cond
		((< n 0) #f)
		((not (pair? t)) (let ((l (string-length (str t)))) (and (<= l n) l)))
		(else
			(let loop ((xs t) (l 1))
				(if (null? xs)
					(and (<= l n) l)
					(let ((x (flat-len (car xs) (- n l)))) (and x (loop (cdr xs) (+ l x (if (null? (cdr xs)) 0 1))))))))))

(define (chain? t) (and (pair? t) (memq (car t) '(CCons SCons)) (= (length t) 3)))

(define (chain-items t) (if (chain? t) (cons (cadr t) (chain-items (caddr t))) '()))

(define (chain-end t) (if (chain? t) (chain-end (caddr t)) t))

(define (tabs d) (make-string d #\tab))

(define (parens n) (make-string n #\)))

# the columns of a line of leading tabs
(define (cols s)
	(let loop ((cs (string->list s)) (n 0)) (if (and (pair? cs) (eqv? (car cs) #\tab)) (loop (cdr cs) (+ n 1)) (+ (string-length s) n))))

# T's lines at depth D, CLOSE parentheses after its last
(define (layout t d close)
	(lets ((room (- width (* 2 d))))
		(cond
			((or (not (pair? t)) (< room 40) (flat-len t (- room close))) (list (string-append (tabs d) (flat t) (parens close))))
			((and (chain? t) (all (λ (x) (flat-len x (- room 4 (string-length (str (car t)))))) (chain-items t)))
				(lets ((items (chain-items t))
						(tokens (append (map (λ (x) (string-append "(" (str (car t)) " " (flat x))) items)
							(list (string-append (flat (chain-end t)) (parens (+ (length items) close)))))))
					(let fill ((ts (cdr tokens)) (line (string-append (tabs d) (car tokens))) (lines '()))
						(cond
							((null? ts) (reverse (cons line lines)))
							((<= (+ (cols line) 1 (string-length (car ts))) width)
								(fill (cdr ts) (string-append line " " (car ts)) lines))
							(else (fill (cdr ts) (string-append (tabs (+ d 1)) (car ts)) (cons line lines)))))))
			# a chain of which an element does not fit: the element 1 tab deeper, the rest of the chain at this depth
			((chain? t)
				(cons (string-append (tabs d) "(" (str (car t)))
					(append (layout (cadr t) (+ d 1) 0)
						(layout (caddr t) (if (chain? (caddr t)) d (+ d 1)) (+ close 1)))))
			(else
				(let lead ((args (cdr t)) (head (string-append "(" (str (car t)))))
					(lets ((l (and (pair? args) (pair? (cdr args)) (flat-len (car args) (- room (string-length head) 1)))))
						(if l
							(lead (cdr args) (string-append head " " (flat (car args))))
							(cons (string-append (tabs d) head)
								(let rest ((args args))
									(if (null? (cdr args))
										(layout (car args) (+ d 1) (+ close 1))
										(append (layout (car args) (+ d 1) 0) (rest (cdr args)))))))))))))

# decimal digits only, at most 20 (B below 2^64 has 20)
(define (natural s)
	(let ((cs (string->list s)))
		(and (pair? cs) (<= (length cs) 20) (all (λ (c) (and (char<=? #\0 c) (char<=? c #\9))) cs) (string->number s 10))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (nums (and (>= (length args) 4) (map natural (cddr args)))))
		(call/cc
			(λ (ret)
				(define (fail . parts) (write-stderr sys (string-append "wasm: " (str* parts) "\n")) (ret 1))
				(cond
					((not (and nums (all (λ (x) x) nums)))
						(write-stderr sys "usage: ya-lisp work/SX/cmd/wasm.scm IN.wasm OUT.in B K [ARG ...], B K ARG naturals\n")
						(ret 2))
					((>= (car nums) two64) (fail "B must be below 2^64"))
					((>= (cadr nums) 20) (fail "K must be below 20")))
				(lets ((bv (read-file fs (car args))))
					(if (not bv) (fail "cannot read " (car args)))
					(lets ((funcs pages data (decode bv fail))
							(ps (car (car funcs)))
							(vals (cddr nums))
							(fv (list->vector funcs))
							(peaks (map (λ (i) (peak fv i (> pages 0) fail)) (iota 0 1 (length funcs))))
							(m (list 'Module
								(seq (zip (λ (f k) (list 'Func (seq (car f)) (seq (cadr f)) (seq (caddr f)) (code-term (cadddr f)) k)) funcs peaks))
								pages (seq data))))
						(cond
							((not (= (length ps) (length vals)))
								(fail "function 0 has " (length ps) " parameters, given " (length vals) " arguments"))
							((not (all (λ (x) x) (zip (λ (p a) (< a (if (eq? p 'I32) two32 two64))) ps vals)))
								(fail "an argument past the width of its parameter " (map (λ (p) (if (eq? p 'I32) "i32" "i64")) ps))))
						(if (> (depth m) 12000)
							(write-stderr sys (str* (list "wasm: warning: the module term is " (depth m)
								" deep; mm0-c's stack holds inputs of about 12000\n"))))
						(lets ((text (str* (append (map (λ (l) (string-append l "\n")) (layout m 0 0))
										(list (flat (seq vals)) " " (car nums) " " (cadr nums) "\n")))))
							(if (write-file fs (cadr args) (list->bytevector (map char->integer (string->list text))))
								0
								(fail "cannot write " (cadr args))))))))))
