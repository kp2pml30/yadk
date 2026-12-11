# Transpiled once from R2.5.1/quote/fixtures.mm1 at 484fc8db0e75; this is the source
(define-library (R2.5.1 quote fixtures)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.5.1 quote env) F) R2.5.1/quote/env:)
		(prefix (only (R1.2.1 length length) F) R1.2.1/length/length:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/fixtures"))
		(import-unit F R2.5.1/quote/env:F)
		(import-unit F R1.2.1/length/length:F)
		(theorem F quote_wordSet () #"quote_isSet quote_tyWord"
			'(quote_natIsSet quote_nat64))
		(theorem F quote_twoSet () #"quote_isSet (Tb0 (Tb1 mz))"
			'(quote_natIsSet quote_nat2))
		(theorem F quote_fiveSet () #"quote_isSet (Tb1 (Tb0 (Tb1 mz)))"
			'(quote_natIsSet quote_nat5))
		(theorem F quote_twelveSet () #"quote_isSet (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(quote_natIsSet quote_nat12))
		(theorem F quote_tyW0 () #"quote_typed quote_tyWord mz"
			'(iani pZeroNat @ orr @ iani mEqId sys_zeroWord))
		(theorem F quote_tyW5 () #"quote_typed quote_tyWord (Tb1 (Tb0 (Tb1 mz)))"
			'(iani quote_nat5 @ orr @ iani mEqId quote_word5))
		(theorem F quote_tyW12 () #"quote_typed quote_tyWord (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(iani quote_nat12 @ orr @ iani mEqId quote_word12))
		(theorem F quote_tyB0 () #"quote_typed quote_tyBit mz"
			'(iani pZeroNat @ orl @ iani mEqId @ orl mEqId))
		(theorem F quote_tyB1 () #"quote_typed quote_tyBit (Tb1 mz)"
			'(iani (gd1 pZeroNat) @ orl @ iani mEqId @ orr mEqId))
		(theorem F quote_fitsCong ((A B class)) #"A = B -> (sys_fits A <-> sys_fits B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F quote_seqLen ((S A B class)) #"A = B -> (bytes_seq S A <-> bytes_seq S B)"
			(fresh
				'(aneq1d @ aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d lit_belowLen))
					(!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d lit_belowLen))))
		(theorem F quote_ref0Set () #"quote_isSet (quote_ref mz)"
			'(quote_pairIsSet quote_oneIsSet quote_zeroIsSet))
		(theorem F quote_ref1Set () #"quote_isSet (quote_ref (Tb1 mz))"
			'(quote_pairIsSet quote_oneIsSet quote_oneIsSet))
		(theorem F quote_ref2Set () #"quote_isSet (quote_ref (Tb0 (Tb1 mz)))"
			'(quote_pairIsSet quote_oneIsSet quote_twoSet))
		(theorem F quote_lit0Set () #"quote_isSet (quote_lit mz)"
			'(quote_pairIsSet quote_zeroIsSet quote_zeroIsSet))
		(theorem F quote_lit5Set () #"quote_isSet (quote_lit (Tb1 (Tb0 (Tb1 mz))))"
			'(quote_pairIsSet quote_zeroIsSet quote_fiveSet))
		(theorem F quote_writeSet ((H A N class))
			#"quote_isSet H -> quote_isSet A -> quote_isSet N -> quote_isSet (quote_write1 H A N)"
			'(exp @ exp @ sylc quote_pairIsSet (La1i quote_zeroIsSet) @ sylc quote_pairIsSet anll @ sylc
				quote_pairIsSet anlr anr))
		(theorem F quote_bindSet ((I T V class))
			#"quote_isSet I -> quote_isSet T -> quote_isSet V -> quote_isSet (quote_bind I T V)"
			'(exp @ exp @ sylc quote_pairIsSet anll @ sylc quote_pairIsSet anlr anr))
		# `hello.yair` (work/M-hello.0/fixtures/, whose emit.py makes the reference ELF):
		# memory `heap` (name 0) holds `hello world\n`; `let off: word = 0`, `let len: word = 12`,
		# `let ok: bit = 0`, `sys_write1(heap, off, len)`, `exit ok`
		(def F quote_helloG1 () class #"quote_let quote_noLets (quote_bind mz quote_tyWord mz)")
		(def F quote_helloG2 () class
			#"quote_let quote_helloG1 (quote_bind (Tb1 mz) quote_tyWord (Tb0 (Tb0 (Tb1 (Tb1 mz)))))")
		(def F quote_helloLets () class #"quote_let quote_helloG2 (quote_bind (Tb0 (Tb1 mz)) quote_tyBit mz)")
		(def F quote_helloWrite () class #"quote_write1 mz (quote_ref mz) (quote_ref (Tb1 mz))")
		(def F quote_helloBody () class #"quote_cons quote_helloWrite quote_nil")
		(def F quote_helloExit () class #"quote_ref (Tb0 (Tb1 mz))")
		(theorem F quote_helloLetsOk () #"quote_letsOk quote_helloLets"
			'(quote_letsAdd
				(quote_letsAdd
					(quote_letsAdd quote_letsNone quote_freshNone quote_zeroIsSet quote_wordSet
						quote_zeroIsSet quote_tyW0)
					(quote_freshAdd quote_freshNone quote_oneIsSet quote_zeroIsSet
						(quote_pairIsSet quote_wordSet quote_zeroIsSet) quote_zeroNeOne) quote_oneIsSet
					quote_wordSet quote_twelveSet quote_tyW12)
				(quote_freshAdd
					(quote_freshAdd quote_freshNone quote_twoSet quote_zeroIsSet
						(quote_pairIsSet quote_wordSet quote_zeroIsSet) (lit_lessNe pZeroNat quote_lt0w2))
					quote_twoSet quote_oneIsSet (quote_pairIsSet quote_wordSet quote_twelveSet)
					(lit_lessNe (gd1 pZeroNat) quote_lt1w2)) quote_twoSet (quote_natIsSet (gd1 pZeroNat))
				quote_zeroIsSet quote_tyB0))
		(theorem F quote_helloOff ((bound a set))
			#"quote_val quote_helloLets (quote_ref mz) quote_tyWord a <-> a = mz"
			'(quote_valRef quote_helloLetsOk quote_zeroIsSet quote_wordSet quote_tyW0
				(quote_letUp @ quote_letUp @ quote_letIn @ quote_bindSet quote_zeroIsSet quote_wordSet
					quote_zeroIsSet)))
		(theorem F quote_helloLen ((bound n set))
			#"quote_val quote_helloLets (quote_ref (Tb1 mz)) quote_tyWord n <-> n = Tb0 (Tb0 (Tb1 (Tb1 mz)))"
			'(quote_valRef quote_helloLetsOk quote_oneIsSet quote_wordSet quote_tyW12
				(quote_letUp @ quote_letIn @ quote_bindSet quote_oneIsSet quote_wordSet quote_twelveSet)))
		(theorem F quote_helloOk ((bound b set))
			#"quote_val quote_helloLets quote_helloExit quote_tyBit b <-> b = mz"
			'(quote_valRef quote_helloLetsOk quote_twoSet quote_oneIsSet quote_tyB0
				(quote_letIn @ quote_bindSet quote_twoSet quote_oneIsSet quote_zeroIsSet)))
		(theorem F quote_helloWriteSet () #"quote_isSet quote_helloWrite"
			'(quote_writeSet quote_zeroIsSet quote_ref0Set quote_ref1Set))
		(theorem F quote_helloStmt ((w set))
			#"w = quote_helloWrite -> quote_stmtOk mz lit_data quote_helloLets w"
			(fresh
				'(!! opsUse hs (La1i quote_zeroIsSet) @ !! opsUse xs (La1i quote_ref0Set) @ !! opsUse ys
					(La1i quote_ref1Set) @ !! opsUse as (La1i quote_zeroIsSet) @ !! opsUse ns
					(La1i quote_twelveSet) @ !! opsUse ks (La1i quote_twelveSet) @ Lsyl (!! iex hs) @ Lsyl
					(!! iex xs) @ Lsyl (!! iex ys) @ Lsyl (!! iex as) @ Lsyl (!! iex ns) @ iand
					(iand
						(iand
							(iand
								(mEqTrd an6l @ sylc quote_pairEq (La1i mEqId) @ sylc quote_pairEq (Lsyl Teqcom an5lr) @ sylc quote_pairEq (Lsyl Teqcom an4lr) (Lsyl Teqcom an3lr))
								an5lr) (mpbird (Lsyl quote_valCong an4lr) (Lsyl (bi2i quote_helloOff) anllr)))
						(mpbird (Lsyl quote_valCong an3lr) (Lsyl (bi2i quote_helloLen) anlr)))
					(iand
						(Lsyl (!! iex ks) @ iand
							(iand (mpbird (Lsyl quote_seqLen anr) (La1i lit_data_seq))
								(mpbird (Lsyl word_ltCongL anr) (La1i quote_word12)))
							(Lsyl orl @ mEqTrd (Taddeqd anllr anlr) @ mEqTrd (La1i quote_add0w12)
								(Lsyl Teqcom anr))) (mpbird (Lsyl quote_fitsCong anlr) (La1i sys_fits12))))))
		(theorem F quote_helloList () #"quote_listAccepted mz lit_data quote_helloLets quote_helloBody"
			(fresh
				'(ax_mp tru @ !! opsUse w (La1i quote_helloWriteSet) @ !! opsUse v (La1i quote_zeroIsSet) @ !!
					opsUse l (La1i orderedPairExists) @ !! opsUse f (La1i quote_zeroIsSet) @ Lsyl (!! iex l) @
					Lsyl (!! iex f) @ iand
					(iand (mEqTrd (Lsyl (bi1i quote_pairOp) anlr) (sylc quote_pairEq an3lr anllr))
						(sylc quote_reachCons
							(Lsyl (bi2i quote_accAt) @ Lsyl (!! iex w) @ iand anlr @ Lsyl quote_helloStmt
								an3lr)
							(mpbird
								(Lsyl quote_reachEqR @ sylc zEmptyUnique (Lsyl quote_eqNil anr) (Lsyl quote_eqNil anllr))
								(La1i quote_reachRefl)))) (Lsyl quote_eqNil anr))))
		# Gate: the quote of `hello.yair` is accepted
		(theorem F pub quote_helloAccepted ()
			#"quote_accepted mz lit_data quote_helloLets quote_helloBody quote_helloExit"
			(fresh
				'(iani
					(iani
						(iani
							(iani quote_zeroIsSet
								(eximi (iand (mpbiri lit_data_seq quote_seqLen) (mpbiri quote_word12 word_ltCongL)) quote_twelveSet))
							quote_helloLetsOk) quote_helloList) (eximi (bi2i quote_helloOk) quote_zeroIsSet))))
		# Gate: the quoted hello block is one returning write of `lit_data[0, 12)` to fd 1, then `exit 0`
		(theorem F pub quote_helloRun ((s h set) (bound tr o d b a n r l x t set))
			#"quote_run quote_anyHost mz lit_data quote_helloLets quote_helloBody quote_helloExit s h tr o <-> E. d E. b (d = lit_data /\ sys_mem s h d /\ b = mz /\ E. a (a = mz /\ E. n (n = Tb0 (Tb0 (Tb1 (Tb1 mz))) /\ E. r E. l src_write s h a n tr (bytes_slice d a n) r l x t (src_exit o b t))))"
			(fresh
				'(exeqi @ exeqi @ bitr (exeqi anass) @ bitr word_exAn @ aneq (aneq2i quote_helloOk) @ bitr
					(ax_mp tru @ quote_listCons (La1i quote_helloWriteSet) (La1i quote_zeroIsSet)) @ bitr
					(exeqi @ aneq2i quote_listNil) @ ax_mp tru @ quote_onePtD
					(quote_writeStep anr (La1i quote_zeroIsSet) (La1i quote_ref0Set) (La1i quote_ref1Set)
						(La1i mEqId) (La1i quote_helloOff) (La1i quote_helloLen)) (La1i quote_helloWriteSet))))
		(theorem F quote_runListCongL ((Hc M G class) (s h d l l2 tr o b set))
			#"l =s l2 -> (quote_runList Hc M G s h d l tr o b <-> quote_runList Hc M G s h d l2 tr o b)"
			(fresh '(!! exeqd u @ !! exeqd v @ !! exeqd z @ aneq1d @ aneq1d @ aneq1d opCongA)))
		(theorem F quote_listAt
			((P wff) (Hc M G class) (s h d tr o b l2 set) (bound l set) (L class) (hl #"P -> l2 = L")
				(hs #"P -> quote_isSet L"))
			#"P -> (quote_runList Hc M G s h d l2 tr o b <-> E. l (l = L /\ quote_runList Hc M G s h d l tr o b))"
			'(bicomd @ quote_onePtD
				(Lsyl quote_runListCongL @ Lsyl (bi1i mSetEq) @ mEqTrd anr @ Lsyl Teqcom @ Lsyl hl anl) hs))
		(theorem F quote_fits5 () #"sys_fits (Tb1 (Tb0 (Tb1 mz)))"
			'(iani quote_nat5 @ ordTrans quote_nat5 quote_lt5w12 (anri sys_fits12)))
		(theorem F quote_tenSet () #"quote_isSet (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(quote_natIsSet quote_nat10))
		# `two-writes.yair` (work/M-hello.0/fixtures/): memory `buf` (name 0) holds `tail\nhead `; `let head: word = 5`,
		# `sys_write1(buf, head, 0x5)`, `sys_write1(buf, 0, 5)`, `exit 1`
		(def F quote_swapLets () class
			#"quote_let quote_noLets (quote_bind mz quote_tyWord (Tb1 (Tb0 (Tb1 mz))))")
		(def F quote_swapHead () class #"quote_write1 mz (quote_ref mz) (quote_lit (Tb1 (Tb0 (Tb1 mz))))")
		(def F quote_swapTail () class #"quote_write1 mz (quote_lit mz) (quote_lit (Tb1 (Tb0 (Tb1 mz))))")
		(def F quote_swapBody () class #"quote_cons quote_swapHead (quote_cons quote_swapTail quote_nil)")
		(def F quote_swapExit () class #"quote_lit (Tb1 mz)")
		(theorem F quote_swapLetsOk () #"quote_letsOk quote_swapLets"
			'(quote_letsAdd quote_letsNone quote_freshNone quote_zeroIsSet quote_wordSet quote_fiveSet
				quote_tyW5))
		(theorem F quote_swapOff ((bound a set))
			#"quote_val quote_swapLets (quote_ref mz) quote_tyWord a <-> a = Tb1 (Tb0 (Tb1 mz))"
			'(quote_valRef quote_swapLetsOk quote_zeroIsSet quote_wordSet quote_tyW5
				(quote_letIn @ quote_bindSet quote_zeroIsSet quote_wordSet quote_fiveSet)))
		(theorem F quote_swapFive ((bound n set))
			#"quote_val quote_swapLets (quote_lit (Tb1 (Tb0 (Tb1 mz)))) quote_tyWord n <-> n = Tb1 (Tb0 (Tb1 mz))"
			'(quote_valLit quote_tyW5))
		(theorem F quote_swapZero ((bound a set))
			#"quote_val quote_swapLets (quote_lit mz) quote_tyWord a <-> a = mz"
			'(quote_valLit quote_tyW0))
		(theorem F quote_swapBit ((bound b set))
			#"quote_val quote_swapLets quote_swapExit quote_tyBit b <-> b = Tb1 mz"
			'(quote_valLit quote_tyB1))
		(theorem F quote_swapHeadSet () #"quote_isSet quote_swapHead"
			'(quote_writeSet quote_zeroIsSet quote_ref0Set quote_lit5Set))
		(theorem F quote_swapTailSet () #"quote_isSet quote_swapTail"
			'(quote_writeSet quote_zeroIsSet quote_lit0Set quote_lit5Set))
		(theorem F quote_swapRestSet () #"quote_isSet (quote_cons quote_swapTail quote_nil)"
			'(quote_pairIsSet quote_swapTailSet quote_zeroIsSet))
		(theorem F quote_swapHeadOk ((w set))
			#"w = quote_swapHead -> quote_stmtOk mz quote_swapData quote_swapLets w"
			(fresh
				'(!! opsUse hs (La1i quote_zeroIsSet) @ !! opsUse xs (La1i quote_ref0Set) @ !! opsUse ys
					(La1i quote_lit5Set) @ !! opsUse as (La1i quote_fiveSet) @ !! opsUse ns
					(La1i quote_fiveSet) @ !! opsUse ks (La1i quote_tenSet) @ Lsyl (!! iex hs) @ Lsyl
					(!! iex xs) @ Lsyl (!! iex ys) @ Lsyl (!! iex as) @ Lsyl (!! iex ns) @ iand
					(iand
						(iand
							(iand
								(mEqTrd an6l @ sylc quote_pairEq (La1i mEqId) @ sylc quote_pairEq (Lsyl Teqcom an5lr) @ sylc quote_pairEq (Lsyl Teqcom an4lr) (Lsyl Teqcom an3lr))
								an5lr) (mpbird (Lsyl quote_valCong an4lr) (Lsyl (bi2i quote_swapOff) anllr)))
						(mpbird (Lsyl quote_valCong an3lr) (Lsyl (bi2i quote_swapFive) anlr)))
					(iand
						(Lsyl (!! iex ks) @ iand
							(iand (mpbird (Lsyl quote_seqLen anr) (La1i quote_swapSeq))
								(mpbird (Lsyl word_ltCongL anr) (La1i quote_word10)))
							(Lsyl orl @ mEqTrd (Taddeqd anllr anlr) @ mEqTrd (La1i quote_add5w5)
								(Lsyl Teqcom anr))) (mpbird (Lsyl quote_fitsCong anlr) (La1i quote_fits5))))))
		(theorem F quote_swapTailOk ((w set))
			#"w = quote_swapTail -> quote_stmtOk mz quote_swapData quote_swapLets w"
			(fresh
				'(!! opsUse hs (La1i quote_zeroIsSet) @ !! opsUse xs (La1i quote_lit0Set) @ !! opsUse ys
					(La1i quote_lit5Set) @ !! opsUse as (La1i quote_zeroIsSet) @ !! opsUse ns
					(La1i quote_fiveSet) @ !! opsUse ks (La1i quote_tenSet) @ Lsyl (!! iex hs) @ Lsyl
					(!! iex xs) @ Lsyl (!! iex ys) @ Lsyl (!! iex as) @ Lsyl (!! iex ns) @ iand
					(iand
						(iand
							(iand
								(mEqTrd an6l @ sylc quote_pairEq (La1i mEqId) @ sylc quote_pairEq (Lsyl Teqcom an5lr) @ sylc quote_pairEq (Lsyl Teqcom an4lr) (Lsyl Teqcom an3lr))
								an5lr) (mpbird (Lsyl quote_valCong an4lr) (Lsyl (bi2i quote_swapZero) anllr)))
						(mpbird (Lsyl quote_valCong an3lr) (Lsyl (bi2i quote_swapFive) anlr)))
					(iand
						(Lsyl (!! iex ks) @ iand
							(iand (mpbird (Lsyl quote_seqLen anr) (La1i quote_swapSeq))
								(mpbird (Lsyl word_ltCongL anr) (La1i quote_word10)))
							(Lsyl orr @ mpbird
								(Lsyl word_ltCongL @ mEqTrd (Taddeqd anllr anlr) (La1i quote_add0w5)) @ mpbird
								(Lsyl ordLtCongR anr) (La1i quote_lt5w10)))
						(mpbird (Lsyl quote_fitsCong anlr) (La1i quote_fits5))))))
		(theorem F quote_swapList () #"quote_listAccepted mz quote_swapData quote_swapLets quote_swapBody"
			(fresh
				'(ax_mp tru @ !! opsUse w1 (La1i quote_swapHeadSet) @ !! opsUse w2 (La1i quote_swapTailSet) @
					!! opsUse v (La1i quote_zeroIsSet) @ !! opsUse l2 (La1i orderedPairExists) @ !! opsUse l1
					(La1i orderedPairExists) @ !! opsUse f (La1i quote_zeroIsSet) @ Lsyl (!! iex l1) @ Lsyl
					(!! iex f) @ iand
					(iand
						(mEqTrd (Lsyl (bi1i quote_pairOp) anlr) @ sylc quote_pairEq an5lr @ mEqTrd
							(Lsyl (bi1i quote_pairOp) anllr) (sylc quote_pairEq an4lr an3lr))
						(sylc quote_reachCons
							(Lsyl (bi2i quote_accAt) @ Lsyl (!! iex w1) @ iand anlr @ Lsyl quote_swapHeadOk
								an5lr) @ sylc quote_reachCons
							(Lsyl (bi2i quote_accAt) @ Lsyl (!! iex w2) @ iand anllr @ Lsyl quote_swapTailOk
								an4lr)
							(mpbird
								(Lsyl quote_reachEqR @ sylc zEmptyUnique (Lsyl quote_eqNil anr) (Lsyl quote_eqNil an3lr))
								(La1i quote_reachRefl)))) (Lsyl quote_eqNil anr))))
		# Gate: the quote of `two-writes.yair` is accepted
		(theorem F pub quote_swapAccepted ()
			#"quote_accepted mz quote_swapData quote_swapLets quote_swapBody quote_swapExit"
			(fresh
				'(iani
					(iani
						(iani
							(iani quote_zeroIsSet
								(eximi (iand (mpbiri quote_swapSeq quote_seqLen) (mpbiri quote_word10 word_ltCongL)) quote_tenSet))
							quote_swapLetsOk) quote_swapList) (eximi (bi2i quote_swapBit) quote_oneIsSet))))
		# Gate: the quoted two-writes block writes `[5, 10)` then `[0, 5)` of its memory, in that order, then `exit 1`
		(theorem F pub quote_swapRun ((s h set) (bound tr o d b a n r l x t a2 n2 r2 l2 y q set))
			#"quote_run quote_anyHost mz quote_swapData quote_swapLets quote_swapBody quote_swapExit s h tr o <-> E. d E. b (d = quote_swapData /\ sys_mem s h d /\ b = Tb1 mz /\ E. a (a = Tb1 (Tb0 (Tb1 mz)) /\ E. n (n = Tb1 (Tb0 (Tb1 mz)) /\ E. r E. l src_write s h a n tr (bytes_slice d a n) r l x t (E. a2 (a2 = mz /\ E. n2 (n2 = Tb1 (Tb0 (Tb1 mz)) /\ E. r2 E. l2 src_write s h a2 n2 t (bytes_slice d a2 n2) r2 l2 y q (src_exit o b q)))))))"
			(fresh
				'(exeqi @ exeqi @ bitr (exeqi anass) @ bitr word_exAn @ aneq (aneq2i quote_swapBit) @ bitr
					(ax_mp tru @ quote_listCons (La1i quote_swapHeadSet) (La1i quote_swapRestSet)) @ bitr
					(exeqi @ aneq2i @ ax_mp tru @ quote_onePtD
						(!! exeqd t @ aneq2d @ bitrd (quote_listAt anr (La1i quote_swapRestSet)) @ La1i @ bitr
							(ax_mp tru @ quote_listCons (La1i quote_swapTailSet) (La1i quote_zeroIsSet)) @
							bitr (exeqi @ aneq2i quote_listNil) @ ax_mp tru @ quote_onePtD
							(quote_writeStep anr (La1i quote_zeroIsSet) (La1i quote_lit0Set)
								(La1i quote_lit5Set) (La1i mEqId) (La1i quote_swapZero) (La1i quote_swapFive))
							(La1i quote_swapTailSet)) (La1i quote_swapRestSet)) @ ax_mp tru @ quote_onePtD
					(quote_writeStep anr (La1i quote_zeroIsSet) (La1i quote_ref0Set) (La1i quote_lit5Set)
						(La1i mEqId) (La1i quote_swapOff) (La1i quote_swapFive)) (La1i quote_swapHeadSet))))
		(theorem F quote_consNonEmpty ((W L class) (l set))
			#"quote_isSet W -> quote_isSet L -> l = quote_cons W L -> ~ zEmpty l"
			(fresh
				'(exp @ exp @ !! opsUse a anll @ !! opsUse b (Lsyl anlr anl) @ Lsyl opNonEmpty @ Lsyl
					(bi2i quote_pairOp) @ mEqTrd (Lsyl anr @ Lsyl anl anl) @ sylc quote_pairEq
					(Lsyl Teqcom @ Lsyl anr anl) (Lsyl Teqcom anr))))
		# The first statement of an accepted list is accepted
		(theorem F quote_listHead ((M D G W L class) (bound w set))
			#"quote_isSet W -> quote_isSet L -> quote_listAccepted M D G (quote_cons W L) -> E. w (w = W /\ quote_stmtOk M D G w)"
			(fresh
				(let* ((c1 '(Lsyl anl anl)))
					`(exp
						(exp
							(!! quote_use2 l v anr
								(Lmpd (Lsyl quote_reachCases (Lsyl anlr anr)) (eord (exp (sylc absurd (Lmpd (Lsyl anll (Lsyl anr anl)) (Lmpd (Lsyl anlr (Lsyl anl anl)) (Lsyl quote_consNonEmpty (Lsyl anll (Lsyl anl anl))))) (mpbid (Lsyl emptyCong anr) (Lsyl anr (Lsyl anr anl))))) (Lcom12 (!! eex u (Lcom12 (exp (Lmpd (Lsyl (bi1i quote_accAt) anrl) (!! eximd w (exp (iand (Lsyl anl (Lmpd (mEqTrd (Lsyl Teqcom (Lsyl (bi1i quote_pairOp) anrl)) (Lsyl anll (Lsyl anr ,c1))) (Lmpd (Lsyl anlr (Lsyl anl ,c1)) (Lsyl quote_pairInjR (Lsyl anll (Lsyl anl ,c1)))))) anrr))))))))))))))))
		(theorem F quote_range12 ((A K class))
			#"A = Tb1 (Tb0 (Tb1 (Tb1 mz))) -> K = Tb0 (Tb0 (Tb1 (Tb1 mz))) -> (A = K \/ paLT A K) -> paLT (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(exp @ eord
				(exp @ mpbid
					(Lsyl ordLtCongR @ mEqTrd (Lsyl Teqcom @ Lsyl anl anl) (mEqTrd anr (Lsyl anr anl)))
					(La1i quote_lt12w13))
				(exp @ Lmpd
					(mpbid (bitrd (Lsyl word_ltCongL @ Lsyl anl anl) (Lsyl ordLtCongR @ Lsyl anr anl)) anr) @
					sylc ordTrans (La1i quote_nat12) (La1i quote_lt12w13))))
		(theorem F quote_tyW13 () #"quote_typed quote_tyWord (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(iani quote_nat13 @ orr @ iani mEqId quote_word13))
		(theorem F quote_lit13Set () #"quote_isSet (quote_lit (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(quote_pairIsSet quote_zeroIsSet (quote_natIsSet quote_nat13)))
		(theorem F quote_spanBad ((a n set))
			#"a = mz -> n = Tb1 (Tb0 (Tb1 (Tb1 mz))) -> quote_span lit_data a n -> paLT (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(fresh
				'(exp @ exp @ !! opsUse k (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ sylc quote_range12
					(mEqTrd (Taddeqd (Lsyl anll anl) (Lsyl anlr anl)) (La1i quote_add0w13))
					(Lsyl Teqcom @ sylc bytes_lengthUnique (La1i lit_data_seq) (Lsyl anll anr)))))
		# Rejected: `sys_write1(heap, 0, 13)` reads past the 12-octet `heap`
		(def F quote_badRangeWrite () class
			#"quote_write1 mz (quote_lit mz) (quote_lit (Tb1 (Tb0 (Tb1 (Tb1 mz)))))")
		(def F quote_badRangeBody () class #"quote_cons quote_badRangeWrite quote_nil")
		(theorem F quote_badRangeStmt ((w set))
			#"w = quote_badRangeWrite -> quote_stmtOk mz lit_data quote_noLets w -> paLT (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(fresh
				(let*
					((eqs
							'(Lsyl (bi1i (quote_writeEq quote_zeroIsSet quote_lit0Set quote_lit13Set))
								(mEqTrd (Lsyl Teqcom (Lsyl an4l anr)) anll)))
						(va
							`(Lsyl (bi1i (quote_valLit quote_tyW0))
								(mpbid (Lsyl quote_valCong (Lsyl anlr ,eqs)) (Lsyl anllr anr))))
						(vn
							`(Lsyl (bi1i (quote_valLit quote_tyW13))
								(mpbid (Lsyl quote_valCong (Lsyl anr ,eqs)) (Lsyl anlr anr)))))
					`(exp (!! quote_use5 hh x y a n anr (Lmpd (Lsyl anr anr) (sylc quote_spanBad ,va ,vn)))))))
		(theorem F pub quote_badRangeRejected ()
			#"~ quote_accepted mz lit_data quote_noLets quote_badRangeBody (quote_lit mz)"
			(fresh
				'(mt
					(Lsyl (!! eex w @ imp quote_badRangeStmt)
						(Lsyl
							(quote_listHead (quote_writeSet quote_zeroIsSet quote_lit0Set quote_lit13Set)
								quote_zeroIsSet) anlr)) (ordIrrefl quote_nat12))))
		# Rejected: op tag 1 (any op but `sys_write1`) is unsupported
		(def F quote_badOpWrite () class
			#"quote_stmt (Tb1 mz) mz (quote_lit mz) (quote_lit (Tb0 (Tb0 (Tb1 (Tb1 mz)))))")
		(def F quote_badOpBody () class #"quote_cons quote_badOpWrite quote_nil")
		(theorem F quote_lit12Set () #"quote_isSet (quote_lit (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(quote_pairIsSet quote_zeroIsSet quote_twelveSet))
		(theorem F quote_badOpStmt ((w set))
			#"w = quote_badOpWrite -> quote_stmtOk mz lit_data quote_noLets w -> mz = Tb1 mz"
			(fresh
				'(exp @ !! quote_use5 hh x y a n anr @ Lsyl anl @ Lmpd
					(mEqTrd (Lsyl Teqcom @ Lsyl an4l anr) anll) @ Lmpd
					(La1i @ quote_pairIsSet quote_zeroIsSet @ quote_pairIsSet quote_lit0Set quote_lit12Set) @
					Lmpd (La1i quote_oneIsSet) @ Lmpd
					(La1i @ quote_pairIsSet (! quote_setIsSet hh) @ quote_pairIsSet (! quote_setIsSet x)
						(! quote_setIsSet y)) @ La1i @ quote_pairInjC quote_zeroIsSet)))
		(theorem F pub quote_badOpRejected ()
			#"~ quote_accepted mz lit_data quote_noLets quote_badOpBody (quote_lit mz)"
			(fresh
				'(mt
					(Lsyl (!! eex w @ imp quote_badOpStmt)
						(Lsyl
							(quote_listHead
								(quote_pairIsSet quote_oneIsSet @ quote_pairIsSet quote_zeroIsSet @ quote_pairIsSet quote_lit0Set quote_lit12Set)
								quote_zeroIsSet) anlr)) quote_zeroNeOne)))
		# Rejected: `let ok: bit = 2` in `hello.yair` is not a `(bv 1)` literal
		(def F quote_badWidthLets () class
			#"quote_let quote_helloG2 (quote_bind (Tb0 (Tb1 mz)) quote_tyBit (Tb0 (Tb1 mz)))")
		(theorem F quote_badBit () #"~ quote_typed quote_tyBit (Tb0 (Tb1 mz))"
			'(mt (Lsyl (eor anr (Lsyl (absurd quote_bitNe) anl)) anr)
				(bi2i notor @ iani (mt Teqcom @ lit_lessNe pZeroNat quote_lt0w2)
					(mt Teqcom @ lit_lessNe (gd1 pZeroNat) quote_lt1w2))))
		(theorem F quote_badLets ()
			#"quote_letsOk quote_badWidthLets -> quote_typed quote_tyBit (Tb0 (Tb1 mz))"
			(fresh
				(let*
					((pi1
							'(Lmpd (mEqTrd (Lsyl Teqcom anrl) (Lsyl anr anl))
								(Lmpd (La1i (quote_pairIsSet quote_oneIsSet quote_twoSet)) (Lmpd (La1i quote_twoSet) (Lmpd (La1i (quote_pairIsSet (! quote_setIsSet t) (! quote_setIsSet v))) (La1i (quote_pairInjC (! quote_setIsSet i))))))))
						(pi2
							`(Lmpd (Lsyl anr ,pi1)
								(Lmpd (La1i quote_twoSet) (Lmpd (La1i quote_oneIsSet) (Lmpd (La1i (! quote_setIsSet v)) (La1i (quote_pairInjC (! quote_setIsSet t)))))))))
					`(!! opsUse b (La1i (quote_bindSet quote_twoSet quote_oneIsSet quote_twoSet))
						(!! quote_use3 i t v
							(Lmpd (Lsyl (bi2i quote_letAt) (Lsyl orr anr)) (Lsyl (!! eal b) (Lsyl anl anl)))
							(mpbid (sylc quote_typedCong (Lsyl anl ,pi2) (Lsyl anr ,pi2)) anrr))))))
		(theorem F pub quote_badWidthRejected ()
			#"~ quote_accepted mz lit_data quote_badWidthLets quote_helloBody quote_helloExit"
			(fresh '(mt (Lsyl quote_badLets anllr) quote_badBit)))))
