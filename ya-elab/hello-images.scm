# M-hello.1's images, the hello compiler's theorems (ELABORATOR.md E8.7), on M-hello.1's library
# transpiled from its staged tree (hello/stage.sh) into hello/, on work/'s committed R0.2b and R0.2c
# libraries (ELABORATOR.md E8.9). The ELF defs and the theorems are the generator's values (hello
# gen); their statements must be those of compose/images.mm0. The gate runs it next to the staged
# tree, as stage/
#   ya-lisp hello-images.scm check --out FILE.mmu [--param octet|table|swap]

(import (core file) (hello gen) (prefix (only (hello M-hello.1 compose twoVals) F) twoVals:))

(define P (proof-file "stage/M-hello.1/compose/images.mm0"))

(import-unit P twoVals:F)

# per quote: its name, the prefix of its AST defs, its data def and that def's length lemma, the
# prefix of its lowered-table lemmas, the ELF def to make and the lemma that the quote is accepted
(define quotes
	'((hello "quote_hello" lit_data lit_data_seq "cpH" cp_helloElf lw_helloOk)
		(two "quote_swap" quote_swapData quote_swapSeq "cpS" cp_twoElf lw_swapOk)))

(generate P (λ (env mutation) (images env quotes mutation)))

(define main (proof-main P))
