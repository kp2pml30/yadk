# M-hello.1's images, the hello compiler's theorems (ELABORATOR.md E8.7), on its frozen library
# (out/freeze.sh: compose/twoVals.mm1 and its closure, staged by hello/stage.sh). The ELF defs and the
# theorems are the generator's values (hello gen); their statements must be those of compose/images.mm0
#   ya-lisp ya-elab/hello-images.scm check --out FILE.mmu [--param octet|table|swap]

(import (core file) (hello gen))

(define stage "out/frozen/stage/M-hello.1/compose/")

(define P (proof-file (string-append stage "images.mm0")))

(frozen P "out/frozen/hello.mmu" (string-append stage "twoVals.mm0"))

# R0.2b's refine-extra-args (library/logic.mm1): arguments past the hypotheses are modus ponens steps
(set-option P extra-args (λ (e ps) (fold (λ (acc p) (list 'ax_mp p acc)) e ps)))

# per quote: its name, the prefix of its AST defs, its data def and that def's length lemma, the
# prefix of its lowered-table lemmas, the ELF def to make and the lemma that the quote is accepted
(define quotes
	'((hello "quote_hello" lit_data lit_data_seq "cpH" cp_helloElf lw_helloOk)
		(two "quote_swap" quote_swapData quote_swapSeq "cpS" cp_twoElf lw_swapOk)))

(generate P (λ (env mutation) (images env quotes mutation)))

(define main (proof-main P))
