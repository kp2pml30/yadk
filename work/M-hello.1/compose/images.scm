# The hello compiler's theorems on the two quotes (ELABORATOR.md E8.7): the ELF defs and theorems of
# images.mm0, values of the generator (M-hello.1 gen) made from the environment; this is the source.
# A run with --param octet|table|swap mutates the generator (the hello gate's negative controls)
(define-library (M-hello.1 compose images)
	(import (owl toplevel)
		(core file)
		(only (M-hello.1 gen) images)
		(prefix (only (M-hello.1 compose helloVals) F) M-hello.1/compose/helloVals:)
		(prefix (only (M-hello.1 compose twoVals) F) M-hello.1/compose/twoVals:))
	(export F)
	(begin
		(define F (unit "M-hello.1/compose/images"))
		(import-unit F M-hello.1/compose/helloVals:F)
		(import-unit F M-hello.1/compose/twoVals:F)
		# per quote: its name, the prefix of its AST defs, its data def and that def's length lemma, the
		# prefix of its lowered-table lemmas, the ELF def to make and the lemma that the quote is accepted
		(define quotes
			'((hello "quote_hello" lit_data lit_data_seq "cpH" cp_helloElf lw_helloOk)
				(two "quote_swap" quote_swapData quote_swapSeq "cpS" cp_twoElf lw_swapOk)))
		(generate F (λ (env mutation) (images env quotes mutation)))))
