# `head`, which writes the header of the ELF, and the return to `compile`, up to `enter`: for a header that isn't of rank 0, with the start of the program as the item at work
(define-library (backend baseline proof headway)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps)
		(prefix (only (backend baseline proof clearnames) F) backend/baseline/proof/clearnames:))
	(export F head-steps head-items head-size header-room header-words)
	(begin
		(define F (unit "backend/baseline/proof/headway"))
		(import-unit F backend/baseline/proof/clearnames:F)
		(define head-size (offset "blc_head-size"))
		# the last word is longer than what is left of the header
		(define header-room (offset "blc_size_elf"))
		(define cells (offset "blc_cells"))
		(define top (+ cells #x10000))
		(define (elf name) (field (string-append "elf_" name)))
		# the words of the header, each (OFFSET VALUE), all but the 2 lengths
		(define header-words
			(list
				(list (elf "magic") #x00010102464C457F) (list (elf "zero") 0) (list (elf "kind") #x00000001003E0002) (list (elf "entry") #x4000B0) (list (elf "segments") 64)
				(list (elf "sections") 0) (list (elf "flags") #x0038004000000000) (list (elf "counts") 2)
				(list (elf "cells-flags") #x0000000600000001) (list (elf "cells-from") 0) (list (elf "cells-at") cells) (list (elf "cells-at-too") cells) (list (elf "cells-size") 0)
				(list (elf "cells-size-too") #x10000) (list (elf "cells-align") 4096)
				(list (elf "code-flags") #x0000000500000001) (list (elf "code-from") 0) (list (elf "code-at") #x400000) (list (elf "code-at-too") #x400000)
				(list (elf "code-align") 4096)
				(list (elf "start") (+ #xBB (+ (* cells 256) (+ (* #xBC (expt 2 40)) (* (remainder top 65536) (expt 2 48)))))) (list (elf "start-too") (quotient top 65536))))
		(define item (field "item"))
		(define current (field "current"))
		(define arena (offset "blc_size_arena"))
		(define head-items
			(list (list 'base 'O header-room) '(load A "out" (at O 0)) (list 'apart 'A 0 arena 'O 0 header-room) '(load A "head-frame" (word "compile+921")) '(load A "shift" 1)))
		(define head-way
			(list "blr_headWay" "head" head-items '((at A 0)) '("compile+921" "compile+920")
				(list 'spans (list 'O 0 header-room) '(A "pos" "out-end") (list 'A item (+ current 24)))
				(append (map (λ (w) (list 'load 'O (car w) (cadr w))) header-words)
					(list (list 'load 'A "pos" (list 'at 'O head-size)) (list 'load 'A item (list 'at 'A current)) (list 'load 'A current (offset "blc_op-start")) (list 'load 'A (+ current 16) 0)))
				(ok-goal "enter" '("A"))))
		(define head-steps (apply way-steps head-way))
		(define F (apply way (cons F head-way)))
))
