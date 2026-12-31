# What the rows of rank 0 for memory, Linux, branches, jumps and blocks do, and the end of the output
(define-library (backend baseline proof walk-control)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walk-specs walk-theorems walks-text)
		(only (backend baseline proof rank-0) rank-0 rank-0-blocks)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-control"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/code:F)
		(define groups
			'(("Written by `../tests/walks.sh` from walk-control.scm\n--| Loads and stores"
					"sink-load" "sink-load+190" "sink-load+182" "sink-load+170" "sink-load+165" "sink-load+156" "sink-load+65" "sink-load+60" "sink-store" "sink-store+191" "sink-store+183"
					"sink-store+171" "sink-store+166" "sink-store+157" "sink-store+146" "sink-store+54")
				("Atomic ops and fences"
					"sink-cas" "sink-cas+271" "sink-cas+263" "sink-cas+253" "sink-cas+246" "sink-cas+234" "sink-cas+222" "sink-cas+217" "sink-cas+208" "sink-cas+195" "sink-cas+178"
					"sink-cas+169" "sink-cas+164" "sink-update" "sink-update+281" "sink-update+273" "sink-update+263" "sink-update+251" "sink-update+246" "sink-update+237"
					"sink-update+224" "sink-update+207" "sink-update+219" "sink-update+117" "sink-update+112" "update-loop" "update-loop+146" "update-loop+129" "update-loop+126"
					"update-loop+113" "update-loop+108" "sink-fence" "sink-fence+26" "sink-fence+13")
				("Calls of Linux"
					"sink-ask" "sink-write" "transfer" "transfer+232" "transfer+219" "transfer+210" "transfer+201" "transfer+175" "transfer+162" "transfer+152" "transfer+139"
					"transfer+126" "transfer+113" "transfer+108" "sink-mmap" "sink-mmap+140" "sink-mmap+135" "sink-mmap+126" "sink-mmap+117" "sink-mmap+108" "sink-mmap+99"
					"sink-mmap+90" "sink-mmap+81" "sink-mmap+76")
				("Branches, and their arms"
					"sink-branch" "sink-branch+49" "sink-branch+73" "sink-branch+70" "first-arm" "save" "first-arm+82" "first-arm+113" "first-arm+100" "sink-arm" "restore" "sink-arm+48"
					"sink-arm+34")
				("The arguments of a jump, as if all at once"
					"arguments" "out" "arguments+125" "arguments+117" "arguments+96" "arguments+88" "arguments+73" "arguments+64" "arguments+26" "clear-reads" "arguments+792" "gather"
					"arguments+233" "arguments+226" "arguments+195" "sort" "sort-late" "keep" "arguments+352" "arguments+695" "unkeep" "loads" "arguments+470" "arguments+463"
					"arguments+450" "arguments+444" "bring" "arguments+591" "arguments+583" "arguments+568" "arguments+514" "arguments+634")
				("Jumps and the exit"
					"sink-jump" "sink-jump+40" "sink-jump+35" "sink-jump-indirect" "sink-jump-indirect+38" "sink-jump-indirect+33" "sink-exit" "sink-exit+26")
				("The start of a block"
					"sink-block" "sink-block+246" "sink-block+225" "resolve" "sink-block+200" "queue" "sink-block+82" "parameters" "sink-block+173" "sink-block+171" "sink-block+167"
					"sink-block+139" "sink-block+158" "sink-block+122" "sink-block+107" "sink-block+216")
				("The end of the output"
					"sink-finish" "to-a-page" "sink-finish-entries+47" "sink-finish+94" "sink-finish+89" "sink-finish+84" "sink-finish+80")))
		(define F (walks F "ywc" (walk-specs "yw" rank-0 rank-0-blocks groups)))
		(define mm0 (walks-text F '("calls.mm0" "octets.mm0" "code.mm0") (walk-theorems "yw" groups)))))
