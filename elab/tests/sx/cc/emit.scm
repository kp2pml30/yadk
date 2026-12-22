# SX cc bk emit: the constants, the slot emitters and the writer octets against the Python mirror
# (R3.1.3 `emit4.py`). ya-elab -I . THIS prints each failure and a summary

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src x86) (bootstrap sx-compiler src wr) (bootstrap sx-compiler src bk emit))

(define (from-list l) (if (eq? l 'Nil) '() (cons (cadr l) (from-list (caddr l)))))
(define (nums l) (map nat->number (from-list l)))
(define (num f . ns) (nat->number (apply f (map number->nat ns))))
(define (slot f . ns) (nums (apply f (map number->nat ns))))
(define (repeat n x) (if (= n 0) '() (cons x (repeat (- n 1) x))))

(define slots
	(list
		(list "eLd 0 0x401234" (slot c-bk-eLd 0 4198964) '(72 139 4 37 52 18 64 0 144 144))
		(list "eLd 1 0x7fffffff" (slot c-bk-eLd 1 2147483647) '(72 139 12 37 255 255 255 127 144 144))
		(list "eLd 7 0" (slot c-bk-eLd 7 0) '(72 139 60 37 0 0 0 0 144 144))
		(list "eSt 0 0x401234" (slot c-bk-eSt 0 4198964) '(72 137 4 37 52 18 64 0 144 144))
		(list "eSt 1 0x7fffffff" (slot c-bk-eSt 1 2147483647) '(72 137 12 37 255 255 255 127 144 144))
		(list "eSt 7 0" (slot c-bk-eSt 7 0) '(72 137 60 37 0 0 0 0 144 144))
		(list "eMovI 0 0" (slot c-bk-eMovI 0 0) '(72 184 0 0 0 0 0 0 0 0))
		(list "eMovI 1 0x400082" (slot c-bk-eMovI 1 4194434) '(72 185 130 0 64 0 0 0 0 0))
		(list "eMovI 0 2^64-1" (slot c-bk-eMovI 0 18446744073709551615) (cons 72 (cons 184 (repeat 8 255))))
		(list "eMovR 0 1" (slot c-bk-eMovR 0 1) '(72 137 193 144 144 144 144 144 144 144))
		(list "eMovR 1 2" (slot c-bk-eMovR 1 2) '(72 137 202 144 144 144 144 144 144 144))
		(list "eAdd 1 0" (slot c-bk-eAdd 1 0) '(72 1 200 144 144 144 144 144 144 144))
		(list "eSub 1 0" (slot c-bk-eSub 1 0) '(72 41 200 144 144 144 144 144 144 144))
		(list "eSub 0 1" (slot c-bk-eSub 0 1) '(72 41 193 144 144 144 144 144 144 144))
		(list "eJrcxz 28" (slot c-bk-eJrcxz 28) '(227 28 144 144 144 144 144 144 144 144))
		(list "eJmp" (slot c-bk-eJmp) '(255 225 144 144 144 144 144 144 144 144))
		(list "eSys" (slot c-bk-eSys) '(15 5 144 144 144 144 144 144 144 144))
		(list "eLdx" (slot c-bk-eLdx) '(72 139 4 202 144 144 144 144 144 144))
		(list "eStx" (slot c-bk-eStx) '(72 137 4 202 144 144 144 144 144 144))
		(list "eShr 63" (slot c-bk-eShr 63) '(72 193 233 63 144 144 144 144 144 144))
		(list "eShr 4" (slot c-bk-eShr 4) '(72 193 233 4 144 144 144 144 144 144))
		(list "eShr 32" (slot c-bk-eShr 32) '(72 193 233 32 144 144 144 144 144 144))
		(list "p4 eLoad8" (slot c-p4-eLoad8) '(15 182 4 10 144 144 144 144 144 144))
		(list "p4 eStore8" (slot c-p4-eStore8) '(136 4 10 144 144 144 144 144 144 144))
		(list "p4 eZx8" (slot c-p4-eZx8) '(15 182 192 144 144 144 144 144 144 144))
		(list "p4 eShl32" (slot c-p4-eShl32) '(72 193 225 32 144 144 144 144 144 144))
		(list "p4 eLoad64" (slot c-p4-eLoad64) '(72 139 4 10 144 144 144 144 144 144))
		(list "p4 eStore64" (slot c-p4-eStore64) '(72 137 4 10 144 144 144 144 144 144))))

(define tests
	(append
		(list
			(list "constants"
				(map nat->number (list (c-x-movRax) (c-x-syscall) (c-x-rexW) (c-x-escape) (c-x-lenMov) (c-x-rax) (c-x-rcx)
					(c-x-rdx) (c-x-rdi) (c-x-exitNr) (c-x-elfF) (c-x-elf78) (c-bk-fs) (c-bk-ltN) (c-bk-ten) (c-bk-nopB)
					(c-bk-oLd) (c-bk-oSt) (c-bk-sh63) (c-p4-b6) (c-p4-b88) (c-p4-bc0) (c-p4-bc1) (c-p4-be1)))
				'(184 5 72 15 10 0 1 2 7 60 15 120 64 14 10 144 139 137 63 182 136 192 193 225))
			(list "x_digit" (num c-x-digit 5 3) 773)
			(list "a64_rex" (num c-a64-rex 1 0) 76)
			(list "a64_modrm" (num c-a64-modrm 1 2) 202)
			(list "bk_hi bk_lo" (list (num c-bk-lo 9) (num c-bk-hi 9) (num c-bk-lo 7)) '(1 1 7))
			(list "wr_le64 0" (nums (c-wr-le64 (number->nat 0))) '(0 0 0 0 0 0 0 0))
			(list "wr_le64 0x0102030405060708" (nums (c-wr-le64 (number->nat 72623859790382856))) '(8 7 6 5 4 3 2 1))
			(list "wr_le64 2^64-1" (nums (c-wr-le64 (number->nat 18446744073709551615))) (repeat 8 255))
			(list "wr_ehdr"
				(nums (c-wr-ehdr))
				'(127 69 76 70 2 1 1 0 0 0 0 0 0 0 0 0 2 0 62 0 1 0 0 0 120 0 64 0 0 0 0 0 64 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 64 0 56 0 1 0 0 0 0 0 0 0 1 0 0 0 5 0 0 0 0 0 0 0 0 0 0 0 0 0 64 0 0 0 0 0 0 0 64 0 0 0 0 0))
			(list "wr_align" (nums (c-wr-align)) '(0 16 0 0 0 0 0 0))
			(list "slot lengths" (map (λ (s) (length (cadr s))) slots) (map (λ (s) 10) slots)))
		(map (λ (s) (list (string-append "emit " (car s)) (cadr s) (caddr s))) slots)))

(define (main sys)
	(let loop ((ts tests) (failed 0) (n 0))
		(if (null? ts)
			(begin
				(write-stdout sys (string-append "sx cc emit: " (number->string n 10) " tests, " (number->string failed 10) " failed\n"))
				(if (= failed 0) 0 1))
			(let* ((t (car ts)) (ok (equal? (cadr t) (caddr t))))
				(if (not ok)
					(write-stdout sys
						(string-append "FAIL " (car t) ": got " (list->string (render (cadr t) '()))
							", expected " (list->string (render (caddr t) '())) "\n")))
				(loop (cdr ts) (if ok failed (+ failed 1)) (+ n 1))))))
