# Written by backend/baseline/tests/blocks.scm: blocks of the compiler, its macros expanded, each (NAME NUMBER TYPES BODY)
(define-library (backend baseline proof code)
	(import (owl toplevel))
	(export baseline-code)
	(begin
		(define baseline-code '(
("next-record" 30 ((oBv 64)) (oLet 2 (oB (bConst 64 8)) (oLet 3 (oB (bAdd 64 1 2)) (oLet 4 (oB (bLoad 3 8)) (oLet 5 (oB (bConst 64 152))
  (oLet 6 (oB (bAdd 64 1 5)) (oLet 7 (oB (bAdd 64 1 5)) (oLet 8 (oB (bLoad 7 8)) (oLet 9 (oB (bConst 64 1)) (oLet 10 (oB (bAdd 64 8 9))
  (oDo (oB (bStore 6 8 10)) (oLet 11 (oB (bLoad 1 8)) (oLet 12 (oB (bSub 64 11 4)) (oLet 13 (oB (bConst 64 64)) (oLet 14 (oB (bLtu 12 13))
  (oBranch 14 (oJump 8 (1 9)) (oLet 15 (oB (bConst 64 16)) (oLet 16 (oB (bAdd 64 4 15)) (oLet 17 (oB (bLoad 16 8)) (oLet 18 (oB (bSub 64
  12 13)) (oLet 19 (oB (bLshr 3 18)) (oLet 20 (oB (bLtu 19 17)) (oBranch 20 (oJump 8 (1 9)) (oLet 21 (oB (bLoad 4 8)) (oLet 22 (oB (bConst
  64 160)) (oLet 23 (oB (bAdd 64 1 22)) (oLet 24 (oB (bLoad 23 8)) (oLet 25 (oB (bConst 64 2)) (oLet 26 (oB (bEq 24 25)) (oBranch 26 (oLet
  27 (oB (bConst 64 26)) (oLet 28 (oB (bEq 21 27)) (oBranch 28 (oLet 29 (oB (bConst 64 168)) (oLet 30 (oB (bAdd 64 1 29)) (oDo (oB (bStore
  30 8 27)) (oLet 31 (oB (bConst 64 176)) (oLet 32 (oB (bAdd 64 1 31)) (oLet 33 (oB (bConst 64 32)) (oDo (oB (bStore 32 8 33)) (oJump 31
  (1 4 17 21))))))))) (oLet 29 (oB (bConst 64 61)) (oLet 30 (oB (bSub 64 21 29)) (oLet 31 (oB (bLtu 25 30)) (oBranch 31 (oJump 31 (1 4 17
  21)) (oLet 32 (oB (bConst 64 168)) (oLet 33 (oB (bAdd 64 1 32)) (oDo (oB (bStore 33 8 29)) (oLet 34 (oB (bConst 64 176)) (oLet 35 (oB
  (bAdd 64 1 34)) (oLet 36 (oB (bConst 64 17)) (oDo (oB (bStore 35 8 36)) (oJump 31 (1 4 17 21)))))))))))))))) (oJump 31 (1 4 17
  21))))))))))))))))))))))))))))))))
))))
