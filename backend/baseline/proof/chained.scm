# Several instructions in the text of 1 way: a chain is (TO K NATS), what is left to write behind the first K octets, from `blo_to` in front of the way
#
#   (chain-from TO)                     nothing is written yet
#   (chain-by CHAIN COUNT LOW DOES)     1 instruction of COUNT octets more: LOW proves those that the walk stored K octets on, and (DOES TO LOW) is what is left behind it
#   (chain-mov D B)                     DOES for MOV of 2 registers, each of `own-reg` or `fixed-reg`
#   (chain-end CHAIN)                   `blo_to` behind them all
(define-library (backend baseline proof chained)
	(import (owl toplevel)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) tr)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (bootstrap sx-compiler decode bridge) sxb-natv)
		(only (backend amd64-baseline proof maskop) num8)
		(only (backend baseline proof spell) moved)
		(only (backend baseline proof fetches) low-text))
	(export chain-from chain-by chain-mov chain-end own-reg fixed-reg)
	(begin
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (chain-from to) (list to 0 (pth to 'anl 'anr)))
		(define (chain-by chain count low does)
			(let* ((k (cadr chain)) (nats (caddr chain)) (there (λ (j) `(iand ,nats ,(n j)))))
				(if (= k 0) (list (does (car chain) low) count nats)
					(list
						(moved (does (car chain) `(mpbid ,(congr 'congr_blm_low same `(Lsyl blo_there ,(there k)) same same) ,low))
							(tr `(Lsyl blo_there (iand (iand ,(snd nats) ,(n k)) ,(n count))) `(sylc pAddEq ,same (La1i ,(bkM-add k count)))))
						(+ k count) nats))))
		(define chain-end car)
		# a register is (NUM HIGH LOW), what proves `abl_num`, and that its parts are those of the walk
		(define (own-reg num) (list num same same))
		(define (fixed-reg k) (list (fst (num8 k)) `(Lsyl abl_hiZ ,(num8 k)) (tr `(Lsyl blo_loSmall ,(num8 k)) (sxb-natv k))))
		(define (chain-mov d b)
			(λ (to low) `(Lsyl blo_doRR (iand (iand ,to (iand ,(car d) ,(car b))) ,(low-text low (congr 'congr_blo_rr (sxb-natv #x8B) (cadr d) (caddr d) (cadr b) (caddr b)))))))
))
