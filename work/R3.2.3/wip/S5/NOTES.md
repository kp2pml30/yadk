# Agent S5 notes (R3.2.3, `bk_slotAt`)

Compile: `wip/S5/tools/c.sh bk/image` (filtered log in `wip/S5/tools/err.txt`); paren balance
`python3 -I wip/S5/tools/bal.py NAME1,NAME2 wip/S5/bk/image.mm1`.

- `bk_slotAt` proved in `wip/S5/bk/image.mm1` from `bkI_insEx` (every node phase has a slot `e` with `bk_ins` and
  `bytes_seq e bk_ten`) + `bkI_slotOct` (octets of a 10-octet table entry are fetchable in every memory with `bk_mem`).
- `bkI_insEx`: `bk_kind` cases, op nodes by the six `bk_opOk` disjuncts; shape lemmas `bkI_wImm/wAdd/wSub/wEq/wGet/wSet/
  wExit/wBr/wJmp`, intro lemmas `bkI_insXY/insS/insX/insJ/insBr/insI0/insI1` (local defs `bkI_xyI/xI/jI/bI/jc` mirror the
  `bk_ins` bodies; congruences by `bkLc-cong`, binder renaming by `put`), octet lemmas `bkI_s*`.
- Moved from flow to dcell (flow statements unchanged): `bkS_fopOk`, `bkS_fk1..6`, `bkS_fokC`, `bkS_fokT`, `bkS_fokE`,
  `bkS_ftixP`, `bkS_ftix`.
- Open: `bkI_wJmp` (temporary axiom): phases of a jump `q < 4 k + 2`: `q = 0`, `q = 4 k + 1`, or `q = 2 t + 1 / 2 t + 2 /
  2 (k + t) + 1 / 2 (k + t) + 2` with `t < k` (parity by `word_remTotal` at 2, predecessor, `Tb0`/`Tb1` order lemmas
  `bkL_b0lt`, `bkL_lt10`, `bkL_qO`, `bkL_qE`, `bkL_q5`), then `bkI_insJ` with `bkI_jcI`.
- PITFALL: `fresh` must wrap the whole proof (it assigns leftover set metavariables); recursive `let` bindings do not work.
