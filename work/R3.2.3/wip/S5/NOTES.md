# Agent S5 notes (R3.2.3, `bk_slotAt`)

Compile: `wip/S5/tools/c.sh bk/image` (filtered log in `wip/S5/tools/err.txt`); paren balance
`python3 -I wip/S5/tools/bal.py NAME1,NAME2 wip/S5/bk/image.mm1`.

- Done, integrated: `bk_slotAt` (`bk/image.mm1` 6/6, 0 axioms). `bkI_insEx` (every node phase has a slot `e` with
  `bk_ins` and `bytes_seq e bk_ten`) + `bkI_slotOct` (octets of a 10-octet table entry are fetchable in every memory
  with `bk_mem`).
- `bkI_insEx`: `bk_kind` cases, op nodes by the six `bk_opOk` disjuncts; shape lemmas `bkI_wImm/wAdd/wSub/wEq/wGet/
  wSet/wExit/wBr/wJmp`; intro lemmas `bkI_insXY/insS/insX/insJ/insBr/insI0/insI1/jcI` (local defs `bkI_xyI/xI/jI/bI/jc`
  mirror the `bk_ins` bodies; congruences by `bkLc-cong`, binder renaming by `put`); octet lemmas `bkI_s*`; jump phases
  `bkI_jCases` (parity `bkI_par`, predecessor `bkI_pred`, split `bkI_jSplit`).
- Moved from flow to dcell (flow statements unchanged): `bkS_fopOk`, `bkS_fk1..6`, `bkS_fokC`, `bkS_fokT`, `bkS_fokE`,
  `bkS_ftixP`, `bkS_ftix`.
- PITFALL: `fresh` must wrap the whole proof (it assigns leftover set metavariables); `let` bindings are not recursive;
  MM1 Lisp has no `append`/`range` (use `sCat`, literal lists).
