# Agent S2 notes (R3.2.3, bk/flow.mm1)

Compile: `wip/S2/tools/c.sh bk/flow` (errors in `wip/S2/tools/err.txt`); statement check:
`python3 -I wip/S2/tools/stmt.py notes/flow.stub.mm1.txt wip/S2/bk/flow.mm1`; paren check `wip/S2/tools/parens.py F a b`.

- Proved and integrated: `bk_advGet`, `bk_enterPh`, `bk_advSet` (flow 11/13). Open: `bk_hereInit` (FALSE, below),
  `bk_enterJmp`.
- `bk/bkScong.mm1`: copy of T's congruence generator renamed `bkLc` -> `bkSc`, plus J-congruences of
  ty/arg/frame/srcAt/here, `a64_rd` address/memory, set congruences of here in g/w/s (bkSc_hereCg/Cw/Cs).
- flow uses internal lemmas of bk/table.mm1: bkL_srcBlk, bkL_glEx, bkL_endNot, bkL_isEffI, bkL_addLe, bkL_caCong.
- bk_hereInit is FALSE when block 0 has more than bk_fs = 64 parameters: frame index 0 lives in cell k0-1 >= 64,
  a table cell (e.g. a table of code values: the cell holds an address, the word1 parameter needs 0/1) or outside the
  image. Fix proposal: add `~ paLT bk_fs (bk_k L mz)` to bk_dataOk.
- PITFALL (besides S's): an `E. v` that is part of a hypothesis/body in the context blocks eliminating v; also the
  goal's binder names get fixed by the first branch (use the same names in the other branch, or `put`).
- x/main.mm1: `xc_compile8/7` proved and integrated; `xc_e2e8/7` open (need bk_init of xc_D8/7 for R3.1.1's
  `fe_xWorld` witness and fe_exit/fe_res -> fe_wRet/fe_wTrap); x/accept (closed bk_src of the 14 blocks) and
  x/image (writer bounds, image = written octets) untouched.
- `bk_hereInit` proved after the approved `bk_dataOk` strengthening (flow 12/13). Reusable for enterJmp:
  `bkS_ftyped` (entry typed from per-cell typing + world tail), `bkS_fiLast`, `bkS_fiSrcAt` (srcAt at a block start
  from start state; generalise J = mz), `bkS_fblk0` (sig/body as sets), bkSc_here* congruences, `bkS_ffstSet`.
- enterJmp plan: v : code S via hereArg at m0 (frame m0, not m); block j2 with bv j2 = v, sig j2 = S from
  ir_val code + nth/prog; cv v = addr (bs j2) = addr (idx j2 0 0 0) (bk_idxBlock, blk uniqueness from distinct bv);
  source jump step from sSrc (srcJmp / reachJump); frame of j2 from the jarg reads.
