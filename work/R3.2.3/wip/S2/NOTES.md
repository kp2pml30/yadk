# Agent S2 notes (R3.2.3, bk/flow.mm1)

Compile: `wip/S2/tools/c.sh bk/flow` (errors in `wip/S2/tools/err.txt`); statement check:
`python3 -I wip/S2/tools/stmt.py notes/flow.stub.mm1.txt wip/S2/bk/flow.mm1`.

- Proved and integrated: `bk_advGet` (helpers bkS_fdataTab, fvalTab, fvalVT, fvalTyCong, fgetVal, fgetH, fgetB).
- `wip/S2/bk/bkScong.mm1`: copy of T's congruence generator renamed `bkLc` -> `bkSc`, plus J-congruences of
  ty/arg/frame/srcAt/here, `a64_rd` address, and set congruences of here in g/w/s (bkSc_hereCg/Cw/Cs). Compiles.
  Not yet imported by flow.
- bk_hereInit is FALSE when block 0 has more than bk_fs = 64 parameters (frame cell k0-1 >= 64 is a table cell or
  outside the image). Fix proposal: add `~ paLT bk_fs (bk_k L mz)` to bk_dataOk (or k <= fs to bk_blockOk).
- bk_advSet needs `~ paLT C en` for the table cell C >= fs: true (a table-typed arg needs an op before, ops have
  en < fs) but needs an induction on en; or add `~ paLT bk_fs (bk_en L J M T)` to bk_effOk.
- Plan enterPh: set version with {j M T q} bound and g w s via bkSc_here* copies; class version via pNat
  elimination + bkSc_k_bk_here_3, fhereCongM/T, bkSc_k_bk_idx_*, ph K-congruence.
