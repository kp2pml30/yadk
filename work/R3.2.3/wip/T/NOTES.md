# Agent T notes (R3.2.3)

Compile: `cd $W && OVERLAY=wip/T TMO=600 ./mc.sh bk/table` (also check `bk/flow`). Old sSrc/sNode/sTab copies moved
out of wip/T (identical to shared; sTab job done and integrated).

## Job 2: bk/table.mm1 (layout stubs), helper prefix `bkL_`
Proved (pub theorem): bk_addrNat, bk_addrSucc, bk_addrPlus, bk_caNat, bk_caPlus, bk_xaCell, bk_bsZero, bk_idxPlus,
bk_sizeImm/AS/Eq/Get/Set/Exit/Jmp/Br (via `bkL_szB` = body of bk_size, `bkL_szO/E/X/J/Br` per node shape,
`bkL_fImm/AS/Eq/Get` per op head with tag clashes `bkL-neg` built on sNode's `bkS_nD1/nD2` trees).

Also proved: bk_addrLt, bk_caLt (`bkL_addLe`, `bkL_leLt`). 18/24 done, compile 3.5 s / 0.93 GB.

Remaining (still `axiom` in wip/T/bk/table.mm1): bk_idxBlock, bk_idxBr, bk_idxNext (need bk_n / bk_gl uniqueness: C2's xi_nUniq / xi_glUniq, and src facts),
bk_kind (case split from bk_blockOk/bk_grpOk), bk_idxLt (sizes > 0 + prefix sum bounds), bk_EAt (idx injective
via sumUniq at 3 levels + bk_ins functional in E).
