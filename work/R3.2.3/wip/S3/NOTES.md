# Agent S3 notes (R3.2.3)

Compile: `wip/S3/tools/c.sh bk/image` (errors in `wip/S3/tools/err.txt`); statements:
`python3 -I wip/S3/tools/stmt.py wip/S3/notes/image.stub.txt wip/S3/bk/image.mm1`.

- Done, integrated: `bk_enterJmp` (flow 13/13); `bk/image.mm1` 4/6: `bk_imageMem`, `bk_entryIns`, `bk_entryNoSys`,
  `bk_imageElf`. image.mm1 now imports encM and exec.
- Library `bkI_*`: `bkI_pAt/pAtNe/pAt68/pX/p68` (patched octet), `bkI_pSeq` (patched image is a byte seq),
  `bkI_seq/len/X`, `bkI_mByte` (writer byte at offset `Q` below data and not 0x44 is the byte of any memory with
  `bk_mem`), `bkI_entrySlot` (`bk_slot m x_entry (bk_eMovI x_rax 0)` via `wr_fetch`), `bkI_base/addr0/caOff`,
  Lisp `iEv` (numeral evaluation of offset terms with proof), `iNe` (`~ I = 0x44`), `iPc/iPw` (field congruence).
- PITFALL: never build proof terms with dotted pairs (`(cons 0 'x)`); `tl` of them is not an atom and refine fails with
  "syntax error" deep inside `refine-extra-args`. Use `(list v p)` and `nth`.
- Lemmas S2 left in flow that imageCell needs (`bkS_fdvAt/fdvFr/fdvTb/fcellInj/fencSet/fencCong(X)/fltLe/fslot/
  fadd1/fgeFs/fatCong/ffstCong`, S3's `bkS_jCan/jBlk/jBlkEq`) sit above image in the import order. Plan agreed with the
  coordinator: move them into a new `bk/dcell.mm1` (imports table, bkScong, encM; copy flow's top `do` block of
  `sH/sExps/sApp/sElim` helpers) imported by image; delete them from flow (flow exports unchanged).
- imageCell without existence of the cell value: `x_at (bk_DV L D) C` is the unique `v` with `bk_dcell C v` or, if
  none, `mz`; both are words if (a) `bk_dcell` is functional at `C` (frame: cancel `C + i + 1 = k0` (`bkS_jCan`),
  frame vs `C >= k0`: `C < k0` contradiction, frame vs table: `bkS_fgeFs`, table vs table: cancel `bk_fs` then
  `bkS_fcellInj`) and (b) every value is a word: `0`; `bk_enc t x` with `bk_valTy t` and `ir_val t x` (frame:
  `bk_dataOk` entry clause + block 0 `bk_blockOk` sig clause + `bkS_nthFun`/`bkS_nthAt`; table: `bk_dataOk` cell
  clause). Word: `word_W1`/`word_W64` (`concrete.mm1`) after `ir_valW1/W64`, `enc = x` by `wr_iteF` twice. Code:
  `enc = bk_cv L x`, `irt_codeVal` + `bkS_jBlk`/`bkS_jBlkEq` give `blk x = j < nb`, `bkS_sumLt` gives `bs j < total`,
  then `bk_addr total < bk_ca L ncells < 2^31` (`bk_ok`). This avoids decomposing a table cell index (no division).
- Open `bk_imageCell`: bytes are easy (`wr_data` at `wr_rip T0 1 + 10 tot + 8 C + J`, `bkI_mByte`-style transfer to the
  patched image, data part of `bk_code` via `relationAt`), but the value needs `x_word (x_at (bk_DV L D) C)`:
  `bk_dcell` value per cell (move S2's `bkS_fdvAt/fdvFr/fdvTb/fcellInj/...` from flow into image or table, add frame
  cells above `k0` = 0), then `bk_valTy` cases: word (`ir_valW1/W64` -> `wW`) or code (`irt_codeVal`, `bkS_jBlkEq`,
  `bs j <= total`, `bk_addr total < 2^31` from `bk_ok`). Then `wr_le64Seq`, `bytes_total`, `x_at (wr_le64 V) k`
  by `bkMe-at` on the le64 tree, `wr_le64Value`.
- Open `bk_slotAt` (consumed by T2's `bk/stepK.mm1`, statement frozen). Plan:
  1. Sum split (new, by induction on `N` with `bkS_sumSucc`): `pNat N -> (A. i < N, pNat (x_at F i)) -> paLT K
     (bk_sum F N) -> E. I E. A (I < N /\ A < x_at F I /\ K = bk_sum F I + A)`. Apply to `bk_bszG` (blocks, `N = nb`,
     `bkL_bszAt/bkL_bszH`), `bk_gszG L j` (groups, `N = ms (bk_n L j)`), `bk_szG L j m` (nodes, `N = bk_gl L j m`,
     `bkL_szAt`): every `K < bk_total L` is `bk_idx L j m t q` with the four `word_below` facts of `bk_E`.
  2. An encoding at every position: `E. e (bk_ins L D j m t q e /\ bytes_seq e bk_ten)`, case split by `bk_kind`
     (table.mm1) and the node's form, phases below `bk_size` (`bk_size*` in table.mm1); `bytes_seq` of `bk_e2/e3/e4/
     eMovI/eAbs/pad` via the encM generators (`bkMe-fin/bkMe-bel` as in `bytes_catSeq`), immediates `< 2^64` /
     disp32 `< 2^31` from `bk_ok` (`bk_ca L ncells < 2^31`, `bk_cv`, `bk_ta`). This is the bulk of the work.
  3. `x_at (bk_E L D) K = e` by T2's `bk_EAt` (table.mm1) at that position.
  4. Octets: for `J < 10`, `bytes_total` on `e` gives `b`; `bytes_at (bk_code L D) (10 K + J) b` from the code
     disjunct (`relationAt`); `x_atRead` on `wr_ok`'s `x_seq (bk_code L D)`; then `wr_data`-style read at
     `bk_base + 10 K + J = bk_addr K + J` (but `wr_data` is for `wr_rip T N + I` with `N = u1`: `bk_base = wr_rip bk_T0
     u1`), then `bkI_mByte` (offset `130 + 10 K + J` is below the data start `bkI_caOff` and is not 0x44).
