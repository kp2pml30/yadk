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
- Open `bk_imageCell`: bytes are easy (`wr_data` at `wr_rip T0 1 + 10 tot + 8 C + J`, `bkI_mByte`-style transfer to the
  patched image, data part of `bk_code` via `relationAt`), but the value needs `x_word (x_at (bk_DV L D) C)`:
  `bk_dcell` value per cell (move S2's `bkS_fdvAt/fdvFr/fdvTb/fcellInj/...` from flow into image or table, add frame
  cells above `k0` = 0), then `bk_valTy` cases: word (`ir_valW1/W64` -> `wW`) or code (`irt_codeVal`, `bkS_jBlkEq`,
  `bs j <= total`, `bk_addr total < 2^31` from `bk_ok`). Then `wr_le64Seq`, `bytes_total`, `x_at (wr_le64 V) k`
  by `bkMe-at` on the le64 tree, `wr_le64Value`.
- Open `bk_slotAt`: needs every `K < total` as `bk_idx j m t q` with `q < bk_size` (sum decomposition over blocks,
  groups, nodes), a `bk_ins` for every phase (case split per kind), `bytes_seq E 10` per encoding, then
  `bkI_mByte` per octet (`bk_addr K + J` = writer data offset `10 K + J`, below the data start, not 0x44).
