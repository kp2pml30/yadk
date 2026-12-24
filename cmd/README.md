# Certified commands

`sxv.sh TEXT OUT DIR` compiles an SX program with the verified compiler and proves what the ELF `OUT` does, the theorem `sxv_elf` in `DIR`. Its head comment and that of `sxc-elf.sh` say what is where. `ya-prove sx` (SX7 in [docs/spec/frontend/sx.yamd](../docs/spec/frontend/sx.yamd)) runs any other SX function

## What an ELF does

`sxv_elf` is about the program that a text means. That this program computes a certain function is a theorem of its own, by a link (`frontend/sx/link`) of the program to its export. `--says UNIT` puts both together, for a UNIT about the program of the text:

```sh
ya-elab -I elab -I . cmd/sxtext.scm cmd/sx/cat.scm cat cat.sx
cmd/sxv.sh cat.sx cat.elf cat.run --says bootstrap/sx-compiler/top/cat-says
```

`cat.run/joined.mm0` then ends with the theorem `sxv_cat_says`, which has no premise about the compiler, the text or the ELF: what the octets `sxv_out` write is a start of what they read, and all of it after exit 0, and they write only once their input is read to its end. UNIT states it for any `Text` and `Elf` with 3 premises, which `sxc-elf.sh` takes from the run: the text is octets, `sxv_main` gives the ELF for it, and its program is the one that UNIT names. The third comes from the evaluation of the second, so it costs nothing. A text of another program is refused, also when only a variable has another name

`sxv.sh` ends with success only when `mm0-c` accepts the theorems, `joined.mm0` trusts just the primitives of `elab/hello/primitives.allow`, so UNIT adds no axiom, and the octets of `sxv_text` and `sxv_out` in it are those of `TEXT` and `OUT`

## The SX compiler from its sources

`sxv-bootstrap.sh DIR [OLD] [--certify [TEXT [UNIT]]]` writes `compiler.sx`, the text of the compiler, and `compiler.elf`, which compiles that text to itself, octet for octet. There are 2 ways to the first ELF:

- **From a certified ELF** `OLD`, in 1 minute and 1.4 GB. The text must still be SX as `OLD` reads it. The theorem `sxv_self_compiles` about `OLD` (`bootstrap/sx-compiler/top/self-says.mm0` of the commit that it is from) then says that what it wrote, after exit 0, does only what the program in the text allows, and `sxv_correct` says it of that program's own outputs. For the last certified ELF the first theorem is about `elf_traces`, the runs of an ELF of the old backend, and the second about `elf_regTraces` (`model/linux/regs.mm0`), which has more instructions: each covers the ELF that its own compiler makes
- **From nothing**, without `OLD`, in 30 s: `ya-lisp` runs the source. No theorem is about that run, so the ELF needs a certificate: `--certify` proves the theorems about it, as below for a large program. That takes a night: 9 to 10 h with 3 threads, about 5 h of it in 1 thread, a final proof of about 1 GB, about 27,000 of the 65,536 places for names and at most 33,000 of the 65,536 of the heap in `mm0-c`. This is estimated from 2 programs, `cat` and the reader of the compiler: 10,689 octets of text to an ELF of 23,891 in 74 minutes and 2.3 GB, on a busy machine and with the theorems about the compiler itself in the cache. The compiler does 9 times as much work on its own text of 91,324 octets. The peak for that is unknown. The last certified ELF, below, was made with the old backend, which took about 52,000 of the places for a text of 71,808 octets

With a TEXT, `--certify` does the same for a program instead: `compiler.elf` compiles it to `program.elf`, which has to be the ELF of the theorems. A UNIT adds the theorems about what that program does, as `--says` of `sxv.sh`. `cmd/check.sh` does that for `cat`, with the theorems that the cache has, so that the way to a certificate stays tested. `YA_ELAB_CACHE` names another cache, and with an empty one everything is proved again: 44 minutes with 3 threads on a busy machine, 2.6 GB at the peak:

```sh
ya-elab -I elab -I . cmd/sxtext.scm cmd/sx/cat.scm cat cat.sx
YA_ELAB_CACHE=$(mktemp -d) cmd/sxv-bootstrap.sh out --certify cat.sx bootstrap/sx-compiler/top/cat-says
```

The last certified ELF is of 2026-12-24. The certificate is not in the repository, but commit `34117c9c42857d58e5ee0d4189f40abc583895d2` gives its text and its ELF again, with `elab/tests/sx-text/elf.scm bootstrap/sx-compiler/src/sx/verified.scm sx-top-verified sxv-main OUT`. `elab/tests/sx-text.sh` does that, checks the hash and bootstraps from this ELF:

| File | Octets | SHA-256 |
|---|---|---|
| text | 71,808 | `07660b54fc0444e6082261e20a977290e3674b9d413327ccc3b209bb5b53b68d` |
| ELF | 950,588 | `02e8c9495fc67ac79a18d54f4d7a200064290028e149a21a1ecab6026e56e321` |

Trusted at the start are the C compiler that builds `ya-lisp` and `mm0-c`, `mm0-c` itself and, for the theorem being about these 2 files, the boot image of `ya-lisp`, which joins the `.mm0` and compares the octets

## The YAIR compiler

It is an SX program (`bootstrap/yair-compiler/main.scm`), so an ELF of the SX compiler makes it, with no certified run (BS1.3). `yc.elf` then takes the raw text of a program for the bottom, as `example/yair/hello.yair`, or with objects (the dialect `ref`), as `example/yair/reverse.yair`:

```sh
ya-elab -I . elab/tests/sx-text/elf.scm bootstrap/yair-compiler/main.scm sx-yair-compiler yc-main yc text
sxc.elf <yc.sx >yc.elf
yc.elf <example/yair/hello.yair >hello
```

- **What it guarantees**: `yc_compiles` in `bootstrap/yair-compiler/runs.mm0`. After exit 0 the text has 1 meaning, is well typed, and the ELF does only what it allows. This is conditional for now: no ELF has the certificate that it takes
- **Not with UB**: from the first op whose obligation is false, the text allows everything, and so the ELF may do anything. The compiler doesn't look for such ops; that there are none is for the author of the text to prove
- **What it takes from a real machine**: 2 runs that exited with 0. The one of `sxc.elf` that read `yc.sx` and wrote `yc.elf`, and yours of `yc.elf` that read the text and wrote the ELF
- **Its other premises**: `sxc.elf` is what today's SX compiler, `sxv_main`, gives for its own text, and `yc.sx` is a text of the program `yc_prog`, which `bootstrap/yair-compiler/text.sh yc.sx DIR` proves. The first takes a certificate of `sxv-bootstrap.sh --certify` made with the backend with registers, and there is none yet: the last certified ELF, above, is what an older `sxv_main` gives
- **A refusal**: exit 1 and no output, which is tested. Proved is that then nothing is written and the exit isn't 0. `cmd/yc.scm`, the same compiler in ya-lisp, says which rule and where
- **Objects**: they lie in a store of a fixed size that nothing collects. `ref_new` takes its second target when that is full, and always from 2^32 slots or octets on. The theorem allows it at any time, but for an object of nothing. See `backend/object/README.md`
- **What it doesn't have yet**: `ref_newOpaque`, `any-get-kind`, `any-num-slots` and `any-num-octets`, and the ops of `code_ptr` in a program with objects. It refuses them, as it does a constant above 2^61 - 3 as the index of a slot, and `cmd/yc.scm` says so by name
- **A text with proof slots**: `cmd/yair-erase.scm` writes its raw text. It is untrusted, and the theorem is about what it wrote

## A large program

A text of 10.7 KB takes about an hour with 3 threads, one of 90 KB a night. Run such a compile as a service of its own, so that it outlives the terminal and running out of memory ends nothing else:

```sh
git worktree add --detach /var/tmp/big/tree && cd /var/tmp/big/tree
systemd-run --user --unit=sxv-big --collect -p MemoryMax=16G -p MemorySwapMax=0 -p WorkingDirectory="$PWD" \
	-p StandardOutput=append:/var/tmp/big/log -p StandardError=append:/var/tmp/big/log \
	--setenv=PATH="$PATH" --setenv=YA_LISP_JOBS=1 --setenv=YA_PROVE_PROGRESS=1000 \
	--setenv=YA_ELAB_CACHE=/var/tmp/big/cache \
	bash cmd/sxv.sh /var/tmp/big/program.sx /var/tmp/big/out.elf /var/tmp/big/run
```

- **Sources**: a tree that nobody edits while it runs, as every step reads its files
- **Progress**: `run/run/prove.log`, a line each `YA_PROVE_PROGRESS` theorems; then `run/prove.log` for the final theorem. `log` ends with `sxv: sxv_text is ..`, after `mm0-c accepts sxv_elf`
- **Stop**: `systemctl --user stop sxv-big`
- **Resume**: the same command. The theorems of finished batches come from the cache, those after them are proved again. A change of the `ya-elab` binary or of what the theorems use makes them miss
- **Threads**: `YA_LISP_JOBS`, each with a heap of its own. 1 needs the least memory
- **Cache**: a run holds the theorems it uses until it ends, whatever `YA_ELAB_CACHE_MIB` allows. Unless set, that is 1/4 of the free disk, with the cache counted as free, and at most 32 GiB, once for the theorems and once for all else. With the same limit, and until the disk is full, a sweep comes at most every 10 minutes, so the cache may be larger in between. One that deletes entries of the last day says so. That does not protect a stopped run, whose theorems a sweep of another run may take, so give a large program a cache of its own. It takes about 16 KB a theorem

`ya-prove sx --long` does the part on memory and stopping for 1 run, but `sxv.sh` has a second step after it

## Limits

- `mm0-c` has 65,536 places for the names of the terms in the joined `.mm0`, several for each name, and takes a file of 4 GB and a joined `.mm0` of 512 MB
- 1 statement of a `.mm0`, and the generated proof program, have at most 16 MB
