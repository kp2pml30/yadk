# YADK

Foundation for proven software development: a verified compiler from WASM to native code, checked by MM0

[![license](https://img.shields.io/badge/license-GPL--3.0-blue.svg)](LICENSE)

## Background

Every proof is an MM0 theorem checked by the small trusted `mm0-c` checker; there is no own logic and no LEAN runtime to trust. Frontends compile into 1 IR, YAIR, whose programs carry proof slots; backends compile it into machine code. The specification is in [docs/spec/](docs/spec/index.yamd), written in [YAMD](https://git.kp2pml30.moe/ya/yamd)

## Install

Prerequisites: [Nix](https://nixos.org) with flakes enabled

```sh
nix develop
```

## Usage

Build the pinned proof toolchain once (rebuild after changing the elaborator), then rerun only the second command after a proof edit:

```sh
nix build .#ya-prove -o .local/prove
.local/prove/bin/ya-prove work/R1.1.1/model.scm work/R1.1.1/model.mm0 --allow ya-elab/hello/primitives.allow
```

`ya-prove` takes a proof program or a `work/` unit exporting `F`. It joins the independent `.mm0` with its imports, checks the converted proof with `mm0-c`, and optionally checks the primitives against `--allow`. New result-cache entries are published only after all checks pass. Set `YA_ELAB_CACHE` to override `${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab`

For the full regression gates, run `ya-elab/r111/check.sh --test`, `ya-elab/hello/check.sh --test`, and `ya-elab/corpus/check.sh --test`. Without `--test` these check only the selected proofs; for example, `ya-elab/corpus/check.sh R2.2-zf.1b` checks 1 task

Render the specification to HTML, 1 page per document:

```sh
nix build
xdg-open result/index.html
```

## Contributing

See [docs/contributing/](docs/contributing/README.md)

## License

GPL-3.0 © 2026 kp2pml30
