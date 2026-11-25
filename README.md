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

Render the specification to HTML, 1 page per document:

```sh
nix build
xdg-open result/index.html
```

## Contributing

See [docs/contributing/](docs/contributing/README.md)

## License

GPL-3.0 © 2026 kp2pml30
