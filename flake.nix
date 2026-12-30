{
  description = "YADK: foundation for proven software development";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    systems.url = "github:nix-systems/default";

    mm0 = {
      url = "github:digama0/mm0/0d414c0bfdaaeb7fea571895127abc1fa5a3d956";
      flake = false;
    };

    git-hooks = {
      url = "github:cachix/git-hooks.nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    yamd = {
      url = "git+https://git.kp2pml30.moe/ya/yamd";
      inputs.nixpkgs.follows = "nixpkgs";
      inputs.systems.follows = "systems";
      inputs.git-hooks.follows = "git-hooks";
    };
  };

  outputs =
    inputs@{ self, nixpkgs, ... }:
    let
      lib = nixpkgs.lib;
      forEachSystem = lib.genAttrs (import inputs.systems);
      # The directories of proof sources (elab/roots.sh)
      sourceRoots = lib.splitString "\n" (lib.fileContents ./elab/roots);
    in
    {
      packages = forEachSystem (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
          yamd = inputs.yamd.packages.${system}.default;
          mm0Patches = [
            ./support/patches/mm0-rs-dedupe-globals.patch
            ./support/patches/mm0-rs-mmu-unfold-mismatch.patch
          ];
          # With the tests that the patches bring
          mm0CSource = pkgs.applyPatches {
            name = "mm0-c-source";
            src = inputs.mm0;
            patches = [
              ./support/patches/mm0-c-dummy-matched-twice.patch
              ./support/patches/mm0-c-bound-arguments.patch
            ];
          };
        in
        {
          ya-lisp = pkgs.stdenv.mkDerivation {
            pname = "ya-lisp";
            version = "0.1.0";
            # Our tests and text stay out, so editing them does not rebuild
            src = lib.fileset.toSource {
              root = ./bootstrap/lisp;
              fileset = lib.fileset.difference ./bootstrap/lisp (
                lib.fileset.unions [
                  ./bootstrap/lisp/check.sh
                  ./bootstrap/lisp/regression
                  ./bootstrap/lisp/README.md
                ]
              );
            };
            buildPhase = ''
              make CC="$CC" bin/vm
              bin/vm fasl/init.fasl --bootstrap ol.scm -o fasl/ol.fasl
              make CC="$CC" bin/ya-lisp
            '';
            installPhase = ''
              install -Dm755 bin/ya-lisp $out/bin/ya-lisp
            '';
          };

          # ya-lisp with ya-elab's libraries preloaded (elab/preload.scm): a proof file run from a tree
          # whose sources of them are the same does not compile them, one whose sources differ does. The
          # keys of cached results cover this binary, so what it does not preload stays out
          ya-elab = pkgs.stdenv.mkDerivation {
            pname = "ya-elab";
            version = "0.1.0";
            src = lib.fileset.toSource {
              root = ./.;
              fileset =
                lib.fileset.difference
                  (lib.fileset.unions [
                    ./bootstrap/lisp/c
                    ./elab/preload.scm
                    (lib.fileset.fileFilter (f: f.hasExt "scm") ./elab/core)
                    (lib.fileset.fileFilter (f: f.hasExt "scm") ./elab/mm0)
                    (lib.fileset.fileFilter (f: f.hasExt "scm") ./elab/out)
                  ])
                  (
                    lib.fileset.unions [
                      ./elab/core/cache.scm
                      ./elab/core/entry.scm
                      ./elab/core/imports.scm
                      ./elab/core/job.scm
                      ./elab/core/main.scm
                      ./elab/core/model.scm
                      ./elab/core/place.scm
                      ./elab/core/source.scm
                      ./elab/core/thm-jobs.scm
                      ./elab/out/link.scm
                    ]
                  );
            };
            buildPhase = ''
              ${self.packages.${system}.ya-lisp}/bin/ya-lisp --preload elab/preload.scm -o elab.fasl
              # Keys of cached results cover the binary, so its assertions name no directory of this repository
              $CC -std=c23 -O2 -fmacro-prefix-map=bootstrap/lisp/=ya-lisp/ -DYA_IMAGE="\"$PWD/elab.fasl\"" -o ya-elab bootstrap/lisp/c/*.c
            '';
            installPhase = ''
              install -Dm755 ya-elab $out/bin/ya-elab
            '';
          };

          ya-prove = pkgs.writeShellApplication {
            name = "ya-prove";
            runtimeInputs =
              (with self.packages.${system}; [
                ya-elab
                mm0-rs
                mm0-c
              ])
              ++ (with pkgs; [
                bash
                coreutils
                diffutils
                findutils
                gawk
                gitMinimal
                gnused
                python3
                util-linux
              ]);
            text =
              let
                support = lib.fileset.toSource {
                  root = ./.;
                  fileset = lib.fileset.unions (
                    [
                      ./elab/core
                      ./elab/mm0
                      ./elab/out
                      ./elab/fix
                      ./cmd/driver
                      ./elab/mm0-join.scm
                      ./elab/mm0-prune.scm
                      ./elab/mmu-mmb.scm
                      ./elab/hello-audit.scm
                      ./elab/library-paths.scm
                      ./elab/proof-gate.sh
                      ./elab/prove-input.py
                      ./elab/roots
                      ./elab/roots.sh
                    ]
                    # what ya-prove sx and sx-prem judge their claims against
                    ++ map (root: lib.fileset.fileFilter (file: file.hasExt "mm0") (./. + "/${root}")) (
                      lib.filter (root: builtins.pathExists (./. + "/${root}")) sourceRoots
                    )
                  );
                };
                libraries = lib.fileset.toSource {
                  root = ./elab;
                  fileset = lib.fileset.unions [
                    ./elab/core
                    ./elab/mm0
                    ./elab/out
                  ];
                };
              in
              "runtime=${support}/elab\nlibraries=${libraries}\n" + builtins.readFile ./elab/prove.sh;
          };

          mm0-c = pkgs.stdenv.mkDerivation {
            pname = "mm0-c";
            version = inputs.mm0.shortRev;
            # 2 dummies of a definition in the MMB can't match 1 of the .mm0, and a term has the variables of its bound
            # arguments: upstream's pull requests 212 and 221
            src = mm0CSource;
            sourceRoot = "${mm0CSource.name}/mm0-c";
            dontConfigure = true;
            buildPhase = ''
              $CC main.c -O2 -Wall -o mm0-c
            '';
            installPhase = ''
              install -Dm755 mm0-c $out/bin/mm0-c
            '';
          };

          mm0-rs = pkgs.rustPlatform.buildRustPackage {
            pname = "mm0-rs";
            version = inputs.mm0.shortRev;
            src = inputs.mm0;
            # Shares repeated Lisp globals across import paths: roughly halves peak memory on the large proofs.
            # Its caches are unreadable by stock mm0-rs
            # The MMU exporter fails with an error instead of hanging or panicking on a proof that
            # unfolds another definition of the same name, which an environment with errors can hold
            patches = mm0Patches;
            cargoRoot = "mm0-rs";
            buildAndTestSubdir = "mm0-rs";
            cargoLock.lockFile = inputs.mm0 + "/mm0-rs/Cargo.lock";
            cargoBuildFlags = [ "--locked" ];
            cargoTestFlags = [ "--locked" ];
            buildNoDefaultFeatures = true;
            checkNoDefaultFeatures = true;
          };

          # MM1 to ya-lisp (ELABORATOR.md E12.5), a crate on the patched mm0-rs library, laid out as
          # in the repository: tools/mm1-transpile next to third-party/mm0
          mm1-transpile = pkgs.rustPlatform.buildRustPackage {
            pname = "mm1-transpile";
            version = "0.1.0";
            src = pkgs.runCommand "mm1-transpile-src" { } ''
              mkdir -p $out/tools $out/third-party
              cp -r ${./tools/mm1-transpile} $out/tools/mm1-transpile
              cp -r ${
                pkgs.applyPatches {
                  name = "mm0-patched";
                  src = inputs.mm0;
                  patches = mm0Patches;
                }
              } $out/third-party/mm0
            '';
            cargoRoot = "tools/mm1-transpile";
            buildAndTestSubdir = "tools/mm1-transpile";
            cargoLock.lockFile = ./tools/mm1-transpile/Cargo.lock;
            cargoBuildFlags = [ "--locked" ];
          };

          # The specification rendered to HTML, 1 page per document
          default = pkgs.runCommand "yadk-spec" { } ''
            ${yamd}/bin/yamd ${./docs/spec}/index.yamd --root ${./docs/spec} --mode multi -o $out
          '';
        }
      );

      formatter = forEachSystem (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
          config = self.checks.${system}.pre-commit-check.config;
          inherit (config) package configFile;
        in
        pkgs.writeShellScriptBin "pre-commit-run" ''
          ${pkgs.lib.getExe package} run --all-files --config ${configFile}
        ''
      );

      checks = forEachSystem (system: {
        spec = self.packages.${system}.default;

        mm0-peano =
          let
            pkgs = import nixpkgs { inherit system; };
            inherit (self.packages.${system}) mm0-c mm0-rs;
            examples = inputs.mm0 + "/examples";
          in
          pkgs.runCommand "mm0-peano" { } ''
            ${mm0-rs}/bin/mm0-rs compile -W ${examples}/peano.mm1 peano.mmb
            ${mm0-c}/bin/mm0-c peano.mmb < ${examples}/peano.mm0
            touch $out
          '';

        # The tests of upstream and of our patches: mm0-c refuses the false proofs and accepts the others
        mm0-c-tests =
          let
            pkgs = import nixpkgs { inherit system; };
            inherit (self.packages.${system}) mm0-c mm0-rs;
          in
          pkgs.runCommand "mm0-c-tests" { } ''
            for f in ${mm0-c.src}/tests/mm0_mmu/{pass,fail}/*.mmu; do
              name=''${f%.mmu} want=$(basename "$(dirname "$f")")
              # one that mm0-rs refuses itself says nothing about mm0-c
              ${mm0-rs}/bin/mm0-rs compile "$f" t.mmb >log 2>&1 || { [[ $want == fail ]] && continue; cat log; exit 1; }
              got=pass
              ${mm0-c}/bin/mm0-c t.mmb <"$name.mm0" >log 2>&1 || got=fail
              echo "$got $(basename "$name")" | tee -a results
              [[ $got == "$want" ]] || { echo "$name: mm0-c says $got"; exit 1; }
            done
            grep -q '^fail dummy_collapse$' results
            # a proof that mm0-rs doesn't write: from `is x` follows `al x (is x)`, by an axiom for a `p` without `x`
            code=0
            ${mm0-c}/bin/mm0-c ${./tools/tests/mm0-c/bound-argument.mmb} <${./tools/tests/mm0-c/bound-argument.mm0} || code=$?
            ((code == 255)) || { echo "bound-argument: mm0-c exit $code, not 255"; exit 1; }
            cp results $out
          '';

        pre-commit-check = inputs.git-hooks.lib.${system}.run {
          src = ./.;
          # The roots, cmd/driver aside, hold byte-pinned proof sources: fixers would break their sha256 and cmp checks
          excludes =
            map (root: "^${root}/" + lib.optionalString (root == "cmd") "(?!driver/)") sourceRoots
            ++ [
              # A copy of another branch's emitter, as it is there
              "^elab/tests/sx/data/emit4\\.py$"
              # A keeps control compares its declarations byte for byte
              "^elab/corpus/yair-base/"
              # Whitespace fixers would corrupt blank context lines
              "^support/patches/"
            ];
          hooks =
            let
              pkgs = import nixpkgs { inherit system; };
              owlSeed = "^bootstrap/lisp/fasl/init\\.fasl$";
              owlUpstream = [
                "^bootstrap/lisp/(bin/|c/|owl/|scheme/|tests/|Makefile$|ol\\.scm$)"
              ];
            in
            {
              check-commit-message = {
                enable = true;
                name = "check commit message";
                description = "Validate the commit message against conventional-commit rules.";
                entry = "${pkgs.python3}/bin/python3 ${./support/scripts/check-commit-message.py} --message-file";
                language = "system";
                stages = [ "commit-msg" ];
              };

              trim-trailing-whitespace = {
                enable = true;
                excludes = owlUpstream;
              };
              end-of-file-fixer = {
                enable = true;
                excludes = owlUpstream;
              };
              check-added-large-files = {
                enable = true;
                excludes = [ owlSeed ];
              };
              check-owl-seed-size = {
                enable = true;
                name = "check Owl seed size";
                entry = "${pkgs.python3Packages.pre-commit-hooks}/bin/check-added-large-files --enforce-all --maxkb=607";
                files = owlSeed;
              };
              check-json.enable = true;
              check-yaml.enable = true;
              check-toml.enable = true;
              check-merge-conflicts.enable = true;
              editorconfig-checker = {
                enable = true;
                types = [ "text" ];
                excludes = [
                  "^LICENSE$"
                  # Indented with spaces; the image has its source's hash, which the keys of cached results cover
                  "^bootstrap/lisp/ya/cache\\.scm$"
                ]
                ++ owlUpstream;
              };

              check-source-text = {
                enable = true;
                name = "check-source-text";
                entry = "${pkgs.python3}/bin/python3 ${./support/scripts/check-source-text.py}";
                files = "\\.(py|nix|yamd)$";
              };

              markdown-local-links = {
                enable = true;
                name = "markdown-local-links";
                entry = "${pkgs.python3}/bin/python3 ${./support/scripts/md-local-links.py}";
                types = [ "markdown" ];
              };

              nixfmt.enable = true;
              ruff.enable = true;
              ruff-format.enable = true;

              yamd-fmt = {
                enable = true;
                name = "yamd fmt";
                entry = "${inputs.yamd.packages.${system}.default}/bin/yamd --fmt";
                files = "\\.yamd$";
              };
            };
        };
      });

      devShells = forEachSystem (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
          inherit (self.checks.${system}.pre-commit-check) shellHook enabledPackages;
        in
        {
          default = pkgs.mkShell {
            inherit shellHook;
            buildInputs = enabledPackages ++ [
              inputs.yamd.packages.${system}.default
              self.packages.${system}.ya-lisp
              self.packages.${system}.mm0-c
              self.packages.${system}.mm0-rs
              pkgs.wasmtime
              pkgs.wasm-tools
            ];
          };
        }
      );
    };
}
