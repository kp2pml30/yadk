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
    in
    {
      packages = forEachSystem (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
          yamd = inputs.yamd.packages.${system}.default;
        in
        {
          mm0-c = pkgs.stdenv.mkDerivation {
            pname = "mm0-c";
            version = inputs.mm0.shortRev;
            src = inputs.mm0 + "/mm0-c";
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
            patches = [ ./support/patches/mm0-rs-dedupe-globals.patch ];
            cargoRoot = "mm0-rs";
            buildAndTestSubdir = "mm0-rs";
            cargoLock.lockFile = inputs.mm0 + "/mm0-rs/Cargo.lock";
            cargoBuildFlags = [ "--locked" ];
            cargoTestFlags = [ "--locked" ];
            buildNoDefaultFeatures = true;
            checkNoDefaultFeatures = true;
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

        pre-commit-check = inputs.git-hooks.lib.${system}.run {
          src = ./.;
          # work/ holds byte-pinned proof sources: fixers would break their sha256 and cmp checks
          excludes = [
            "^work/"
            # Whitespace fixers would corrupt blank context lines
            "^support/patches/"
          ];
          hooks =
            let
              pkgs = import nixpkgs { inherit system; };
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

              trim-trailing-whitespace.enable = true;
              end-of-file-fixer.enable = true;
              check-added-large-files.enable = true;
              check-json.enable = true;
              check-yaml.enable = true;
              check-toml.enable = true;
              check-merge-conflicts.enable = true;
              editorconfig-checker = {
                enable = true;
                types = [ "text" ];
                excludes = [ "^LICENSE$" ];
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
              self.packages.${system}.mm0-c
              self.packages.${system}.mm0-rs
            ];
          };
        }
      );
    };
}
