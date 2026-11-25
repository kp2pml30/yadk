{
  description = "YADK: foundation for proven software development";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    systems.url = "github:nix-systems/default";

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

        pre-commit-check = inputs.git-hooks.lib.${system}.run {
          src = ./.;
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
            buildInputs = enabledPackages ++ [ inputs.yamd.packages.${system}.default ];
          };
        }
      );
    };
}
