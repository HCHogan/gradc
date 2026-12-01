{
  description = "gradc: a Lean formalisation and a Haskell reference for its rules";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      # The reference checker; building it runs its property tests.
      packages = forAll (pkgs: rec {
        ref = pkgs.haskellPackages.callCabal2nix "gradc-ref" ./ref { };
        default = ref;
      });

      checks = forAll (pkgs: { ref = self.packages.${pkgs.stdenv.hostPlatform.system}.ref; });

      devShells = forAll (pkgs: {
        default = pkgs.mkShell {
          packages = [
            (pkgs.haskellPackages.ghcWithPackages (p: [ p.QuickCheck ]))
            pkgs.cabal-install
            pkgs.elan
          ];
        };
      });
    };
}
